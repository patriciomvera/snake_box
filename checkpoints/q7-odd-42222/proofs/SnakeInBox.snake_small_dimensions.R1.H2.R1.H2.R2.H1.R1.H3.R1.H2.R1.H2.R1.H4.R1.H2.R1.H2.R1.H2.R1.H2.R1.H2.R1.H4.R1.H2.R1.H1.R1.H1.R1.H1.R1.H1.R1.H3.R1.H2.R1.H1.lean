import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 136355548954736) (lf 55528357437477) (lf 55528357437477)) (lf 8486466157489704943750) (lf 1933541)) (node (node (lf 1302663) (lf 98966247473176) (lf 1302663) (lf 1302663)) (lf 486415151055273996) (lf 62127843385361) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 126455380754476) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 119311441666201) (lf 16712122552)) (node (node (lf 2080595991) (lf 1597519) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 9298167940976811344028) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 10847144907794660253702) (lf 972891882211803272) (lf 135255904018598)) (node (node (lf 10805715081) (lf 92369446043676) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 6107603027) (lf 140203907735787)) (node (node (lf 119307280507029) (lf 131953475846196) (lf 119307280507029) (lf 119307280507029)) (lf 135802102669463) (lf 8255152219) (lf 16980599003)) (node (node (lf 53328528793625) (lf 16913031292) (lf 53328528793625) (lf 53328528793625)) (lf 8523358239) (lf 140202833862875) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 12483354682) (lf 22541666230281) (lf 22541666230281)) (lf 26391030824968) (lf 1679437) (lf 1126030764565946538)) (node (node (lf 29138736029715) (lf 138548935098396) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 46734747664404) (lf 132507124990160)) (node (node (lf 50031738724379) (lf 16644489336) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 68725987057755) (lf 139105000063196)) (node (node (lf 123705863954589) (lf 15301640271) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 123710025212121) (lf 3195179))) (node (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (lf 102816082665643) (lf 8707854109071898083468) (lf 59930162339885)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 51682885550102) (lf 2056403)) (node (node (lf 414348759850500116) (lf 12885450816) (lf 414348759850500116) (lf 414348759850500116)) (lf 549471593488007194) (lf 105181121531399715726917660) (lf 140204243271902)) (node (node (lf 2617548835) (lf 126458199326806) (lf 2617548835) (lf 2617548835)) (lf 97926681079912863791333380) (lf 6778806307) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (lf 29140078338053) (lf 44535120453641) (lf 15839568068)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (lf 1062952877965025450) (lf 101553901350691461298487312) (lf 9298226494919463764140)) (node (node (lf 963870386419851398) (lf 12215287860) (lf 963870386419851398) (lf 963870386419851398)) (lf 3557179428) (lf 136903762026697) (lf 2056315)) (node (node (lf 778271) (lf 14362001475) (lf 778271) (lf 778271)) (lf 139101174472877) (lf 1826911) (lf 3326221))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 876623) (lf 1925227)) (node (node (lf 14027202705) (lf 102265050841116) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 6107586579) (lf 140203773485287)) (node (node (lf 88520954912905) (lf 12483739706) (lf 88520954912905) (lf 88520954912905)) (lf 1107986675685277862) (lf 6376087579) (lf 17114816699)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 1432213954629058590) (lf 140202699579551) (lf 3244315))) (node (node (node (lf 79790579942186610048679940) (lf 1597447) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96768366002312) (lf 5436448781) (lf 62129722712109)) (node (node (lf 46732801122323) (lf 12215189544) (lf 46732801122323) (lf 46732801122323)) (lf 91882494582086001678942224) (lf 119311307530437) (lf 132507124760752)) (node (node (lf 102815008792731) (lf 13087752250) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703129) (lf 68725718605853) (lf 139104060407996)) (node (node (lf 88521223381137) (lf 16912449615) (lf 88521223381137) (lf 88521223381137)) (lf 1614019) (lf 123710025113761) (lf 3244337))) (node (node (node (lf 112711552966797) (lf 15435874311) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 778319) (lf 110016824868412175078228012)) (node (node (lf 98966516727957) (lf 98967589650476) (lf 98966516727957) (lf 98966516727957)) (lf 132504104607889) (lf 9076798002144061571222) (lf 17114800375)) (node (node (lf 121506572230805) (lf 13893107776) (lf 121506572230805) (lf 121506572230805)) (lf 1126003273486385306) (lf 139103053766869) (lf 3195139)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (lf 125908377247941) (lf 106993846205060452603936802) (lf 3162443)))) (node (node (node (node (lf 1589382) (lf 3195235) (lf 1589382) (lf 1589382)) (lf 88253503491431971867082756) (lf 43985364631560) (lf 61029808136231)) (node (node (lf 2214731785) (lf 13892780056) (lf 2214731785) (lf 2214731785)) (lf 401455) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 18143619751945) (lf 13087703092) (lf 18143619751945) (lf 18143619751945)) (lf 101716973740181) (lf 123709622395033) (lf 8389615675)) (node (node (lf 10671579287) (lf 15301640259) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 69825498701911) (lf 3260687))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 12175328519692063703106) (lf 7449960547)) (node (node (lf 3422724115) (lf 109961632350236) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 14698602707) (lf 62129856946257)) (node (node (lf 6789122479188201341064) (lf 13423263816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1107986125593821334) (lf 14832853203) (lf 68727732019293)) (node (node (lf 35736342700049) (lf 126457259802696) (lf 35736342700049) (lf 35736342700049)) (lf 106115288670369) (lf 1843297) (lf 3326241))) (node (node (node (lf 110511187435657) (lf 13422878792) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 6241755149) (lf 68727060930661)) (node (node (lf 29138736029701) (lf 13087604776) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849709) (lf 990910679573217428) (lf 1007667)) (node (node (lf 119859250970779) (lf 116560715481146) (lf 119859250970779) (lf 119859250970779)) (lf 136901614280857) (lf 68725987057741) (lf 8523735135)) (node (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 46734412161093) (lf 1013431976714764496) (lf 3211583))) (node (node (node (lf 385041) (lf 16644104312) (lf 385041) (lf 385041)) (lf 59926672416805) (lf 1827023) (lf 139104127639725)) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 123709622509781) (lf 17114783975)) (node (node (lf 121508719763613) (lf 125357211287616) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 139103322218701) (lf 3293443)) (node (node (lf 24741763391523) (lf 139653010145376) (lf 24741763391523) (lf 24741763391523)) (lf 1630279) (lf 55531981545509) (lf 3293515)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 25841275035683) (lf 7969930299079227113608) (lf 60480052314150)) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 8265082710607389065360) (lf 110620845065368920025317422)) (node (node (lf 17593863929864) (lf 117659824472116) (lf 17593863929864) (lf 17593863929864)) (lf 846777897163571348) (lf 9150562459341049888920) (lf 8255266875)) (node (node (lf 1318945) (lf 16107044931) (lf 1318945) (lf 1318945)) (lf 4362559535) (lf 69825364418591) (lf 3227925))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 216195324652584968) (lf 1794243) (lf 16040960235)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 46734814781461) (lf 62129789829168)) (node (node (lf 7969822190145161576584) (lf 15033876576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 14698569883) (lf 68727664902236)) (node (node (lf 87046200935750735069642768) (lf 14227767375) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115489988768) (lf 53332622934096) (lf 3211559))) (node (node (node (lf 900803498022609030) (lf 14227767303) (lf 900803498022609030) (lf 900803498022609030)) (lf 58827831861283) (lf 14832738501) (lf 68727060930605)) (node (node (lf 46731190509573) (lf 116559507521576) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 1761367) (lf 67076786634802)) (node (node (lf 51129505521685) (lf 126456320278586) (lf 51129505521685) (lf 51129505521685)) (lf 9150418326558640242840) (lf 51132995575837) (lf 1148555360443678942)) (node (node (lf 123708011454617) (lf 138552693194836) (lf 123708011454617) (lf 123708011454617)) (lf 55530236715013) (lf 1013431976446263456) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055323172) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3959840787) (lf 123709622509769) (lf 16577781943)) (node (node (lf 8117414157133615939724) (lf 139650862661696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021045) (lf 139103053717661) (lf 3178761)) (node (node (lf 55528357404707) (lf 139653278580836) (lf 55528357404707) (lf 55528357404707)) (lf 98531217821735768159698950) (lf 55531914428452) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 29139809902597) (lf 138554572243056) (lf 29139809902597) (lf 29139809902597)) (lf 1646665) (lf 15839568068)) (node (node (lf 1433735) (lf 12215058456) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 62128917192721) (lf 139104127393965)) (node (node (lf 819742003801809030) (lf 131952938975276) (lf 819742003801809030) (lf 819742003801809030)) (lf 102266796671155) (lf 123709622493385) (lf 136905708208312)) (node (node (lf 253979) (lf 1695939) (lf 253979) (lf 253979)) (lf 106115557138589) (lf 9298167940976811278492) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 10847144907794593103878) (lf 630851) (lf 130857387475110)) (node (node (lf 11879456905) (lf 94568469331996) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 5704933395) (lf 140203907735783)) (node (node (lf 88520954929289) (lf 136351522422836) (lf 88520954929289) (lf 88520954929289)) (lf 100617327796375) (lf 6241869851) (lf 16980598971)) (node (node (lf 53330676293663) (lf 17046683715) (lf 53330676293663) (lf 53330676293663)) (lf 8523309103) (lf 140202833862871) (lf 3293463))) (node (node (node (lf 40133852274697) (lf 12885426183) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 5436448837) (lf 1941613)) (node (node (lf 46730922074131) (lf 139648446742556) (lf 46730922074131) (lf 46730922074131)) (lf 62125695639569) (lf 414377900465750036) (lf 132507124990128)) (node (node (lf 10404224882845128286226) (lf 16912924796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 53332555816989) (lf 139105000063164)) (node (node (lf 106113677910169) (lf 15435874383) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 123710025212113) (lf 3244331))) (node (node (node (lf 9887797112474236461060) (lf 15033491552) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167038635) (lf 1695823) (lf 68726792233005)) (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 423386199232135190) (lf 2056371)) (node (node (lf 414348759850500108) (lf 13087801408) (lf 414348759850500108) (lf 414348759850500108)) (lf 846779546229620890) (lf 105181121517887267174711324) (lf 1148555360443678942)) (node (node (lf 2885984291) (lf 131955757547606) (lf 2885984291) (lf 2885984291)) (lf 117111747322053) (lf 7181492323) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (lf 55528894341157) (lf 44535120437257) (lf 1892455)) (node (node (lf 1140957193) (lf 13087473688) (lf 1140957193) (lf 1140957193)) (lf 1062952877965025420) (lf 123709085556937) (lf 1957999)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (lf 3557179412) (lf 119311307448473) (lf 8523849851)) (node (node (lf 10805829787) (lf 14362894422) (lf 10805829787) (lf 10805829787)) (lf 139101174472861) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (lf 819750800968704134) (lf 745539) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189365801) (lf 102157552558725185994768402) (lf 8855513644349823500462)) (node (node (lf 119309428007061) (lf 12886392896) (lf 119309428007061) (lf 119309428007061)) (lf 1107986675685277846) (lf 6107586587) (lf 16846250171)) (node (node (lf 35736342732817) (lf 117661166649416) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 8265145767599913156766) (lf 3277083))) (node (node (node (lf 79791760533807327459983364) (lf 1105987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101166412513416) (lf 6241755205) (lf 68726792478821)) (node (node (lf 15944596496389) (lf 102265856147496) (lf 15944596496389) (lf 15944596496389)) (lf 91882494649641645491191824) (lf 121510599237829) (lf 132506990543024)) (node (node (lf 120409073885339) (lf 109963645616186) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 53332555767885) (lf 2089087)) (node (node (lf 106113677893785) (lf 17046683727) (lf 106113677893785) (lf 106113677893785)) (lf 1630403) (lf 123709890961617) (lf 3309873))) (node (node (node (lf 112160656195725) (lf 15436144742) (lf 112160656195725) (lf 112160656195725)) (lf 26941055131685) (lf 909391) (lf 132507057873125)) (node (node (lf 116558702772373) (lf 12215222316) (lf 116558702772373) (lf 116558702772373)) (lf 7084346957107568115856) (lf 9076770979996205891734) (lf 16712130791)) (node (node (lf 121508719730843) (lf 116561118134336) (lf 121508719730843) (lf 121508719730843)) (lf 1126002723126591642) (lf 139103053766813) (lf 3227907)) (node (node (lf 3422871587) (lf 126458870415456) (lf 3422871587) (lf 3422871587)) (lf 954875284611965122) (lf 1876069) (lf 3195211)))) (node (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (lf 88255274378863047984037892) (lf 43985364615176) (lf 60480052543558)) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 123709085524113) (lf 69826572574767)) (node (node (lf 17593863946260) (lf 109963242962996) (lf 17593863946260) (lf 17593863946260)) (lf 103915996995733) (lf 136904298930329) (lf 8523833451)) (node (node (lf 14966579355) (lf 15302418532) (lf 14966579355) (lf 14966579355)) (lf 139100905906333) (lf 53332690001951) (lf 3293455))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 1679555) (lf 8255299691)) (node (node (lf 5570207763) (lf 10469629980) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 981902380739748034) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 1491023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 16846135515) (lf 68727664902236)) (node (node (lf 53328528744465) (lf 131954818023496) (lf 53328528744465) (lf 53328528744465)) (lf 869298094524989600) (lf 53332690051153) (lf 3178789))) (node (node (node (lf 110512261177481) (lf 1695751) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 7315496973) (lf 62129722662989)) (node (node (lf 46730922074117) (lf 109962437656616) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783081) (lf 972894631594852500) (lf 811091)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 53332555702301) (lf 69827176546398)) (node (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (lf 55530505183301) (lf 8302034753247350751392) (lf 3244351))) (node (node (node (lf 253959) (lf 16912449543) (lf 253959) (lf 253959)) (lf 59926672416781) (lf 1958095) (lf 139104396091621)) (node (node (lf 47830433718291) (lf 13087637548) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 119311441764553) (lf 17114783959)) (node (node (lf 121508719730837) (lf 126456722931776) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472891) (lf 123709890863261) (lf 3318163)) (node (node (lf 29139809902627) (lf 126459138850916) (lf 29139809902627) (lf 29139809902627)) (lf 56630687899719) (lf 59930162274341) (lf 3342667)))) (node (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (lf 56627600613411) (lf 936859236700815496) (lf 495452590436827174)) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (lf 909359) (lf 8855378520966094717072) (lf 110621361578709332567638062)) (node (node (lf 88520954929301) (lf 123157382692916) (lf 88520954929301) (lf 88520954929301)) (lf 101167217918100) (lf 9150593986187843141784) (lf 8255135803)) (node (node (lf 35736342749213) (lf 16107724912) (lf 35736342749213) (lf 35736342749213)) (lf 4362559519) (lf 105784551419033653416149022) (lf 3326229))) (node (node (node (lf 22541129293829) (lf 1490951) (lf 22541129293829) (lf 22541129293829)) (lf 26391030841380) (lf 1925315) (lf 15906726059)) (node (node (lf 3025491222364862709779) (lf 125354795368476) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605713) (lf 51132995510293) (lf 62129789599792)) (node (node (lf 7969822190145161560200) (lf 15302312036) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 9224371956933029675162) (lf 8389492828)) (node (node (lf 87046201075363972919820304) (lf 14228774996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115221553312) (lf 53332622934048) (lf 3227943))) (node (node (node (lf 900812294115631238) (lf 14228185172) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736874783114616866) (lf 15906480325) (lf 62129722466349)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 51682885648454) (lf 2056439)) (node (node (lf 51129505521677) (lf 131953878499386) (lf 51129505521677) (lf 51129505521677)) (lf 9150449853405433495704) (lf 68725718556701) (lf 140204511772910)) (node (node (lf 123708011454609) (lf 139652204838996) (lf 123708011454609) (lf 123708011454609)) (lf 55531042086981) (lf 1013430876934635680) (lf 3178821))) (node (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (lf 3984712917445207425036) (lf 53331750395921) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 117659287601196) (lf 100615985504407) (lf 100615985504407)) (lf 11289668610479358230546) (lf 136904298930391) (lf 16577650871)) (node (node (lf 8117414157133615890572) (lf 13422362691) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399599773) (lf 139103053652125) (lf 3211529)) (node (node (lf 55528894275619) (lf 131956831289446) (lf 55528894275619) (lf 55528894275619)) (lf 127008023060679) (lf 486444291670442020) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3244381) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 139654083887216) (lf 55528894308389) (lf 55528894308389)) (lf 44535120453701) (lf 1876164)) (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 130304007577741) (lf 101553310987325458780586000) (lf 8855504637150434525356)) (node (node (lf 963857191877664902) (lf 138550008840236) (lf 963857191877664902) (lf 963857191877664902)) (lf 1482805) (lf 136904298930389) (lf 136905708208312)) (node (node (lf 253975) (lf 14227767363) (lf 253975) (lf 253975)) (lf 139101174472885) (lf 9298154428528259072156) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 745549) (lf 135255433986214)) (node (node (lf 14026940553) (lf 98966515908636) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 6107619411) (lf 132507192058031)) (node (node (lf 119307817394327) (lf 138550545711156) (lf 119307817394327) (lf 119307817394327)) (lf 135801968320663) (lf 6376087635) (lf 17114816747)) (node (node (lf 18143888220177) (lf 17047249022) (lf 18143888220177) (lf 18143888220177)) (lf 8523309087) (lf 123710025162911) (lf 3326231))) (node (node (node (lf 40134926016521) (lf 12886007872) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173576) (lf 6241787981) (lf 62129722712165)) (node (node (lf 29139004465171) (lf 94569274638376) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446929) (lf 50583239688212) (lf 1085498367919390896)) (node (node (lf 10404368998033204142098) (lf 105565599039546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297241) (lf 68725718605909) (lf 139104999932092)) (node (node (lf 123705863954585) (lf 16107044943) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 123710025212065) (lf 3309867))) (node (node (node (lf 9887797121270329483268) (lf 15301640199) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128654538801323) (lf 663631) (lf 110016382146554406048989228)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 414348759850450956) (lf 109964048269376) (lf 414348759850450956) (lf 414348759850450956)) (lf 1126003273486450858) (lf 123709890978005) (lf 3162371)) (node (node (lf 3422855203) (lf 138552827412566) (lf 3422855203) (lf 3422855203)) (lf 125907840344261) (lf 6913024035) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (lf 55528357404677) (lf 43985364631620) (lf 61029808365639)) (node (node (lf 2214731789) (lf 109961363914776) (lf 2214731789) (lf 2214731789)) (lf 3288719403) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 105565196386356) (lf 18143619768341) (lf 18143619768341)) (lf 29140413874196) (lf 136903762026649) (lf 8389615723)) (node (node (lf 10805829783) (lf 15033172035) (lf 10805829783) (lf 10805829783)) (lf 103915996946589) (lf 69825498701915) (lf 3211535))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 1035923583082487942) (lf 876611) (lf 7315742819)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 14430150867) (lf 9372026984762365821102)) (node (node (lf 101715631349897) (lf 1491011) (lf 101715631349897) (lf 101715631349897)) (lf 9076626847213796245654) (lf 4501428942933745877018) (lf 16846119099)) (node (node (lf 53328528777233) (lf 123158724870216) (lf 53328528777233) (lf 53328528777233)) (lf 4362477601) (lf 9371954918371161129118) (lf 3178785))) (node (node (node (lf 79791760605864921497911300) (lf 1597575) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 828759099802173576) (lf 7315497029) (lf 59930565189677)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 121510599237781) (lf 1007715)) (node (node (lf 102265185861787) (lf 12482895930) (lf 102265185861787) (lf 102265185861787)) (lf 101716973658265) (lf 68725987057749) (lf 8523833455)) (node (node (lf 123705863938201) (lf 17047347326) (lf 123705863938201) (lf 123705863938201)) (lf 1728707) (lf 123709890896033) (lf 3326257))) (node (node (node (lf 139271) (lf 16107044871) (lf 139271) (lf 139271)) (lf 59926403964965) (lf 1712335) (lf 139104396091627)) (node (node (lf 116560313385109) (lf 102266124582956) (lf 116560313385109) (lf 116560313385109)) (lf 8855234388183685070992) (lf 9076798002144061472918) (lf 16712130775)) (node (node (lf 103914654638229) (lf 117660629778496) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187765) (lf 139103322218709) (lf 3252619)) (node (node (lf 3422904355) (lf 131956428636256) (lf 3422904355) (lf 3422904355)) (lf 1026932878649893058) (lf 59930162520133) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 88255274414894044026257412) (lf 110514274869385) (lf 60480052543526)) (node (node (lf 5435957257) (lf 117657945423896) (lf 5435957257) (lf 5435957257)) (lf 385067) (lf 132505178546321) (lf 69826438324327)) (node (node (lf 13745371906056) (lf 12080242740) (lf 13745371906056) (lf 13745371906056)) (lf 103916265447573) (lf 9150593986187843240136) (lf 8523833435)) (node (node (lf 14966579351) (lf 15435874371) (lf 14966579351) (lf 14966579351)) (lf 9298010295745849426076) (lf 69825498701855) (lf 3326223))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 1794253) (lf 7449960491)) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 1744981) (lf 62129856716849)) (node (node (lf 7969822190145161576596) (lf 14228570196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 14832853147) (lf 8389607532)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 106115490054320) (lf 53332690051105) (lf 3195173))) (node (node (node (lf 110512261243017) (lf 1105999) (lf 110512261243017) (lf 110512261243017)) (lf 32438613270563) (lf 3984911095072614285324) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 11274936360) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 990909030104334484) (lf 811059)) (node (node (lf 18143888236565) (lf 123157785346106) (lf 18143888236565) (lf 18143888236565)) (lf 136902151184553) (lf 68725987057693) (lf 140204578824415)) (node (node (lf 106113677861009) (lf 126458065109076) (lf 106113677861009) (lf 106113677861009)) (lf 55531042054213) (lf 1013431976714764448) (lf 3277119))) (node (node (node (lf 385031) (lf 16912539772) (lf 385031) (lf 385031)) (lf 59926403915789) (lf 1712209) (lf 132507057823949)) (node (node (lf 47830836387863) (lf 109962706092076) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 136903762043093) (lf 17114783927)) (node (node (lf 6936696433977169445004) (lf 131954281152576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665325) (lf 139103322218653) (lf 3326211)) (node (node (lf 55528088969251) (lf 131956697071716) (lf 55528088969251) (lf 55528088969251)) (lf 98530627489893313900199942) (lf 59380406698052) (lf 3178833)))) (node (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (lf 56628003282983) (lf 972888033719779464) (lf 131407143297191)) (node (node (lf 2951695242168969035784) (lf 131951596797976) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702699) (lf 1728595) (lf 110621361574202983892762670)) (node (node (lf 84122774184073) (lf 125356405981236) (lf 84122774184073) (lf 84122774184073)) (lf 103366241173652) (lf 6376104027) (lf 17114833147)) (node (node (lf 53328528793629) (lf 16644595832) (lf 53328528793629) (lf 53328528793629)) (lf 8523358267) (lf 105785658228184424664121374) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 1491079) (lf 22541666164741) (lf 22541666164741)) (lf 22542538801160) (lf 1925339) (lf 16846282987)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 50583239802948) (lf 62129655382064)) (node (node (lf 1269787) (lf 15436529766) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 1810525) (lf 139105067180253)) (node (node (lf 88521357631641) (lf 14362001487) (lf 88521357631641) (lf 88521357631641)) (lf 869298094524989600) (lf 53332622835744) (lf 3309863))) (node (node (node (lf 1155085) (lf 14362001415) (lf 1155085) (lf 1155085)) (lf 10994736881380318609451) (lf 13758931085) (lf 68726792429645)) (node (node (lf 46732801122309) (lf 123156577386536) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 51682885648406) (lf 2023635)) (node (node (lf 144131132739452940) (lf 138550948364346) (lf 144131132739452940) (lf 144131132739452940)) (lf 9150449853405299277976) (lf 68725718491165) (lf 140204511772894)) (node (node (lf 7084274890716363292816) (lf 123159664394326) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55531042021381) (lf 6913040483) (lf 3195205))) (node (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 486415151055323148) (lf 62128917192777) (lf 132507057627309)) (node (node (lf 118208171548823) (lf 123156845821996) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 123709622509721) (lf 2039929)) (node (node (lf 2214846487) (lf 13423370312) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 9298167940976811344076) (lf 3227913)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 7896134315035445444742) (lf 59380406452260) (lf 3277139))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 55528088969221) (lf 139654889193596) (lf 55528088969221) (lf 55528088969221)) (lf 40136939708425) (lf 15839568068)) (node (node (lf 927837191354318982) (lf 105563317338136) (lf 927837191354318982) (lf 927837191354318982)) (lf 846773498580123788) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 963870386017198214) (lf 139649520484396) (lf 963870386017198214) (lf 963870386017198214)) (lf 29140480991253) (lf 123709622493337) (lf 16711876792)) (node (node (lf 6375596055) (lf 14228676692) (lf 6375596055) (lf 6375596055)) (lf 106115557073053) (lf 9298167940976408625308) (lf 3244301))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 876621) (lf 1108016365720617126)) (node (node (lf 11879587985) (lf 12215091228) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 5839151123) (lf 140203907735727)) (node (node (lf 119307280507017) (lf 139650057355316) (lf 119307280507017) (lf 119307280507017)) (lf 828762948696850582) (lf 8255168603) (lf 17114816731)) (node (node (lf 35736342732825) (lf 13422420040) (lf 35736342732825) (lf 35736342732825)) (lf 1432179869768597534) (lf 140202833862815) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 548871) (lf 40134926082057) (lf 40134926082057)) (lf 101166882300070) (lf 7315529805) (lf 68727060930667)) (node (node (lf 46731190509587) (lf 98967321215016) (lf 46731190509587) (lf 46731190509587)) (lf 91880723694654925561987088) (lf 121510599237843) (lf 1085498367919390896)) (node (node (lf 10404369013426501148690) (lf 12482797626) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288703145) (lf 51133398294557) (lf 1139548160517701820)) (node (node (lf 123708011454623) (lf 16107823216) (lf 123708011454623) (lf 123708011454623)) (lf 811075) (lf 123710025179297) (lf 3178801))) (node (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (lf 128655344124075) (lf 647239) (lf 110016824881924623630434348)) (node (node (lf 117110136348821) (lf 139649252048936) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 8191327264458147414166) (lf 137455463973042)) (node (node (lf 88521223397517) (lf 12885549120) (lf 88521223397517) (lf 88521223397517)) (lf 1126003273486450842) (lf 123709890977949) (lf 3187075)) (node (node (lf 6644080675) (lf 139652339056726) (lf 6644080675) (lf 6644080675)) (lf 125908377215173) (lf 7181459491) (lf 3342663)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 40136872591368) (lf 61029808365607)) (node (node (lf 5435957261) (lf 10201194520) (lf 5435957261) (lf 5435957261)) (lf 3288719399) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 18143619768329) (lf 12080144436) (lf 18143619768329) (lf 18143619768329)) (lf 3557064724) (lf 136904298930377) (lf 8389615707)) (node (node (lf 14966595743) (lf 15033983072) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 1035927981531652230) (lf 876635) (lf 7315742763)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 14698586323) (lf 1974385)) (node (node (lf 119309428072601) (lf 1597622) (lf 119309428072601) (lf 119309428072601)) (lf 1107986675685179542) (lf 14967087323) (lf 2072701)) (node (node (lf 53330676293661) (lf 125357748158536) (lf 53330676293661) (lf 53330676293661)) (lf 4362469408) (lf 9371950412022486253726) (lf 3211553))) (node (node (node (lf 92919001391241) (lf 13422362631) (lf 92919001391241) (lf 92919001391241)) (lf 101166882300040) (lf 7315628109) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 11274838056) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 990910679573217476) (lf 1007699)) (node (node (lf 119857371906203) (lf 13893058618) (lf 119857371906203) (lf 119857371906203)) (lf 136901614280873) (lf 53332555767837) (lf 8523833439)) (node (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 123709622460577) (lf 3195187))) (node (node (node (lf 253969) (lf 16107233392) (lf 253969) (lf 253969)) (lf 26941055082509) (lf 1695943) (lf 139104127639781)) (node (node (lf 116560313417877) (lf 105564659515436) (lf 116560313417877) (lf 116560313417877)) (lf 1466419) (lf 9076798001593970114710) (lf 16712130743)) (node (node (lf 121506840682645) (lf 123158187999296) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187757) (lf 123709890928797) (lf 3285391)) (node (node (lf 3615787041520735256611) (lf 138553498501216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1026937276964839618) (lf 59930162520101) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 972891882211819716) (lf 56631426072614)) (node (node (lf 3288604689) (lf 123155503644696) (lf 3288604689) (lf 3288604689)) (lf 385063) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 17593863946248) (lf 116560312827956) (lf 17593863946248) (lf 17593863946248)) (lf 103366442524850) (lf 9150593986187843240088) (lf 8523833403)) (node (node (lf 999887088878043286) (lf 15436636262) (lf 999887088878043286) (lf 999887088878043286)) (lf 9298023808193998979228) (lf 69825364451415) (lf 3178773))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 1925325) (lf 4501501009324950700074)) (node (node (lf 3422740499) (lf 117658213859356) (lf 3422740499) (lf 3422740499)) (lf 26941055115281) (lf 51132995624981) (lf 62129789829200)) (node (node (lf 7969822186296669536392) (lf 14362787926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 14967070875) (lf 8389607516)) (node (node (lf 53330676293649) (lf 139651399532616) (lf 53330676293649) (lf 53330676293649)) (lf 106115490054304) (lf 53332555735073) (lf 3309861))) (node (node (node (lf 756688309946753158) (lf 1695879) (lf 756688309946753158) (lf 756688309946753158)) (lf 58826892337187) (lf 14832771277) (lf 68727060930637)) (node (node (lf 29139004465157) (lf 13892911144) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 990910679573102740) (lf 679987)) (node (node (lf 18143888187405) (lf 125356808634426) (lf 18143888187405) (lf 18143888187405)) (lf 7084382990303170461848) (lf 68725718556749) (lf 140204310388959)) (node (node (lf 123705863905425) (lf 131955623329876) (lf 123705863905425) (lf 123705863905425)) (lf 46734143692805) (lf 1013431976714698912) (lf 3326271))) (node (node (node (lf 647215) (lf 17046683655) (lf 647215) (lf 647215)) (lf 216197523944275980) (lf 53331750395977) (lf 132507057823917)) (node (node (lf 10256524826167014998022) (lf 11543371820) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840803) (lf 119311441764505) (lf 16577781975)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 121510330736797) (lf 3350935)) (node (node (lf 29140078338083) (lf 138553766936676) (lf 29140078338083) (lf 29140078338083)) (lf 98531217785703672605851654) (lf 59380406698020) (lf 3211601)))) (node (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (lf 10846892702916925472774) (lf 972891882211819656) (lf 135255904018630)) (node (node (lf 14026940557) (lf 138548666662936) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 5839167571) (lf 132507192090855)) (node (node (lf 101715094462613) (lf 126455917625396) (lf 101715094462613) (lf 101715094462613)) (lf 103366442524820) (lf 6241869907) (lf 16980599019)) (node (node (lf 35736342749209) (lf 16912449603) (lf 35736342749209) (lf 35736342749209)) (lf 8523358255) (lf 105785658223678075989245982) (lf 3227927))) (node (node (node (lf 40134925950981) (lf 12482723847) (lf 40134925950981) (lf 40134925950981)) (lf 26391030841352) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 15944596496403) (lf 131951865233436) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 50583239802900) (lf 132507191877809)) (node (node (lf 32437539397651) (lf 16107618416) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184567) (lf 53332555817045) (lf 139104127525053)) (node (node (lf 106113677910173) (lf 15033172047) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 53332488618016) (lf 3326247))) (node (node (node (lf 24740957921293) (lf 14362402902) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318601250) (lf 15906611405) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 125355600674856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607917) (lf 47834259308566) (lf 2023603)) (node (node (lf 3394345040695296950284) (lf 139650460008506) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 1531963) (lf 105180088500219139439820828) (lf 140204511707358)) (node (node (lf 8265006124671624773776) (lf 125358687682646) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 97926090784102505085681668) (lf 7181475939) (lf 3227973))) (node (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 486413501586505740) (lf 53331750363153) (lf 139104127590605)) (node (node (lf 118209782161559) (lf 125355869110316) (lf 118209782161559) (lf 118209782161559)) (lf 12550840499) (lf 136903762043081) (lf 16712122584)) (node (node (lf 270367) (lf 1695811) (lf 270367) (lf 270367)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3293449)) (node (node (lf 24741763391493) (lf 139653412798566) (lf 24741763391493) (lf 24741763391493)) (lf 8486430125394151096454) (lf 15839568068) (lf 3293523))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ea504c3e7099d 0x16fa505c5430b16 0x932506c4790aa6 0x74c1dc4a0f844e) (w 0x7040434a11870e 0x1c9c21f41c183a2 0xe0418b41d18e4a 0x1e2c41187c69427)) (q (w 0x285e03c82c9142b 0x1dd600787770ee9 0x180250cc7110e69 0x10f42c24a1b8c86) (w 0x287e1c28742943b 0x1fb2510c56d0e81 0x3c218876b1042 0x289605e831c9447))) (q (q (w 0x922513c6730c01 0x1db43b542498552 0x20943c6476b801e 0x1db600780790ed2) (w 0xc6a514c3390e01 0x25f40084a2b866e 0xd1c1da497d90a2 0x28be072831a945b)) (q (w 0xc6a518c2fd066e 0x14343814a3381c2 0x28d6178830a8a1b 0x1c0251bc2050611) (w 0x19dc3004a398dd2 0x28f61e784c09477 0x21a51fc217048d 0xee2520c1c703b6)))) (q (q (q (w 0x82c1844a4385be 0x291e03380aa948b 0x16ea524c1fd0611 0x1ddc3ca4a4b8aaa) (w 0x29363f3879580f2 0xa2a527c34d063d 0xddc18e4a5180ce 0x1e2c411877894a7)) (q (w 0x21a52ac079009a 0x156c39b4a5783ae 0x296e25684e494b3 0x29762b98567087d) (w 0x1b9a52fc6430e85 0x89c3124a61895e 0x29962bc874694c7 0xeba533c4ad09d1))) (q (q (w 0x16442dd4a69834e 0x29b639186e694d7 0xc5a537c2fd0655 0x6bc2dd4a7185fa) (w 0xc6a53ac54f14e7 0x1bbc3824a778dca 0x29ee1bc831694f3 0x18e430f4a7d85fa)) (q (w 0x2a0625684ea94ff 0x1342541c6eb0e01 0x1c743a14a858ada 0x2a262bc8744950f) (w 0x1342542c5051509 0x1b7437f4a8b8ade 0x13262648604951b 0x1bfa547c6eb0dfd))))) (q (q (q (q (w 0xce418d4a918a0a 0x20943f54a9385fa 0x2a5603c84310f1a 0x2a5e37684f50e05) (w 0x1b2254cc33914f1 0x1bcc3ac4a9b85ca 0xd241a688cc953b 0x14440ec8138953f)) (q (w 0x252442080109543 0x2a9624885da9547 0x26ee42d89bb010d 0xc5a553c491083d) (w 0xf9c20e4aa985fe 0x2ab641880109557 0x1b8c3a34aaf91a2 0x2ace1f286069563))) (q (q (w 0x1f0255ac3e70c09 0x1a043a147c1904a 0x23bc1728902956f 0xb6416d89749573) (w 0xd1c1224ab99572 0x26740084abb85b2 0x266c008499d90e2 0x2afe1728abd90de)) (q (w 0x1e9a560c3850631 0x153c26247a7904a 0x2b161fd86249587 0x2b1e42289630021) (w 0x19dc16f84910d95 0x2b2624f84c08cef 0x1e8a565c4b501dd 0x19ec3a147738ee6)))) (q (q (q (w 0x2b361c283168f47 0x42567c3c90c09 0x21a479c83511e6 0x21140084ad185a6) (w 0x2b56112824c95a7 0x2b5e19386df065d 0xf2c20e4ad9844a 0x1d6a56dc0110792)) (q (w 0x17742fc4add8dea 0x20a4445801095bf 0x2b8e36d836695c3 0x1bb42004ae58656) (w 0x1c4439b4ae78dd6 0x2b3e567801095d3 0x1c2c575c65f0e69 0x2446488801095db))) (q (q (w 0x2bbe1fd86f709d5 0x28ba578c72906d5 0x206c3f24af3869a 0x1bc43ae47e58f42) (w 0x2bde38e874095eb 0x1bc457cc6a30eb5 0x2bf61c7831695f7 0x1d0257fc2270495)) (q (w 0xcaa580c45b08b2 0xb6c1274b038dea 0x176c0c781dc960b 0x19ec3654b078ba2) (w 0x14f43a04b0985b6 0x2c3633d87489617 0x42587c6730c11 0x894043485b90b6)))))) (q (q (q (q (q (w 0x20b641680109623 0x2442589c5750e89 0x22bc41649119072 0x216e4c3885a905b) (w 0x1c8421f48af8a16 0x4258ac71f130f 0x7344c7c863131e 0xa04317825e962f)) (q (w 0x894193425f84ee 0x2c6e1bf87449633 0x1fca58ec18b06cd 0x1dde3d284310eee) (w 0x2c7e180814915c9 0x1342590c14b087d 0x38c2bc8b23895a 0x2c9e4978010964b))) (q (q (w 0x2b52594c6e109d1 0x1bcc3ae42cd859a 0x260c0084ad58b46 0x2cae2d3875c9307) (w 0x10c2596c37506cd 0x3ac18e4b2f8fd6 0x2cce37d832a9663 0xd9259ac68f0d6d)) (q (w 0x5241b34b3784c2 0x2cee59b80871673 0x1d4a59ec6d10e6d 0xb543644b3f8d2a) (w 0x1b342fc4b418d4e 0x2d1636b84c09687 0x2d2606a8b478616 0x2d2e20780950819)))) (q (q (q (w 0x16b25a6c49f09b9 0x17d25a7c1930a6e 0x261a5a8c62b0c62 0x1d243a2866d0cf2) (w 0x2d4e3858734930f 0x17da5aac8250ed1 0xbc41844b578bba 0x3fc1fd84ea96b3)) (q (w 0x1d9c3f4843096b7 0x29c15080868ecf 0xba416b80868fd3 0x2be638e8af896bb) (w 0xd4c5afc055049d 0xfec30f4b6185ca 0x2d96113862096c7 0x21a16ac2d5010d))) (q (q (w 0x19b43604b6781f6 0x1bd4083819696d3 0x71c2eb875d0a6a 0xe143a241078b42) (w 0x2a1e1c28a8696d7 0x1e5a5b6c4af09a9 0x3c06f87651046 0x2dbe05380868f2f)) (q (w 0x1f525b8c6510e69 0xea43eac7911036 0xdb45544b7380f2 0x2dd61a983ba9553) (w 0x53a5bbc1d505c6 0xc041b34b798a6a 0x2df606a830e96f7 0x2c525b6c56916d9))))) (q (q (q (q (w 0x261e4c3874308b2 0x17dc58ac6cd0e69 0x2b1637b8ac496ff 0x295a5c0c47d0821) (w 0xbc45244a57838a 0x2e1602381149707 0x425c3c19102a1 0x99a4d2c9a510f2)) (q (w 0x1dbc3f74b898546 0x1fbe403876f8862 0x9125c5c1ff0481 0x1c744d241238246) (w 0x2e3e06a84c0971b 0x3fc5c8c3410655 0xd1428987029727 0x2e5e0238118972b))) (q (q (w 0x2e5a5ccc50f0dfd 0x3fc1954b9b8352 0x2e7e1ea84c4973b 0x1bfa5d0c3d51591) (w 0xb041d744ff89fe 0x17e436984c09747 0x177432a85f6974b 0x2ea62a78b9e974f)) (q (w 0x6d40894bab81b6 0x2ebe1ea85fc975b 0x1b6c5d8c0ff09d5 0x17742fa4bb38dc2) (w 0x1fb63f68430976b 0x2e6a5dbc47d0b7d 0x127c25f4bb9819e 0x2ef60d783ae9777)))) (q (q (q (w 0x1e2a5dfc2270651 0x2f0603c87f51046 0x64c0a84bc3890e 0x133c09584d482a3) (w 0x39c18c4bc58dc2 0x2f260728318978f 0xad41d74bcb870a 0x2f3e05e830a979b)) (q (w 0xfcc5e8c5dd0c25 0x2f5615e8bbc97a7 0xeba3c6c78d00f1 0x285403c4bd7857a) (w 0xb3c04342c7858e 0xfcc30b4a1585ba 0x2f6e27d870297b3 0xc345eec6d7097d))) (q (q (w 0x2f8623e841297bf 0x12fa5dac3d51769 0x143c3834be38d9e 0x2f9e2a684be97cb) (w 0x2fa62f185e51445 0xca25f5c377062d 0x35408c4bed8db6 0x2fc61c1831e97df)) (q (w 0x10425f9c6e50639 0x140c26b4bf588fe 0x15a429d4bf78ade 0x2fe62bc84d08a77) (w 0x1d1a5fdc6dd099d 0x9941b54bfd8c86 0x300619c8a6e97ff 0x902601c2170661))))))) (q (q (q (q (q (q (w 0xdd418e4c05840a 0x1fcc2184c0785fe 0x30261a3831e8fe7 0x1c44605c5550e6d) (w 0x2f765ee830a981b 0x1bac3824c0f81b6 0x28409480589823 0x4a616c83b480b3)) (q (w 0x16b2609c6ef0e01 0x12c627584ed0962 0x187a56cc33b15b1 0x1df260ac6f10d46) (w 0x42409c477d9042 0x1f7e41087de982f 0x1d964118765001d 0x306603381c902f5))) (q (q (w 0x306e252858b09b5 0x13a260ec63f04c9 0x2cf41854c1f8b12 0x14f406a8bdc9843) (w 0x309642080869847 0x1cda613c53d17b9 0x89c5624c298e16 0x161c21a85809857)) (q (w 0x21c35386c28b03 0x30b659e8a488b0f 0x1af2617cb3d0611 0x262c0084c3188fa) (w 0x1a1c21e857c9317 0x10e42be468788be 0x19644fa4c338866 0x127c26f4c358cbe)))) (q (q (q (w 0x30e602a824a986f 0x12f261acc350e75 0x30f639b8c3b8d9e 0x30fe180837106cd) (w 0x30d430483cf1879 0x12d413486870a7a 0x196439d46878e5e 0x30ba620c89d186b)) (q (w 0x31164b88c438416 0xd4c623c2e50775 0x1cec32f88df1893 0x1cbc25a85810396) (w 0x2262625c53d185a 0x308c6228c4b1886 0x1d7a621c6870a7a 0x19d42be81d10a5e))) (q (q (w 0xb9404385870d4e 0x72c43e88291122 0x30cc2c081cf037e 0xdc457488848b0f) (w 0x311643e82e50772 0x312e239846d0d91 0x161c6228c491559 0x30cc29e8c2d0b02)) (q (w 0x310c569872f096a 0x12d43978c330d0e 0x10dc50e45819846 0x161e06d8bba886f) (w 0x22542b3868790f6 0x1d7435086f3087e 0x2dd444581d10ebe 0x11b42e6848f0b86))))) (q (q (q (q (w 0x10fa50ec2e50a7a 0x1bcc365845f020e 0xe52083c2e50eba 0x2ab639481d10ae6) (w 0x290404383b9020e 0x41e17286a70d42 0x1d7e3b086db0ebd 0x2d040434107820e)) (q (w 0x10fa083c1070b4e 0x1b2c364845f0d42 0x1d86448888b0a5e 0x14d436f8bff0729) (w 0x74421f875d0ace 0x1d7c35086cb08be 0x41c03f81db0772 0x222c1728269060a))) (q (q (w 0x1cbc3b088911052 0x2dd2083ca1d05ca 0xb94083876183b2 0x41e2c08c231256) (w 0x4e250ecc3512e9 0x21c569c0330062 0x2d062ec84710b4e 0x10dc3948af50d55)) (q (w 0x266a21bc75f072a 0x1aa421f8af5986a 0xfcc26f46a98ebe 0x26cc4f189fb093e) (w 0x3c40cb4bff986a 0x159c0b586a917fe 0x21c1db84370ae6 0x14f425a872f060a)))) (q (q (q (w 0x30d44e3416b84d2 0x170427e883d02d6 0xb8c1698b410a22 0x28740ec83530ec2) (w 0x310408385810a7a 0x5ae0838c230a7a 0x2a8401980fd010d 0x2dd424d82d300aa)) (q (w 0xd4c22b85cd08da 0x5cc21b419796ee 0xb4c02a83b70276 0x115c2368b750936) (w 0x13c60b443786a6 0x2b4c1a9843700fa 0x1cbc1828a1d06a6 0x17340cb82690a7a))) (q (q (w 0x14f450e85c30b96 0x14f425a816b1882 0x41e08385811846 0x18f419482270d55) (w 0x1d7c3ae84730dc6 0x17045a0416b8dea 0xb94169816b0b86 0x2b1c0ec8b770776)) (q (w 0xb8c568416b8682 0x17142d383bb032f 0xe5452083b6886f 0x7441948573044a) (w 0x10dc3ae86e30e52 0x221c41488910676 0x41c37a816b1116 0x308c134872f060a)))))) (q (q (q (q (q (w 0x15cc34341078b02 0x2ab43ad86a1087e 0x30d444e8b5d0772 0x168c29785a7112a) (w 0x14f439783050b8a 0x2244414888b04d2 0x1ca45c1888482d7 0x221c43e816b0eba)) (q (w 0x1bd408385811846 0x4ec0b980ee82d7 0x17041508b410146 0x1bd43ae875b0b86) (w 0xcf40ec83b70776 0x21345ae8af482e7 0x14f43978305155a 0x11c43af42a184d2))) (q (q (w 0xcac07d82a108e6 0xeec1db81730dc6 0x12d418281d9067a 0x2e0c4a241738dea) (w 0xa8608388cd0e52 0x10fc2b985871155 0x25a44b1853d0d42 0x168c297896d143a)) (q (w 0x1bd429e875d0eb6 0x16040b581730542 0x1d7a0b9c92b02d7 0xf2c20b42a18b86) (w 0x297445044378792 0x15cc21f449b91a2 0x1ca41b883670296 0x24a4177892f114e)))) (q (q (q (w 0x159e24d8b831492 0xc3c2e6c1fd1191 0x11cc350856701b6 0xa8615086c08acf) (w 0x235c24d88df0cd6 0xa8224dca49148a 0x126c36887390c86 0x159c61380db0a7a)) (q (w 0x82c0fe88de8543 0x41c0b582a08937 0x24fa083c58102e6 0x14f40b58107186a) (w 0x5ae37b8b62820f 0x105a0b9c68b0c3d 0x1372150c45908ae 0x14bc272456781e2))) (q (q (w 0x180c4f445318a62 0x117c31c843e8b03 0xca2301c6c90d96 0x3ec588463d844a) (w 0x42335c32b0652 0x30cc0084687932e 0x1aa641e8b268d43 0x26923b0c53d1851)) (q (w 0x41e083853d1852 0x12e636984b90bf1 0x1d72443c49f0979 0x1bcc2d184f91652) (w 0x24be1a983bc91a3 0x258e4a48a5d1151 0x424b4c36f0771 0xf241f744398872))))) (q (q (q (q (w 0x10de21b860287df 0x254a301c495148d 0x265e4aa895f0b22 0x14d6299853506cd) (w 0x287639784b50d41 0xd8a523c20511fd 0xa2a1b1c3690dc6 0x206c3c843698c86)) (q (w 0x1f563ea80788f23 0x13b240dc0390265 0x1ed2550c6f707f6 0x1b7427647b5904a) (w 0x14f439b44e789ce 0x3f42d284e689db 0x2b4634586ba955b 0x5d2569c0d51841))) (q (q (w 0x5241b1828301da 0xb3c1c381d3010e 0x74c1db417585ba 0x1a82588c38715eb) (w 0x1a8625a872f108a 0x1eb63c588230f59 0x2c9e2dc840509b5 0x18823d6c7ad00f1)) (q (w 0x12e425e4b29842e 0x16642cb8a949683 0x128c2508a228b33 0x2f7c25f820303e6) (w 0x2dd602a8b0496c7 0x2f7a5ffc20513e9 0x191c5b14c1781aa 0x217c06a8bba9847)))) (q (q (q (w 0xcc419e86fb1052 0x2ba44208301064e 0x14f450e8033006a 0x1ce2350c6a90d42) (w 0x98c1b24a1d8e16 0x309e18082638e56 0x98e180837b04c5 0x4ea5b2c6f916c9)) (q (w 0x309c52e4c3380aa 0x266e4cd895b14bb 0x222e442888b14b9 0x18a450e865716c5) (w 0x25344af88cb12c6 0x258e29e8947107e 0x35450e86571845 0x271c4e6889111ae))) (q (q (w 0x118e231885312fe 0x2caa429c94f1849 0x25244b186f503a2 0x12d4182808702ea) (w 0x3544cd857302a6 0xb74588833d1116 0x284416f82d9059e 0x29744204175870e)) (q (w 0x5d61c38175109a 0xeda0e8c0ff09cd 0x1ca43ad4573867a 0x253c2b984630dea) (w 0xb641c3817508e6 0x14f40e98a1105be 0x118e29e8ae882eb 0x1aa43508ac702ea)))))))) (q (q (q (q (q (q (q (w 0x21e437a833082eb 0x3082350c033006a 0x14bc3ae484181b6 0x1b8c3ae45338a66) (w 0x14f4607882c9117 0x1bec080832a9123 0x23cc0ba889091af 0x209440b4107820e)) (q (w 0x5d621886990fd6 0x2ba22e9c4930ba5 0x14430147eb8a9a 0x224639583648c07) (w 0xd824a4c0c90ed9 0xb44043494f828a 0x1b5418642d185c2 0x79c3168a2292c7))) (q (q (w 0xbc436c87350612 0x37406484b70e22 0x155c2a282f10616 0x25fe36a85f683cf) (w 0x2a524cdc54d0e71 0x1adc35e868d0586 0x1da63b4800e938f 0x28d24e6c33b0765)) (q (w 0x1f541d34a1181aa 0x1ae40c482c3074f 0x1f5635c82b10ea6 0xbd417982030ed5) (w 0x3c5aa879c94bb 0x1e463c880789623 0x18ac3a94b2b8f42 0x21062ad884096ab)))) (q (q (q (w 0x425b1cbe30e6d 0x177430a49939326 0x2c82612c68f1847 0xe1c42b884d184e) (w 0x2d3e2388b4e9643 0x307202cc03100b1 0xf2c1ff42a5854a 0xff61e583fc87ff)) (q (w 0x16aa200c3cb0801 0x11c42d745ab88e2 0x1ab623986ac8b5f 0x12ca1f6c3c907d9) (w 0x11c42d644b3879a 0x8be01a822e88e3 0x1aaa115c0350455 0xd411645ad88e6))) (q (q (w 0x40e0198102845b 0x412084c0330211 0x11b424c41058066 0x15e018805688db) (w 0xfaa02dc03100b5 0xf2c57343eb8792 0x11ce23987e88933 0x3e2355c6ef1801)) (q (w 0x119424440f98056 0x121623284848913 0xfda1fac02f07e9 0xbc1fc43f7805e) (w 0x126014804887f3 0x132025c0290095 0xf041ef404d8052 0x1676234859c87bf))))) (q (q (q (q (w 0x167a2cdc4690b35 0x11ac34e459f88d2 0x1a6623586988d3b 0x121a1f0c3c107c1) (w 0x11ac34d448788ca 0x17a61e385e88d37 0x882255c3c50955 0xac07b4221805a)) (q (w 0x87e016821e81ef 0x2c62111c02d0445 0xc0459b47e98602 0x14ee257853a95cf) (w 0x2b924b4c2df12d1 0xd0c6094ae58602 0x29560148a549633 0x2fa24c3c3c9130d))) (q (q (w 0x11ac0ba4b37878e 0x2cee1808b3a82eb 0x19aa21bcc4b086d 0x1dc4007466b8682) (w 0x1dc63c78078801f 0x1e23c5c78b00f1 0x1f3c17d40798f26 0x10c63f8843085f7)) (q (w 0x12aa3c7c7fd0955 0x20442f444ab8ffe 0x1e2e411878a8bd3 0x1f723c2c8250f09) (w 0x20944014793904a 0x1f7641288128f9f 0x2cba3b4c8250ed1 0x20942f447f1904a)))) (q (q (q (w 0xbee41282fa8bd3 0x1e623f1c8210fc5 0x20843cf47999042 0x1eee41087ba8f3f) (w 0x3a3bfc80d0efd 0x203403c400f901a 0x10c6406843080f3 0x1e02255c80d0955)) (q (w 0x1f643c447818fb2 0x1e6e3ec879a8f13 0x1ec23d2c7d90f49 0x1f643df47b18fb2) (w 0x1f363ec87cc8f7f 0x423ebc7d90fad 0x10cc00843c98792 0xf361e680108867))) (q (q (w 0x4221dc43b0021 0xf2c00843bf877e 0x1f6642480108797 0x423fec9810021) (w 0x213421f40119342 0xfd61e183f4887f 0xfe21fbc3c307ed 0x119c1fa43f98786)) (q (w 0xfde23383f687eb 0x260a1fcc46707f1 0x11bc1ff47ff90ae 0xff623783fc87ff) (w 0x1262200c46f0801 0x212c1df446f88de 0xf2e01b83ca877f 0x1ff224cc0270fb1)))))) (q (q (q (q (q (w 0x215c21f47d990aa 0x14ee390853a887f 0x1a1a3fec8671325 0x217c4c5468790d6) (w 0x4643a80109007 0x298a406c37b1675 0x197410948118df2 0x1d943b587b30fda)) (q (w 0x20863ff80869027 0x22ea411c3c909a9 0x1352412c8a1040a 0x5241b148498dca) (w 0x1944471484d810e 0x178436c485791be 0x1dbc3c787751303 0x1e3e2c685910fe6))) (q (q (w 0x1b624c1c6df15c5 0xb74426498b8bbe 0x1daa426c36f059e 0x30fa4c9c2f305ea) (w 0x2aa4d0c14b0e5a 0x2bc2571c051092a 0x1bdc1ff4af18602 0x8b2273c4e709d2)) (q (w 0xc04193832b0df2 0x24be16c892e864f 0xb3c50a80fb064d 0xdbc19e892f0766) (w 0xefc3ec876c925f 0x29461bd8a50965f 0x2a5259dc4970d95 0x13425f4c2b30c8e)))) (q (q (q (w 0x233c3b64c018dc2 0x8041204c1391aa 0xbb603e82ec983b 0x1814300845b07d5) (w 0x310615e86bc87d7 0xfe25d3c201174d 0x2d5a621c467149a 0x1a2c3104c458402)) (q (w 0x312e23c8a949893 0x1bfa626c0d50615 0x1b8c18e4c4f89f6 0x12fa629c74518a3) (w 0x2e0c4794c558946 0xadc02f828098af 0x316e01e823c98b3 0x317612a85e503dd))) (q (q (w 0x317e37b83fb0c4d 0x462630c0470481 0x2a52631c0410366 0x5ea632c58d0b2a) (w 0xe245864c6780ba 0x313e3768c4e98d3 0x185a635c3d51749 0x28ec4fb4c6d8bba)) (q (w 0x1dc43f183f698df 0x31ce1e686e698e3 0x8b263ac68d0fe1 0x11dc6324c778c16) (w 0x11d42eb4c7988fe 0x7cc101894898f7 0x14fc2a587f29293 0x31fe19f870098fb))))) (q (q (q (q (w 0x324640c0dd1445 0x187c153822a9907 0x321e1fd8ac5190b 0x187c31282a70d59) (w 0x322e19c8a709913 0x12fa646c0f10655 0x1392647c0cf0a9e 0x13fa648c10108e2)) (q (w 0x69c45c44ff8dda 0x1bbc5144c93836a 0x325610085f69453 0x228c45e8c451175) (w 0x1aa45148910992f 0x121c3b387f49933 0xe7c1d087709937 0x327e2ca80f8993b))) (q (q (w 0x5ca650c1fd061d 0x5ce26d875307e2 0x2a8a648cc9109d5 0x1bbc5cc4ca3946a) (w 0x329e5088aa2994b 0x32a601580290229 0x2af2523c1fd148d 0xe744544cab8cf6)) (q (w 0x1aa43778c7e9153 0x32b60fe8b7c98ff 0x32be10b80f10661 0x32c638f866f0e8d) (w 0xc5a594cb290475 0x32d61c28cb38666 0x32de34686450d71 0x32e6250853f097d)))) (q (q (q (w 0x32ee32285df0bed 0x1d4a65ec4750b79 0x1eec1114cbf8d1e 0x330e28787049983) (w 0xeda662c0bd0635 0x194c3f64cc78712 0x105c05280569993 0x152c1f040a5883a)) (q (w 0x128c25f84c11997 0x333e1ed87f0999b 0x1302668ccbb0bfa 0x1da425186d90be2) (w 0x2e92669c1f5040e 0x333e6698cbb199e 0xbe426083dd0ed1 0x333e66786d705ee))) (q (q (w 0x1af435c847918e9 0x192432d87f098eb 0x335615c8c750cb7 0x333c3d08ccd01f1) (w 0xf43c687910f26 0x44c08c8cb918c6 0x1fc43468752999b 0x128c25f854b0b6a)) (q (w 0x335e65c878d0ed2 0x33661e283c70db1 0x336e23584690ea5 0xf8266ec7ad0375) (w 0x128c25f84c10896 0x1e2c3c687db0ed2 0x338658880f899bf 0xd82671c49f0946))))))) (q (q (q (q (q (q (w 0x14b2672c2f703c6 0x339e250853f0b1a 0x333a674ca111221 0x164407c4ccf9972) (w 0x128428e84be99d7 0x33be404859a99db 0x2442678c6810e8d 0xaa411d4cf381aa)) (q (w 0xd840f483b319eb 0x1fc2004c009028a 0x16d41e089c716aa 0x12fc260854b0b6e) (w 0x321a2dbccb919b6 0x24c449e89370dee 0x7a400486170666 0xfd401e8cd719ca))) (q (q (w 0x1e8407c8b85022a 0x1b4c3b887e30f22 0x128c0a28361093e 0x16dc1e286d70f4e) (w 0x336c1d18cb90f1a 0x6a465483a50e2e 0x2eec6658ac88013 0x1e3438b8ccf199a)) (q (w 0x2e5c654878b0fb6 0x13022dbc119007a 0x32ca4e3c3c50782 0x33b42cd4b5585fa) (w 0x151c676852c990f 0x32d20a0c4a10282 0x17a43dc452d85fa 0x130436c82230be6)))) (q (q (q (w 0x88a2f4c1e10946 0x113c3344cb38f72 0x1da401281ff098a 0x17a465987dd19a6) (w 0x17a60f089c70e2e 0x32ce01287690f71 0x1b5c17c84c10446 0x18ac34781e10bd2)) (q (w 0x1af411f86bb0482 0x25c03889c71952 0x17a602081190132 0x2b2425f844b0ac1) (w 0x2004405859b093e 0x32d6676878b0f22 0x332e3b788070ac1 0x112e25f844b0981))) (q (q (w 0x333623c854b0b71 0x333e01e80250481 0x1ae42f982970475 0xf845644cd38536) (w 0x33960da8ba299af 0x33de24f84a301f1 0x33e623284690b79 0x33ee17b898107c1)) (q (w 0x1fcc3b387750fb6 0x33fe0c2811299fb 0x31ca669c2b119a5 0x1a044fa4d018d42) (w 0x201c1cc87909a07 0xe444514d058ac2 0x19543a38d07871e 0xf8424286bd0c86))))) (q (q (q (q (w 0x1ae2684c7f50fb6 0x1b641b0860f04da 0x1da4111821505f2 0xf54630823f03c2) (w 0x1ecc3de8d09008e 0xe643c580790f1a 0xb0466781a7060a 0x1304682871b0a46)) (q (w 0x69c4e38b8d097e 0x1e8467b8b848c1f 0x32a43c587911a12 0xb046678ba3034e) (w 0x128468284c50732 0x2e345d181a70c1e 0x2cac67b460f9952 0x1c6e65481130732))) (q (q (w 0x1da40f181e90475 0x3e41b08115007a 0x1e443d387a1028a 0x69c65483990f1a) (w 0x111422184c483c7 0x128c0f1871a9657 0x112c36b86cf093e 0xb044e3860f084a)) (q (w 0x119423586ba83c7 0xb041cd81e30c1f 0xc7c17e835a83c7 0xccc18c471b863a) (w 0xe444554cf785fa 0xa408b4d05870a 0x14fc2dd4d098056 0x3436023823c9a17)))) (q (q (q (w 0x3412687c3ab0e35 0x5c11f4d11873a 0x112c6654d138476 0x33b667684bf1997) (w 0x1c6a68ac1ad0b7d 0x6c408c4d17817a 0x1dac64e4d198082 0x346e17982f50406)) (q (w 0x1fb268ec1f50bed 0x324c1d74d1f9326 0xae416088ee9a43 0x25b42c48a9c9a47) (w 0x6a42a78bbb0b76 0x16c469089791a0a 0x2a761c88385171a 0x24aa0f1cd1903c5))) (q (q (w 0x2a740f1897915ba 0x190c69186b90d16 0x1d143a08385071e 0x81418641e3971a) (w 0x2a76486897105e2 0x315a692c1b5075d 0x2a7654e890d0d02 0x33a262bcc8d09b9)) (q (w 0x339448641e383c6 0x7c43b44ce58716 0x6c4088878d0482 0xe6c1cc8d27875e) (w 0x348c41588ad1166 0xe3c1c88d051a0e 0x33a4694c745070a 0x78c06780c301a6)))))) (q (q (q (q (q (w 0x2456341e3971a 0x33540da81a91a0e 0x1e344e38cb90b6e 0xe9438b8cdb0bd2) (w 0x3372004c3a31952 0x1a345cb87f10282 0x1af435c8b2b090a 0x1fec3c689c70e2e)) (q (w 0x2b1a66acca90f2a 0x190c66a82a90772 0x196c66a4cdd8e92 0x348c477865b8282) (w 0x33741c2838f1a22 0x1e344e38009073a 0xe9465483a30bd2 0x2a72004c71719b6))) (q (q (w 0x190c63a82a90772 0x33944524c758e92 0x6d40d48c751422 0x1e344e38cb90b6e) (w 0xe9438b8cdb0bd2 0xee22dbc3a31952 0x190c54e8cd50552 0xae432d4a9d8e92)) (q (w 0xe241c588e9114a 0xe7454e8a11121a 0x271c3c680090b6e 0xe8c2f48ca9074a) (w 0x34a2004c71719b6 0x16de05e8d1118a2 0x17a61c5839d1219 0x30c06985b71221)))) (q (q (q (w 0x78c00480d5019e 0x78e15a88f28013 0x16c41c8838f1a42 0x325a2dbc385158e) (w 0x230c45f867315f6 0x190c1c8838f171a 0x69c0f183ae8cb7 0x25b20f1c38f0cb6)) (q (w 0x2ec07985db09f2 0x50467e8491027e 0x1b3436985df12ca 0x31ac1ed83dd0daa) (w 0x25c41008ba50bee 0x259c477896f0ce6 0x16dc0f189751a0a 0xe3c1c28ca9138e))) (q (q (w 0x2e343a086430e8a 0x240c33988fe8177 0x78e24885d6827f 0x2ee00480bb19d1) (w 0x247227cc67b1a05 0x1d022dbc9210ce6 0x196e5c687450cb6 0xe6415a839b1a4d)) (q (w 0xe2c1c9890d11d2 0x243c48a88a50e8a 0x3545c6865b106e 0x2ec06980c3019e) (w 0x18c13d40bb8012 0x1e343c482ab04a6 0x14fc63187f10fe6 0xadc11d42539952))))) (q (q (q (q (w 0x207c3dd87950446 0x1d4c1d186991032 0x177c25f825319da 0xf6c1ee86d30bc2) (w 0x8045d28b570bee 0x32a41d2871719b6 0x19cc55e4253938e 0x32ac12988f28cb7)) (q (w 0x1d2432d87fd0c86 0x1fc41d1878c84a7 0x17dc62c83db0bbe 0x32ac4798201174a) (w 0x196c3fe82530282 0x1c5c66d87490c86 0x5064e38ca9074a 0x69602081a50231))) (q (q (w 0xe14129c39d158d 0x9020a0cce90282 0x2f462948ef856e 0x22924bac0d51222) (w 0x33c4ba8d110bd2 0x1ff20a0c14101aa 0x25d63a485e98cb6 0x2600481410175)) (q (w 0x2a8a05dc6730e81 0x2642d8ae10012 0x420a0cbc10909 0x30c26040098012) (w 0x17cc3f987750946 0x1a7254ec6530c8a 0x2d41b04bc1902e 0x334432987f098a7)))) (q (q (q (w 0x32bc11f4c599976 0x1186034846098eb 0x8fa64bc223047d 0x1dac668c24103c2) (w 0x1a2c0b589e499ab 0xf4103824099bb 0x9dc229806299cb 0x7c412a8ced84f2)) (q (w 0x31d663a81169a07 0xeda682c1b10ee1 0xf45c54d078666 0x34460048aae9717) (w 0x27044c888651529 0x28f605e8a3c9a4f 0x23dc41988f11529 0x32a44e38a949a53))) (q (q (w 0x34762f08d1c9a57 0x34b6232846b0d6d 0xc72697cccf07c1 0xf0425e4d3185de) (w 0x11a42dc4d33878a 0x195c3994d3588ca 0x61407c4d378aae 0xf842608ac90946)) (q (w 0x1fcc3b387a50fb6 0x228a69cc03d138e 0x157a69dc3830702 0x235c50a455f8fde) (w 0xccc5f847ef8766 0x22e41c688fc9a7b 0x35060d883ae9a7f 0x128425e4d43857e))))))))) (q (q (q (q (q (q (q (q (w 0x314e17c8c529a8b 0x20526a3c3330d51 0x1da240ac6650862 0x352e3c68d4983e6) (w 0x1e3406080d11a91 0xe6c6a18a350612 0x96a6a6c2f10732 0x1fb42918361052a)) (q (w 0x113c007876b0f8a 0x1cd406080d103e6 0x2e0c51a830915d2 0x2e92291c2f10e22) (w 0x2a526a7c3dd040e 0x28646884d518536 0x1b5c251894e9aa7 0x35562a6898e929f))) (q (q (w 0xf466783ad0231 0x1b6417b82f90ed6 0x1e443d5894f0982 0xd826abcca90ee2) (w 0x345c6ab4d5985ee 0x10a4216862d0c5e 0x15142ad87110dfa 0x356e3ec8d2a8853)) (q (w 0x357641588ad1529 0x1bf42148d171ab5 0xe641cd85570a8a 0x5146ac44299a86) (w 0x355c06180d30ed6 0x1e44316862f0f56 0x23c46948d5f8ee2 0x156c38888f71066)))) (q (q (q (w 0x35726b0c5570a8a 0x22cc41588ad1abe 0xe6c6b08429071a 0x156c3888d430732) (w 0x1daa214c5570a8a 0x2b1a6afc7ed0bc2 0x10a66888d530852 0x349a6b0c2170651)) (q (w 0x350c1cc839b0c02 0x44c5cb8d389ac7 0x340c3b54d398232 0xaac69c80c301a6) (w 0x1e243f687950376 0x34e23c4c7f30f62 0x60c1b047b182fe 0x34c3b582f704aa))) (q (q (w 0x9563f687b10186 0x30c1b080b50229 0x9b40ff877505f2 0x10415b8cd10482) (w 0x210c3f982550f12 0x193c6b1896712c2 0x15142ab84290cbe 0x190c388855b0a9a)) (q (w 0x1c4439b8d111aa6 0x2d5435444299a22 0x340e36986168f63 0x34f64568d3d1259) (w 0x341c49f8a4311d5 0x358e34a86129aa7 0x269a6b2c5df0be9 0x23dc4e0840d0cee))))) (q (q (q (q (w 0x6ea33bc46508ce 0x1fc469c87af02fe 0x18044e04d67938e 0x253c66784c09ad3) (w 0x3344120825b042a 0x1c403780410586 0x359c3e287b70f56 0x15146b484310ede)) (q (w 0xc14388855b0a9a 0x194432386430756 0x1cdc4e386570cb2 0x34ec3d840718e22) (w 0x1c60388659019e 0x197c3d8cd3b1aa5 0x1c4452c494f9432 0x1cc0dd8d08999f))) (q (q (w 0xa64149823a8377 0x253e667894e9aa7 0x35ae17c84a30db1 0x9b40ff8c530ed5) (w 0x1046688241022a 0x1fb469c8d67012e 0x193c3ec89c71952 0x15342a285570f62)) (q (w 0x333c50c83ab0e22 0x7fe3888737129e 0x9b63168d310db1 0x9b440a8677137d) (w 0x9b669d8abd1a7a 0x1ebc0dd82550f11 0xadc66a41bb8fe2 0x1fb40dd806d0082)))) (q (q (q (w 0xe0c683892c8377 0x35a40dd4255915a 0x12dc136864f04aa 0x15342a285570976) (w 0x333c32183ab0e22 0x1cdc06980c3017a 0x2864038894f03fe 0x1c668887110852)) (q (w 0x23e20ddc2f71301 0x22d20ffc64f1486 0x1c442d42558aaa 0x5f40c385ba80e3) (w 0x1c60388ae084db 0x34c0a28d590ed1 0x18b43178d570186 0xe6c3c68a950f4e))) (q (q (w 0x15142ab8d430732 0x20dc4878915121a 0x284466787370e6a 0x35344b541458e22) (w 0x21644c289b9122e 0x1c46744145828a 0x148c3238734856f 0x26e44c288590e22)) (q (w 0x7fc1c388b48853 0x28d439a88f9019a 0x10a44eb85231706 0x21644c289b9122e) (w 0x34443888145056e 0x79c574414580e2 0x2224413888f1102 0x344403881451126)))))) (q (q (q (q (q (w 0x177c64a40719546 0x79e25184c0828b 0x30a20ffc54d0e6d 0x15143f942b78a9a) (w 0x10a63ca86630c9e 0x30a2291c3cb1829 0x4342dd46778ab6 0x127c2c88be709ba)) (q (w 0x19444cd410d8a9a 0x1ebe31886d88f13 0x243a3d8c2c114d1 0x253e1e283c1171e) (w 0x2a624c0c2fd0635 0x196439a4a438a1e 0x33562a2873698a7 0x33a606781a7172d))) (q (q (w 0x3446248850f0bb5 0x34c62fa86d30979 0x32143124d3987aa 0x197c64a46258dd6) (w 0xb7c1c083bc990b 0x34ee2c88752992b 0x17d269ec68b0c25 0x1e241ea8d578d9a)) (q (w 0x39460347898ca2 0xf7c3c9877a9ab3 0x3d4079876c9acf 0x12942538a229ad3) (w 0xbf419b832c9adb 0x51632681449adf 0xca4195822916cd 0x3341854b67867a)))) (q (q (q (w 0xf406581189ae3 0x35ce1f684ce8197 0x35d62b780e309a1 0x184c10e8a4d07e9) (w 0x8142fc4a4d8c2a 0xfd43f187ec9aef 0x1943c2878c9af3 0x35ee0b081650306)) (q (w 0x35f610289631aed 0xcaa6a5c2031a95 0x102435d4d7f8602 0x360e1ba83169b03) (w 0xb9c16a4d8585fe 0xb9e107830c85ab 0xfd26c3c2a304c9 0x13d452d4d898fc2))) (q (q (w 0x1c444a14d8b8dda 0xf243034d8d9252 0x364628584d29b1f 0x18026c9c6e509a1) (w 0x34f43ac4a7f94fe 0x365658083ec9a7b 0x365e268845907d9 0x17fa6ccc2c118c1)) (q (w 0x44a4c3c673130e 0x14143814d9b8352 0x35f606a8d7c8e07 0x3676300868111d9) (w 0x1d0a6cfc4f50dfd 0xb8c1de4da18e3e 0x36962c885b89b47 0x369e37585090dfd))))) (q (q (q (q (w 0x1aea6d4c6550d71 0xd0c3804dab88fa 0x36be1f986129b5b 0x320e29f854b1905) (w 0x2e6a6d8c20516ad 0x1b5c26e4db3819a 0x312e2418c4a9b6b 0x13426dbc7150ea5)) (q (w 0x1b4c30945698ad2 0x36ee38a8a949b73 0x3da6dec4ad099d 0xf644c94dbf816e) (w 0x33263228cc89b83 0x36ea6e1c49f09b5 0x1e0c0314dbb8e26 0x2bf44764dc58f16))) (q (q (w 0x12c437288d69b8f 0x65408148d789d6 0x16f26e4c4eb09ca 0x222c1954dcb88fa) (w 0x37361c08b549117 0x373e2c8859316e5 0x1c126e8c0230f2d 0x2f4a6e9c6ef068a)) (q (w 0x1a3c5e84dd58d1e 0x37663cf80f69baf 0xfcc2084ddb894e 0x377e05680f69bbb) (w 0x292a6f0c2170c31 0x29741854de38352 0x1a3454a4a5d861e 0x14243824de58d26)))) (q (q (q (w 0x37a638687349bcf 0x37ae1598be9152a 0x2a526f4c6471bd1 0x37be1cf8ded8742) (w 0x1da26f8c597197d 0x1e3410181f305ea 0x37d6102823a9be7 0x186a6fbc2050bf9)) (q (w 0xf546be461b842e 0x37e64c986d89afb 0x1cca6fdc64b0fd9 0x2a0a6fec5f50d9a) (w 0x63c4454dff8686 0x19446d8488b831a 0x380e4bf83089c03 0x1da44c980c10615))) (q (q (w 0x264a702c78d0ee2 0xc3c1848e0781a2 0x382e066830e9c13 0x2a5269ec5891a79) (w 0x4c22c5c5930b16 0x6dc1d74e0d8332 0x2a52708c2bf1c1f 0x2d0c0ff4e13836e)) (q (w 0x1fb25a1c20507aa 0x1cdc39a844f0a82 0x385e38787369c2b 0x2fcc5454e198a82) (w 0x151454a4e1b81ce 0x30c06987689c3b 0x2a2e0738a8a9c3f 0x388632581f51445))))))) (q (q (q (q (q (q (w 0x12b427a86ed1b91 0x176429784369c47 0x15c05080a31a22 0x28e2878491083e) (w 0x284a712c4ad1b91 0x20242ce434b8696 0x284e1f984e08b3b 0x2fa6162865717d1)) (q (w 0x1cd2713c6951529 0xb24714c70d0c9e 0x38b616d86c29c57 0x1d7c24b85a7010d) (w 0x340c26d4e2f8d8e 0x25404885bc9a07 0x355e6ab87349c63 0xedc1da888b08e5))) (q (q (w 0x25435e4e338dea 0x51c0af4e358126 0x36863368da09c6f 0x188271cc1bf010d) (w 0x73c71c4e3b8d3e 0x15ec33c87469c73 0x38fe10582c89c7b 0x38fa720c1fb0ed5)) (q (w 0x1b542fc4e3f840a 0x3141854e438612 0x83c4c987691c8b 0x1b5451b4e4783f6) (w 0x2be63788af89c93 0x89c37c83410651 0xa4c14786149c97 0x168c37984e49c9b)))) (q (q (q (w 0x26c0c487709c9f 0x394614885bf0b76 0x394e26880bd061d 0x395609d818d026d) (w 0x4e272bc341141d 0x2dca72cc34101f6 0xd0457f4e5b8126 0x303e2a78c0e95ff)) (q (w 0x39763b287db07bd 0xf3c05e89630bf1 0x2d9a4b1c4cf09a2 0x16342dc4b678df2) (w 0x1b4439a4e5f8a86 0x82c32f8e618612 0x15242ae8dfa9cc7 0xbcc59e876b0e6a))) (q (q (w 0xc2406280d70da2 0x152470b4dfb861e 0x15540668c209c2f 0x1bec27b8a809ccb) (w 0x3ec1974e6781fe 0xd4c17182d3010e 0xb8e3478614810f 0x357a197c6e109a9)) (q (w 0x11f42dc4d5f8bbe 0x150c2c685ba9cd3 0x2a7425084c09cd7 0x1b4c2fa4e6d8be6) (w 0x380a738c4c11cdf 0x192c39a4e738416 0x3041864e758e1a 0x1cca73bc20505ea))))) (q (q (q (q (w 0x140c5524e7997c6 0x10fc1818c72954b 0x39ee39180108607 0x1d4a5b7c18b16dd) (w 0xfcc2c886130d9a 0x1bac53f8c889cfb 0x2cb617f8b2c94ff 0x302a531c3cb14c5)) (q (w 0x3344494c898e16 0x156c5dd4e7f81b6 0x3a0e02d81389d03 0x1c9e2d087270eb9) (w 0x23ca0c8c1910209 0xe3418f4e85871a 0x3a26353875a9d0f 0x133a745c529028d))) (q (q (w 0xf7452a4e8d8792 0x3a463e687f29d1f 0x3a4e4b982bd1201 0x3a564b682bd11f5) (w 0x1d1274bc3771915 0xde41b34e998a7a 0x2a8a74dc72305fe 0x3a7e1bc8e9d873a)) (q (w 0x2d4a750c3770631 0x153c2dd4ea38ca2 0x3a9e32c8b529d4b 0xcb2754c1f70ed5) (w 0x6441954eab844e 0x6a42aa85be9d5b 0xcc01a832c9d5f 0x365e6cb84d29d63)))) (q (q (q (w 0x1954759c20b16ad 0x3ade38587529d6b 0x3ae61e983d91445 0x385275dca1b16a5) (w 0x17745ec4ebd9cea 0x3afe23f85bc97b3 0x3b0623f81b70b7d 0x39f2761c2ff1545)) (q (w 0xe240944ec58d1e 0x3b1e1c488e88253 0x18f2764c3011545 0xdc1fe4ecb8602) (w 0x1b9419184ee87fb 0x39b60fd8e6c8647 0x1ada6c7cd8f0ff9 0x19443994ecd8c86))) (q (q (w 0x3b1c4924ecf8e16 0x35e2763c6510caa 0x6426bcc5910b1a 0xc041944ed18df6) (w 0x3b561ea84c09da7 0xfcc6dccdb909bd 0x3b663288df69daf 0x37a76dc54d15a5)) (q (w 0x1b746ba4edd8042 0x3b7e37489a49aeb 0x3b861ec820f0bf1 0x3140f982bf0ed9) (w 0x35c6a4476d81ae 0x27e26a4c30b0612 0x543cb4a1b9436 0x42672a81089dc7)))))) (q (q (q (q (q (w 0x17e2772c0bd026d 0x16ba773c5dd07aa 0x156c25f4ee98a5e 0xe640db87709dd7) (w 0xdc1ff4eed875e 0x100601b840087ff 0x4fa237c03708dd 0x384570413f89f2)) (q (w 0x3bbe073885a89f3 0x23ca6bac5071ae9 0xbc6214ef19956 0x330e3758cc29887) (w 0x339a33ac6751565 0x1bec5d84ab38e2a 0x339e37a863c9763 0x3172191c6df0645))) (q (q (w 0xbc46b84c5d85ee 0x3bd63878cd49de7 0x304a5adc50116b5 0x1bec6484c13905e) (w 0x2611880089923 0x338a6aec8b31ab9 0xf146b64ce38056 0x37c638a8df09adb)) (q (w 0x35e272ec3c11cb9 0x11a46324d7988d2 0x2cbe24c8b2e98cb 0x35a22ccc4690b31) (w 0x11a42c54d698056 0x312e2328c4a8b17 0x373a6f2c46b1bc9 0x11a463c4dcf88d2)))) (q (q (q (w 0x3ae61e08eb898f3 0x32d2728ccf91ca1 0x271c66f4cb588d2 0x37ae1628dea99bf) (w 0x33f23eaccdb0fa9 0x11a43c74cfd8782 0x3bde3948aa28f1f 0x1bfa77cc6f914c5)) (q (w 0x1bd4445446f88de 0x2d6e37d8b5a9117 0x35e2671c3c519c5 0x33c7754d798786) (w 0x3bee17e86a89dd7 0x1bfa3c7ccd90f1d 0x1eb40dc4efd9dbe 0x1eb619e832a8373))) (q (q (w 0x3bfe10181f30ed5 0x3af2750c0e11d41 0x381e18783091c0e 0x1cdc32e85411529) (w 0x3c063858e7516a6 0x3c0e32e85510e75 0x12b4648872d14c1 0x3e2530c3010df6)) (q (w 0x2242782c7910f42 0x52c1b3463b8c76 0x1bb46cf48918e5a 0x1ce632f87389b3f) (w 0xc72783c0791039 0xa6c3a94f099d86 0x3c3633687489e17 0x264a787c3d51ce1))))) (q (q (q (q (w 0x12b46b94f118412 0x3c4e1ff84ee9ae7 0x3c5616182b118c9 0x353a78bc0c318a9) (w 0x35425f4f1981a6 0xb9c736830c9e37 0x25fc18642e781aa 0x28262848a089cdb)) (q (w 0xe4c34087210e8d 0x3c7e06b89929e3b 0xc3c18482bf193a 0x3b144734f21875e) (w 0x1145fa4f2391c6 0x2ac6558831c97eb 0x3c963a1845f0e89 0x3c9e267816909a5))) (q (q (w 0x234c46d8f2311c1 0xb044634f2391ba 0x1c8c5444f299242 0x238c5ff89209e57) (w 0x3245888dde97ff 0x330464e4b1181ba 0x34cc06487689983 0x1bbc19f8ed29e5b)) (q (w 0x3cc6023823e9e5f 0xff2799c54d0e75 0x3bf227dc50f09f6 0x5ec4164f358a0a) (w 0xad40fe82789e6f 0x3cee19a83169e73 0x2a5279ec3911059 0xd1c5544f3f8576)))) (q (q (q (w 0x3d0e19a8d849e83 0x8f2117c60b045d 0xa3c11e4f45840a 0x3d261ea8c3c9e8f) (w 0x6dc3ca4f4b8a9a 0x3d3e01f82409e9b 0x3d4601f89930ee1 0x383e64e82bb1c1d)) (q (w 0x2a527a9c3790631 0xdfc3a44f558136 0x2e727acc5751eaf 0xcdc18c4b9d8df6) (w 0xcdc18b4f5b85fa 0x38c4164f5d85fa 0x3d8617e8a2a9ebf 0x1e327b1c0e1180d))) (q (q (w 0x3c42704f659c3e 0x3da62f081ee9ecf 0x12f25f8c0e117e1 0x3bfc3f64f6b87aa) (w 0x3dbe39187469edb 0x3d6a7b8c6cf197d 0x3c7c1874f7381c2 0x3dd60a9814e9e3f)) (q (w 0x2d327bbc2051cd9 0x190c13d4f798b22 0xca47688ad69ef7 0x120c0d685bc9da3) (w 0x3dfe1a48bc89efb 0x3e0632b855d0e75 0x136a7c1c25b06c1 0x1edc1084f8587e6)))))))) (q (q (q (q (q (q (q (w 0x99c1444f87801e 0x3e263ba87e684cf 0x85c7c5c0f115ad 0x34562418d149f1b) (w 0x6dc7c7c2c5075d 0x1bec1808b929f23 0x189e37c86269727 0x1d0a7b9c3911ee5)) (q (w 0xd0c53c4f9386e6 0x3e561ea8b8e94f3 0x20b27cbc67b0e8d 0x15e442c4f998af2) (w 0x16ec22285bc9f37 0x24146378a02888b 0x3e7634088f298df 0x29827cfc30114d9))) (q (q (w 0x275a530c6a90796 0xf246de4fa19afa 0x27d47d089b29f47 0x3e960788d7e9f43) (w 0x31ca7b7c37d1edd 0x36542674fa79d62 0x3ea61bf8f2a9b2b 0x31ca7d5c0d51759)) (q (w 0x1ca44d24fad887e 0x7063ff81c09f5f 0x2902406c7ff1019 0x1ffc52b4a418ffe) (w 0x2d763ff8b5c94af 0xb42258c7ff0961 0x1ffc33542d18ffe 0x24be3ff892e8cd7)))) (q (q (q (w 0x2852426c7ff1099 0x1ffc3f74a158ffe 0xb563ff82d48fdf 0x261a5b3c7ff16cd) (w 0x1ffc71c49878ffe 0x38be3ff8e2e9c73 0x21a46bc7ff11ad 0x1ffc5b740878ffe)) (q (w 0x65e3ff819696df 0x18223ffc80f0b3d 0x291c46244cb8996 0xe4c5444fb18936) (w 0x3ed62f485fe9f67 0x36527dbc1b5022d 0xe4c55b4d958ada 0x3eee0fe8d989f73))) (q (q (w 0x38127dec21715ad 0x61408b4fbf8522 0x3f0e5c68a889f83 0x3f16019803515ad) (w 0x2b727e3c1c10ba9 0xdc2754add9c66 0xe4c67844eb8066 0x1ca418086e69c67)) (q (w 0x3f2e07881169f93 0x2d6209fc13f0c01 0xf2426b4fcd840a 0x125421b4fcf8a7a) (w 0x19fe33f8af69fa3 0xfa47e9c43f0791 0x19fa7ebc6051fab 0x3bcc551467f8ae2))))) (q (q (q (q (w 0x3f6e1bf83669fb3 0x427eec2251041 0xc041984fdf9f32 0x3f8e65587469fc3) (w 0x2b727f2c68304c9 0x2b544014add8e3a 0x15962b284369fcf 0x20327f4c0c91dfd)) (q (w 0xb845284feb9832 0x300c11c4a51901a 0x36ae1608daa9807 0x134a7f6c0511041) (w 0xf2c7334fef8792 0x3fce758866a9fe3 0x1ca6394837b1fd5 0x180e17081c90c05))) (q (q (w 0x1d6a7f5c2d5049d 0x28844c74ff58e3a 0x3fe61be87429fef 0x2c927fdc1c91041) (w 0xf2420e4b2589ee 0x3ffe07f8d7e9ffb 0x40060ea81c31041 0x1fb2801c2e90d95)) (q (w 0x2c0a802ceff07a2 0x89c56b4b0381f6 0xf2c46b50078682 0x402e1e58a80a013) (w 0x190c3408d230d79 0x134429e85ba9a47 0x403625684e90b12 0x3542807cf911529)))) (q (q (q (w 0x3e446d58de90346 0x2d2c02450119746 0x4bc1955013881e 0x405e01f8992a02b) (w 0x7f464286d50611 0x1dc44c98308a033 0xe7c1d783a1036e 0x2a0a80dc1fd056a)) (q (w 0x1c8c6394a83868a 0x407e18086f9203b 0xca2810c1250655 0xc0475888210452) (w 0x407a114c1490df2 0x408e37c83011d62 0x409678581750ea5 0x29d2813c2b711b1))) (q (q (w 0x236445090298b22 0x40a445d502b91b6 0x814187502d93be 0x2a0e541899ca05f) (w 0xcaa818c7230e85 0x28dc4ab50338df2 0x3a7281ac39d1216 0xadc00850378602)) (q (w 0x40ee01a8330a073 0x1c8c18086f918e6 0xf545a08b9ea07b 0x177c2f08c829683) (w 0x31ae2fc8b4118d6 0x12d428a80ff2079 0x242a641ca830dfa 0x320c74e503f873a)))))) (q (q (q (q (q (w 0x328c4884c83a072 0xf541028c6aa083 0x80c06e830e98d7 0x1d0c23e8d22a087) (w 0x348e5c68a27140a 0x30b41e890111029 0x30f439d870d0e1e 0x281c1e8c1ff0a9a)) (q (w 0x26dc63589f91a46 0x21dc4d189cb11ce 0x23b2641cc83124e 0x251c41f894d2036) (w 0x410e821839d1a47 0x410c822c39d1195 0x2e0c4af5043a07e 0x249c4739047920e))) (q (q (w 0x41261c9837f2086 0x300c0d181b71ea1 0xad40fe8bcd1492 0x267c180837b120a) (w 0x25727a8c9c910e6 0xe7c7a8904b873a 0xadc49288e5136a 0x281c5a183d0a09b)) (q (w 0x268c4e588e7136e 0x4124826892710ee 0x12d428a80ff1906 0xf4654186fd0df2) (w 0x216a5a1c6af1de1 0x38c42d4c839e56 0x5ec7cd8dc49e57 0x9dc02e84530036)))) (q (q (q (w 0x336c1b282511e72 0x6640d181b7017a 0x29241d7830f0da2 0x54c1cf82b503fa) (w 0xf44641401b8e46 0x3e6e1ce89509907 0xfb2824ce490bed 0x2f147ea904d88ba)) (q (w 0x38c0bd871f0e42 0x4bc5448bc58af2 0x40cc5c38176a09f 0x1be437187212042) (w 0x38c2bc904f1512 0x2a2664183d11f36 0xf445448fc313b5 0x320e1ce88ec9513))) (q (q (w 0x7f44a58f4f1a45 0x411c6418b83056a 0x408682288e69a47 0x40fc49350479a46) (w 0xe4c1bf9047209f 0x16d48124a899512 0x414e8089024a0a3 0x34ec2a085510c56)) (q (w 0x1c2c6148b530b22 0x23c447b88fb20ab 0x415e48288f51066 0x14f482ccc290021) (w 0x40ee019903aa0b7 0x40ec40686e11045 0x40ee07183011832 0x1e482ec00101bd))))) (q (q (q (q (w 0x97c3e187c50f32 0x6dc66d817b00ba 0xbcc17a81990346 0x29241d7830f0da2) (w 0x40ec82b82b503fa 0x216c27b80e320b6 0x1be4305810b073e 0x1764d2835f02a6)) (q (w 0x18ac0bdc6592049 0x15042a88591118a 0x2d4c46d903b1a76 0x13dc82d870b1852) (w 0x239c46788d911ca 0xf4437c860b00ba 0x3e44812405d9512 0x15042a8862b152a))) (q (q (w 0x3c2c1d08c2916a6 0x13dc48c85911a76 0x249c49289170e16 0x17441b890f122a) (w 0x17654483d10c16 0x3adc31590531195 0x251c41f894b132e 0x336c2a08551073a)) (q (w 0x412c3858c2916a6 0x286a3e1cf9b09ee 0x1c445ac8735040a 0x1f0c4738a0712be) (w 0x41423e1d04f0c16 0x38a432c85410aa2 0x1c2c6148b53179a 0x261446c89d911f2)))) (q (q (q (w 0x3d442c885669437 0x3d461cf89b513ca 0x196481281731311 0x38a42a085510b6a) (w 0x1b5c7a88c2916a6 0xad452483af0da2 0xdec37c860b20ae 0x15042a8817a82e7)) (q (w 0x30a45a98e290b22 0x239446d88c50e16 0x286c27b8173119e 0x1fb20b9c37b0c16) (w 0x9042a08551202e 0x38a415a81fd1492 0x26dc5038907185a 0x21dc4d189cb11ce))) (q (q (w 0x2a520b9c37b02e6 0x193c0d181b71e16 0x2f342a085510b6a 0x23a43858c290e6a) (w 0x245449388c7124a 0xdec0b98837121e 0xf4454487c300ba 0xbcc0db8cc080bb)) (q (w 0x29245e6839f0476 0x2adc45182b503fa 0x20ac4598c6b1176 0x303c45888a1115a) (w 0x2adc4e941738c16 0x3c845e6820511f2 0x216446c88b5035e 0x5ee39189b9130a))))))) (q (q (q (q (q (q (w 0x2e8c102813f1f61 0x23c447b81af1e42 0x1b9a09fc8a31066 0x131e3a283d1898e) (w 0x5ce391817302f6 0xf444838f971409 0x6bc4ed8bcd1746 0x5cc47388c3181e)) (q (w 0x7d43b541738e46 0x2ea45a080c701b2 0x2adc48e417b8a9e 0x153c7608c9d02f6) (w 0x249c48a890f106e 0x131c48b417b9226 0xad45de417b82f6 0x22940bd88e907a3))) (q (q (w 0xc043918173118e 0x230a0b9c05d0df2 0x1db20bdcc0f1152 0xe6451a8bbd0736) (w 0x272c461895f16b2 0x408474e88771346 0x1740b9904f098f 0x327401f876a82e7)) (q (w 0x300c17982f5036e 0xad40fe8a49179a 0x20ac45988a301fe 0x22c446188a1115a) (w 0x1bf425a8c0f0a2a 0x20ac7a787968edb 0xbd40d788b1115a 0x29241d7830f05e6)))) (q (q (q (w 0x4fe09f82b503fa 0x126a3e1cf1f0611 0x327447187c3144e 0x6bc1d782bb057a) (w 0x233c41788c51142 0x241a09fc13f11aa 0x4fc47388c307a2 0x42c180837d0eda)) (q (w 0x17454184c70df2 0xdf481f413f82e6 0x22945de82b511d2 0x5cc09f8927118e) (w 0xadc460413f80ba 0x5d2263cc0f02e7 0x15042a8862b2022 0x2d4c45b8d3b0edb))) (q (q (w 0x230427b870b1852 0x22c4456882b1166 0x8146374a1b916a 0x27245d18f21179a) (w 0x32240d7899f10e6 0x182c1cf8a1b1507 0x239464488a09437 0x286e2638a1b1513)) (q (w 0x3b041578c0d16e5 0x292c2aa8bbd0312 0x26dc4618a07035e 0x286c43b89cb11ce) (w 0x249464488a49437 0x286c660c92718df 0x217202ec05d027e 0x4fe015802f186e))))) (q (q (q (q (w 0x3c41988035203d 0x1be44018591169a 0x31c250dc3010a02 0x16446e14c7188ce) (w 0x2d647f48a349e3f 0x26f44c489530ee2 0x68c0db8c711e3e 0x31c478f4f51827e)) (q (w 0xe7415f83a112a6 0xe7c50d8f51075e 0x140409f84030c16 0x3dc05b830a9437) (w 0xfdc3f28f519bbe 0x1f962c88f1f169a 0x182c0858a1b11b6 0x216c1d085010806))) (q (q (w 0x21e480f4a1b8a16 0xe644a48a349f2f 0x6dc7cb895f16b2 0x272c4d188770346) (w 0xe6c4a44f9793b6 0x20344af8b59146a 0xad450289070c06 0xebc5d182bf055e)) (q (w 0x239c5c689db1f2e 0x21dc4d189cb10f2 0x180e02e850b1436 0x252615b87e513c9) (w 0x1544315900f02e9 0x2d4c75b81758a82 0x27642c8839f1852 0x273c4dc898510b2)))) (q (q (q (w 0xc224a4c3a11292 0x2816064844d1eda 0x2cf439d870d0e1e 0x15340ff8c21187a) (w 0x272c4738a0713b6 0x180c4a488771346 0x1404201860b0216 0x22da301c05d0a16)) (q (w 0x1f961d08c0f0fca 0x11142de82bf1785 0x286e0d783af1746 0x26e442c88b50b22) (w 0x40ac1cf87e5139e 0x303c4ed4f6d8742 0x42c3018f6d1186 0x142c28084030c16))) (q (q (w 0x36fc36c460380ba 0x1c4c69d86310742 0x111429f87f09b7f 0xe7c6384f978b76) (w 0x36fc7cb81a3036e 0xfdc3f087e70f4a 0x164424f8f1f169a 0x24544938919122e)) (q (w 0x142c3018837121e 0x42c02e84030a02 0xbd4640405d8c16 0x2924714830f05e6) (w 0xdf4678460383fa 0x320617a8e448fcf 0x1dc26dfceff0f85 0x3272722c19b0356)))))) (q (q (q (q (q (w 0x1744c74f97857e 0x7cc3cb405d958e 0x129c18583090406 0x1e746ef4fe98dae) (w 0x1b3c1858d4909ba 0x3afa6a4cc810da2 0x3c2c3b8500f835a 0x35266408dbf1a92)) (q (w 0x89c37c8c490ea5 0xe4c7e14c498b22 0x17677c805c9f87 0x29ba808c2fd1d41) (w 0x40ca537c0ff066e 0x17480bc33705fa 0x27947bc89d8a03f 0x30a415b8254a043))) (q (q (w 0x48418d4255a042 0xcdc17e901f2043 0x2f34483405d80ba 0xa8c1164907871e) (w 0xdfc80fc33106ca 0x8b2819c6fb0e46 0x245a827c331010a 0x140427b9043208e)) (q (w 0x1748198e9ca087 0x22c463588baa067 0x22b441588b3116a 0x303c42d5047914a) (w 0x2542828c82d1222 0x5ee1ce890b02f6 0x40ce27b903320a1 0x11f481a8cab0c01)))) (q (q (q (w 0x14f42dc8aaf12fa 0x16245a7839302ee 0xc04277904302f6 0x4bc81982ef0dca) (w 0xffc27b86fb0256 0x1d12095c05d0a02 0x8b404284710ad6 0x410c0bd839315ae)) (q (w 0x1b8c372830109de 0x14041ff812b2066 0x4ae02e86fb09ee 0x377c0db879f1939) (w 0x16445dd8b4d0b76 0x371269acd350742 0x1b4406e845319b6 0x3ce41878277036e))) (q (q (w 0x7f415a8bcd1492 0x54c09f88f308a7 0x1c8c1bf836504a2 0x23e279cc39f0742) (w 0xdfc79c801b8036 0x1a1a79cc12b1222 0x32ac16086b90d1e 0xdfc39187430c86)) (q (w 0x3fb279cc05d1e72 0xa8c1b24fed8062 0xaec1d7503395ae 0x3d443cf8e0ea06b) (w 0x3ce45574e0f8742 0xdfc00d89169e73 0x112c3d08dde8037 0x2d32821cdbb0f22))))) (q (q (q (q (w 0x20fc829c9511c1e 0x242c4a6899712a6 0x1b6c3a25057873a 0x3ce679c8e9ca0bf) (w 0x40fa830c7231635 0x2f143a24d239a46 0x417c80a805b0262 0x38c28583931832)) (q (w 0x3ea4691405b8af2 0x383c2704bc58a16 0x236c46283f30b22 0x231c46a882f11a6) (w 0x142c02d8bc511c2 0x4ac02e810b1e72 0x22dc60789ce80b7 0x383c4514f399232))) (q (q (w 0xf444525015981e 0x119c80a906391d2 0x164409f8f1f169a 0xf4447c50159e72) (w 0x407a80ad015116a 0x1c8c69a853d20be 0x3ce40bd813f06fa 0xafc6a45065a02a)) (q (w 0x419e0d783af0742 0x22d44dc8859130a 0x3ce42c89065122e 0x22dc1e888faa0d3) (w 0x41b68078d48a0d7 0x23c445188f511ee 0x22b4771506f8b22 0xc3c12082f305ea)))) (q (q (q (w 0xad40fe8a49177a 0xbc270506fa0de 0x41bc83150718056 0xe84835859120e2) (w 0x2ef46df8f96a0c7 0x26f44c488b71902 0x22c2837c91910ba 0x136a839c8bd07e6)) (q (w 0x22c483ac3f31fd2 0x41c408588bd115a 0x3dc27050778b22 0x32746a4879f0786) (w 0x32045de8cf9057e 0xe840859077035e 0x1fca83bc59120e2 0x1a5460d8795088a))) (q (q (w 0x39f41f9900f035e 0x245448f8913114a 0xe841cf9077121e 0x142c837859120e2) (w 0x1740859069096a 0x3542834c05b0256 0xe8450584450d2a 0x142c469900f1cfa)) (q (w 0x236c81581af0b22 0x2354467882f1142 0x17402d906911c2 0x3a6469a405b8256) (w 0x20fc4a883931aa3 0x415c1ce8c8312a6 0x142c7d98d22a0d3 0x40fa691c10b20d2)))))))))) (q (q (q (q (q (w 0x12d4285906f20ee 0xc048228d2302f6 0x174095805b0dc6 0x2440dc405b934a) (w 0xe7c1d082410257 0x3ece15a81fd179a 0x23ea02dc05b131d 0xd9412884531ef2)) (q (w 0xdfc00d83a1073e 0x320a229c1530e46 0x4fc2295057a0ae 0x42c5e290570036) (w 0x200c69a885a8037 0x1c8c4068c190a7a 0x2542229c3930216 0x254c4cb8bc5969a))) (q (q (w 0x2e1a229c453073a 0x3ea469181770e42 0x49409080ff0af2 0x4fc42c412580b6) (w 0x6c1c9812508a6 0x48407f803301e2 0xc04691401b80b6 0x48602d80ff0dc6)) (q (w 0xfcc48b850b1225 0x24642c884e1169a 0x48400d8125923e 0x16c07f80f100ba) (w 0x418a00dc9a5155e 0x42c80a84b50a16 0x22d41d08d488243 0x13845a683c308ce)))) (q (q (q (w 0x41ba229cf390b22 0x2e1e25a850b20ee 0x41c4410808908a5 0x1644391837d15ce) (w 0x42c5c38f3902f6 0x48407d803301e2 0x17402d80ff0036 0x3fc078805d024a)) (q (w 0x284c469412580b6 0x236c81585910a16 0x3c402e812511c2 0x49600d805b01fe) (w 0xfcc3b8859309c1 0xabc28589b71b7e 0x32045de89db057e 0x27fc4f388c3181e))) (q (q (w 0x21dc4d189cb11ce 0x17400d8125124e 0x263c02d80ff01e2 0x16e81c801b958e) (w 0x30f406490050611 0x3084368870d0e1e 0x281c4db81ff0a9a 0x16c43b89a31396)) (q (w 0x2f3202dc5010036 0x216a092ce291c26 0x1cea02dc4f700b6 0x1c343878887140a) (w 0x7fc2a68c210da2 0x268c4e58a0713ce 0x3d42229c13f2072 0x1a54493c7f10f3a))))) (q (q (q (q (w 0x34ec2a8854109ba 0x30a42c88fe90742 0x273c4dc89850e16 0x1372502c9d513b2) (w 0x24142c88fe91c1e 0x41d25c3c9e5133e 0x23ec47a8d238b22 0x30a42a08551024a)) (q (w 0x26242c884da9a93 0x2e1a709c3c3078a 0xe841cf8e131a92 0x7f47a7901a970f) (w 0x2e1c4d88901056a 0x348c4da4b879c26 0x902691ce1313ca 0x2a5410282bf1c62))) (q (q (w 0x3adc65f8695102a 0x1b6c4064d498e16 0x40162c888029e9f 0xe842a885411a92) (w 0x348c5a98c29073e 0x9a470981530216 0xe7c3b68eb69a47 0x27f23b6cb531852)) (q (w 0x348c4d889e120aa 0x28142858e13170e 0x42c02e815308a6 0x348e73e89a6970f) (w 0x2e1c23589c3137a 0x54c0858a050a16 0x17400d805b08a6 0x21742c89070970f)))) (q (q (q (w 0x18625c3c05b170e 0x1e843c8821d0536 0x137c5fa85931ea2 0x142c4db83f309b6) (w 0x27fc4f389db1fd2 0x2e1c43b89a31396 0x174085805b08a6 0x3d4202dc01b02a6)) (q (w 0x272e70a84538f3e 0x34ec1f9869509c2 0x142c46d88d30b22 0x1c2c15b88d909ee) (w 0x235446788e50742 0x42c02d88e711c2 0x34d202dc01b00ba 0x376464e49ff8a9a))) (q (q (w 0x16e02d8910970f 0x376645a8c8913b1 0x1644460906d1369 0x15046a488bca02b) (w 0x32246148b530aa2 0x41c41cf83a1202a 0x348c4e150158b22 0x484134901508d6)) (w 0x13dc709810b20de 0x2a242638dd90a16 0x243 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,66498742336049359281422377),(7,14942159955973048942596),(8,2064508),(13,5152358504695255340240670362501273),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(43,92369178460297),(44,109961968525449),(45,345764107577313764805725807697358656118849),(46,76775312950216632835694745),(56,544757697216952384430357291049),(60,14942214005766452543494),(67,609124836751509062139663032454),(81,75264524615074624495222936),(82,7969898772232433631384),(93,1139548160853319900),(101,184665178854596613),(123,1252017190694215698),(124,1252047977422446610),(129,100066162573463),(130,117658348617879),(131,995364242830393397),(132,534854781291855219797339046024),(134,4686035998007800537113),(144,343042845562913380689623304725713834745909),(145,55617081717386495095152791),(146,1393928619421926439186030227534466506857627654),(148,1139516820946264233),(149,1947304454500553425822304320954374),(159,14361993223),(160,1947311891813782304172406491709446),(162,58830650449961),(168,122610177753243),(181,130857387614409),(185,9297861644516982431772),(186,1393947678391877331561289393722998385214210054),(189,628937619888412284118325010497),(200,117658147291287),(203,869292046204256390),(210,184663529318678545),(220,1947304454500553425822304321011718),(221,549494685379813411),(224,1013405584475791494),(232,8191327264457341984921),(241,8892344075504718520480),(243,46733807747091),(255,68727664812117),(271,1324083581899038754),(272,1324114368627277863),(273,1324114368627269666),(276,69822365993791349499060368),(277,100067236446375),(278,126455515512999),(279,100067236438119),(292,92919873732657),(297,12885942331),(298,76170222797034077127712790),(303,737829794609565677363315097612),(305,1058448729051603101),(307,71335257280268613717442733),(310,53332488216599),(336,995414278663643334),(338,16040427691),(347,69827377766485),(355,1582186420220897410657437207363590),(358,6789226074075802443912),(360,1085464828586475654),(362,1085464828318040198),(369,572019281996038182),(371,18777556473198315224145453590945931270),(374,8855234388183685071007),(381,14499402079304820211730),(385,619044377214654560521313239220),(401,8191322751510859112615),(403,6899911046515800735894),(407,1130524467044843668),(421,1121502422235496621),(433,103366643761306),(436,846773498579877997),(467,23576414926960772897701894),(479,67),(484,1613958),(485,199),(486,1728646),(488,436884901003075613),(495,11953868503918762827780),(496,11953940561512800755716),(501,15369666760),(502,125358017413317),(503,125358554316997),(506,179226167279687),(507,179227241021511),(508,179227241136199),(510,14362935495),(511,15436677319),(512,15436792007),(532,170159296078386367733228142054230097788934),(536,14942340130748496445506),(537,1679494),(539,72845935074565467380719792),(540,1794182),(541,1925254),(543,128657491853447),(546,53332622811168),(549,46734747738132),(553,1787958191137685527),(560,71334740861516989100040349),(561,14832083003),(566,1008921229187940496),(567,16711876807),(568,1144037465621479582),(569,1076457628526428294),(578,12396644407632368042000),(579,12396716465226405969936),(580,12396716473473078755344),(588,7),(589,1026913077574344741),(597,14942268070955837972498),(600,628947897159993720095179522198),(601,119861130461395),(604,454910297178931221),(611,9297861644516982431797),(612,125908645748947),(613,1062975420973654229),(627,67103352950441143751065734),(629,1108004270019068039),(630,14832083066),(636,99516339626008),(637,136904298930375),(639,16711868617),(646,1121531561441165465),(657,17114734823),(662,139101174423733),(664,9076793500193768792262),(665,140204243132635),(666,995415926790119602),(669,1139532766214004890),(687,2150173130585465956269840052797468),(690,596755109167340390603537588400),(691,83019436843090),(692,9335038908376978964628),(697,869298094457749657),(704,1062972670515904608),(707,414379000178581533),(709,2150175607069896720337866078683142),(716,2576128491667288936085706539925510),(717,12913153249393756520478),(718,14462814860124271362078),(719,12913288357382577635358),(725,1008928926708973726),(726,1080995317913796782),(727,1144036915530088606),(731,9335119953372283437108),(742,819747494715301925),(745,68010268698602296885641361),(756,139104126632036),(769,20771013061477022700659638490590683142),(775,7583948848),(781,752161617823416390),(786,1121523314097307816),(787,1071983718196240550),(797,1067482316921069746),(798,9076626847213796319401),(813,139104127590512),(821,74355690216364324613652614),(826,132506520756425),(827,69827377668125),(831,1148557008570163405),(835,1884262),(844,13503521126143666995246),(845,13503584177088541573166),(846,13503584176538450182190),(848,100617260425342),(852,182),(853,136901480063126),(854,1144046262788374702),(897,1121531562246709432),(909,74960485212607560323104916),(915,140204243165403),(916,5172559199072495879951453772742790),(924,563017030409355309),(943,17114710238),(944,14832099453),(946,14351864145614343290884),(947,14352044320389790793794),(948,14499438098204019703812),(949,14647012050793696116740),(950,172884213652316847102634951394950532898822),(951,14794766178158820032578),(952,14610172612439680614406),(953,3318039),(954,15089733908562725355524),(955,10293760624173689438274),(958,3252489),(959,3318025),(960,3350793),(962,3219725),(964,4612194980717128228937),(965,14351918195407746891782),(966,14462598659850004201478),(967,1416263395516071695166875080784786096824303620),(968,14794640053176776130566),(969,3219781),(970,15089787958356128956422),(971,1703885825068828578298268649308164),(972,3252501),(973,3350805),(975,3252503),(977,1139548160852983981),(978,3350807),(979,3219739),(982,9076667379610442473622),(983,549500184615862322),(984,508942494772469785),(986,3219749),(989,3252519),(991,3350823),(992,3219755),(993,14647012061240264728582),(998,3350833),(999,3219805),(1002,2576168111189560950861814607192070),(1003,3350847),(1004,79),(1006,3219821),(1007,3252549),(1009,3252551),(1010,35560013257612270426700933356793012248),(1011,9335178527112722604205),(1012,6899911046515867852950),(1013,68725986992187),(1014,14610298737421724516418),(1015,4361195966466576045898066369446022),(1016,14499618272979467206722),(1017,15053020595190753755202),(1022,1867876),(1023,15053110669932885622814),(1025,1753174),(1030,75564763632451740893315206),(1032,127006882062505),(1033,11419197076555677939049360733958707010131013451780),(1034,2271899778577775274351287710793772),(1037,7969714099905612644361),(1040,95668115996806),(1041,990909030103941254),(1042,8412471988114417819676),(1046,1277980),(1056,68725181423645),(1060,990909029164671124),(1062,58337570675921678262050950),(1065,837765198806908986),(1067,8855464068462991482920),(1069,1736788),(1091,50583374045252),(1093,1148519072331473055),(1096,986391685037965469),(1108,837755301121237020),(1111,119310501748820),(1128,1148541614467653782),(1131,5152341173534668555019712390946966),(1143,202684525636100104),(1145,1409068),(1155,628950011488748285612414804000),(1160,1474612),(1171,2150158270771006118239077715345431),(1175,58337570702943275355152518),(1188,41875022827804995269287327931516231704),(1191,98961751302169),(1201,66498890031626623264399396),(1204,1085473625619144864),(1210,1139531664621174884),(1214,1638472),(1215,59380406312996),(1216,101167352160404),(1217,135802304028826),(1219,139104396026044),(1221,549497985189953586),(1223,1835104),(1225,14647012061241271173124),(1227,9371954913421210411066),(1229,563017030879158357),(1230,2031736),(1232,986394433817075869),(1234,2080894),(1245,954858789118541908),(1251,5704802324),(1253,20771662150583563675529322130806341655),(1254,7121289989798959063200),(1279,314474552489409757186927820806),(1282,23021215664976485185687143139387461934593515651078),(1284,9187509993982599512265),(1285,436899197472735261),(1286,508960089374457885),(1287,8523224525002375504008),(1288,46733204037657),(1289,463922444504735766),(1290,869292046472691846),(1291,2271823009066154195719340926566406),(1292,8389492795),(1293,16118796188535257407534815564030779398),(1294,69827377856604),(1295,1139548160517480629),(1296,1139548160517742805),(1297,2150158270771006118228631549427716),(1298,103366241173525),(1299,16980517093),(1300,16711606453),(1301,824258249557745812),(1302,869298094323663017),(1303,959367887847833753),(1304,117110270763161),(1305,828761849185149081),(1306,3959857172),(1307,55528894382121),(1308,17114800312),(1309,16175112365),(1310,108311895253074),(1311,101166882299943),(1312,1013416030708703366),(1313,1121520015763759285),(1314,55528894382125),(1315,1026915276597567525),(1316,29140413947945),(1317,563003286043754525),(1318,18278974272894011857553619267084222470),(1319,846776247090618516),(1320,619042866131027395395489865862),(1321,842272648067260564),(1322,193140408490553001469529890820),(1323,1013405584475758726),(1324,68727664713757),(1325,9076798002144061595846),(1326,14647012061240600199174),(1327,139104999669869),(1328,9371954914522669162683),(1329,135255433863337),(1330,9335178530960543547549),(1331,9076798002144061595798),(1332,35737349365785),(1333,572010485164728352),(1334,1139545959749345458),(1335,1108003718115532953),(1336,103366442541237),(1337,436900847075991581),(1338,436900846606229533),(1339,116010826244244),(1340,136903694672041),(1341,1139513522411446450),(1342,1139513522411462837),(1343,9372067517708566831302),(1344,9076770979996407218326),(1345,76167012545601261772546077),(1346,9335174021313602404500),(1347,1148557009039663285),(1348,9297915703657442844712),(1349,8302007727800892956829),(1350,16711876819),(1351,16711999704),(1352,136905708282069),(1353,136901480063124),(1354,2150158270771006118235229424582662),(1355,136903627808952),(1356,136903694672053),(1357,1085498366040219817),(1358,1260140483612286810789112826616193675690033156),(1359,833265447134036008),(1360,8523395679932774949014),(1361,1523770),(1362,8892344074404737130656),(1363,8892344072204908544136),(1364,106115422945461),(1365,8449581680389965529224),(1366,8302007728899599098009),(1367,1376296),(1368,9335115471767989559444),(1369,572010485097603098),(1370,15369674953),(1371,1139548160047677613),(1372,797230050293841964),(1373,7121258459103539544200),(1374,1966192),(1375,106114751733872),(1376,9334921797192333541524),(1377,436895897662758932),(1378,127008023060646),(1379,1572928),(1380,47834460618772),(1381,98966516703317),(1382,1139516820946329778),(1383,1876102),(1384,131399223476272),(1385,563000536660877337),(1386,140204511600855),(1387,101167352037526),(1388,869295345141883030),(1389,118760745795718),(1390,77078355922232001445683334),(1391,56631627382820),(1392,1245208),(1393,72845197015620544632070284),(1394,6936818046012461629590),(1395,9224218816401341014189),(1396,8389361723),(1397,68727664844845),(1398,69827377799213),(1399,8523368657784919367830),(1400,1148520721598988442),(1401,959366238378991769),(1402,1013416031648415901),(1403,140204713017564),(1404,140204713058535),(1405,140204511731943),(1406,1139511872942653613),(1407,1040432130579177608),(1408,139104999809221),(1409,9408668240540568117401),(1410,1085468676877262984),(1411,557139516568430222437820596368),(1412,1139543210835943593),(1413,139105000063069),(1414,1139543211641372845),(1415,139104396026052),(1416,1724168240415099279843836362399750),(1417,1139548159779242141),(1418,8389492835),(1419,88521223381088),(1420,16711606441),(1421,1139548159443689629),(1422,9224218816401005355167),(1423,56826413432934086005203094),(1424,505137873599138095433996525703),(1425,990910679707459732),(1426,1139528917520195737),(1427,29319919527919614859747397),(1428,9076870067973228142628),(1429,46734680629268),(1430,1126002723327942810),(1431,1697253593662491852804),(1432,7822266263500544508056),(1433,968375087236792470),(1434,572019282331623504),(1435,255045572327589054522597621764),(1436,9224218816401005338781),(1437,1085497267669303441),(1438,8389361715),(1439,572024230066839646),(1440,454914145604149284),(1441,139104396091436),(1442,46733808001044),(1443,46733808017428),(1444,46733808017433),(1445,40136872591377),(1446,51682885672982),(1447,139653010940059),(1448,61030076817476),(1449,8523849836),(1450,106115490046133),(1451,59380540940324),(1452,3959857188),(1453,8523364151435908800665),(1454,1085473624947933318),(1455,905324691983769753),(1456,1085478024068276377),(1457,68725651447828),(1458,130857387352233),(1459,69822587350213885338714246),(1460,1139543212849717456),(1461,1139548159443738805),(1462,1139531116543770772),(1463,797232802361991302),(1464,68727664943205),(1465,38084041271170386861621254),(1466,8892235968219786322073),(1467,106114214731921),(1468,121506639347867),(1469,1126003273486491802),(1470,46732801245209),(1471,68726725320740),(1472,508960089106333704),(1473,32439150157865),(1474,328785314464317460),(1475,2576059157956042144645368487477254),(1476,128655344099495),(1477,216197523877076997),(1478,16980598910),(1479,382851052867067929),(1480,9076622340864785719446),(1481,968376736504160409),(1482,1121531562246463641),(1483,328785314934104084),(1484,136905708282057),(1485,3578997135614385790996),(1486,968375087236792473),(1487,454914145604149268),(1488,454911396825079828),(1489,62126769381408),(1490,454910296172298260),(1491,508963389520060457),(1492,3726679198787327729684),(1493,3726679198787327926301),(1494,436884899660742676),(1495,486444290798067748),(1496,7969961829224420925593),(1497,9261238420732495978649),(1498,486445391383535689),(1499,508960090381426720),(1500,3579051196402905620505),(1501,50583374045204),(1502,53330676416541),(1503,9076838516946374115497),(1504,14462814868371346866222),(1505,2271830445472209030955562512285702),(1506,7822257208466426249238),(1507,7859159753297432559773),(1508,7859159753297432559769),(1509,76472417272896590869577881),(1510,35737148137504),(1511,9999654962),(1512,60480052568134),(1513,495452590638293065),(1514,508960088569258013),(1515,62126769414176),(1516,463926292795432998),(1517,1121531562246725816),(1518,50583239565332),(1519,414377898519330836),(1520,508960089106317320),(1521,67626139820052),(1522,136904298799288),(1523,563003285440184340),(1524,20771479616322655426023469252228661254),(1525,842274297536200861),(1526,1130504673822130342),(1527,382835107532316680),(1528,869295895300251801),(1529,116011094679700),(1530,436889300727308305),(1531,8301994210404001357972),(1532,9335025395928627650708),(1533,1112510068736827588),(1534,1139548159443697773),(1535,8855464075062946955301),(1536,1130524467246309524),(1537,609121814252370921110848700424),(1538,454892702644117512),(1539,102816485318804),(1540,869298094323605652),(1541,68727664812061),(1542,68725986779165),(1543,53332018634781),(1544,136904701575352),(1545,415961757322706005379592093700),(1546,140203907670214),(1547,414377898519330841),(1548,66497856833785376866992273),(1549,53332421566534),(1550,454889953663721480),(1551,9076770979996205498463),(1552,68725651185684),(1553,60480052568102),(1554,572019281996062758),(1555,1058449279075934381),(1556,8523849820),(1557,1040449724912951465),(1558,563000534513328169),(1559,68725651185700),(1560,508966138030923824),(1561,65289410679062857581273236),(1562,68727060791341),(1563,47834460635158),(1564,905324691513983129),(1565,67626139820100),(1566,68725651447876),(1567,9224241334399477719194),(1568,508966136890007597),(1569,3763523139640452431888),(1570,486445391383207977),(1571,1085473625417785504),(1572,69822218352253976737226839),(1573,2292174757820739162940200003551238),(1574,46732801359897),(1575,16711950551),(1576,138001327235220),(1577,68727664943149),(1578,50583239294995),(1579,74355727132375414012043346),(1580,973055026759360682935169073188),(1581,184668477859241989),(1582,3800295016303744548899),(1583,1071983719337238694),(1584,328789163828871193),(1585,436871705521192977),(1586,2576128492272046993798200480104454),(1587,8117414157133615890445),(1588,1139543211641413805),(1589,2048763556028991764277431701413894),(1590,56631627399206),(1591,9297969746852971290676),(1592,30830265051100522454581254),(1593,137455463710854),(1594,609121814251911550099962142728),(1595,95668787273831),(1596,2576128492272047016320048250077190),(1597,1013431976714305617),(1598,123314344747336099095494722),(1599,2040001),(1600,3557007379),(1601,837764097214259244),(1602,563005485335552041),(1603,105784551419031454325391380),(1604,69827377766429),(1605,136901815623861),(1606,1107986675685277719),(1607,436895898602283033),(1608,628941247846624910751009652919),(1609,1008892082800304153),(1610,8892199939423304261792),(1611,88859811093664354722398216),(1612,2039860),(1613,2271892346101135253292025345753104),(1614,14610393306415956623366),(1615,84025030373112846296997906),(1616,29140078370836),(1617,12482682900),(1618,136904298799287),(1619,102260286070809),(1620,1677885447),(1621,139104127131760),(1622,382835108404863001),(1623,1107986125592780823),(1624,1139539913710731452),(1625,89160825144518992206118918),(1626,20604981281222445425494349635869868038),(1627,572019282264498224),(1628,53332421550100),(1629,62129588445220),(1630,114905475432480),(1631,572024230469492830),(1632,9372080995517065863220),(1633,1121523315909402808),(1634,101167217917973),(1635,1139516820946264224),(1636,119687825596956837415600194),(1637,168797668211071234014984479319514989953044),(1638,508960090515742797),(1639,68725181472797),(1640,26391030816776),(1641,508962287860965417),(1642,68727664762965),(1643,802215371812533100444062482436),(1644,8187830322),(1645,8523825231),(1646,9298199455172777599062),(1647,136127071398036826470888273034426607255556),(1648,212945635287622766310694371332),(1649,3136320309993406652420),(1650,454889953395154949),(1651,9408668240540568248489),(1652,3136275291040301424665),(1653,84025030373112842538901522),(1654,663550369827195340507324743684),(1655,14462679751585358856222),(1656,9335178527112722612397),(1657,98961750958101),(1658,97309530832932),(1659,869298094457921684),(1660,6510207008),(1661,6571802793738510381642197017845764),(1662,1360489751789420792851608668341622488193613828),(1663,17594266624020),(1664,1126035159055220862),(1665,463922444504711206),(1666,980472087565787576298069237766),(1667,869298094457921696),(1668,2147688455),(1669,436900847009046560),(1670,328785315336847385),(1671,74960337607122625355743297),(1672,9187564039927376715936),(1673,26391030841349),(1674,508960090381066257),(1675,74960485212607560323104789),(1676,292756517445337105),(1677,21103076624462356498464516915004047366),(1678,59380406231075),(1679,2150158270771006118239079124484100),(1680,1008892082800427033),(1682,53330676416537),(1683,564532698138107373520033136656),(1684,425883413369146834369548369936),(1685,17614096571487847502423012084151386128),(1686,7584186447),(1687,802215371406646180177395392537),(1688,486444291267928132),(1689,6174711875),(1690,314466089824205014045609361414),(1691,563017031214604365),(1692,486444291267928137),(1693,572024230268117079),(1694,77078245480411604422746182),(1695,8264992624863697272860),(1696,35737349333009),(1697,35736879570961),(1698,50583642480708),(1699,12953526453),(1700,52251047464928816948459865933696266581289759438109746745579913222),(1701,12961311729172319095035640455412973574),(1702,193138595802885435365712404486),(1703,454910294360227845),(1704,42041906434602719143324843133395730438),(1705,61026049794084),(1706,123153691680853),(1707,68726725320772),(1708,959369537115234457),(1709,2150158272886626212480041504374800),(1710,386269332112014665571836854288),(1711,2048768509300306193827614299308036),(1712,1107986675685277735),(1713,572015983461154886),(1714,59380809375812),(1715,9777152703221035737092),(1716,1764762774112797123438590556241924),(1717,549493036313698323),(1718,262469585527588075253608267780),(1719,9076622342513851834518),(1720,29140413816857),(1721,68916889258322026468835528),(1722,1112512817314111641),(1723,454917442998018089),(1724,38387305919409498479984711),(1725,125236872541441291144788612856033969225732),(1726,3726625148993387438105),(1727,1107988325019869334),(1728,4169459596754308956169),(1729,842274297536200877),(1730,102816686710957),(1731,128654404575399),(1732,215510050996295),(1733,1121518367436087494),(1734,138550948839547),(1735,15838789732),(1736,7859258841836089974932),(1737,990910679572963476),(1738,626473226154857059711641600200),(1739,8412688192243150422164),(1740,4169292959168036372505),(1741,436865108451442708),(1742,1139536612288839724),(1743,16711868629),(1744,139104396075196),(1745,7121289990348245041297),(1746,572010485164728400),(1747,136904701550793),(1748,508967237810782253),(1749,4169459609948582846505),(1750,136905707937961),(1751,495452590436966473),(1752,486445391383273513),(1753,3578997142212260896793),(1754,51682885394454),(1755,69826371108955),(1756,495452589698629654),(1757,2576170576490284032236265043787782),(1758,990910679707459780),(1759,119988322805682997435711494),(1760,982954919263072627079889969158),(1761,51682885673030),(1762,1582216129874555527191914881269764),(1763,76471421108182564437704748),(1764,74356907868128918665347224),(1765,508960090515644448),(1766,106115154485421),(1767,29319956398873818807009286),(1768,1703893262380692226441883934670854),(1769,136903694672025),(1770,4685981958111746515017),(1771,572019281996062790),(1772,9298113862041047146580),(1773,14647106653324711231511),(1774,463918595744276488),(1775,1252017190694215701),(1776,91816603738182),(1777,563003286043729945),(1778,2576145827663652890332513010057222),(1779,1121531561441304760),(1780,8389533803),(1781,20771479569277307081933198623699615750),(1782,21103644591356310488466182757809258502),(1783,2576128490155799620174094574682118),(1784,572019281995980887),(1785,12961311729173830436795617726582358022),(1786,454892702644117542),(1787,486444289657053225),(1788,982961267046021354363690205188),(1789,309515538076279680325013184518),(1790,563009333827960900),(1791,136904701305001),(1792,4612194981816908029993),(1793,59380406329380),(1794,12961311729172318836749695477174288388),(1795,20771662138204163282675519382217760774),(1796,14647012061240264695814),(1797,29139474292761),(1798,6789090952341407989793),(1799,2576106203607835305545003364966406),(1800,53330676359185),(1801,117656267792451),(1802,119688268377364150849486914),(1803,8389353501),(1804,8389402715),(1805,8302007727799416561821),(1806,170158797617887948390144828080598986915846),(1807,118780098020886115820675078),(1808,1393944954803470532306562123364968728857985028),(1809,9187446939738518765720),(1810,74356907868130567932788888),(1811,172881887523589297107181947861687311925254),(1812,8389484589),(1813,752705326949926748912567517200),(1814,1085498367919104169),(1815,631422266597888873911006118022),(1816,53332622319625),(1817,9335178527112722489501),(1818,62129654865929),(1819,46857153055948558150017808277369405452),(1820,869290396399935622),(1821,1108018015256764582),(1822,9335178533708785746077),(1823,752701397534941437366261555216),(1824,982954919004746136508650536964),(1825,55529901039652),(1826,119686534126683053747314694),(1827,983043171880908645190596796422),(1828,55531981414441),(1829,1040432131183288473),(1830,56631425900591),(1831,9408852906269715611846),(1832,14610258206122643292166),(1833,8117540287063796391972),(1834,7969822189595405746312),(1835,8523220017553987543176),(1836,65288746528717261757423752),(1837,311984466093441328766315995142),(1838,207996898847158477818741964804),(1839,572010485097562141),(1840,68726724927524),(1841,68726255165485),(1842,563003283292266521),(1843,968391031162069145),(1844,508960090515800137),(1845,572010485097168925),(1846,486444288650280980),(1847,59380406575172),(1848,486444290798026772),(1849,59380406329389),(1850,8389484645),(1851,454892702174224403),(1852,563009333223923732),(1853,16845856892),(1854,4685968447312595968073),(1855,954846687443263509),(1856,562997787881611284),(1857,534850550051423522048869318800),(1858,103915996815404),(1859,828761848849604756),(1860,1148555360443703471),(1861,10404391531424638001170),(1862,990910679573217414),(1863,16783227644741282626526855608829870089),(1864,11252991316006586122306),(1865,8486367059600433004593),(1866,7896071249241727221809),(1867,1121499123834855581),(1868,139104999669853),(1869,139100771754138),(1870,12483289153),(1871,1139514621721305153),(1872,6899911045416557453465),(1873,69827377897573),(1874,436900846605959197),(1875,69827377897517),(1876,982944340424173133789904551940),(1877,74357461130824696754151574),(1878,74356833941526190629281944),(1879,563003285104205849),(1880,1107986675685277831),(1881,486445391383273517),(1882,508963389520125997),(1883,69827377872990),(1884,2150185509078721673959301611405318),(1885,15368970365),(1886,119688268377361402070417474),(1887,436900845800652817),(1888,436899746289295377),(1889,12148170810),(1890,4685981958111478079561),(1891,58337644476375782539436084),(1892,12282388538),(1893,9076640358562769789097),(1894,130299712094288),(1895,572025879736918108),(1896,6789226075724600008856),(1897,1107988325019869350),(1898,454910297112125460),(1899,495452589698654230),(1900,4612194980715181809705),(1901,563003285439946777),(1902,83418980773062377245679634),(1903,16712130686),(1904,454917443333562373),(1905,1703885825068828578298268649332742),(1906,7969822186296669437973),(1907,463926292661215268),(1908,1144036915731415198),(1909,562996688168656921),(1910,980477830443131674390876635142),(1911,99516339626068),(1912,139104126631980),(1913,32439150026777),(1914,8389353557),(1915,17114816570),(1916,15503646889),(1917,1482931),(1918,16711876734),(1919,119988322805682997972582406),(1920,21104029984379203205912739140348280838),(1921,68726255525965),(1922,212949262507803467967247810566),(1923,13540261456164526620678),(1924,103366240927802),(1925,69827176415279),(1926,1139543212648267964),(1927,486444290798067732),(1928,119988322805688496067747846),(1929,74357424408490929508909206),(1930,21103786607843360405955800021114101766),(1931,50583239335955),(1932,454910294360268805),(1933,414377900465627161),(1934,9335083946572678275229),(1935,572010484829167686),(1936,21103076624462356498419478169615835142),(1937,628946083992661255283329531944),(1938,139104999809212),(1939,7969952822025031753883),(1940,8855247895676850700337),(1941,86321931657300),(1942,973048679308345234545711300612),(1943,1121502422638190758),(1944,328789163828887577),(1945,68726725288021),(1946,136904298897534),(1947,8117414157133011845148),(1948,7896161325635206914134),(1949,846777347407757481),(1950,139100905971740),(1951,144294678971646624732516993322805295824902),(1952,106115422920873),(1953,842273747780346025),(1954,454892702174330888),(1955,220702223016165384),(1956,563005484933226569),(1957,563005485268770889),(1958,1012664271464551554390421651462),(1959,74658069267740769012285574),(1960,1252029835480596503),(1961,9334894775594569318548),(1962,17614096561584327188230052324275634182),(1963,1139540462862295197),(1964,1139540463197839517),(1965,846777347407552660),(1966,103366375415961),(1967,117108257234972),(1968,100617461899412),(1969,842272647731716249),(1970,14124629646585805067005501169647878150),(1971,83019436843078),(1972,3726467505962992566307),(1973,454914145604223049),(1974,291316934034042714088176630161861442445336),(1975,1139540462862295213),(1976,572019281996005459),(1977,1139511323186667673),(1978,119857371897885),(1979,486444288650321940),(1980,572010484829167638),(1981,8743972888462271741964),(1982,508960090515283985),(1983,7859182273494592667801),(1984,68727060668445),(1985,6044460151296494579917000215379994),(1986,463922444504809545),(1987,1338767792904755849467804898082820),(1988,12064467880474358890500),(1989,101167352037399),(1990,101167350997015),(1991,62126769307665),(1992,62128917061649),(1993,1139548160517480635),(1994,3726625153942532038681),(1995,119688341966159518873493510),(1996,139103053717532),(1997,954865384107442241),(1998,139104127590444),(1999,1139545959749345463),(2000,594280135451020834569070125081),(2001,990910679707459718),(2002,1107988325019869207),(2003,1126035159122370738),(2004,139102516633757),(2005,3579051192005664382998),(2006,9224480051020600803506),(2007,16845856894),(2008,1026915284315185189),(2009,21103441737545783171354252964738039814),(2010,1139536612960370788),(2011,436884899660742664),(2012,1139548160047554717),(2013,34154847921511151637438489),(2014,101167351906343),(2015,12961311729173225531114406449055318020),(2016,17594266624008),(2017,1139527815324213374),(2018,12349530247),(2019,68010268698602295073677446),(2020,1148553159004086455),(2021,83015275585544),(2022,55529297059881),(2023,972894627433594973),(2024,72845935074565466910752913),(2025,128657491853509),(2026,1053968221517553861),(2027,128658230165717),(2028,102258138390553),(2029,9335178504020159602842),(2030,6752269531134546804870),(2031,121510330073116),(2032,1107988324952621206),(2033,9335178522162772680816),(2034,9335119983065339117739),(2035,140204511600726),(2036,1764777634531941236704201068969990),(2037,8892159398778776912006),(2038,905319193217540233),(2039,972894631594459270),(2040,118211795673241),(2041,74355727132375419045748880),(2042,140204713099502),(2043,1139548160517644384),(2044,1139548160517431469),(2045,6420192104062886551686),(2046,972888033719287942),(2047,9076766461001670779033),(2048,869290396399902854),(2049,1085497266528592017),(2050,117656267792479),(2051,1040432130579177622),(2052,628947897159993720094240202902),(2053,1108004270019092630),(2054,609131789255725586114845351968),(2055,436900845800628241),(2056,6899911046516270407833),(2057,79791797634489647120973828),(2059,1040432131384483990),(2060,563005482315653161),(2062,1139545958205767814),(2063,5071211536932417458968703106613398),(2064,8006715689839130517655),(2065,1139537711868608695),(2066,2576168110887181895000464695066690),(2067,7822176161817625894952),(2068,4685909891720541642781),(2070,564565341201438951146995228737),(2071,55528894308372),(2072,139104060145851),(2073,619026846056123071536842530966),(2074,35737148063761),(2075,100617327468609),(2076,138546988720213),(2077,4990017520497833204136445018874009),(2078,1139537711868600470),(2079,837768495260770356),(2080,12483723284),(2081,1416264753155930477152367778976281307102969862),(2082,837761898191003688),(2083,564564738362081343885424271388),(2084,486444288650321956),(2085,1135009369202589761),(2086,125357748953229),(2087,74357424232830200257437846),(2088,116560313417825),(2089,19366970836817488206198546286187862015648995672070),(2092,16912474204),(2093,16913244287),(2094,83418980732527781374738439),(2095,139104798605500),(2096,139102986395805),(2098,104502245653865057093660826643817467730544093918629271758008819736),(2099,1416229365285253606858216904465878020924833798),(2101,64683877731958890888175657),(2103,529892744231981577451828944937),(2104,6308945927),(2105,8486403079599613861916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef46408dbf1ca1 0x281c46181af0aaa 0x48443b89a311ce 0x6c02e805b1982) (w 0x407a00dcac7131e 0x486391805b8602 0x27f24d1c7231ff1 0xadc4924cc1856e)) (q (w 0x29f619b8a7c9a47 0x22a27fcc39d12a5 0xde480acc8307a2 0x6c7b98f5d071e) (w 0x29be37d8a6ea037 0x406c00d82b713ca 0x34d42a788c0a03f 0x4fc15b904b1d42))) (q (q (w 0x136419b82fd0216 0x406e00d901b203e 0x20b280fc0e510b5 0xad4641502b9ee6) (w 0x3d6c1c78379177a 0x6a815d02b203e 0xe3447d505594de 0x15042aa8125116e)) (q (w 0x3d6c61483a10aa2 0x26244e780e5073e 0x41544f2885d137a 0x415e00d901b2056) (w 0x15442a08e111529 0x26e475b8c290d2a 0x2a52831c9d513b2 0x2a8a834c54117ea)))) (q (q (q (w 0x41a2836c39d06ee 0x30a41f986950aa2 0x22f445988b11d6e 0x412a834c5911182) (w 0x2f34525890506ea 0x3d6c8369069035e 0xe84831850b01ca 0x13647099071073e)) (q (w 0x406c81590570b22 0x279280dc01b00ba 0xfcc78f502b856e 0x415481488daa0af) (w 0x406c00d8f731142 0x40a481388e4a053 0x2a22813d01b096a 0xe74465837906ee))) (q (q (w 0x409c46c80e51eb6 0x2a264c7901b0036 0x1fc43c887131e15 0x110c3ce87a11566) (w 0x9b46ef81ad02aa 0x16ec2dc84bf097a 0x25b42c8849f169a 0x3dcc455854f14de)) (q (w 0x210c4b089670216 0x6b415b8976835b 0x6b6544896f0036 0xbf40d68a2f12d5) (w 0x6b6544801b066e 0x12fc05e89070631 0x3dcc46181af0a9e 0xc7a483c33705fa))))) (q (q (q (q (w 0x1c444af896786ee 0x257e50383370e6e 0xebc14882bf1b9d 0x230c0d78c0d1496) (w 0x15345f380bd12be 0x279c24f8907140e 0x27c443b801b20aa 0x21de0d688e712f2)) (q (w 0xbf443b8a2f13b5 0x6e0d6801b066e 0x3fc0d6c6fb1721 0x230e1ce895890ef) (w 0x12d428a903710ed 0x247c60788bc90ef 0x21de43b801a91cf 0x241e7e28fdd15ad))) (q (q (w 0xd040e4895f837a 0x2f4820496b8036 0x1541a0896b0262 0x40fa4b5c3010036) (w 0xc044b5882d181e 0x25ae43b801b1722 0x1b7c7ed816920bd 0x724098837f0db6)) (q (w 0xd041bf8b1f120e 0x16ec05e8e0c82d3 0xe4c82f853d097e 0x127c26e8e0f11da) (w 0x20fc4a9894d132e 0x42c1ce81691216 0x21dc02a85010682 0x17fa4b5c96b0036)))) (q (q (q (w 0x22922dbc91d0b6e 0x303c41649799d4a 0x12d479c859112f2 0xbd407b84dc92f3) (w 0x2f464e830b0f3e 0x4c4452882b1166 0x25e40cc81b7035e 0x3ce42c8849f0742)) (q (w 0x12d41a0810b12d6 0x6c43b80550a02 0x25e602a8fea92d7 0x333438987151bdd) (w 0x26f44bc89e3197e 0x224709813f169a 0x2d347658ff893b7 0x276e1a089db1042))) (q (q (w 0x1f8c10b83f50c31 0x278c3478c9d0652 0x3b2c410808912f2 0x11a420183410602) (w 0x276c2c88ff90b22 0x3de44f043f5827e 0xfd4192824a92f3 0x17428080f112f2)) (q (w 0x1544b5803301f6 0x92e00d834110ee 0xfd60b98c0f1a45 0x216a125c24b2071) (w 0x724098487789ee 0xf34411496b809e 0x276e1f9840e9047 0x25424afc95f0261)))))) (q (q (q (q (q (w 0x279e27b839d1726 0x20b44f8c53d14e5 0x281e1a08fc51046 0x306c80784451bd9) (w 0x6bc73e86950d2e 0x244c452891907e6 0x29ce41b890f122a 0x39ac3a986950fe5)) (q (w 0x217445b8dbb0f2a 0x340a544c44519f2 0x25f4401821707e6 0x6c4f3834115ae) (w 0x38fc4f94b918496 0x1f0c03c87cb144e 0xe8464e89fb073e 0x6bc80783af1b96))) (q (q (w 0x26c44618fa9117a 0x21a44ca89c313aa 0x92c02e8b91123e 0x2f9e1ce89969723) (w 0x92c43b85151f52 0x154c59b4d039722 0xc2c63c80d70b7e 0x85c30a86d50bc6)) (q (w 0x32041cf875115ae 0x26244d588b7035e 0x279c4f0891910ba 0x16442c684690682) (w 0x1745c88d0313cf 0x2a525c8c24b0036 0xe7c04d8dbb167e 0x92c4578b909a07)))) (q (q (q (w 0x252c5098952915f 0x2f9c5c8c8c3073a 0xe841cf8a8897cf 0x26ac45b81af201e) (w 0x16f42228f549513 0x6bc1d08695075e 0x119c8398753073e 0x137427086cf094a)) (q (w 0x348e7098a8920e2 0x1f2c06b8ea90591 0x327403c830b0612 0x403c6e586d7073e) (w 0x32041d784dd0742 0x26c44f088bd035e 0x247c43489951386 0x3ea48028d239a46))) (q (q (w 0x373e118851517ce 0x1b3c65f8feb13ad 0x273c4ea859109ba 0x3ec0938dcf0a16) (w 0x22bc078803301fe 0x92c00d834100ba 0xdec21d8d86824f 0x52458f86db06d6)) (q (w 0x3f1456b89070656 0x22be180834112d6 0x1a543bb4dcf81c6 0x3d44227854119b6) (w 0x2d4c614870b1d6e 0x40fc709904b0742 0x26d23bbcb911186 0x136c34a83f31c2a))))) (q (q (q (q (w 0x1b4436b8d3b19b6 0x1e7c50380bd0616 0x384c1d08a891ea2 0x22f2503c10b14e6) (w 0x348c50389fd1912 0x8c408587771b9e 0xe7445789528eef 0x1ddc2c889e701c6)) (q (w 0x6c02e88770a2a 0x1b0243bc1270496 0x190c54a81b7197a 0x2d4c345869513ae) (w 0x3adc65f839f0742 0x1c2c61485510a82 0x2614457c9d90b22 0x273c4ea89b910b2))) (q (q (w 0x3afa4f3c5010a16 0x150434a8a95036e 0x3adc1cf83a10aa2 0x279442e89ab1852) (w 0x1e6476e4a07937a 0x1a5470a83090616 0x119c1f98753136a 0x138436b86cf094e)) (q (w 0x281e7098a0709ba 0x2d4c1d08f0b02e9 0x27f43858c291d6e 0x384c50388691386) (w 0x244c509891882eb 0x348c0a98175123e 0x31943e58e2a82eb 0x1f2e2ca846900f2)))) (q (q (q (w 0xaec3358f4f11f5 0xe7c5f487cb0112 0x113c2da88b7075e 0x1c2c39a8c291912) (w 0x16444f2885d1312 0x5d4234858d0b2a 0xcc07f8be70602 0x49c4f3887701e2)) (q (w 0x6c118805d0216 0x1a5469d405d8496 0x1e7422287f0824f 0xe8469d80f70d2a) (w 0x306c26d86cf094e 0x6bc2c883f309c2 0x17602e8ac68497 0x136c3698fbd0c2d))) (q (q (w 0x21de53e8aa28f97 0x6b617e81ad0035 0x6c1a08a2f0a29 0x145602e81ad05fa) (w 0x279e4168a7510b5 0x279a503ca7502e5 0x257a4f3c3412022 0x257e1a080e112d6)) (q (w 0x22a41ce8a7512a1 0x15428589e712be 0x145400d81ad200a 0xd0418d41ad80ba) (w 0x6b228ac0e505fa 0xbf400d83412042 0x87a02ecac700ba 0x9120d6c7690f72))))))) (q (q (q (q (q (q (w 0x1744c7424585aa 0x22a67628abc80bb 0x1bbc00d83410e01 0x1a6a00dc9a500ba) (w 0xf2c258405d902e 0x3fc37d801b0963 0xad40fe823892bf 0x1bec07f904e92d7)) (q (w 0xf2c5d849e78c16 0x279c4af4a898dca 0x342a4afc01b1512 0xcdc48849e78b1a) (w 0x257e4af88029723 0xe8415f84531939 0x85c764833088a7 0xeba65ec039047e))) (q (q (w 0x114c65e81330332 0x2d34838839d0036 0x42c78f84670b22 0x232c1c98120997b) (w 0x383c65e88c511ca 0x2d34838860b0216 0x119c15b839d0b22 0xdfc0904cbd9e3e)) (q (w 0x32f448589250243 0xcdc15b839d0c16 0x377c66b4cbd92be 0x31f43f687a50fbe) (w 0x80c30887530e26 0x1644120823f040a 0x14fc2a583f308ce 0x410c0938a9499af)))) (q (q (q (w 0x152c29f8cd71c62 0xe841cf8d3508a6 0x41c426c8e13093e 0x3c7c2338591169a) (w 0x114e0858aaf024f 0x242c492837f1aa1 0xadc65e86db08a6 0xcdc0859071073a)) (q (w 0x2282229c95f0b22 0x5ec53a830120ca 0x136425a860b07ea 0xcdc08584530b22) (w 0x164424f856712be 0x11c4274417b92be 0x8b4370872d010a 0x1c8c1be805a845b))) (q (q (w 0x159e15f877088a7 0x4820bdc17b158d 0x4440186fb0c16 0x49c15b817b023e) (w 0xcdc0bd8acb0216 0xcdc8208aaf1722 0x47e563817b017a 0x3522090cfa910b5)) (q (w 0x12b42278541183e 0x23c43858c290e6a 0x241447c883311ee 0x206a0bdc3a1073e) (w 0x2f34601881b8332 0x5ec4afc2b503fa 0x15046a4417b8df6 0x30a439a8591089e))))) (q (q (q (q (w 0x20cc47b88fb0e16 0x384c1d0839f120a 0x2f3440d82409597 0x2b2a40dc2b503fa) (w 0x16a0bdc81b02f6 0xc0437d8331045a 0x2164502422d86f6 0x443b0903a940b)) (q (w 0x1342601c37b1723 0x281460186dd20b6 0x6c085817b045a 0x5ee0a983010c16) (w 0x3ec2116c11f0242 0x3c841ff84d307ce 0x23c40d78a81095a 0x228c47c883311ee))) (q (q (w 0x307e30586fb08a6 0x23dc478859120cd 0x32f683588a31066 0x27c466bcf991169) (w 0x41bc2c8845320be 0xdf408f83370c16 0x47c0858c1f197a 0x114e116801b1036)) (q (w 0x39ac2228873166d 0x20b40d78c891902 0x11ac36a83090406 0xcc410b86190c2e) (w 0x12b41f884e90b12 0x27c637d8dd91502 0x27c445b85911a91 0x1cd4614844f0a82)))) (q (q (q (w 0x20ac45988c10e16 0xe7c1d08a83115a 0x6c40d822d08a6 0x3b8a116c301023e) (w 0xc3c17982f50052 0xad40fe8a490482 0x114c6018aca88a7 0x182c0858e13140a)) (q (w 0xdec81d49f182a6 0x4844f84acb91f6 0x300e180901c93e3 0x3fa426e4c1f8066) (w 0x20ac45b85911a17 0x27c460f8a83115a 0x8b407880ff0642 0x3272116c11f0216))) (q (q (w 0x185c01783c31dfe 0x336c5de82bf0466 0xc2c36886d505ea 0x2f44168233861e) (w 0x47c11683219e56 0x27c604d85bc845b 0x1a5454a81b7075e 0x15041cf8eb70742)) (q (w 0x307e2c88c290aa2 0x340a116c22d155d 0xe842de84451416 0x340e0d78591075e) (w 0x8b619b822d1221 0x320c60083930e89 0x63c0994c018af2 0x134c297841508e2)))))) (q (q (q (q (q (w 0x12b41ff84e909a2 0x254a20ac6fb1502 0x253441f89471a06 0x1054641c82d073a) (w 0x6c40d8f9b1802 0x4114116811f0c16 0x251c229481b845a 0x42c0a98c01073a)) (q (w 0x3fc8228f9b1906 0x8b408f801b1036 0x105630584149037 0x20fc4a38c1f12a5) (w 0x412c3858cdb073a 0x300407f84149803 0x47c40d801b1f36 0x8b419b903f045a))) (q (q (w 0x40fc05e8ca2823f 0x47e19b822d023e 0x2b1a116c44d1cb9 0x164426e411f823e) (w 0x42c0938802882b 0x30061808b9d1037 0x234c09b90331fd9 0x3c7c5a683f301e2)) (q (w 0x236c1bf8b390b22 0x2e743918c011142 0x2844104c018602 0xc0409b81352066) (w 0x6c08f8c008143 0x26146814c0190b6 0x303c79c89b910b2 0x3004641c153060a)))) (q (q (q (w 0x300608f8301173a 0x1bec69ac0ff2011 0x30066008e9c9a93 0xdfc01881bd0141) (w 0x3c44528137026a 0x24642c88b4d14ea 0x245c1808b9d0e46 0x41120dec3011ea6)) (q (w 0x3dcc18c838f202a 0x30040de903f05fa 0x23920dec11f0036 0x49e15b902b024e) (w 0x320c0938a0511b1 0x27fc49241278c16 0x281a4ffc8371232 0x2e7481585911d42))) (q (q (w 0x2e7408589ff0602 0x22bc4e74a058602 0x22be4dc8859130a 0x49c1808b9d140a) (w 0x28160858301173a 0x28147cd82b72095 0x3ffa0dec11f037a 0x206c5574a058df6)) (q (w 0x29f408f8a051222 0x320c79588b49037 0x300480f89169803 0x47c50281bd1036) (w 0x40ac2c88a069037 0x22bc08589ff01c2 0x47c0858a05024e 0x3522093c81b037a))))) (q (q (q (q (w 0x49c74e41bd8036 0x2b9c0788326824f 0x3fa465e84dd06fa 0x384c391810b08a6) (w 0x2e74837859120e2 0x340a193c3011ea6 0xc9c229c1af19f2 0x41bc2c890711c26)) (q (w 0xc9e1808f53173a 0x2454452824b1435 0x41c41cf83a1064e 0x3ea48378e130b22) (w 0x2e7409384b50216 0x92e08f83011ea6 0x2aba193cd031141 0xcc7e7424b8496))) (q (q (w 0x279448c817b1852 0x342a40dc4b50036 0x12d4085817b01e2 0x16448388e1302a6) (w 0x5ee1808b9d1036 0x22be4928915183d 0x206c2c8907102f6 0x5ee1808b9d1c26)) (q (w 0x206e46088b3183d 0x164483888af1506 0x5ec457ce1320de 0x22da0bdc301173a) (w 0x24124ffc9e51912 0x206c0d78a4b179a 0x384c4ff859120e2 0x5ec18c8ea106ea)))) (q (q (q (w 0x307a0bdc301173a 0x239441788cf11aa 0x92c0bd88db1037 0x47c1808b9d024e) (w 0x92e2ee8c8482f7 0x1c8c18086fb1f4d 0xc8619088a4940f 0x12d419082331221)) (q (w 0x2f409380e501c6 0x20bc193423382f6 0x200c11988d5119e 0x5ec071811f140e) (w 0x22bc40d4233824e 0x47c1198a0513fe 0x49c0bd80e301ca 0x282c54a411f9d3a))) (q (q (w 0x47c5634127888a 0x39147cb83ae823f 0x32046df417b873e 0x263a0bdc17b0467) (w 0x3fc258411f823e 0xc043918b390df6 0x216a190c80306fe 0xadc614853d1646)) (q (w 0x2b2a193c01b0022 0x14f42a0844f024a 0x2d4c61483a1073e 0x40ac4f286f9139e) (w 0x27844de885d1312 0x47c00d8321064e 0xc8629e8b22824b 0xd9a193cab7208d)))))))) (q (q (q (q (q (q (q (w 0x3fc1808aa1169e 0x22be66b84d09037 0xc9a503c4b5095a 0x1c8c503837d1036) (w 0x22d41908c289037 0x228c40d81731182 0x22dc37c80ff12be 0x6c09288bd114a)) (q (w 0x216a092c301023e 0x164481e80f1169a 0xc8608f8fa90d0e 0x3fa431589cb09b9) (w 0x2d4c75b83a11037 0x33044fe89cb8e16 0x164483889c3123e 0x3ada503c4d91c26))) (q (q (w 0x1c2c15b8b531036 0x1644838890511ee 0x36d240dc4d91c26 0x257e4af8a4901e2) (w 0x164408583a11036 0x26e43b689d89037 0x41c408589492072 0x2e4426c8e130b22)) (q (w 0xc0440d837b0df2 0x24440858a070df2 0x49408f801b0642 0x1db625a88ae8643) (w 0x206e1be872306cd 0x206c0a7808118e5 0x1be4180876d095e 0x1f923b6c8a30e46)))) (q (q (q (w 0x1db445a83270806 0x22f426c872306fa 0x2302193c8a3114a 0x257c19381731396) (w 0x22f445288b30df2 0x16448388e130642 0x6c085812509b2 0x5ea092c301023e)) (q (w 0x5ce43489951386 0x26e442c898502f5 0xc042568a6c8643 0x26240bd43278df2) (w 0xc8419389bd10ba 0x16da0b9cc0f02e6 0x12f45db83cf07aa 0x13a4550849d1226))) (q (q (w 0x6bc53a854f0b12 0xc9c8068916864f 0x247c48c86f901fe 0x2492274c1af02e6) (w 0x3f8a2dbca831912 0x2f345d188e906fa 0x384c67c853d02f6 0x13642c885bb20e2)) (q (w 0x6c2db872309d2 0x28ac08f8125035e 0x3d42092ce9d0602 0x254c3c88b4d0f42) (w 0xe7409f894d132e 0x3e6c1d0839f1c22 0x127c593888689d3 0x4960928aae8edb))))) (q (q (q (q (w 0x6c1bf8b390961 0x1c8c18080ff0df6 0xe846f9830e8963 0x22cc1cf8e110616) (w 0x1e8626c81731056 0x239c3d083271149 0x47c00d89c70962 0x3fc37d8125017a)) (q (w 0x49405e904110b6 0x6c37d80ff2016 0x127c74c84be864f 0x200c1bf8723017a) (w 0x37946d544b190b6 0x22fc7b683a11c22 0x2294817902d161e 0x2b2453a844b079e))) (q (q (w 0x41c47098cb9093e 0x22d23d0cf390b22 0x12c43d089170642 0x49405e811f0216) (w 0x5cc45b44b1864e 0x6bc67c817a82e7 0x16448388e131ebe 0x12c448880e302e6)) (q (w 0x5ce1938125023e 0x251c071817b1059 0x28d4274894d107e 0x49405e810b207e) (w 0x27520b9c173064e 0x40e442d43279982 0x5cc2db8f5f0963 0x16444f04173824a)))) (q (q (q (w 0x22f44ea8a0514ea 0x34d2274c3372046 0x3c45e245b78df2 0x200c80b8591073a) (w 0x13a419b88c30b6e 0x16dc646825489d3 0x39427483270df2 0x5cc17e833701c2)) (q (w 0x2abc092811f0036 0x49629c84b2823f 0x137208fc11f158d 0x47c4c74173830a) (w 0x23d47628902823f 0x3fc46b425591f6 0x12ce24a841e864f 0x22ea274c37d11d1))) (q (q (w 0x1f2a29cc9f71912 0x92c47d45b79ece 0x279446d89e113be 0xca410b8bd88f43) (w 0x24023e5c2fd0dde 0xe744ad425584aa 0x206e1f985b68fcb 0x27cc4d788af8b22)) (q (w 0x414c47648c393be 0x16441ce894d107e 0x239e02a8ada91af 0x247a4a4c3411a91) (w 0x6f24afc59114e6 0x340c4ef41bd8682 0x270443289911176 0x300c74e499793e6)))))) (q (q (q (q (q (w 0x272e08f83411f8a 0x239a0dec1bd023d 0x11d420f4a059f8a 0x40cc7fd4a078b7a) (w 0x1b6c36f8b390272 0x13841f989a89417 0x5a408f4a1b969a 0x5bc0b6874482d3)) (q (w 0x286c07881370272 0xd0400d88030b22 0x5be37d86db023e 0x3c440185911435) (w 0xdfc59c88210fd2 0x1bec36d86df0682 0x252a3f4c04f0062 0x3fe41ce895120ae))) (q (q (w 0x1bec08f816f0fd2 0x256429e8b1a82df 0x26c41ce85910eda 0x1b6c0b789d513c2) (w 0x2fe23b6c9cb0df6 0x1b743b687e981c6 0x2b6a3b6c01b1396 0x47c02a81690066)) (q (w 0x383c6ce4a1b8036 0x25444ab894d169a 0x1644838810b1436 0x1fa437d8803073a) (w 0x3ff250dc01b0dba 0x1db402a8a1b1072 0x1bec200811f0036 0x1bec401476d9396)))) (q (q (q (w 0x28401881369437 0x3c41bf8b1f017a 0xf544bc89591592 0x27544f089b1073a) (w 0xd0436d801b02de 0x275a050c6fb023e 0x13743678cbf048a 0x3c40198325169a)) (q (w 0xd041bf81691672 0x47c02a86db0dbe 0x2f45dd41698b22 0x417c078853d026e) (w 0x254446b8b4d0726 0x286c2c8839d02d2 0x1541a0801b0216 0x282a0b7c11f0142))) (q (q (w 0x2564078837f10d6 0x5bc4ea839d12f2 0x28402a83410036 0x40fa0b7c6fb023e) (w 0x5bc48f891902d2 0x1fa43b680a10df6 0x2864e586dd0036 0x41cc2db4169a0a2)) (q (w 0x1644838845302df 0x1bec70983411436 0x32041d08b86848b 0x22f42c8900f1a46) (w 0x21a44e189e11362 0x1bec118810b048a 0x9144af8918848b 0x2aac4cb42458df6))))) (q (q (q (q (w 0x6c0b4824500aa 0x272c37d8401023e 0x286c4e541698142 0x119c681882c848b) (w 0x164483883410b6e 0x34ec3468e3e864b 0x1e2c6dd87c30f8e 0x26c1cf8127193a)) (q (w 0x16f422283a1075e 0xc944e188bd035e 0x49e2c88e1320e2 0x257c0d78055140d) (w 0x9142c88127114a 0x1bec200811f0036 0x2860b480a11396 0x49e37c83411a69))) (q (q (w 0x28608f8ef90141 0x31243678f8b09b9 0x164408f8341044e 0xe74769895282d3) (w 0x91611386f90682 0x3762050c0a1158d 0x1b947f74325898e 0x114e07183410656)) (q (w 0x208476588e717cd 0x38c1a0813b0392 0x131e22980fb01e2 0x1544108ecb17cd) (w 0x3c407d84c7009e 0x6c7e284b108a6 0x2840de811f0682 0x12c605084b088a7)))) (q (q (q (w 0xd0409b80330791 0x131e36e80e309a6 0x134c26380310791 0x114c36e84b101c6) (w 0x245a071c11f0036 0x3a32192c3f5064a 0x3f14195853d0dba 0x66418582ef0b76)) (q (w 0xd0409b8139017a 0x22435a8bc288a7 0x77c1d785bd088a 0x34ec05e813b0332) (w 0x1b5c36784670616 0x348c26e84e10806 0x8c422980f101f6 0xe7c1d083250682))) (q (q (w 0x27fc2c88c6f20e2 0x1ddc078817488a7 0x27fc2c8845300aa 0xc941fa82310216) (w 0x47c00d81bd01c6 0x5a412240a18142 0x47c00d80a1024e 0x206c47389648143)) (q (w 0x263c0508ac681c7 0x49e7b884dc8143 0x200c4be88a90d0d 0xbf41a08a3282d3) (w 0x22dc6628ba882eb 0xd044e789ab02ea 0x3c4772417585fa 0x6f61ea8b4d1592))))))) (q (q (q (q (q (q (w 0xd0416a80fb0655 0x5a41a082fd049e 0xffc1938fc50142 0x263c00d811f0682) (w 0x5d41f589de82d3 0xd0440d41758df6 0x3a840b742458b22 0x26a41ce8a751296)) (q (w 0x9140b7c59105fa 0x6f44d842458682 0xfac12289f313aa 0x263c1a081750b22) (w 0x6c08f80a102d2 0x18543668cbe82d3 0x47c1a08a0482eb 0x28bc57f81690036))) (q (q (w 0x28417e811f0682 0x6f602a83ea82d3 0x16441a0881b12f9 0x91602a88030d0e) (w 0x27a41f983d5081d 0x27ac4e889ad13ba 0xe40de8245064b 0x5a402a83ff064e)) (q (w 0x91600d811f0682 0x2f40708ba9116d 0xc9e4e789ab0636 0x1a1c2c8881b02dd) (w 0xd0446182fd064e 0x15401c81bd064a 0x5a405082450df6 0x1be4335416f823e)))) (q (q (q (w 0xc40278a2f02de 0xbf408f834102d2 0x164407140a18142 0x25bc422894912da) (w 0x47c1a080a112e6 0x269408f8ef90036 0x2861cc8d4a8037 0x3742071c20b061d)) (q (w 0x1e5a08fc2f305ea 0xc3c77082f305ea 0x5be1ce892882d3 0x1aa20dec3dd0bf1) (w 0x25c4f8401b8036 0xc9634089a2848b 0x6e2193c2ff14d9 0x113c2fe43f58132))) (q (q (w 0x2a8a229c3db110e 0x3e241fb44b18e46 0x1a060708966898f 0x29ea35ac1a31e99) (w 0x344c025476d85fe 0x81c0de4777847e 0x1e5e7788742837b 0x5ba3e3c3fd0c49)) (q (w 0xe4c58647e98eda 0x230e0648c549153 0x18020bac68f02e9 0x1e8c49f465b8cb6) (w 0x252667887fc91af 0x257e4cf870b19b1 0x39a24b3cadf12e5 0x7dc184496f8b22))))) (q (q (q (q (w 0x3240f349739326 0xe440708a4e83cf 0x265e04d85be92f3 0x20b24e5c0c90615) (w 0x11f4620497992f2 0x38441649f18caa 0x1dc472387c293ff 0x12bc2b44a058f1a)) (q (w 0x15a61be8744895f 0x159a503c0ef0269 0x3a1a2b3c3af0466 0x3eac4134a0b81c2) (w 0x222250dc02b10b2 0xf141e08985171e 0x28be0fd8ce29457 0x38c2519c01b15c1))) (q (q (w 0x1e74026806f19d6 0x2e3c1ee87690ef6 0x1b5c17982f51f2a 0x16f478f8c9e949f) (w 0x1f6c1f0840b080e 0x643b487650f3a 0x1b5c17982f5171e 0x2f7406a8ae094db)) (q (w 0x29b2539c85b0036 0x3eac1d78237149e 0x6d45f78c4d16fa 0x29b62a58a33149f) (w 0x29d604980171c09 0x28ac5398a6d10b5 0x418250dc01b1436 0x24c64e4a6d8a7a)))) (q (q (q (w 0x29b464983af0232 0x1b5c5c780251326 0x2554185830f17ba 0x21844e880d51422) (w 0x286c44b89bf131a 0xbd44e549558036 0x286e15b889e9397 0x21cc527854b17b9)) (q (w 0x286c76d80d5133e 0x293e6a18c9c9437 0x1fb43d98e290426 0x942f989930eca) (w 0x155c1878b8f16a6 0x1b5c17982f50a8a 0x27bc06a830b15a6 0x225c4df898d10c2))) (q (q (w 0x216c4aa801b1436 0x15ec3418746912f 0x286e1ed84c492ab 0x98c7ed814b1f59) (w 0x1c8c4aa86ef0602 0x98e47986a90297 0x25566268f1116f9 0x308418585451a3d)) (q (w 0xf601e811894db 0x293a539ce2914d9 0x38a479f4a4f9c12 0x2a86019805a9507) (w 0x264a44bc897158d 0x1e043fd4ab787ba 0x102c243804d1597 0x16fc08c80951656)))))) (q (q (q (q (q (w 0xa5c30a4adb898a 0xbf419c8a7a961b 0x1bec1934b0f9546 0x127424f88951637) (w 0x29ea44ac0bd097e 0x244253dc2fd066a 0x6456d4b1f912e 0x295256dcac30232)) (q (w 0x3e408b8113002a 0x16442418c9d0f3e 0x16ec2df8f17176e 0x2c8e1d081b5073e) (w 0x3072593ca3b11f5 0x11c2434b39856a 0x2d3e3ca87fb142e 0x2c8e0da8ba31645))) (q (q (w 0x12f436b86d303dd 0x8d4213844304ba 0x387c5918a17169e 0x3e45d68117075e) (w 0x1e43c6879f0f8a 0xe7c1d0839d193a 0x16fc67c8f171a66 0x9760da85bb0b22)) (q (w 0x16fc12e809b075d 0xcd457e425d836a 0x342412e442785fa 0x1d1212eca33036a) (w 0x97429e84b18962 0x8840f7425d873a 0x12f4110c6130dae 0x121c023840b0812)))) (q (q (q (w 0x95c2f3827b0c92 0x2c8e6998c6500c6 0x2a8c39182ff06c9 0x1124223827b04a2) (w 0x1d442df839d1646 0x1e0c3ca87fb0f76 0x34c06781170f16 0x1e7c07c8bad1c3e)) (q (w 0x3c5c2dd8591193a 0xe841cf878d1a66 0x882591c1b519f2 0x102425e82570bce) (w 0xad452a840b18f2 0x45c0698e1f1646 0x1e7c3dd80f9175a 0xe7c1d08c9d0f1a))) (q (q (w 0x16fc67c8f171a66 0x6d42dd87510b22 0x190c8188aa28443 0x1fc470f825704f6) (w 0x46408b80f90f3a 0x11ec15d8095011e 0x16ec2df85910442 0x34cc78b8cf913ce)) (q (w 0x6d468483a1073a 0x25612e8a33163e 0xd943a382511ef5 0x886551872305fe) (w 0x14f41ce80d300c6 0xe841cf878b0f06 0x9ee0098dc484af 0xe7412b81190442))))) (q (q (q (q (w 0x153c29e839f0742 0x95e0da8cf90a96 0x3c22204c6fb0661 0x22c110447b873a) (w 0x95c23d80bd0232 0x88629e839d036a 0x1d1c128864304fd 0x95e39182ff06ca)) (q (w 0x232c17e83350631 0x34c031825702de 0x2a8a13fc39d017a 0x9fc08c827b04ae) (w 0xaec15a878b0f06 0xe740da8cf90442 0x153c29e839f0742 0x342412e80950a96))) (q (q (w 0x25651981b5163e 0x1aa2110c8d711d5 0x89c34342579916 0x2c7c74f809484bb) (w 0x332c5f14095931e 0x9fe16d86ca84f7 0xc7a23dc4f90639 0x25481c45e789f2)) (q (w 0xf6069803c812b 0x25246bcd8511e5 0x2563a583ab096a 0x2faa4f3c02b1e09) (w 0xcd43544a3385fe 0x1db40084a55955e 0x2252591c39d1546 0xde4391831d1d32)))) (q (q (q (w 0xeac00d889f1106 0x8dc1d7489585fe 0x23025a7c1b50232 0x2d3c05e80cf14a6) (w 0x2f45a74a5385fe 0xbfc5298379063a 0x1d2c04a82b7112a 0x250c19a88e4812b)) (q (w 0x2c8c04a8a54863b 0x2561ce8aa3056e 0x2c7a44ac7df1a5d 0x2543a583ab096a) (w 0x6c43c64095931e 0x22141ba887e94a7 0x5bc3b68942963f 0x14ac25181469647))) (q (q (w 0x2d3e37c8bbe8a57 0x206c1f987510c31 0xfcc3a88db8970f 0x178c54a4b919036) (w 0x1ae430984470902 0xfcc3478df10d76 0xc6c27c80ea8903 0x3e1227cc2fd096a)) (q (w 0xf1c3094ba9893e 0x27fc18d4bad8786 0x74627e81d0977f 0x13f45d88fc50799) (w 0x15641ed84bc9787 0x2f0e1e58bc2978b 0x3fb25f3c8110d0d 0x295c09a813b01f6))))))))) (q (q (q (q (q (q (q (q (w 0x8a40bb4bf98a22 0x2d2c2cc42299832 0x300615e8da88b33 0x130a601c401154d) (w 0x282c4534c199cde 0x1c2c7538a5911d6 0x2c0658083ee983f 0x228a620c4bb061d)) (q (w 0x31261808d831d2e 0x231262ac24b13e9 0xe745518d831d4e 0xa4016823e98f3) (w 0x10402381409907 0x313468d8b7c8283 0x944c94c8d9a86 0x32f61a28880993f))) (q (q (w 0x33061e08ed91321 0x502662c6010ff9 0x2cae01481111656 0x332e7518ebb0ff9) (w 0x17d266bc3391221 0x8a2671c3c1078e 0x332c55e422986f6 0x334464b4ccb8022)) (q (w 0x33ae0cf8d04992f 0x242428983510e0d 0x32f43804d039106 0x25468186ef1452) (w 0x28ee51d88ea9453 0x28e287846f0145 0xbec0f281eb0479 0x32f66a1839f0f1a)))) (q (q (q (w 0x2d4a5cac6ef1729 0xf3c681c5ff0c86 0x30f42ab86029a0b 0x2e5457046039dea) (w 0x166426d4d0b812a 0x20ec496859987e6 0xf5424f839f127a 0xf546fb865d0c96)) (q (w 0x28ec68286029a27 0x24ec499883b125a 0x342c49b87c71a26 0x22345ca89308c07) (w 0x25462780950c06 0x3232301cc991996 0x1c2c66d80d51952 0x2df23e3c305129e))) (q (q (w 0x1f1c301494f840a 0xa8468846039932 0x105c20f812d07de 0x11bc248850f17ca) (w 0x12d41d58ca506ae 0x2542878be5060a 0x5bc1bd89828543 0x10dc042819305d6)) (q (w 0x176429785850b5e 0x19d409680511a22 0x28c23786ef083e 0x1d2c1d58b9909fe) (w 0xa84248850f17ca 0x25466584b50c06 0x4b60088aaf1932 0x229a150c57520c1))))) (q (q (q (q (w 0xe7455182a102f6 0x254499883b125a 0x15d41c9874885d7 0x2b845ca82ea886f) (w 0xbae04a812d1452 0xde417f82a11661 0x1616778874889ff 0x15d41c9839d0961)) (q (w 0x36646748fb1104a 0x228a301c4b51f42 0xc9467488bf1f76 0x180e3018e9d0542) (w 0x180c33aca270ff9 0x2540968c991afa 0x1212096c97d05d6 0x1aa2175c04b1596))) (q (q (w 0x2540968b990dde 0x33ac7c7412d955e 0x294a301c9931c0a 0x143c53c47c7833e) (w 0x2bb41bd88fa9453 0x2c643544a3b916e 0x5ba096c12d14a7 0x1b6c5804acb86f2)) (q (w 0x143c2488b99082e 0x2e5633d89a29663 0x32662ab865d0e65 0x1aec1d083f5075d) (w 0x320c66d839f14b2 0x1c2c04a85b10582 0xcdc63c4ca58d1e 0x3294463887d05fa)))) (q (q (q (w 0x28cc3f24c798d52 0x24fc19b8a59117e 0x1c2c63c8921113a 0x279427e85d88fcb) (w 0x2a5465f85970b12 0x6ac0cc839f1b76 0x23045e686490336 0x111c6c18681120a)) (q (w 0x1aec35c895d08ea 0x250c17e8337073a 0x227c49282c10d1e 0x21cc4cf89c91406) (w 0x165e04a87e511ca 0x191c6a18e1d1851 0xe845d68d370d72 0xb046418cdb073e))) (q (q (w 0x2af4557868f0e16 0x1ec47b28cb48d03 0xe840a08cd11a86 0x1aec2238cbf073e) (w 0x50634782c10d72 0x1fc410e87c7075d 0x1b3438987150c2a 0x1aec35c84470282)) (q (w 0x272450182c10d1e 0x1a044728873133e 0x165e04a85b10b2e 0x8a2340c12d1339) (w 0x23fc19b895701c2 0x24744f988991176 0x24ec29e839d0332 0x1cd461483af0ca2)))))) (q (q (q (q (q (w 0x165c52c8ea70e16 0x11ea114c2c10e16 0x11ee17e887b163e 0x852095c0290255) (w 0x1ee43da87f1000a 0x8fc1208cd10446 0x30a46f485450256 0x3a9c52c82c1075e)) (q (w 0xe841cf870b1a6e 0x8a466d85eb0b62 0x2abc3858597012a 0x2f46038910842b) (w 0x151469580711a52 0x37a46a181990a7a 0x42c25a8ba31852 0xe7c3858d371d4e))) (q (q (w 0x32bc08b40718742 0x1a0466d80708453 0x2af455782150e16 0x1d446c08c7080e3) (w 0x8fc5a68c370122 0x3c407f821713ca 0x1be41958329075e 0x25744a182ff066e)) (q (w 0x21cc1ce839f0742 0x221a048c2c113fa 0x24444f42158a7a 0x239450189250b2e) (w 0x2cac11f409180e2 0x1a0668e86bd0446 0x31c435d8c3719b9 0x11c595810f136a)))) (q (q (q (w 0xebc64e87bb192e 0x21cc04a85b11a86 0xe7c16089fd1392 0x239450180910742) (w 0x2622038c59700e2 0x138c4bd86e116b6 0x251c07b8413101a 0x24b44ca88ad11e2)) (q (w 0x2c1e0884b1112 0x1fc43b983c3078a 0x1d4464b87b90f7a 0x6e435d80890d1e) (w 0x151411f802d07ea 0xebc52c8c290256 0x336c32386570cb2 0x1c2c04a85b116a6))) (q (q (w 0xb041d0839f073a 0x350c2a28d2a8017 0x336c323865715a6 0x1c2c00580d516a6) (w 0x1aea005c3a1073e 0xebc52c809187ea 0x1c2c04a85b10d1e 0x2af40058aae89c7)) (q (w 0x1b3c13d400b80e2 0x42038c7130e2a 0x11ec440400b8016 0x11ee37c868684f7) (w 0x9ec1a08fc50cd6 0x138c1d781b90112 0x1c2c66d80950b62 0x22220dcc3011d4e))))) (q (q (q (q (w 0x3574694890f1ec6 0x307a13dc2c51bd6 0x165e4418909069a 0x3a9c66d827b0371) (w 0x2a8c6f4870b1a6e 0x179a0dccc290a8a 0x9ee440887b066a 0x9ec1a08a711221)) (q (w 0x4fc5c9883e8bcf 0x2c7c4404647904e 0x165c32381b88caf 0xe741cf83a10cee) (w 0x1be419441b98016 0x34a46f58d408b2f 0x19ae6f4883311e2 0x15143358a551b09))) (q (q (w 0xe841cf82311852 0x1c2c69b8ea719b6 0x6e600581b91222 0x2a8a335c0f1186d) (w 0x13020dcc39d0372 0xbd430a821f1966 0xc2c18786d505e6 0xbcc3014773893e)) (q (w 0x4fc6f584e28c07 0x1fc4404859b09b2 0x1a3c5d68cdb197e 0x1c2c69b80950b62) (w 0x138e61485451bd2 0x27823dacb651135 0x1ed41a08b93169e 0x1aec3458751169a)))) (q (q (q (w 0x1e941d780991ea2 0x34dc3f98deb1bde 0xc0461485451bd2 0xe842718cdb0c8e) (w 0x1e96385839d073e 0x1ed64448e4b1329 0xe8427183010f4a 0x3be44ac47a5873e)) (q (w 0xe7c1ce84e30f4a 0x2c0dc86a90742 0x37a40128a6c8017 0x2df46548a2b0982) (w 0x2b4c36b855719b6 0x2c08580d50616 0x2af40dc870b096a 0x18ac4938b4c8017))) (q (q (w 0x2441d741b98ea2 0x1dac2f286d88123 0x2441628c9d1326 0x1dcc06e80c901b6) (w 0xe841cf80950b62 0x49a271c68f093e 0x1b343a786151f1a 0x2c00845e58d1e)) (q (w 0x8561e782148017 0x1d3e0d380cf0225 0x1b5c30180250981 0x180e06a830b16fa) (w 0x1e963e18c9f0615 0x174a3f2c53d0fcd 0x53c4108b790a6e 0x2b9c1b38a571cb2))))))) (q (q (q (q (q (q (w 0x154180872306fa 0x226e0d583ae8ba7 0x4044104927858a 0x192435c41018066) (w 0x112c2a38de5152a 0x12a324c49f1776 0x221c61b8cd1080e 0x31c0ac8ddf0ed6)) (q (w 0x29f4488499581b2 0x2652519c00b15c2 0x371a4cac79f0efa 0x20fc4a3894d0c92) (w 0x19244ca83ae8c93 0x25341d0839f193a 0x254c160883f128e 0x221417e8337173a))) (q (q (w 0x2f346e34649873a 0xbf419b86490356 0x28cc46588851216 0x2202324c39d0016) (w 0xd043b6499594f6 0x57400f80649467 0x7e24f8ac90896 0x377c5fc8b911225)) (q (w 0xd9c09e801f017a 0xaf4474837d15ce 0xc043918095075e 0x1e1464e879f1f8a) (w 0xe841cf89150f1a 0x111c242401f906e 0x1a3c24086b90d76 0x7a240c78b0fea)))) (q (q (q (w 0x2542d88481075a 0x20dc48783a1073e 0x246448f8927122a 0xd045c98b4f1466) (w 0x120200fc301132a 0x256415e83af0356 0x2f0c5a788ed12a6 0x20fc1a0842705fa)) (q (w 0x22144a6890b128e 0x2542d88649003e 0xe841cf839d0016 0xc2c3d28b44803f) (w 0x3274413888901b6 0x12064938827111e 0x23c469387e50985 0xf04211842b085a))) (q (q (w 0x36c0bd81fd040a 0x1f94462442b8e46 0x1e9410488df0986 0x10ac4678c13140a) (w 0x1c8c1d0839f193a 0xbd417986d7061e 0x8fa215c0db0616 0xa4016882f0582)) (q (w 0x1924493842a8c93 0x2c18586d119b6 0x185c3da47e581b6 0xb8c4f04a558786) (w 0x1b5452a87a51592 0x1eec10f80db0616 0xbcc118839f193a 0x36c18586d119b6))))) (q (q (q (q (w 0x249c2408341169e 0xc043f28b930c8e 0x2a8c00f8481073a 0x1f9c475401f873a) (w 0x264c26182090a7a 0x28143d287c31276 0x24cc1d0839f193a 0x24a4391883b125a)) (q (w 0x36c18586d7073a 0x7e00f86a885c7 0x190c1d783f50d79 0xde42ba82c10e8e) (w 0x2204447887b10fa 0x1af2240c7230b62 0xdfc39183f517fa 0xebc2ba8915114a))) (q (q (w 0x120453e8f29114a 0xe7c00580950b62 0xc2a240c01f0742 0x108c33447e585ea) (w 0x80c3dc87690fba 0x904347868d0446 0x1af46688c05047e 0x3ecc1fa812b0d76)) (q (w 0x2abc160860f075e 0x12044e5872f0b62 0x7c32483a1073e 0x228a11fc0950016) (w 0x23ca211c8bb19e2 0x15d441644819292 0xe7411f8aa28cd3 0x22941bf85e6847f)))) (q (q (q (w 0x2422f3c9951466 0x228c45e82bd0d1e 0x2461be837f1166 0x190c45e85750e8d) (w 0xfd435d86bd0d1e 0x2d3c391860f075e 0xc042d88ae10682 0x138e2f284e287eb)) (q (w 0x22b445988bd116e 0x3a4c47884e28bcb 0x138e15e83ab1d2a 0x1a1c3fe8dd512f9) (w 0x19c05588030926 0x1c8c678880d009e 0x23dc271480d839a 0xaf433485e5101a))) (q (q (w 0x2d3c04883f50552 0x2b841a08b931f8a 0xe841cf80950b62 0x191c2f383010462) (w 0x2d3c3434091873a 0x2a271c34107eb 0x3a7411f801f0122 0x109c43f401f8d52)) (q (w 0xde427440919102 0x130e36984c2847f 0x11ba151c2a30455 0x19ec00844e989f6) (w 0x17963918f9289f7 0x2fc22f3c3010d51 0xe0460446478692 0x23de37a8d7e901b)))))) (q (q (q (q (q (w 0x3fd2493c6f51fc1 0x15b44c749498dd2 0x278627e8aac932b 0x3f22519c56b1e39) (w 0xcf47ff4a558dea 0x298e36f8a6294af 0x12ca536c7231fb5 0xbc63844b380a6)) (q (w 0x29f61a08ff294e3 0x357a0a5c37f0295 0xdfc1314aad878e 0x1fbe7e287ee84c7) (w 0x1e92569c50b11cd 0x13d453047a58782 0x1c6385807094c3 0x29f252bc6fb14ad))) (q (q (w 0x3747964a7d8dea 0x2a0e1568a82963f 0x2cae19b82fd15f9 0x2d6e1bf837d1145) (w 0x2d961ed86531831 0x106200fc6af003d 0x1abc0054b919fda 0x36ec5128d189787)) (q (w 0x1ae435d8141088e 0x2f0c397868f175a 0xe8404a85b105fa 0xb0400f860f073e) (w 0x112c44a8c9c8283 0x130668b8d190982 0x8c432481410d0d 0xe745518bc306f2)))) (q (q (q (w 0x22563d8801e8283 0x31d464b87bb19d5 0x19a45fe868097e3 0xe842d8801f075e) (w 0x2f0c1bc8723073e 0xb043078c9d0f76 0xc9c24e84c08d03 0x2fc402380410d02)) (q (w 0xde4324860f112a 0x8c45e1810b0756 0x4b417e801f0582 0x1be4305839f012a) (w 0x5061ce8aa30282 0x12760a0812d1281 0x127437e835b0fd1 0x42c1d582310282))) (q (q (w 0x2c3a0a0cbc3003e 0xcd4599435b873a 0x2abc79d86a8893b 0x2f0c0a0837905fe) (w 0xcd437c8eaa8283 0x183e19a8b4e8983 0xf041e385f91321 0x5060a08e9c8d03)) (q (w 0x51a3f4c12d1245 0x5740b288958a8e 0x25543d48c9d00be 0xe844e580cf034e) (w 0x5060a0891080bf 0x279a3d4c6d119b5 0x180a0c0c181016a 0x12d45158c4d0f52))))) (q (q (q (q (w 0x7c06a8ca90216 0x1be41138330803f 0xe7c00f81408c07 0xdd47ae401f8742) (w 0x248e32e85f48283 0x185a40fc7bf103d 0x9024a0c02f005a 0x19dc00849e78256)) (q (w 0x2c3c17e8bbe961f 0x39c4c044f989f2 0x2c3e02a8d969303 0x306c34a8bf51bdd) (w 0x30a2599c3f31cfa 0xf32599cb330aa2 0x2a861bd86e11542 0xeac6e985130035))) (q (q (w 0x144e57086a90e96 0x15b45cc86dd1411 0x144e289899c9413 0x184a21bc67b086d) (w 0xfcc5d48bbf8ea2 0x1d4430d8ad69787 0xfcc61b8ba901e2 0x2e4c5a78c028c37)) (q (w 0x2fc6288834100aa 0xe840bd89e7075d 0xafc44d49e7873e 0x1f9e39187e697eb) (w 0x2fe664583751d39 0x37da5fec12d122d 0xc22601c3d30cba 0x147426d4c138dae)))) (q (q (q (w 0x192c1f98c290abe 0x300c7058c1316a6 0x19f42304c03840a 0x304e096885a8cfb) (w 0x157430986951bdd 0xebc15f8c290a92 0x15261f985dd034e 0x306628e84a509b5)) (q (w 0x11c60fc1a7022d 0x31d666b870498e3 0x1aaa63cc6ef0a0a 0x31c448c8c8381e2) (w 0x31c62ee89410a92 0x11ac4de8e7d137d 0x31c41e08ade994b 0xe345e34c71994a))) (q (q (w 0x22dc17e8339195f 0x2f1a659c9190f42 0x22e469f82fd0672 0xb45ec4cb59236) (w 0xafc7098dee9997 0x1cdc34a85511996 0x6d473e8c1b075e 0x31c465983f3196a)) (q (w 0x92c3058231194a 0x14bc6b94c718e16 0x12b46c58c91086a 0x32bc458452f89ea) (w 0x26b417e83391816 0x14bc638891311ea 0x1c2c125874b18f2 0x137a297c60b07fe)))))))) (q (q (q (q (q (q (w 0x1fb46b6876b01e6 0x1cd473a8e170cba 0x31c61f981f5040e 0xfcc39a85f3081d) (w 0x141438283391232 0x1c1602386ef0e16 0x8c448c8bf90f41 0x21844c68c708f43)) (q (w 0x182c38587a11912 0x2cca3d0cca50a26 0x32cc65a8ccb1c26 0x8c43828ca50f42) (w 0x304c297824b0c16 0x13d463a452f8a26 0x14be60986ef0a5e 0x14bc4898bf911e9))) (q (q (w 0x152449b452f8496 0x1526499892d1076 0x1c162358daf1379 0xe3449c85051c35) (w 0x20ec47588a71666 0x24b42a488031212 0x144c12585dd0e0a 0xffc2978e231262)) (q (w 0x144c609810b0c16 0x11c6418c1e871b 0x15262828a8e8a5f 0x247c2a48c6f1235) (w 0x14be28981530a5e 0x1c0a382c0e71525 0x2f1a3d0c3390dde 0x39c4164b33a0da)))) (q (q (q (w 0x14bc4888a93183f 0x2a62297c38d1826 0x29845514a9389ea 0x8c43124c6f873a) (w 0x24e2312c3fd127a 0x365a638c70b1816 0xd5c63888a701ce 0x388c1ff84e91822)) (q (w 0x14bc31284f5095a 0x8c4609810b0756 0x22c2297c38d0a26 0x26b464486259666) (w 0x304c19c82fd0a92 0x14bc4d889131262 0x2c64463438d871a 0x2fe447e452f8f42))) (q (q (w 0x246a599cc8915da 0x22da599cb331912 0x1c1619c87cb0e0a 0x16da3e5c2451a49) (w 0x231c1f985910686 0x2ccc38289191236 0x37fc557452f8a5e 0xe34609852f0d0e)) (q (w 0x2a4c53c88c68a5f 0x302c31245b789ea 0xd0c38587a1135a 0x14bc48982fd11a6) (w 0x14be1c68c130b6e 0x2324383834f1211 0xddc5e345b78a0a 0x5bc45382ff0c4b))))) (q (q (q (q (w 0x23244848c71069e 0x14bc1c68c130b6e 0xf342b78e8c871b 0x11fc60d8dee8a5f) (w 0x39f434a85bd08ee 0x16440da85b787e6 0xe361c687fc8e0b 0x423d0d04d09ad)) (q (w 0x814705438d871a 0x15bc5508e529527 0x2f1e47d88b71667 0x22b44598c031179) (w 0x31c62b78e5297f3 0x336c4788c031201 0x2f1c5fc8c711542 0x81411884b51526))) (q (q (w 0x152438590190b62 0x1414377839d1546 0x2406609838d0a26 0x2a8c7058b331161) (w 0x8141188513073a 0x24042a4901911ea 0xe343778c130a0a 0x277460189ea8a93)) (q (w 0x293a480c98d137e 0x8144de898910ba 0x1c1666587049543 0x8143828869149d) (w 0x1c1465289c28e0b 0x1c164808aa11c26 0x16f2434c205149d 0x1a643a9446588ca)))) (q (q (q (w 0x21a403c842d103a 0x2a842c884651a12 0x263c0da83af057e 0xe841cf87050c16) (w 0x144c751870b096a 0x213c70389ac80f3 0x152403c89a712f6 0x1c2c2898c13040a)) (q (w 0x33408c4079871a 0x14bc45d8465834e 0x1414289804710ce 0x38447024549935e) (w 0xe7c527820303e6 0x27042a489e90742 0x304c03c88651322 0x293a03cc38d0a26))) (q (q (w 0x81449689331076 0xe3428980791276 0x141453c88da80f3 0x20c429788a08407) (w 0x15262828e0b1632 0x20bc34cc3430e05 0x1a6446747038dde 0x152428946998dde)) (q (w 0xe7c6b481128a93 0x46446a80430e0b 0x14bc41281a7019a 0x141434c8b191062) (w 0x20760fd820f0a26 0x39d470b82f51025 0x2092434c30b16a6 0x141458c88310a5e)))))) (q (q (q (q (w 0x80c40e8548904b 0x80c53c88d28407 0x1e41c68c130a0a 0x217470389dc8407) (w 0x1c2c70345498e16 0x1524665898f103b 0x27ac1a18b4e8a93 0x342440e490191ba)) (q (w 0xc042a48901036a 0x270e709898c8a93 0x336c1ce8aa30a92 0x45a2a4c5130e16) (w 0x3a8c4f18b050072 0xd0c0da832b01e2 0x1bbc46d89dd11f6 0x10c060811891f7))) (q (q (w 0x27763f68def0ed6 0x1cdc34a85511a12 0x263c0da8c1b1cfa 0x2772550c70b07e6) (w 0x15442a089dd9cea 0x24040da8d090e6e 0x2406180870b1542 0x2402550c70b19b5)) (q (w 0x2a8c18088fb1386 0x7ec2898aa1073a 0x15262a4820b041e 0x7ec4c98d6d0db1) (w 0x381c75e8e75041e 0xc045a789b10bba 0x1cdc1ce85511546 0x213c4d589ad0686)))) (q (q (q (w 0x152446989a712f6 0xe3438585130406 0x31c4453420380f2 0x141437f86dd1c16) (w 0x1c1402181188a93 0x14bc45381a7019a 0x24cc496883d126e 0x152410781fb0a0a)) (q (w 0x7ec4ee45499262 0x15442a0881d041e 0x20ec49c81b50e6e 0x24c4550870b125a) (w 0x304c28982030a92 0x141453c4203871a 0x27cc0788a128a93 0x2a8c1808b4f0656))) (q (q (w 0x15244f48591073a 0x277c46f86ef0686 0x1e4101893b135e 0x14f472940799826) (w 0x152610282039852 0x1522382c74b14c1 0x21a22a4c4f5095a 0x1c0c0fd820f0416)) (w 0x33427a84ad0406 0x13d42568203104a 0x407 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,66498742336049359281422377),(5,1135039056016220225),(7,14942159955973048942596),(8,2064508),(13,139653010686105),(15,69826572361793),(30,382828510462550021),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(43,92369178460297),(44,109961968525449),(45,619044377066945490596765434006),(46,14462814868921438257198),(47,172877567025483330987744496555321620373510),(56,314473947989597450677443067924),(60,5111783783176452891498770586337345),(67,609124836751509062139663032454),(72,76471310360148176395403288),(74,123153825833025),(80,106179065928800743338298495913529268371462),(81,9187564039926101377176),(82,7969898772232433631384),(93,1139548160853319900),(101,184665178854596613),(113,55528894341140),(123,1252017190694215698),(124,1252047977422446610),(128,968374536876777616),(129,100066162573463),(130,117658348617879),(131,995364242830393397),(132,534854781291855219797339046024),(134,4686035998007800537113),(143,1703893262381393306301675551760390),(144,139100771557460),(145,55617081717386495095152791),(146,117661972979867),(147,4685981958111276752918),(148,1139516820946264233),(149,237708063293524588113074257929),(150,136897721180225),(159,14361993223),(160,842273747780346009),(162,58830650449961),(165,9335174000420867907741),(168,122610177753243),(180,137490360982910670360354002387195851374598),(181,130857387614409),(183,102266796236865),(185,51682885648415),(186,572019281996005414),(189,314460346467232055938534055942),(192,3173191286739557343248),(200,117658147291287),(203,869292046204256390),(210,184663529318678545),(214,163421989308510949497330778116),(220,1416248423590164541026362654648761169872142360),(221,549494685379813411),(222,454917444138770437),(224,1013405584475791494),(232,8302034750497363517593),(241,8892344075504718520480),(243,46733808017427),(255,68727664812117),(257,186344749647500629667190268168952513172869875904086041),(266,121509256028245),(271,1324083581899038754),(272,9335178504570183483436),(273,1324114368627269666),(276,74355690216292848236699656),(277,100067236446375),(278,269896318663066720822047588356),(279,100067236438119),(281,14647012061240600272902),(287,1139514622123343916),(290,53332622581777),(292,92919873732657),(293,563006585048506409),(297,12885942331),(298,594280739987717651168811032620),(299,16711647413),(302,100616656707686),(303,737829794609565677363315097612),(305,1139547607473037356),(307,71335257280268613717442733),(310,53332488216599),(317,56826265791410452306296856),(319,1085497266528428201),(336,139103321940125),(337,100067035119783),(338,16040427691),(347,69827377766485),(355,1582186420220897410657437207363590),(358,6789226074075802443912),(360,1085464828586475654),(362,1085464828318040198),(369,626452670689050721154643501072),(371,18777556473198315224145453590945931270),(373,237708971094869580593655521284),(374,8855234388183685071007),(381,14499402079304820211730),(385,619044377214654560521313239220),(398,1135008823070654504),(400,64077754290908174869667869),(401,8191322751510859112615),(402,139103590375597),(403,1139545959749345461),(407,1130524467044843668),(421,1121502422235496621),(429,9335173998221710057537),(433,103366643761306),(436,846773498579877997),(454,623997043844718756579355664436),(467,23576414926960772897701894),(479,67),(484,1613958),(485,199),(486,1728646),(488,436884901003075613),(495,11953868503918762827780),(496,11953940561512800755716),(501,15369666760),(502,125358017413317),(503,125358554316997),(506,828762948696875110),(507,179227241021511),(508,179227241136199),(510,14362935495),(511,15436677319),(512,15436792007),(516,968374537145335958),(522,572010484829143062),(529,626473225859542488353142571036),(531,1139511323186798761),(532,170159296078386367733228142054230097788934),(533,344396829436150473309474998673429512716294),(536,14942340130748496445506),(537,1679494),(539,1139543211976794269),(540,1794182),(541,1925254),(543,128657491853447),(546,53332622811168),(549,46734747738132),(553,454911396825112612),(560,71334740861516989100040349),(561,14832083003),(562,292763114783580168),(566,1008921229187940496),(567,16711876807),(568,1144037465621479582),(569,1076457628526428294),(573,16577388646),(576,9335178522162772082732),(578,12396644407632368042000),(579,12396716465226405969936),(580,12396716473473078755344),(588,7),(589,1026913077574344741),(590,7932924209944665071766),(597,14942268070955837972498),(599,1139531116745236628),(600,139102986403898),(601,8892303531561723437201),(604,454910297178931221),(608,8523220020303370723478),(609,445906946349367316),(611,252561531298705554139634515972),(612,125908645748947),(613,1062975420973654229),(625,824256599686324326),(627,67103352950441143751065734),(628,16711950535),(629,1108004270019068039),(630,14832083066),(636,76169115861799009256120344),(637,132507057365116),(639,9335065927773974864024),(646,1121531561441165465),(649,69827041959960),(650,959367338091946137),(657,17114734823),(661,10404346509174138716187),(662,139101174423733),(663,1013428677709635718),(664,9076793500193768792262),(665,140204243132635),(666,995415926790119602),(668,9298185919635085099105),(669,1139532766214004890),(676,616559127185808664497104527401),(687,2150173130585465956269840052797468),(690,596755109167340390603537588400),(691,12961311758884995842554548889969729542),(692,1139548159443689645),(697,869298094457749657),(704,1062972670515904608),(706,1139531664621174828),(707,414379000178581533),(709,2150175607069896720337866078683142),(715,1040432681274720422),(716,172881056756084505103451521852548852334598),(717,12913153249393756520478),(718,14462814860124271362078),(719,12913288357382577635358),(725,1008928926708973726),(726,1080995317913796782),(727,1144036915530088606),(731,172880558173908960809870217198548054966278),(742,819747494715301925),(745,344403144242869358592448411268181891686534),(754,139104060186811),(755,1532083),(756,139104126632036),(769,1040432131183288470),(775,1040432131384688809),(781,455617247499204229813374722121),(786,7859155249697805189277),(787,1071983718196240550),(797,1067482316921069746),(798,9076626847213796319401),(803,106115020071065),(804,92366560567303),(811,6973553838894898053144),(813,16980418672),(820,139103322218524),(821,83018967064646),(826,16980516964),(827,69827377668125),(830,72845898136035275568423069),(831,1148557008570163405),(832,15301369892),(835,1884262),(844,9187491975733784895528),(845,13503584177088541573166),(846,13503584176538450182190),(848,100617260425342),(852,182),(853,136901480063126),(854,1144046262788374702),(858,123616244075262640916799494),(898,9187487473235683401855),(909,74960485212607560323104916),(915,140204243165403),(916,5172559199072495879951453772742790),(924,563017030409355309),(935,382841704400756758),(943,17114710238),(944,14832099453),(946,14351864145614343290884),(947,14352044320389790793794),(948,14499438098204019703812),(949,14647012050793696116740),(950,139100771778741),(951,14794766178158820032578),(952,14610172612439680614406),(953,18278974245659028319012926149510725638),(954,15089733908562725355524),(955,79791760641907464358526992),(958,3252489),(959,3318025),(960,3350793),(962,3219725),(964,4612194980717128228937),(965,14351918195407746891782),(966,14462598659850004201478),(967,1416263395516071695166875080784786096824303620),(968,14794640053176776130566),(969,3219781),(970,15089787958356128956422),(971,1139548157295591468),(972,3252501),(973,3350805),(975,3252503),(976,68916889258320926084333709),(977,1139548160852983981),(978,14647025572038677004294),(979,3219739),(980,8523472947),(982,9076667379610442473622),(983,549500184615862322),(984,508942494772469785),(986,6752310064626946039832),(989,3252519),(991,3350823),(992,3219755),(993,14647012061240264728582),(995,118477608307068424572575750),(997,436900845263724561),(998,3350833),(999,3219805),(1002,2576168111189560950861814607192070),(1003,3350847),(1004,79),(1006,3219821),(1007,3252549),(1009,3252551),(1010,3556933651),(1011,1139536614571597997),(1012,6641399889664517087284),(1013,68725986992187),(1014,14610298737421724516418),(1015,532372554500314458727791304864),(1016,14499618272979467206722),(1017,15053020595190753755202),(1022,1867876),(1023,15053110669932885622814),(1025,1753174),(1030,869294245496037524),(1032,127006882062505),(1033,11419197076555677939049360733958707010131013451780),(1034,2271899778577775274351287710793772),(1037,6789226034488081571913),(1039,3006759),(1040,95668115996806),(1041,120960574455942),(1046,1277980),(1056,68725181423645),(1060,990909029164671124),(1062,58337570675921678262050950),(1065,837765198806908986),(1067,8855464068462991482920),(1069,1736788),(1083,1139511323186634810),(1091,50583374045252),(1093,1148519072331473055),(1096,986391685037965469),(1098,698226292818468232975050039314),(1099,9371954912322101698613),(1101,35737349365777),(1108,1139543211641249949),(1111,55617339782617703767531593),(1121,50583239565331),(1128,1148541614467653782),(1131,102816686710828),(1139,972888031773270150),(1143,202684525636100104),(1145,1409068),(1147,1148520721666203798),(1155,6789226070776260771984),(1160,1474612),(1169,563005485335814212),(1171,1148520721598955670),(1175,58337570702943275355152518),(1184,6913015815),(1188,140204713124078),(1191,454910295165706265),(1194,119989023840511191698055174),(1199,138546988474418),(1201,66498890031626623264399396),(1203,8486367020564750008356),(1204,1085473625619144864),(1205,2398315445104255746056),(1207,4685981954812607651913),(1209,119988322805685196861521924),(1210,1139531664621174884),(1212,1139510222869700636),(1214,1638472),(1215,59380406312996),(1216,959367887982076061),(1217,135802304028826),(1219,139104396026044),(1221,549497985189953586),(1223,1835104),(1225,14647012061241271173124),(1226,139103053717600),(1227,436899744678412305),(1229,563017030879158357),(1230,2031736),(1232,986394433817075869),(1233,139104060137645),(1234,2080894),(1245,954858789118541908),(1251,5704802324),(1253,5704687635),(1254,7121289989798959063200),(1261,463918595274473480),(1264,1013428126947205273),(1267,172879394713977535246885249329095719976966),(1272,4169419077551936512045),(1279,99516071190556),(1282,2048716508564178817836828718137350),(1283,534854176828936409132123234454),(1284,9335174023513430991049),(1285,828761848849604761),(1286,508960089374457885),(1287,8523224525002375504008),(1288,46733204037657),(1290,869292046472691846),(1291,2271823009066154195719340926566406),(1292,8389492795),(1293,454914145604182036),(1294,69827377856604),(1295,1139548160517480629),(1296,1139548160517742805),(1297,2150158270771006118228631549427716),(1298,103366241173525),(1299,16980517093),(1300,1121520015763759273),(1301,116558433640501),(1302,869298094323663017),(1303,250089580671711853758600372228),(1304,117110270763161),(1305,1139536614504374429),(1306,3959857172),(1307,55528894382121),(1308,17114800312),(1309,529895465458773858331633827868),(1310,108311895253074),(1311,101166882299943),(1312,1013416030708703366),(1313,1121520015763759285),(1314,55528894382125),(1315,1026915276597567525),(1316,29140413947945),(1317,563003286043754525),(1318,18278974272894011857553619267084222470),(1319,2576059158259565002248471456194566),(1320,619042866131027395395489865862),(1321,2039977),(1322,140201826934967),(1323,968380035307593881),(1324,68727664713757),(1325,9076798002144061595846),(1326,14647012061240600199174),(1327,139104999669869),(1328,9372067508911399936187),(1329,127005875396777),(1330,9335178530960543547549),(1331,9076798002144061595798),(1332,35737349365785),(1333,572010485164728352),(1334,1139513522008596634),(1335,118209782390937),(1336,3763460089245669244944),(1337,20770911632097239060408954922087792644),(1338,106179065685387067177924971431675125899270),(1339,116010826244244),(1340,136903694672041),(1341,1139513522344337577),(1342,9408663734191557648528),(1343,9372067517708566831302),(1344,9076770979996407218326),(1345,20771013044145257318815120054573842438),(1346,9335174021313602404500),(1347,1148557009039663285),(1348,972895729294401689),(1349,8302007727800892956829),(1350,16711876819),(1351,16711999704),(1352,136905708282069),(1353,454892702174257177),(1354,2150158270771006118235229424582662),(1355,136903627808952),(1356,136903694672053),(1357,1085498366040219817),(1358,1260140483612286810789112826616193675690033156),(1359,833265447134036008),(1360,8523849807),(1361,1523770),(1362,8892344074404737130656),(1363,8892344072204908544136),(1364,106115422945461),(1365,8449581680389965529224),(1366,250093812170447533423001124868),(1367,1376296),(1368,9335115471767989559444),(1369,572010485097603098),(1370,15369674953),(1371,982954919705794484848919207942),(1372,797230050293841964),(1373,7121258459103539544200),(1374,1966192),(1375,106114751733872),(1376,9334921797192333541524),(1377,436895897662758932),(1378,127008023060646),(1379,1572928),(1380,47834460618772),(1381,9334903781694312013889),(1382,1139516820946329778),(1383,1876102),(1384,131399223476272),(1385,959377232891158662),(1386,140204511600855),(1387,101167352037526),(1388,869295345141883030),(1389,2271870063785038429046003443376148),(1390,77078355922232001445683334),(1391,56631627382820),(1392,1245208),(1393,72845197015620544632070284),(1394,6936818046012461629590),(1395,9224218816401341014189),(1396,8389361723),(1397,68727664844845),(1398,69827377799213),(1399,8523368657784919367830),(1400,1148520721598988442),(1401,959366238378991769),(1402,1013416031648415901),(1403,140204713017564),(1404,140204713058535),(1405,140204511731943),(1406,1139511872942653613),(1407,1040432130579177608),(1408,1139548159980765381),(1409,9408668240540568117401),(1410,1085468676877262984),(1411,557139516568430222437820596368),(1412,1139543210835943593),(1413,139105000063069),(1414,60480052543535),(1415,564565947767651419570452988041),(1416,1724168240415099279843836362399750),(1417,1139548159779242141),(1418,8389492835),(1419,88521223381088),(1420,16711606441),(1421,9335020890678189547701),(1422,9224218816401005355167),(1423,118780356360881986638880774),(1424,505137873599138095433996525703),(1425,6789221573771622580289),(1426,1139528917520195737),(1427,1085493418639671340),(1428,9076870067973228142628),(1429,1139511323186798745),(1430,1126002723327942810),(1431,1697253593662491852804),(1432,626472924403031017717413519558),(1434,572019282331623504),(1435,255045572327589054522597621764),(1436,454899299512557576),(1437,1085497267669303441),(1438,8389361715),(1439,572024230066839646),(1440,454914145604149284),(1441,139104396091436),(1442,46733808001044),(1443,46733808017428),(1444,46733808017433),(1445,40136872591377),(1446,51682885672982),(1447,1040432681274720425),(1448,61030076817476),(1449,8523849836),(1450,106115490046133),(1451,59380540940324),(1452,3959857188),(1453,1139514622123278364),(1454,1085473624947933318),(1455,905324691983769753),(1456,1085478024068276377),(1457,68725651447828),(1458,4169419074803962847252),(1459,69822587350213885338714246),(1460,1139543212849717456),(1461,1139548159443738805),(1462,1139531116543770772),(1463,797232802361991302),(1464,68727664943205),(1465,38084041271170386861621254),(1466,8892235968219786322073),(1467,106114214731921),(1468,121506639347867),(1469,1126003273486491802),(1470,46732801245209),(1471,68726725320740),(1472,508960089106333704),(1473,32439150157865),(1474,328785314464317460),(1475,55617339782617703096328230),(1476,128655344099495),(1477,216197523877076997),(1478,16980598910),(1479,382851052867067929),(1480,534852968530387177594783252633),(1481,968376736504160409),(1482,139104395681965),(1483,328785314934104084),(1484,136905708282057),(1485,3578997135614385790996),(1486,968375087236792473),(1487,454914145604149268),(1488,454911396825079828),(1489,62126769381408),(1490,454910296172298260),(1491,508963389520060457),(1492,463922444504834121),(1493,3726679198787327926301),(1494,7382818883),(1495,486444290798067748),(1496,7969961829224420925593),(1497,9261238420732495978649),(1498,486445391383535689),(1499,508960090381426720),(1500,3579051196402905620505),(1501,50583374045204),(1502,53330676416541),(1503,572013784102330438),(1504,14462814868371346866222),(1505,4685936919365754200137),(1506,454910297112158237),(1508,7859159753297432559769),(1509,76472417272896590869577881),(1510,35737148137504),(1511,9999654962),(1512,60480052568134),(1513,495452590638293065),(1514,508960088569258013),(1515,62126769414176),(1516,463926292795432998),(1517,1121531562246725816),(1518,50583239565332),(1519,414377898519330836),(1520,508960089106317320),(1521,67626139820052),(1522,136904298799288),(1523,108863933456486),(1524,20771479616322655426023469252228661254),(1525,842274297536200861),(1526,1130504673822130342),(1527,382835107532316680),(1528,596755108429340006771273834649),(1529,116011094679700),(1530,35736879603729),(1531,8301994210404001357972),(1533,1112510068736827588),(1534,9187433410792929108020),(1535,8855464075062946955301),(1536,508967237810921517),(1538,454892702644117512),(1539,102816485318804),(1540,869298094323605652),(1541,68727664812061),(1542,68725986779165),(1543,53332018634781),(1544,136904701575352),(1545,136903425777729),(1546,140203907670214),(1547,414377898519330841),(1548,51133398310982),(1549,53332421566534),(1550,454889953663721480),(1551,117110136283164),(1552,68725651185684),(1553,60480052568102),(1554,572019281996062758),(1555,1058449279075934381),(1556,8523849820),(1557,1040449724912951465),(1558,563000534513328169),(1559,68725651185700),(1560,508966138030923824),(1561,65289410679062857581273236),(1562,68727060791341),(1563,47834460635158),(1564,905324691513983129),(1565,67626139820100),(1566,68725651447876),(1567,9224241334399477719194),(1568,418881499220582436),(1569,3763523139640452431888),(1570,486445391383207977),(1571,1085473625417785504),(1572,75262532182057182394941468),(1573,2292174757820739162940200003551238),(1574,46732801359897),(1575,16711950551),(1576,138001327235220),(1577,68727664943149),(1578,72543961455186895022956585),(1579,74355727132375414012043346),(1580,973055026759360682935169073188),(1581,184668477859241989),(1582,3800295016303744548899),(1583,1071983719337238694),(1584,328789163828871193),(1585,436871705521192977),(1586,2576128492272046993798200480104454),(1587,8117414157133615890445),(1588,1139543211641413805),(1589,2048763556028991764277431701413894),(1590,56631627399206),(1591,76775977033002188276752449),(1593,137455463710854),(1595,95668787273831),(1596,1121520016569065524),(1597,1013431976714305617),(1598,123314344747336099095494722),(1599,2040001),(1600,3557007379),(1602,563005485335552041),(1603,105784551419031454325391380),(1604,69827377766429),(1605,136901815623861),(1606,2576076493046929403954147920912390),(1607,436895898602283033),(1609,1008892082800304153),(1610,8892199939423304261792),(1611,10847144908894574551048),(1612,563017030409297997),(1613,2271892346101135253292025345753104),(1614,14610393306415956623366),(1615,119988433544700833395154950),(1616,29140078370836),(1617,12482682900),(1619,102260286070809),(1620,1677885447),(1621,139104127131760),(1622,382835108404863001),(1624,1139539913710731452),(1627,572019282264498224),(1628,53332421550100),(1629,62129588445220),(1630,1416203499006327876558751350066481862258262022),(1631,572024230469492830),(1632,8412278309691880546345),(1633,1121523315909402808),(1634,1933412),(1635,1139516820946264224),(1636,119687825596956837415600194),(1638,508960090515742797),(1639,68725181472797),(1641,508962287860965417),(1642,68727664762965),(1644,8187830322),(1645,8523825231),(1647,136127071398036826470888273034426607255556),(1648,212945635287622766310694371332),(1649,7248584771),(1650,454889953395154949),(1651,9408668240540568248489),(1653,119686534126683053747281926),(1654,663550369827195340507324743684),(1655,14462679751585358856222),(1656,9335178527112722612397),(1657,98961750958101),(1658,97309530832932),(1659,869298094457921684),(1660,6510207008),(1661,6571802793738510381642197017845764),(1662,1360489751789420792851608668341622488193613828),(1663,17594266624020),(1664,1126035159055220862),(1665,125907235758205),(1667,869298094457921696),(1668,2147688455),(1670,328785315336847385),(1671,74960337607122625355743297),(1674,508960090381066257),(1678,59380406231075),(1680,1008892082800427033),(1682,53330676416537),(1685,17614096571487847502423012084151386128),(1686,7584186447),(1688,486444291267928132),(1689,6174711875),(1692,486444291267928137),(1693,572024230268117079),(1694,77078245480411604422746182),(1696,35737349333009),(1697,35736879570961),(1698,50583642480708),(1699,12953526453),(1702,193138595802885435365712404486),(1703,454910294360227845),(1705,61026049794084),(1706,123153691680853),(1707,68726725320772),(1708,959369537115234457),(1709,2150158272886626212480041504374800),(1710,386269332112014665571836854288),(1712,1107986675685277735),(1713,572015983461154886),(1714,59380809375812),(1715,9777152703221035737092),(1716,1764762774112797123438590556241924),(1717,549493036313698323),(1718,262469585527588075253608267780),(1719,9076622342513851834518),(1720,29140413816857),(1722,1112512817314111641),(1723,454917442998018089),(1724,38387305919409498479984711),(1725,125236872541441291144788612856033969225732),(1726,3726625148993387438105),(1727,1107988325019869334),(1731,128654404575399),(1732,215510050996295),(1734,138550948839547),(1735,15838789732),(1736,7859258841836089974932),(1737,990910679572963476),(1738,626473226154857059711641600200),(1739,8412688192243150422164),(1741,436865108451442708),(1743,16711868629),(1744,139104396075196),(1745,7121289990348245041297),(1746,572010485164728400),(1747,136904701550793),(1748,508967237810782253),(1749,4169459609948582846505),(1750,136905707937961),(1751,495452590436966473),(1752,486445391383273513),(1753,3578997142212260896793),(1755,69826371108955),(1757,2576170576490284032236265043787782),(1758,990910679707459780),(1760,982954919263072627079889969158),(1761,51682885673030),(1762,1582216129874555527191914881269764),(1764,74356907868128918665347224),(1765,508960090515644448),(1766,106115154485421),(1770,4685981958111746515017),(1771,572019281996062790),(1773,14647106653324711231511),(1774,463918595744276488),(1776,91816603738182),(1777,563003286043729945),(1778,2576145827663652890332513010057222),(1779,1121531561441304760),(1780,8389533803),(1781,20771479569277307081933198623699615750),(1783,2576128490155799620174094574682118),(1786,454892702644117542),(1788,982961267046021354363690205188),(1789,309515538076279680325013184518),(1790,563009333827960900),(1792,4612194981816908029993),(1793,59380406329380),(1794,12961311729172318836749695477174288388),(1795,20771662138204163282675519382217760774),(1796,14647012061240264695814),(1797,29139474292761),(1798,6789090952341407989793),(1800,53330676359185),(1801,117656267792451),(1802,119688268377364150849486914),(1803,8389353501),(1804,8389402715),(1808,1393944954803470532306562123364968728857985028),(1809,9187446939738518765720),(1810,74356907868130567932788888),(1811,172881887523589297107181947861687311925254),(1812,8389484589),(1814,1085498367919104169),(1815,631422266597888873911006118022),(1816,53332622319625),(1817,9335178527112722489501),(1818,62129654865929),(1819,46857153055948558150017808277369405452),(1820,869290396399935622),(1821,1108018015256764582),(1822,9335178533708785746077),(1824,982954919004746136508650536964),(1825,55529901039652),(1826,119686534126683053747314694),(1828,55531981414441),(1830,56631425900591),(1831,9408852906269715611846),(1832,14610258206122643292166),(1833,8117540287063796391972),(1834,7969822189595405746312),(1835,8523220017553987543176),(1836,65288746528717261757423752),(1837,311984466093441328766315995142),(1838,207996898847158477818741964804),(1839,572010485097562141),(1840,68726724927524),(1841,68726255165485),(1842,563003283292266521),(1843,968391031162069145),(1844,508960090515800137),(1845,572010485097168925),(1846,486444288650280980),(1848,486444290798026772),(1849,59380406329389),(1850,8389484645),(1851,454892702174224403),(1852,563009333223923732),(1853,16845856892),(1854,4685968447312595968073),(1855,954846687443263509),(1856,562997787881611284),(1857,534850550051423522048869318800),(1858,103915996815404),(1860,1148555360443703471),(1861,10404391531424638001170),(1862,990910679573217414),(1863,16783227644741282626526855608829870089),(1864,11252991316006586122306),(1869,139100771754138),(1870,12483289153),(1871,1139514621721305153),(1873,69827377897573),(1878,74356833941526190629281944),(1879,563003285104205849),(1880,1107986675685277831),(1881,486445391383273517),(1882,508963389520125997),(1883,69827377872990),(1884,2150185509078721673959301611405318),(1885,15368970365),(1886,119688268377361402070417474),(1887,436900845800652817),(1888,436899746289295377),(1889,12148170810),(1891,58337644476375782539436084),(1893,9076640358562769789097),(1894,130299712094288),(1895,572025879736918108),(1896,6789226075724600008856),(1898,454910297112125460),(1899,495452589698654230),(1903,16712130686),(1904,454917443333562373),(1907,463926292661215268),(1908,1144036915731415198),(1909,562996688168656921),(1910,980477830443131674390876635142),(1911,99516339626068),(1912,139104126631980),(1913,32439150026777),(1914,8389353557),(1915,17114816570),(1916,15503646889),(1917,1482931),(1918,16711876734),(1919,119988322805682997972582406),(1920,21104029984379203205912739140348280838),(1921,68726255525965),(1923,13540261456164526620678),(1925,69827176415279),(1926,1139543212648267964),(1927,486444290798067732),(1929,74357424408490929508909206),(1930,21103786607843360405955800021114101766),(1931,50583239335955),(1932,454910294360268805),(1933,414377900465627161),(1937,628946083992661255283329531944),(1938,139104999809212),(1939,7969952822025031753883),(1941,86321931657300),(1943,1121502422638190758),(1944,328789163828887577),(1945,68726725288021),(1946,136904298897534),(1947,8117414157133011845148),(1950,139100905971740),(1952,106115422920873),(1953,842273747780346025),(1954,454892702174330888),(1955,220702223016165384),(1956,563005484933226569),(1957,563005485268770889),(1963,1139540462862295197),(1964,1139540463197839517),(1965,846777347407552660),(1967,117108257234972),(1968,100617461899412),(1972,3726467505962992566307),(1973,454914145604223049),(1975,1139540462862295213),(1978,119857371897885),(1979,486444288650321940),(1980,572010484829167638),(1982,508960090515283985),(1983,7859182273494592667801),(1984,68727060668445),(1985,6044460151296494579917000215379994),(1986,463922444504809545),(1987,1338767792904755849467804898082820),(1989,101167352037399),(1991,62126769307665),(1992,62128917061649),(1995,119688341966159518873493510),(1996,139103053717532),(1998,139104127590444),(1999,1139545959749345463),(2001,990910679707459718),(2002,1107988325019869207),(2004,139102516633757),(2006,9224480051020600803506),(2007,16845856894),(2008,1026915284315185189),(2010,1139536612960370788),(2011,436884899660742664),(2012,1139548160047554717),(2015,12961311729173225531114406449055318020),(2016,17594266624008),(2017,1139527815324213374),(2018,12349530247),(2019,68010268698602295073677446),(2021,83015275585544),(2022,55529297059881),(2024,72845935074565466910752913),(2025,128657491853509),(2026,1053968221517553861),(2027,128658230165717),(2028,102258138390553),(2031,121510330073116),(2034,9335119983065339117739),(2035,140204511600726),(2038,905319193217540233),(2040,118211795673241),(2043,1139548160517644384),(2048,869290396399902854),(2049,1085497266528592017),(2051,1040432130579177622),(2055,436900845800628241),(2057,79791797634489647120973828),(2060,563005482315653161),(2066,2576168110887181895000464695066690),(2071,55528894308372),(2074,35737148063761),(2084,486444288650321956),(2086,125357748953229),(2092,16912474204),(2094,83418980732527781374738439),(2104,6308945927),(2105,8486403079599613861916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a641018a7911a9 0xe74551870509ea 0x1e41c685490a26 0x29840b742039826) (w 0x80c71184e90e96 0x304c03c85130216 0x14bc0bd88ba8407 0x219437684ad09d6)) (q (w 0x80c27a89c11322 0x31bc1c68c1300f2 0xe3660980790e96 0x24ec1c68a7911bd) (w 0x304c03c84f50406 0x30452e40798022 0x3274101ce091dfe 0xfac03c438d9a86))) (q (q (w 0x322c1bb88b889d7 0x152619c8c488a5f 0x13aa297c52f1235 0x1bfa34cc6a918f2) (w 0x1c1628287038dde 0xeac38283570e0d 0x13ac28285130216 0x1aa234cc699060a)) (q (w 0x13ac34c850514f2 0x45c023897c8d33 0x1aae35580f11926 0x3224383c91b11ba) (w 0x209615a8d20903b 0x207445288a10a92 0xc0419c86248a93 0x247c2c885b68c4b)))) (q (q (q (w 0x20dc48789131232 0x54c29781b50c4a 0x152627a8aa10a92 0x24622dbc70b1a75) (w 0x1c1c2db88db0d56 0x1aac45045b782a6 0x189448846ab914a 0x1a2c27a85b70d56)) (q (w 0x13d41fe85490c3e 0x11c23245498dde 0x21844c6838c8b6f 0x384c1c646ab9542) (w 0x1aac383c1b51a12 0x3afc54a48699542 0x1cdc60d8551167e 0x23840da859107e6))) (q (q (w 0x233c46988dd11b6 0x2a843858869105e 0x2c9a434c39f0742 0x262442e8a4f03fa) (w 0x2a8438586ab1a76 0x1d2c53f861f0d16 0x1aae37784f507fa 0x1aac46e8d3b11b5)) (q (w 0x1c2c434861f0d16 0x152427a86ef07fa 0x11dc23f8e268a93 0xfcc60d85bd1cfa) (w 0x1cb47ea46ab8b22 0x132430286390dce 0x24f4375861f0c02 0x24e417f81b50d56))))) (q (q (q (q (w 0x24c4496883b126e 0xff41d0839f1212 0x13262a484f51542 0x132446487071271) (w 0x3a7427a85491542 0x1a6427580790a26 0x14bc312881c8993 0x54c40e452f9236)) (q (w 0x246431288b68a93 0x244c355891e8c4b 0x18946848a99121e 0x14bc0da8aa10a92) (w 0x2a3c434839f0742 0x1cac3968fd68a5f 0x14bc25685498dce 0x1aaa297c6ef0602))) (q (q (w 0x24dc49c893d036a 0xe7c498892d1076 0x14bc5478aa10742 0xd5c17f85488c4b) (w 0x1bb471183ff1822 0xeac2978625095a 0x144c2648e9d0216 0x132634c84eb00f2)) (q (w 0x1cac3968fd51a05 0xd0c7e2830118e6 0x132474e86a90dde 0x1e6008807909d6) (w 0x1222264ccbd0db1 0x1352275c78b0fea 0x1e44ce452fa09a 0x152619a898080f3)))) (q (q (q (w 0x1896331864f0fe5 0x3545a483d714e5 0xc0419a8bea87af 0x1a661ad86a88c9f) (w 0x119444b82a11169 0xeac46c8917008e 0x2292232c12d0e96 0x246c5e682a1034e)) (q (w 0x1c1423246ab918e 0x361c19846eb8d32 0x1d1c1b281910c76 0x1c8c2bc837f14da) (w 0x209446e47058602 0x1a6423287050dd6 0x1bae08582690dde 0x2282383cbcd118d))) (q (q (w 0x1c1c24d8bcd1c16 0x119438286eb036a 0x42c13486ef0d32 0x1aac0da870688cb) (w 0x1bae70588b08d57 0x244c4d48a470e0a 0x42c377846511a6 0x11961348699025a)) (q (w 0x229c49c837f1625 0x82c5e68e0b036a 0x119449d88c91212 0x2482232c6990e46) (w 0x52c3d188a50f62 0x242446388e9047e 0x52c38247078e46 0x16dc416414b8dde)))))) (q (q (q (q (q (w 0x98e3838263155e 0x24c4102814b0dd5 0x234c48989a9135e 0x1a64096846504c6) (w 0x1e8c49042638216 0x1aac00f88e9047e 0x225a232c723122e 0x1d2c1d58465189e)) (q (w 0x98e13186991b3e 0x1cbc1a7835b1645 0x4b458c893486b7 0x1aae58c890888cb) (w 0xd9c1be825511f9 0xc0477c832b0322 0x16446e542558686 0x3652375c9371272))) (q (q (w 0x1c163918505151a 0x2f5c37586ef04a9 0x324c391810b0d5e 0x82c70588a684ab) (w 0x882383c93b0dd7 0x2c6438388eb06fa 0x1aac391870504aa 0x886131835b08ca)) (q (w 0x42c110814b0d51 0x24c2110c26308ca 0x88613182211632 0x24d212acdad1211) (w 0x225c0968bdb0686 0x1bb43a583ab04aa 0xd0c1e58e2484ab 0x1bb412a84f5152e)))) (q (q (q (w 0x42c131835b0442 0x23e40668ca08443 0x225c1508325116a 0x1d2c1d588d9122e) (w 0xb046904255825a 0x22fa131c74b1e46 0x3c8c13189b30b6e 0x98e1fe874b14fe)) (q (w 0x1bfc33984cb0175 0x1bbc0a58a9104c6 0x95448887230216 0x2a8c35482210d32) (w 0x52e2898079073a 0x98e25686ed1f3d 0xd5c60883ff1c45 0x1a6412a84f504c6))) (q (q (w 0x88408583ab0296 0x144c03c839d1546 0x7c4d9407994a6 0x7c55e414b9352) (w 0x1e603c899c8443 0x24d212ac10b1a1d 0xc963778263825a 0x2ff41bb812d1169)) (q (w 0xe5c521826286af 0x9a403c83ab02a6 0xdd4451426386ae 0xdec474435786ee) (w 0x23e21adc357114a 0x245a1cbc375025a 0x98e13183970fd2 0x98e131837917f9))))) (q (q (q (q (w 0xd3e5f2834f0145 0x27ea131c2631d39 0x28a466188e318aa 0x2f5c501893f0672) (w 0x144c0858079069e 0x231451488ea872f 0x69c1cb89030f62 0x144c0858079069e)) (q (w 0x2a64453434f86ea 0x1e42878377069e 0xd3e03c8ab51d3a 0xe5e3858b711239) (w 0x2492232ca291211 0x11940514397872e 0x144c08583971242 0x2ad403c439780f2))) (q (q (w 0x98c1a7839708cb 0x143c54c8aca869f 0x8fa1cbc079069e 0x1a3c1ce8aa31802) (w 0xe5c48f8a09123a 0x98c03c834f1b4e 0x2c1c0b68a84847f 0x2e6455284b30dba)) (q (w 0x248424880a309d2 0xd3c2b68397047e 0x144c08583ab04c6 0x144a0b6c0790a1e) (w 0x26e442c823f871a 0x28a449a4263930a 0x4b403c826311b2 0x21641c6426382da)))) (q (q (q (w 0x144c46c89851372 0x27041c6434f825a 0xe366608ea310ca 0x144c1c68ea311bd) (w 0x2e2c1798768871b 0x1e341028e770612 0x24146a1839f0742 0x382c55188c106f6)) (q (w 0x239410282c1073a 0x27244cf887313ee 0x2af4289816d071a 0x1e4289810b0146) (w 0xe3603c8263156a 0xe345148ea31275 0x1594583439780f2 0x23ac25982db06f6))) (q (q (w 0x24fc576849109d2 0x144c08583ab1276 0x98c1c68a290a1e 0x28a40b7839700f2) (w 0x2ad40088079071a 0x22f2131c07904c6 0x382c5ad88bb1d6a 0x3a741be837f1f62)) (q (w 0x98c547851302da 0x1aa21c6c0790a1e 0xe3603c838d1452 0xe3450483251731) (w 0x36c2192c07904c6 0x394c3708a210c86 0x275c4fa89fb0ada 0x42c0518bff11c6))))))) (q (q (q (q (q (q (w 0x5b40968513060a 0x1e42878263151e 0x2cc44eb40a3864a 0x143c5478c4f0802) (w 0x12442598b0682db 0x144c08583ab127e 0xdfc0b7438d80f2 0x10040b6856d071a)) (q (w 0x4b40518a29189e 0x1e42878263151e 0x289c4eb40a3864a 0x98c19280a31412) (w 0x2a8a051c079025a 0x2bac1ce8c8906ae 0x1c2c09689d313a2 0x4b44ec416d8146))) (q (q (w 0x4b40b6891684c7 0x1d2c1d5889704c6 0x2bac475412d8146 0x24ec0b783750e16) (w 0x1e409685091532 0x2a8c644835a82db 0x246c3858aeb073a 0x5b60b6891d0146)) (q (w 0x5b44928a991285 0x4b603c812d0a12 0x26fc4c68861047d 0x22b4703416d91ba) (w 0x381a11fc2050e16 0x2bac11f837b11e2 0x23c211fc2050e16 0x8fa192c8ad06f6)))) (q (q (q (w 0x2a8c5508c891a12 0x8fe28981b5073a 0x2a8c1bd8fb1149d 0x26444e08539073a) (w 0x144c0b6823f10ca 0x23141bd88a0847f 0xe745768aa31912 0x4b40b6823f11be)) (q (w 0x5ec460416d8146 0x27245e6890506f6 0xe745518873133e 0x27bc4728513036a) (w 0x4b6051812d02da 0x5b620e849500ad 0x4b660984650259 0x229c475837b02dd))) (q (q (w 0x24e449d8c8915da 0x304c2848a790146 0x304c55a8079025a 0x29e44a1416f80f2) (w 0x4b40b782630a12 0x225c5fe412d80f2 0x3a7c0b7c74b0756 0x1c0a11fc12d0146)) (q (w 0x1e411f82638a12 0xd5e74f812c847f 0x23aa1c6c20b1c15 0x24ec1be837f0dd6) (w 0x242455a839d1546 0x144c11f835702de 0x28e09680a300f2 0x95a052c3e70149))))) (q (q (q (q (w 0xf34746412d8146 0x4b41a78bfc847f 0xf8c246867c825b 0x133c1f18fd284af) (w 0x29628480a4869f 0x1aa403c82630259 0x28a4645816e825b 0x1bbc1a18de70146)) (q (w 0x1d1203cc079025a 0x1e435440a3932a 0xde43a34079933a 0x2bb44ec412d8e46) (w 0x98e576889e82df 0x250a1abc33709f1 0x5bc131835715da 0xebc04c841284c7))) (q (q (w 0x37bc43e82bf008a 0x3bd432e864b04f6 0x1c2c1ea87350cee 0x223c32b889f111a) (w 0xd5c1ce88271112 0x50447c427b860a 0x9ec44989510283 0x98e3548263073a)) (q (w 0x227c4ec83571285 0xf541058e4284f7 0x5bc57689b5124a 0x1b0c14f882082df) (w 0x1d4c198868b006a 0x166c37d89e101fe 0xc042d883a11476 0xe5e30583ff0e16)))) (q (q (q (w 0x2f0c839837b11e9 0x37bc0448397186e 0x202430585dd1282 0x1c2c66d83250fe2) (w 0x3745568df8872f 0x30dc09f83f71742 0x40942cd84d9093e 0x1e7440480f7072e)) (q (w 0x1fc43f689cb0fc2 0x190c2a2835b064a 0x30a452c8cdb1932 0xe843858e7516a6) (w 0x2c008801f0b62 0x233c5c98988864b 0x3b8410281fb1026 0x16a1cbc5dd1dce))) (q (q (w 0x2e4c27e80ff1766 0xffc1cb89ab0df6 0x16e30585dd1282 0xe5e1028e490bf1) (w 0x336c3f88cef2049 0x233c1e08d76883b 0x16c20e83c70f6a 0x1c2c66d83010b62)) (q (w 0x3740de877280b7 0xbcc3f981b90eea 0x17745e186d912f6 0x4fc24f89cb19b6) (w 0xc1c2fc41b989b2 0x2e8406e8aad0db2 0x137a183c49f07aa 0x1f843ce83f701ee)))))) (q (q (q (q (q (w 0x6e4183897b0fe2 0x16c26c849f027e 0x32642a289111396 0x39d45a98c2919b6) (w 0x7c1cf83a10e16 0x241a02dc3250022 0xfc407f834113c2 0x2245a589531196)) (q (w 0x192c54a8307072e 0x79c77a87350aae 0x242c1ea870b1852 0x251c41f894b12ba) (w 0xe74570805b129a 0x98c0b7839f0742 0x39240b4830880b7 0x206a0b4c20502f6))) (q (q (w 0x17740b7c3f3177e 0x2e4c5a789cf13aa 0xc040b488d90682 0x26144a889a9122e) (w 0x16c44989b910b2 0x1ff43548263073a 0x5a61a68b7480b7 0x5020dcc3570d51)) (q (w 0x254449a87350cbe 0x1c2c570839d0372 0x31041cb414184f6 0x2fc46148aaf040a) (w 0xe7455189110602 0x2e354800b0022 0xe5c187811f0611 0x2fc446c82050642)))) (q (q (q (w 0x1c2c39a865113ae 0x24d44ec89170602 0x2c42c898512a2 0x50402d8ae1073a) (w 0x254449400b8ffa 0x16e3a583ab0036 0xf545a3400b8016 0x52c49080db023f)) (q (w 0xdf43d14141803e 0x47c187820b11ea 0x1c8c0a0891101b6 0x190c7ac88b08283) (w 0x2d6c2c2414b87aa 0x390c0a5897e8373 0x19a40dc414b8612 0x7c02d814b0416))) (q (q (w 0x24420a0c1411222 0x174a0a5c39d10ee 0x82c1a089031f8a 0x27140bd830f11c6) (w 0x54c288899910da 0x98e1028aae8373 0x36c0dc8bf1061e 0x52e180801f0296)) (q (w 0x20ac4f389931f2d 0x336c3218f591142 0x37436883c112fe 0x16c418783091c86) (w 0x24441108bf104c6 0x2b8443b81410296 0xc0402d839d0016 0x277c30d89f28283))))) (q (q (q (q (w 0x1b541a08b93169e 0x36c0bd830b11be 0x27044c888650602 0x6e62f48f588297) (w 0x26bc5f8817b11bd 0x24740dc88bb0296 0x21944c889c113ea 0x21dc00f83010282)) (q (w 0x16c1ce800b15c2 0x216c354839d1546 0x2ed41388ee68017 0x2e840ac888680b7) (w 0x36c187414187aa 0x5667ac882c8297 0x2462110c5451a89 0x228213dc91f07f6))) (q (q (w 0x238c183c8c5086e 0x229421b88e88643 0x56633d8158864b 0xc3a1abc9730ed5) (w 0xd5c20ec0dd0412 0x36c3d28b4688cb 0x4475d800a891b 0x7c32d800a89d3)) (q (w 0x15d47b744f589d2 0xc96192892089f3 0x143e0ac82a11145 0x13e665584f9117d) (w 0x17d2289c0391f95 0x88455685f91c42 0x95637e82548a73 0x13fa228c45100c9)))) (q (q (q (w 0x13fe04a84b50216 0x7c4e2842b1241 0x342408c80930f46 0x1c8c0d380cf075e) (w 0x27d22b2c37d09fe 0x14f43f38423086e 0xc8406a8bdd205e 0x9a41be8565064a)) (q (w 0x13fc3918095003e 0x8dc5be88e88643 0x69c08c83af056a 0x23542154325819e) (w 0x4640498325118e 0x69c06783af1a12 0x238a192c32109fe 0x108e4908903195a))) (q (q (w 0x22b44158c8d1149 0x13fc19282a11166 0x2ec24d442b812a 0x231c183857516fa) (w 0xc94211842b1142 0x7c39184ff0642 0x2452183ce9d012a 0xb2450b87c9091a)) (q (w 0x4641d0839f0126 0x69c06783af1a12 0x56427c4321803e 0x25400f82690642) (w 0x56627f83070462 0x7c4e2805f1241 0x33c4e381a71a12 0xb8e1718908864b)))))))) (q (q (q (q (q (q (q (w 0x2ec48e8b57123d 0x9cc137853d16fa 0x9ce067815d02c2 0x342462687a900bd) (w 0x17e06789c7034e 0x16e049805b1d1d 0x6043d388951775 0x2d402f89150f1a)) (q (w 0xb8c180860304e6 0xe841cf8093064a 0xebc684811901e2 0x69c067874f0642) (w 0x1c8c1af83070462 0x33ac81a405f89fe 0x24844818955193a 0x7c4cc886d138a))) (q (q (w 0x6e445d4181873e 0x24445be820b144e 0x25400f81810a1e 0x3a7402f815909fe) (w 0x57405a814680bf 0x1eac6bd80650a8e 0x51e3c587830f22 0x1564225852b02c1)) (q (w 0x2f3401e814682b3 0x1e443d581590e9e 0xe7c1d781190126 0x342402f86771392) (w 0x51e0d380cf0742 0x2e1c00c805b07c1 0x27f44f282171592 0x285c307849d15ae)))) (q (q (q (w 0x5640a388e5063a 0x32743c887df0f56 0xe841cf80931286 0x342408c89c901e2) (w 0x33c33b874f075e 0x16e02f801f034e 0x337c1f08b4503dd 0x34ac73a862d0c5e)) (q (w 0x8dc11a87df19aa 0x285c64e803d172e 0x2542d8801f00e2 0x271c684839f0742) (w 0x2d4c1d781190126 0x2a8401ecc290aae 0xbfc02d805f0022 0x2ab4264407186be))) (q (q (w 0x95403c41478742 0x56605e830506b6 0x1c20c0caad0bf1 0xd7c17f805b02b2) (w 0x5666a18aae80e3 0xe8408780f31979 0x45400c83e0821f 0x33ac3ef810f170a)) (q (w 0x1b64557839f1952 0x1d4c643849f1592 0x39d4316862b1016 0x16c46548d2b0f22) (w 0x5641cf83a1060a 0x155c2a28b530e16 0xd7c03880111852 0x8e2087c09500be))))) (q (q (q (q (w 0x1dac36c81eb03ca 0x51c332842d0c5a 0xe7c67587c70fba 0x301c4194115875a) (w 0x44425b8aaf022a 0x43c05e80c301a6 0x2d4c3858305003e 0x4461485570a8a)) (q (w 0x336c02f835f00e2 0x1c602f80110e16 0x233c614842916a5 0x2f3415d88e511aa) (w 0xe8402f83af1a12 0x17c008410f873e 0x34ac1bb8a248223 0x15142ab81159aba))) (q (q (w 0x16c0888c291c52 0xe7c1d0835f05fe 0x1c6038810f0362 0x43e66d870b1391) (w 0x446451864f11d5 0x1c40888f430d51 0xbfc02d805f021e 0x193c496411186be)) (q (w 0x342415d8a831aba 0x4520a3ce29075e 0x15142ab81470362 0xe7c1d08c291c52) (w 0x16c02f810f00e2 0x44088835f05fe 0x33cc01e405b80be 0xf602d805f021e)))) (q (q (q (w 0x2444038cc9f16f9 0x321c24f8ac90db2 0x18b4315880b0ea6 0x32a46958ceb0f22) (w 0xf40d88cf3138e 0x17c08780950b62 0x1c2c02d839f0742 0x2d4c61485570a8a)) (q (w 0x2a0c5be890e807b 0x43c1d78d0904e2 0x155c2a28b5300be 0x243c6f740959852) (w 0x6c469580d5106e 0x155c01e8e29012a 0x17c0878c290a8a 0xf602d839f0742))) (q (q (w 0x33ac1d7809317dd 0xbcc01280711c0a 0x3545be8c4d168e 0x43c4398925133e) (w 0x16c01e805f80be 0x17c33b83a1073e 0x3a741d0839f00b6 0xb244238e90807b)) (q (w 0x197439d405b942e 0x2a5404ac55700bf 0x1ff2087cef51cea 0x1b3c77541118bfe) (w 0x198c39d411594b2 0x56614d86b8828f 0x18a0dcc63f1b0d 0x7613e8279003a)))))) (q (q (q (q (q (w 0x2a52031c557028d 0x31ca0a3c98910ba 0x29520f2c6a10dea 0x350454a4125824a) (w 0x1a1a0f7ce291506 0x340211bc2fd0c1e 0x8e637a82fd007a 0x9563888d550e6d)) (q (w 0x269211cc2390d51 0x8e611c8273807a 0x1b6c37088d11e25 0x1a9c0e042798b46) (w 0x28e20e0c75f0bae 0x9f6354899d0672 0x1c2441684ed0381 0x1a8c13c8101092e))) (q (q (w 0x4542d1875f0d4e 0x406371803d0d42 0x169c3aa82d51c5d 0x7742398b3a84f3) (w 0x1d7c0e085d71116 0x20b428c8fc68383 0x190c13c81c10922 0x45439b87350a7a)) (q (w 0xeac085833519ce 0x1a8437e8709096a 0x44208ac6e3007a 0x1cd408781c18c86) (w 0x12643ec83bf1a86 0x40408a8aaf0792 0x1c2477b83990736 0x1b8c01e86a104fa)))) (q (q (q (w 0x4063548abd0472 0x40412a8ef70471 0x1cd43218d8e8203 0x1aa45b8803d0d42) (w 0x8e438486e30202 0x26f40a3410184e6 0x51e0d88f8e822b 0x288a080c1011221)) (q (w 0x9ec40841dd9dea 0x33fa11cc91f1226 0x494578425582fe 0x9e60c48172824b) (w 0x84a13dc4d9027d 0xa5c14883d71e62 0x1f6c1d483e100ee 0x3c3b287d10f6e))) (q (q (w 0x1cd401285f30ed2 0x9546548a2b168e 0xbcc17a855716fa 0xc2c61086d105e2) (w 0x35401e84b50216 0x1de008800f8202 0x4060f8821b18b9 0x263a0f8c2010475)) (q (w 0x2e34639421395aa 0xb8e25084be84fb 0xf435086f504f9 0x3eb213ec6a905fa) (w 0x14cc79287430c72 0x2442183c75b0e8a 0xa9213ec07704fa 0x120c2df431d84d2))))) (q (q (q (q (w 0xc962a78bba8643 0xa4412a8e5b17dd 0x2e34109435b85e2 0xeba1bbc03d00ee) (w 0x35401e830b06b6 0x9f46848cf906b7 0x16021bbc80306ee 0x27b40ac86430be6)) (q (w 0xa5c30a89eb15f2 0x2dcc5be83cf0536 0x1b5436b82f1171e 0x35443089bf0616) (w 0x6d40d8819f04fa 0x1dc01e8377075a 0xf403b8b8d1fce 0x67e18081e482b3))) (q (q (w 0xd6c23384691b85 0x6c60ac827d04f6 0x89c0cf861512b1 0x3c4195833106ba) (w 0xa6c14b851d169a 0x1f4c40283a90ac2 0x28ac5a3844b00e2 0xbbc36a82f117ba)) (q (w 0x6d435486f50616 0x9ec13c81b1034e 0xeac0858159093e 0x354182800f096a) (w 0xf403b8b8d04fa 0xdf41528124801f 0x329c4a48301060e 0x1dc5c684d90d52)))) (q (q (q (w 0x56401e800f1dbe 0x3e13984b504fa 0xbf475883351061 0x1c60fa8768807b) (w 0x106a03bcc150d0d 0xcd418d405380a6 0x148c343412585fa 0x67e178892882b3)) (q (w 0x3a020d8c54b1435 0xf545a441e5819e 0x14fc25d8180844f 0x109c46542738a96) (w 0x83c720427991da 0x9f6007885a84f7 0xc1e18580c106ad 0x2d621adc71d0175))) (q (q (w 0x264c18343778416 0x1fb43878e14860f 0x19cc265835a87af 0x11f4568875a8847) (w 0x10ae65589a28853 0x82618382091c11 0xc1e2358f070d35 0xca2216c17f1f81)) (q (w 0x25c221bc2fd0666 0x197c50c444b92ce 0x31cc19c8eb088cf 0x23fa19cc2fd133a) (w 0x276a234ce751c52 0x42409b446b808e 0x4de32f8b7e8213 0x32406e82731681))))))) (q (q (q (q (q (q (w 0x2dca246c3d5174a 0x16fc67c81890136 0xa446848c0d1bc6 0x6d42aa8c291a4a) (w 0x13267148e14893b 0x132e3a982911b75 0x1a220f8c2b903e1 0x36f221ec435087a)) (q (w 0x1c8c3a244ed89e2 0x142423780a489f3 0x38e41308362814b 0x15443f6446f86f6) (w 0xc042cb44ff8e76 0x143e39185688a13 0x1fe2270c59109c1 0x192c39945198fbe))) (q (q (w 0x8b42fc45238e1a 0x1d2c2118efc8a57 0x1a4410e86188847 0x158636e8fac8a67) (w 0x23ca11fc43f047d 0x67c184438f871e 0x2a546f5889a8acb 0x15a66f48e171f02)) (q (w 0x12946b68eb91245 0x155461a44a5894e 0x165e5318b4e8b03 0x166e17887170db1) (w 0x5421f7c45d07dd 0x3bd43f641518a6e 0x1b62031ce2900c6 0x157c2f7845d8a3e)))) (q (q (q (w 0x2ba473a8735089e 0xbc4626871105e2 0x174e32c8e608b6f 0x1f920eec9cb03b9) (w 0x7f42e940c18182 0x175e1f38bf68ba7 0x1b62230c48b08c1 0x1a7c361448b8c5a)) (q (w 0x16fc04d82408bff 0x131a301c1b30082 0x131e26e84db01e6 0x3274307c27b1c11) (w 0x4620a3c1470182 0xe7c179830f14ea 0x33418583af0742 0x80409b4619834e))) (q (q (w 0x5fc14b812a826f 0x122a095c23b0482 0x1cdc22781dd096e 0x13d225bca3505e2) (w 0x18b625a861b801e 0x5e61bd846f02f1 0x1062237c6511cc1 0x197c6ab463f9602)) (q (w 0x15b62b68b6a8c9f 0x1cca32bc55b1d9d 0x143232dc70f0a82 0x5c7df450d86a2) (w 0x4641d781850126 0xbcc18781b50226 0x80c3b846638616 0x38440504203942e))))) (q (q (q (q (w 0x82610484c88143 0x132625684f709a1 0x3af2332c3730769 0xed2307c0c10c1e) (w 0xd4c1da466985ca 0x19ee14d86ba8cef 0x19f66f284cb0d71 0x18a348c27b0fd9)) (q (w 0x94187435786ae 0xcba34cc0dd168e 0x32c45198cf11faa 0x1a861608bbc865f) (w 0x1cec2a887f11781 0x1aae32d8de916a6 0x6746f284cb0d75 0x16442a985bd201e))) (q (q (w 0x67623e8e5f12de 0x1cea375c6511cf1 0x1bfe2a686ed8ca2 0x1c0e24182c30d79) (w 0xd64382c30106c9 0x24bc57390008e0f 0x314a3a7c3890e46 0x3241ab47558e22)) (q (w 0x1a721abc30b01ba 0x7cc25b469d903e 0x12de3888b590e6a 0x1d961a98373076d) (w 0x41e083856f1375 0x1d4c435868b0c4d 0x189e01b8035197e 0x211479784090a2d)))) (q (q (q (w 0xd4019885b001e 0x16f2204c3010216 0x1c541d38c4b0366 0x189c07a82970e26) (w 0x2154013812702ea 0x164437c86871096 0x20c429892710f2 0xcc01a808100f6)) (q (w 0x49e41e86fb10be 0x2dec3a28fa916f1 0x1dce36d808106e6 0x15dc6168b2111e5) (w 0x95c59047918a7a 0x30fc3c8820911e6 0x21d43858de3105a 0x20e4093886f0ee6))) (q (q (w 0xeac19d83331062 0x1b6c4258855004e 0x214c49388790b22 0xd4040807b0106) (w 0x20f437d885f0066 0x15043e58c9a824f 0x29ac2de84450d2a 0x21d43858eb7197e)) (q (w 0x6d42c8884b10aa 0x18ec1324257958e 0x29ac29e87470a1e 0xc04041837906ca) (w 0xd449388790db6 0x6d437d885f0066 0x10fa132c98f158e 0x38f444887738c76)))))) (q (q (q (q (q (w 0x21bc416837f14ca 0x143c41a8bd70c32 0x99441c8a6b0a7a 0x49c56381b504ae) (w 0x9c204851b0806 0x1b6c180884b10aa 0x21e47e286f90d0e 0x1ec0418853124e)) (q (w 0x263c01980350102 0x20f437d885f0dde 0x2f433141278216 0x29ac29e84d104af) (w 0x9c5638897036a 0x21e44c7884b10aa 0x3c9429a87728813 0x10241b987450e86))) (q (q (w 0x20c42989270602 0xcc01a808100f6 0x1bec42f86db0dba 0x992204c127107a) (w 0x214c20488390666 0x3f14040807b0106 0x14f45354265907a 0x3bbc56384d1036a)) (q (w 0x1bec42f86dd0666 0x1ec04180811376 0x3b840fd84a48813 0x219c2cc85dd12c6) (w 0xf8c1f483cf10a2 0x10fc79384410aee 0xdec61389831122 0x102441c820911e6)))) (q (q (q (w 0x378c4dd8695105a 0x1c2c0868eb71e16 0x9c093826510ea 0x1b74180884b10aa) (w 0x16447e286f90d0e 0x214c4938879131e 0xd4040807b0106 0x20f437d885f0066)) (q (w 0x20a419e801a821b 0x20c4298927021a 0xcc01a808100f6 0x216a086c83d1f8a) (w 0x20b46ba812789ea 0x2b1c41c883102f6 0x20a419e83370682 0x21e44258855004e))) (q (q (w 0x3f140198035124e 0x18ec7f2843e82f7 0xdfc53283651122 0x178c6b142658106) (w 0x21541f98c190abe 0x51c43343e39096 0x140c5538aab10de 0x30a422783e310a2)) (q (w 0x54c132887516a6 0xc44258855004e 0x3c4dd85b1006e 0x20e403d80830102) (w 0x18644164147958e 0x21540138839028e 0x2d4a0a3cac71096 0xaa43d1887506d2))))) (q (q (q (q (w 0x23cc3d883af10de 0x10d403581a7179a 0x23cc1ba8b2d029e 0x1ec41681a7179a) (w 0xf3c235414f8102 0x3bbc28184d510a2 0x20c40a7856f1516 0x3c4dd8147066a)) (q (w 0x20c040807b158e 0xd449388790602 0x1a1c36d86dd0066 0x217c0bd8fc50df2) (w 0x31ec20841478df6 0x53e0e983f3008e 0x23cc32184611641 0x9c34785d30faa))) (q (q (w 0x214436d8c3f0756 0x20e44d085af029e 0x3f1419d88310666 0x217c086817b028e) (w 0x1c2c37c86870df6 0x20c429892710f2 0xcc01a808100f6 0xf945904265907a)) (q (w 0x174c70088f310ce 0x21440f1886f04ca 0x5ec1998839029e 0x3f1419d883110be) (w 0x1b6c61f86f90d0e 0x249c4d085af03a6 0x21d437d8033006a 0x43441e81470542)))) (q (q (q (w 0x20403d808310a6 0xeac1508875020e 0x4340a383331072 0x20403d808310a6) (w 0x2142083c83d1f8a 0x1fb428186951b5e 0x14f42ae86d509a2 0x30a452e830b1c2e)) (q (w 0x215401388411376 0x20c040807b1096 0x1d145bc8982829f 0x3340a7887506e6) (w 0x20e408380e9105a 0x51c19d83331062 0x3f14086817b0216 0x20c429892710f2))) (q (q (w 0xcc01a808100f6 0x1be434386db0dba 0x41e41e86fb10be 0xcc2086c61b10b5) (w 0xcc4298301020e 0x20c040807b006a 0x3bec1984107907a 0x20f401a8033028f)) (q (w 0xe641228202829f 0x8241cd8d2517d2 0x1cd44258855004e 0x5ee38887370a82) (w 0x205416f862904cd 0x5dc0cc8dcb10de 0x15040bd8845070e 0x23cc321844f0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x82439a87370c1e 0x3994185882d017a 0x263c428858902a2 0x13c42798ae109de) (w 0xcc5408e67095a 0xdc4258855004e 0x1c441af883d0106 0x41c0a7883905e2)) (q (w 0x53c508883882a3 0x53e0a8885b020e 0x53c414833d15ad 0x53e41e80350066) (w 0x7fc43185a303a1 0x3c41484e9134a 0x54442d814f158e 0x21d4388883d006e))) (q (q (w 0xd04418414f820e 0x3740e684b70262 0x2104185882d017a 0x212c42a80270066) (w 0x41c178883d0062 0xe642b3882c8263 0x4cc0cc81cd0736 0x9c019830b017a)) (q (w 0xbc4018884b10aa 0xd0456b41338a0e 0x26ec09981519062 0xcc6b788390262) (w 0x21d40838035107a 0x4c603d80830102 0xe6454a80b30915 0x21540138e110142)))) (q (q (q (w 0xbc41cd830b1096 0x1cdc227854102a2 0x4c44c78b590e6a 0x35bc41c81070e22) (w 0x21d401a883d0066 0x4c67e2883c8143 0x212c42a80271a99 0x2cdc31586128267)) (q (w 0x21441f98c190abe 0x219c40885d70d0e 0x215401385b10b6e 0x26ec41e80371096) (w 0x113c03d80830102 0xde0838ef3105a 0xdc4c782491a49 0x2d6441880bd01a2))) (q (q (w 0xbc4099830b0182 0x1cd400780350062 0x1c4442f8ae10e6e 0x51c41c4031820e) (w 0xd401980a10062 0xc60a78875107a 0x20f477d83331d61 0x190c3008866806f)) (q (w 0x20c45ac8735040a 0x41c388883d0676 0x20f401a803315ae 0xc442280371072) (w 0x3bcc416403190ea 0x4ce51c88708143 0x53e3378727087d 0x2040078f351375))))) (q (q (q (q (w 0x10a20a8c07b0106 0x29443788510582 0x26ec418871d0846 0x20c0408ae1001e) (w 0x3f3443340a580f6 0x20c40a8898f014a 0x4cc1a2834315c2 0x20f443883391072)) (q (w 0x269438e8ac7020e 0x51c1ae40a58062 0x1bf441e80350066 0x20e20a3c0a50267) (w 0xcc0a38d6f1f9a 0x8c4083883d006a 0x6bc1cd856682a3 0x2e0c4798fb9105a))) (q (q (w 0xcc6b788390732 0xd44258855004e 0x51c0188107107a 0x2b1c118815110ce) (w 0x51e01889a50e3a 0xe640fb82bb1c09 0x3f0c1cd8b59106a 0x33406883af105a)) (q (w 0x2b84178830b036a 0x20c401e83411072 0x212c42a8027028e 0x2b1c0188107107a) (w 0x219c7dc88f2804f 0x51e4168fcd1706 0xd0441c8831181e 0x216c00788291ade)))) (q (q (q (w 0x20f401a8033004e 0x269438e8ac7020e 0x19fc0a740278062 0x2d6441a820b10ce) (w 0xc2c066882d1f86 0xd0441c8ae105e2 0x41c41e8831007a 0xc44d2871d1442)) (q (w 0xf41188132807b 0x296052802710c6 0x3f345248f9d10cd 0x2946b7883905e2) (w 0xd40198a21007a 0x218c38e8107107a 0x9e4d28031004e 0xbc418580db028d))) (q (q (w 0x35bc1a088391062 0x9c42d800f1052 0x41c41e80350066 0xc44d2871d158e) (w 0x20f401a803315ae 0x9e0838ac7073a 0xf619e8c4d15c1 0x41c178885b15ae)) (q (w 0xd401380371072 0x20b2052c83d0066 0xe2c41641338396 0x23cc1978866828f) (w 0x2f41848b83040a 0xe2c2bc82f10616 0x20c45708d71105a 0x2947e2833b067a)))))) (q (q (q (q (q (w 0x20e41788031107a 0x9e0838027006e 0x20e4018cef315c1 0x20f40838333067a) (w 0x21ba01bc82d0262 0x10fc2c8866d0c4e 0x3c942ba856b131e 0x217c36d87430e8a)) (q (w 0x1bd443c87170df6 0xe2c083883d004e 0xfcc5a54037806e 0x219c1e783e710a2) (w 0x7cc29e84d5165e 0x26ec05e80d1040a 0xe941d18c290182 0xbc401e830b0612))) (q (q (w 0xcf441c883115c2 0x20403d83330676 0x1be434386dd0106 0x21d408386fb10be) (w 0x9c37a8879006e 0xd40198ad7107a 0x94c43c4033907a 0x41c01386f50066)) (q (w 0x1d744d24027907a 0xd61c388f28067 0x23ca01bcbf309a1 0x190c2f2403d901a) (w 0x2061a3876c80f7 0x20e0728349063d 0x23ca052c54d1879 0x151417140d1980e)))) (q (q (q (w 0xedc16c8358820f 0x19b43a041318772 0x5460078ae0829f 0x26920bdc34b11e5) (w 0x1d6c4d241cb8ec6 0x7465078686839b 0x10020f1c60b07fd 0x1a8c34341ff8c16)) (q (w 0x82630f86868407 0x1a1a122c6210d0d 0x182c2d642498c46 0x99637b868684a7) (w 0x1a1a133c6f10d0d 0x1a9434342a18d3e 0xce61fd8686865f 0x1a1a1a1c61d0d0d))) (q (q (w 0x2b14343434b95de 0xda6594868686bb 0x1a1a1c3cb670d0d 0x2bfc34343e395f6) (w 0xf9e71d868687cb 0x1a1a0b5c16b0d0d 0x30ac34343e998be 0xffe803868687f7)) (q (w 0x1a1a200ca630d0d 0x395c34344098982 0x108e305844a8823 0x1a1a214c5970d0d) (w 0x142434344358bfe 0x11067ce8608887f 0xef2225c0791349 0x4162230c385068e))))) (q (q (q (q (w 0x16c4746853d132a 0xf342788e4f134a 0xc22235c0270796 0x1b5c25381ad03f6) (w 0x12641df875109b6 0x177477086130d2e 0x3b5a245c3f317b2 0x14a252c68f1f16)) (q (w 0x3f7c4114053892a 0x12de01380bd019a 0x3c42d8fa91059 0x295435444c1958e) (w 0x130430c89a509d3 0xf343ec8499077e 0x328c0138911158e 0x2b1c007885b096e))) (q (q (w 0x1aa225bc9110e5e 0x3bec63944c18dea 0x265411f44f58982 0x2bd2284c5b10a0e) (w 0x3b407583110626 0x39c5e789108a1f 0x2dc40e0453585de 0x15b400887110e6a)) (q (w 0xf24287853501d2 0x7060138abd0dc6 0xee40cb82a50e0d 0x169c2828131076e) (w 0x74c2b78e8d06e2 0x3b4074875b0eba 0xf345518ec314aa 0x3b601386e30dbe)))) (q (q (q (w 0xa96073830b1221 0x3a41888313076d 0x7047448a410a6a 0x1b7c4d280ed0a1e) (w 0x3a2076c0270dc6 0xbbc05e82a51df6 0x2b84563800f10b6 0xf3427440e981da)) (q (w 0x13e20e0caa301db 0x7044d242a586f2 0xe744d241c1804e 0x2a8c77d8c730e3a) (w 0xeac1e684b7064e 0x122c5f34311804e 0x25f43fe902f155e 0x198c4c785030c0e))) (q (q (w 0x14f411f8823017a 0x2d4c3218c290d52 0xf2421c843b0796 0x10cc3ec8499077e) (w 0xc4e013800f10b6 0x15a44be8047142d 0x3d4049850303de 0x44c08c898f0522)) (q (w 0x69c24e8a691c2e 0x208c05e8eef105a 0x2d4c29e844f1d1a 0x1f6424c83bf1852) (w 0x2444007885b079a 0x208a07ac0270626 0x127441680e70ec2 0x3c42d846b131e))))))) (q (q (q (q (q (q (w 0x9c00880f51006 0x208c12b898e83df 0x2444614853d09da 0xf2407a880303de) (w 0x216c3ec8499077e 0x3d60138011001e 0x5745e680cb08a1 0x1e3409e8aaf0f0a)) (q (w 0x24c74d86a914f6 0x46455182910742 0x20b40d3839d075e 0x14f441180bd1dde) (w 0x216c25b87d90932 0x7be01383ab001e 0x584551813d1d35 0x3bbc41681a7073a))) (q (q (w 0x1aa20b0c00f017a 0xe744018aa31636 0x208c4ca81b514d6 0x12dc1e681ef02c2) (w 0xeac07a800f10b6 0x130418840f5804e 0x7020b0c0f5134a 0x3d441180bd146a)) (q (w 0x9c29e800f10b6 0x3d457481c083df 0x118c0e041ef83de 0x3d4007885b1046) (w 0xc541444257804e 0xcc419588f31712 0x1cd435486430c4a 0x13043ca835f0e22)))) (q (q (q (w 0x24c07880e90382 0x263c154829104aa 0x385c1d781190226 0x3bbc41681a7093a) (w 0xefc21d8257017a 0x3c08587d90932 0x3d44d281ef1222 0x5840084093804e)) (q (w 0x17ac7da40938126 0x142442d800b003e 0x10cc1e484390876 0x24c570874b0036) (w 0x208a00dc0270756 0x12d44168fdf1e56 0x9c076401f804e 0x2af4502867481d3))) (q (q (w 0x14f44be8bb71d82 0x2f426988230a16 0x3a45518a350736 0xefc1e48bbd0522) (w 0x26941e687d90932 0x1cbc00f81af0036 0x24c5708509131e 0x9c21c84330876)) (q (w 0x244401384f4803f 0x269438e801f01d3 0x3346cd401f8036 0x3d627984e481db) (w 0x5862ca817f0b75 0x25d20e0c02b19c1 0x2eba0f7c38b0af2 0x155439d42578402))))) (q (q (q (q (w 0xc4601388208513 0x11ca189c02716b9 0x9c1684315804e 0xc9e013843885a3) (w 0x139a1afc027125d 0x9c2194379804e 0x10e6013884c8867 0x10ea1e6c0270799)) (q (w 0x9c1e4443b804e 0x113e0138a148793 0xb52228c02718e5 0x9c1c342d5804e) (w 0x118e0138e8c870f 0x2dba043c027010d 0x9c0cb446b804e 0x11ce0139000832f))) (q (q (w 0x2b72245c0270e51 0x9c569449d804e 0x139e0138822896f 0x2942274c02711cd) (w 0x9c56744ed804e 0x14160138fa289eb 0x1d3a0bcc02702f1 0xd245e54027804e)) (q (w 0xcc623d83308a13 0xedc1da81c3089d 0x63405383108a1f 0x2ab2053c3b7053e) (w 0x30e214fc1e701ba 0x129229ac34104ba 0x129634783f31bc2 0x65c2a2c0fb15ad)))) (q (q (q (w 0xdcc33b455f86a6 0x2b6411281228acf 0xee2091c35308e6 0x28a081c103031a) (w 0x26543a3437d86fa 0x15ae12e82468ad3 0x10d6172866d0869 0x19022b6c99509f1)) (q (w 0xd3a2cbc71f0542 0xb4c2354599932a 0xdcc3328b7b076e 0x3722235c33b0e46) (w 0x16b6256833904ca 0xd2a2d7c15301d5 0x80c3ac434b89e6 0xed40e183128b6f))) (q (q (w 0x175e2ad87388387 0x5e22ffc0fb1d05 0x10e422782830292 0x116422b842082f3) (w 0x10e614d869a8507 0xff2214c33b0851 0x1004271445780aa 0x2f9c22b83e488b3)) (q (w 0x7560ea838687cb 0x110c1ef85190909 0x134e1e484d288af 0x2b9228cc3c909a9) (w 0x39820c5c18d0316 0x37ea0c6c651040a 0xe0418c4607840a 0xb2a304c33305fa)))))) (q (q (q (q (q (w 0x25e04b87c919d6 0x2052165c36f0a1d 0x24c563450f8d22 0x16ea307cae10c17) (w 0x3c2c1d346198ea2 0x9540e085911c62 0xc3c36882f3002e 0x3340d4830b0232)) (q (w 0x5e06080ed1de6 0x13fa060c3cd08c5 0x26c2c544639cea 0x166227fc5bf0b76) (w 0x162e370871f0e42 0x8143a086432091 0x18761508b688b33 0x263a281c503131d))) (q (q (w 0x141c4c741d383a6 0x17062e0898e8a0f 0x263a2bac575131d 0x15c44c7456f8ade) (w 0x123e247898e8ae3 0x263a2d1c5a3131d 0x169c4c745a18b42 0x16962d2898e8b4f)) (q (w 0x263a2e1c5c3131d 0x12444c745c58b8a 0x124e249898e8923 0x263a2e4c5c9131d) (w 0x173c4c74497892e 0x172e2e5898e8b9f 0x263a288c511131d 0x13c44c744fd89fa)))) (q (q (q (w 0x171e2e3898e89e3 0x263a0ecc1d9131d 0x7144c741c7838e 0x76e0ed898e838b) (w 0x263a0ebc1d7131d 0x17444c745db8bb6 0x17562ea898e8ba3 0x16aa2ecc5d9131d)) (q (w 0x16c423845ab8b62 0x11b62d8846c88e3 0x15f228dc5b10a35 0x16c42bf457d8b62) (w 0x160e2d885828aff 0x145a0efc5b103bd 0x140c2c545178b62 0x16c619d83b68b17))) (q (q (w 0x39ca30fc33d0385 0xb40d646218caa 0x188e3ec8c6a835b 0x1232312c71116e1) (w 0xd44380448d8fb2 0x189e696867c86a3 0x922315c58b0145 0x1244365463b8546)) (q (w 0x198e1e484d68c83 0xc4207ac33901e9 0x13f42724665838e 0x1062337c6f30b46) (w 0x187c2b944938926 0x187e00d8ac68ae7 0x24d2176c08505d9 0x91233ac8a701b6))))) (q (q (q (q (w 0x123c2ed467784ba 0x19f63ec8b72891f 0x1fb233fc7d90ee1 0x1f643c546878fb2) (w 0x1a5e3ec878c8d23 0x1fca34fc7d90f29 0x1f643f846a38fb2 0x1b763ec876e8d4b)) (q (w 0x10c2377c7d90ecd 0x1f6462c44318fb2 0x1bde3ec8cfc8de3 0x327237cc7d91529) (w 0x1f6454e46fb8fb2 0x1c863ec8a4c8e0f 0x35b2393c7d91ad1 0x1f646e247298fb2))) (q (q (w 0x1d3e3ec8e048e73 0x31f23adc7d91c29 0x1f646fd47638fb2 0x1db63ec8ebc8ecf) (w 0x3bb23b7c7d91e01 0x1f6416347718fb2 0xb9e3ec82e6858f 0xe9a3b9c7d91c89)) (q (w 0x1f6435a43a78fb2 0x1e2e3ec8aac8d6b 0x285a3c6c7d91b75 0x1f646f747918fb2) (w 0x6063ec81808f2b 0x43a275c7d909d5 0x1f6402d410f8fb2 0x1e8e3ec8a2280b7)))) (q (q (q (w 0x9ca29cc7d90a71 0x1f6464d42738fb2 0x132e3ec84ca8f4b 0x18a3d4c7d91991) (w 0x1f640ee40638fb2 0x1aae3ec86aa83bb 0x672095c7d90255 0x1f6414f419d8fb2)) (q (w 0xd5e3ec8356853f 0x181a04bc7d9012d 0x1f6428746078fb2 0x5e3ec80168a1f) (w 0x118a1ebc7d907ad 0x112403244638fb2 0x132408440138026 0x11266b3804c8213))) (q (q (w 0xf7c264c7df0d0d 0x1ec61c28c0887bf 0x3d613284ad01e9 0x1b9a2dbc2670b6d) (w 0x199a373c2fd08f6 0x1f42ff4667888e 0x1b64059830a80fb 0x17fe13d85ef05ea)) (q (w 0x1b223dac36f0769 0x173c1dd46c985aa 0x1ede248841e8b9f 0x20023e3c65f16ad) (w 0xc423e4c5630dde 0x1b1a3e5c1c703b6 0x62c22747d385a2 0xdd419983b7076a)))))))) (q (q (q (q (q (q (w 0x99419c85308fab 0x6420584568673 0x9042fe86bd1c6a 0x115e32a82010572) (w 0x14c610683d90bf1 0xc4a3ecc2fd1605 0xdb468383b50316 0xec120418b8666)) (q (w 0x124430e403b8586 0x1f7e18084508fb7 0x113418483570a1d 0x30f439d8b3d0e1a) (w 0xd5e4e58ef50e6e 0xc3a232c9cb08c9 0x172012c0250046 0x7e43d1405d8d4a))) (q (q (w 0x128c06c84b90fcf 0x1fa625e84c50942 0x1dd42a385590d45 0x178401080c7097a) (w 0x3c3c2fe8d650da6 0x1f9a3f6c3d50bea 0xca23f3c6610c9a 0x10823f8c2fd04ba)) (q (w 0x1ac418347f38922 0x10340c3829916a2 0x2f643098bb51696 0x17741ea8ba9186e) (w 0x197c39d47f587e6 0xd0e1a186c48ff3 0x6f2362c20718b5 0x130e06c83dd0986)))) (q (q (q (w 0xc247218dc107ad 0x19a2400ce610c96 0x65c1da48058676 0x16c619d85b1038e) (w 0x16e2405c1d90775 0x23c2de40998132 0x394570408d811a 0x154285813a811f)) (q (w 0x1b343068d3a901b 0x26604c85ba8c1b 0x822130c26111e5 0x3d5c45548118796) (w 0xb4c2394813928a 0x205620285b885a7 0x18c41fb87e30d0d 0x18363a686d90c1a))) (q (q (w 0x34ec3f087130d49 0x256a1fbc60d07ee 0x5e645f890302f2 0x30ca306c4910d81) (w 0x12442ed46318a22 0x141c331481b8a06 0xaec156867e903b 0x208631c8742903f)) (q (w 0x7dc3b5881f0ee1 0x2e323b8cb590736 0x49e00784b5024e 0x18a1abc54d06ad) (w 0x714188406388ca 0x17fc3ad446583ae 0x154439a864b1002 0x48c1dd475b8e6e))))) (q (q (q (q (w 0x90c04348018682 0x1ff2043c6df1002 0x2af448888f31d6a 0xf2430282d905ca) (w 0x21c12782fd08b2 0x30944db40878682 0x91a127c9b3135e 0x29f22afc3410abe)) (q (w 0x48a411c08716ee 0x16440ba412385a6 0x3ec56b8217134a 0x208c22c8341032e) (w 0x2ddc18848019002 0x2afc1dd482581f6 0x2092414c1230682 0x20a2412c55f044a))) (q (q (w 0x144409c48019002 0x90c1dd482980aa 0x90e2af81230682 0x20ae4d98bd913e9) (w 0x27e2127cbd9049d 0x20ac12789af094a 0x85c1dd82e507d6 0xfae3668614849f)) (q (w 0x20044148507049d 0x4e42af882308b2 0x48c41283410486 0xd040438b9c8247) (w 0x2b1c043c1231006 0x443b884408247 0x1ff43f589cb0d32 0x12644888aa30792)))) (q (q (q (w 0x3fc45c9885b077e 0x90e091880314de 0x93e4018ff110b5 0x13c22cce0d0b75) (w 0x1dd405e89070ec6 0x79c0fd811f0b52 0x42c00589a51dc2 0xc8c2c483c31282)) (q (w 0x93c1ea8b511dce 0xfc45d8850112fa 0x18545ce86e50c2e 0x85c0918ff10bd6) (w 0xffc2ee834115ae 0x2444121880301fe 0x2a22027c80314de 0xd045ce804f09fa))) (q (q (w 0xbf4204404f9006 0x48e3458244823f 0x90e02a85110f6d 0x2692127c6a50b39) (w 0x432191c3370fb2 0x4361918f6101ca 0x124c09c83f10cd5 0x4e61888fed03ae)) (q (w 0xeea0ebced11305 0x19941dd432383b6 0x174c44043238646 0xcf4199887f113e) (w 0x102669e8ba887ff 0x265428184910ba1 0x8b2249c5890b22 0x380c17982f5004a)))))) (q (q (q (q (q (w 0x87a012c3091c86 0x8b630986170532 0x129610b8c2304b9 0xc4a2afc09b058d) (w 0x29c1da459d838e 0x4e451e813a814f 0x127c288807f00a2 0xedc2ce83b480a3)) (q (w 0x4ee1c28cf68273 0x157e35c855f0d6d 0x5600a80210479 0x1a1a2cec9230a71) (w 0xf8230bc70d0e1e 0x1c443ad43e18992 0x162c27a852e8993 0x364c579452f8dc2))) (q (q (w 0x2e007800a8b17 0x1996072834d1019 0x1eba190c1b70641 0x26c3d246338c66) (w 0x19ae0cd86f88137 0x1a1a372c6511aad 0x30a42ff85ef08ba 0x2d4c325865d0612)) (q (w 0x2ae4361445d8e16 0x64c2d546c38d5e 0xb4c3b241938a6e 0x146e256851a85a7) (w 0x1e8a29bc0d51e1d 0xb9c29b45ab9972 0x1dd61bb89108ecb 0x39c3d7c57909cd)))) (q (q (q (w 0x28d40908aa28f6f 0x135a090c7af017a 0x244228dc4d50a36 0x48642d81210f6e) (w 0x1fa228cc6e10a31 0x198432683d51a66 0x205c2c786a48f5f 0xa64632869b060e)) (q (w 0x17744a08c6d0c26 0x14a405787e68f6f 0x83413a816302ca 0x25043db84050bf2) (w 0x58e330864d0bba 0xa640c48751060d 0x58c1e18bad18da 0x27c40d785bf0b76))) (q (q (w 0x3b0432685dd1282 0x39c2bc8ab082c7 0x34cc45689850722 0x197c4cf864302c6) (w 0xf042fc820b121e 0xe744a340e78bba 0x14f457b812d134a 0x17e4105890f01ce)) (q (w 0x190c2ee83c1133e 0x1dfc3de40e78cbe 0xeba096c22d2026 0x17742fa85f904e2) (w 0x59614d8b0c82c7 0x12f425184a10f45 0x22042a4887a84e3 0x59434b42759126))))) (q (q (q (q (w 0xe460db81a31282 0x236213ac04f04e9 0x236c43e88a1164a 0x2c9449b452991ca) (w 0x220c453885b1286 0x12f213ac52904ea 0xfcc60d45298a7e 0x1da4254852904ea)) (q (w 0x6bc0da83910d4a 0x193433080e702c6 0x82c10681f90cbe 0x25042fc85f50402) (w 0x3b043ca40e78bba 0x205c403869b0ac6 0x137a0b1c6a50dba 0x6b42538633016e))) (q (q (w 0x58c3268b5703f2 0xf541e0894113e2 0x306c07383d907a6 0x17741f986130532) (w 0x61c7c2439197b2 0x158c30c418789be 0x205c40386b50d36 0x129e35286dd0d46)) (q (w 0x27c425381450721 0xf4c1ea83c11282 0x184c14c8c1b01ce 0xe465ec85dd07e6) (w 0x118c0fc87bb0459 0xe44125865f16ae 0xf042ee83f31836 0x11a402e439181ce)))) (q (q (q (w 0x17ac32f8aed0cb6 0x6242de405d84d2 0x68c231c22d080a 0x11fc718809c88d3) (w 0x1a5c04682bb036e 0x1ee440484690b3e 0xeb42dd408d9282 0x1a5434f880f0b3e)) (q (w 0x16ea04ecec11282 0x2740d184698312 0x1f3c2b18ec1003a 0x2d5c0fc808d0f0a) (w 0x58c31a86950722 0xf041ea83d300ba 0x27c42ee894101ce 0x17744a081630c9a))) (q (q (w 0xf041e9805d07aa 0x1a5a00ec9f101ce 0x16f2046c1a3036e 0x3b0423f809d8a3a) (w 0x206437d869a82c7 0x1b640f58c6c88ff 0x16f4290851f080a 0x17742c784630b76)) (q (w 0x31b40f5822c88c7 0x16f428f84050db2 0xc1c3a8874d0b76 0x250423f87bb08c6) (w 0x58e0b1842f0bba 0x116c0e713e2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,66498742336049359281422377),(5,1026937271796539457),(7,5704785945),(8,2064508),(9,9887819639268466335753),(10,22542538678277),(11,314466088864870721826681200646),(13,16979583041),(14,151102486772105966109566497530794597482524),(15,16980287553),(18,3726620644844004212742),(19,9334921798841735159961),(24,83566843568157),(25,137455464071294),(26,106115556941868),(27,8117540287062321045652),(29,508929300297293829),(30,869294245227429932),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(39,100616656592982),(40,4077219940631305419997483616624725),(41,8892235975917911220369),(43,92369178460297),(44,109961968525449),(45,18611342099258987767647473687058432016),(46,2535578532576676901674782468456493),(47,68726255485005),(49,4612068860683155251206),(56,973051398690409051113929097220),(59,140203907399782),(60,8523808833),(61,139101174456429),(62,534850550051491080441796223129),(64,1139516821147656361),(65,959372836119945369),(67,106115154387097),(70,14462684238689358585862),(71,117110136283160),(72,76471310360148176395403288),(73,532505),(74,68726255427661),(75,980482362844958496334863867910),(76,53332622934033),(77,277330608654923735874344075313),(78,436900297253191712),(80,85765866823705),(81,1139548158973935712),(82,68725986992196),(83,869298094524915863),(93,1139548160853319900),(96,14765719765),(101,184665178854596613),(104,102816485113900),(113,55528894341140),(115,31133566534268891171397677),(116,17114808372),(118,436878302859436054),(122,999917329072070758),(123,1252017190694215698),(124,1252047977422446610),(128,463903200232415267),(129,7121289989249203110039),(130,117658348617879),(131,68725584338964),(132,544758907138968248728580948104),(134,824258248282677313),(135,309515538334534093508253450246),(136,15839297636),(138,529870376669163829950157144080),(143,824258248953741414),(144,16979828820),(145,135251071197286),(146,100617462030484),(147,139105065934913),(148,1139516820946264233),(149,29015990742849554456215576),(150,2089330847489301046604516062068740),(152,614076597093140548022275670168),(153,106113677860892),(155,68726255099945),(156,1085473625686343776),(157,1139516820879220884),(159,14361993223),(160,3726634162791054057501),(162,58830650449961),(163,139101174472732),(165,46732801245213),(167,1139548160853369052),(168,10201243713),(172,17114734694),(176,69825498677279),(177,1248992833604487001892412021238767540163117088),(178,6913015855),(180,8892235966570518880409),(181,130856313757798),(182,596752388641456837677311918232),(183,55617339782617703834640457),(185,51682885648415),(186,572019281996005414),(188,594277716898301747718663798812),(189,1121502422235496492),(192,250091091570799508456984330244),(195,3800421137436625125407),(197,1085473625619226805),(198,563012082606710825),(200,117658147291287),(201,122609909063777),(203,106114751733918),(206,314470925711950906702401085446),(207,102266795630643),(210,184663529318678545),(214,19948973304261590514810884),(216,454916894383251476),(220,131403183644839),(221,549494685379813411),(222,454917444138770437),(224,25994340245071138465660932),(225,8892199941622528745625),(226,88521357598816),(227,106113677910112),(229,1126035162746568830),(230,137455464202366),(232,6789226074625289551974),(233,106113677893728),(234,7121267469051036377190),(235,611599205820410789887447711896),(236,106113677860960),(237,106113677795424),(238,2535563669437265172788473585778692),(239,7084274890716363227233),(241,13423403111),(242,562997787881611289),(243,46733808017427),(247,9335011874131072122980),(248,508962286250303526),(255,14362927207),(257,140203907735654),(260,135255903748198),(265,140204511518816),(266,121509256028245),(271,1324083581899038754),(272,68725584339012),(273,1324114368627269666),(275,454910296507981849),(276,74355690216292848236699656),(277,100067236446375),(278,151102486772105966411797952434451891159072),(279,100067236438119),(281,14647012061240600272902),(283,100617462030438),(284,55314997836400238071971892),(287,8634067138275356352716),(289,8892235975916099149920),(290,135255903486054),(292,130855172620390),(293,563006585048506409),(295,311992929976338370547667189790),(297,1080995317913337959),(298,2080579604),(299,3984951630217771065385),(302,100616656707686),(303,737829794609565677363315097612),(304,102816082649132),(305,92365755162661),(306,16577650790),(307,17114783846),(310,53332488216599),(312,2150163224646783453100124716187652),(313,2048763558447101491265794411118596),(314,37479873626365141144797208),(316,76471421103678956757155880),(317,119989614136321549866778630),(318,14227611673),(319,1085497266528428201),(321,995414278663643272),(324,68726725287965),(335,2048768509300564448245748093591558),(336,132507192090726),(337,100067035119783),(338,139102986395829),(347,69827377766485),(355,158471136067117589551607054342),(357,869297544769151129),(358,6789226074075802443912),(360,132503030833310),(361,9334921798841332474009),(362,132503030800542),(369,50583642480660),(371,2292182186669716159834600509743110),(373,237708971094869580593655521284),(374,1080961228892078239),(381,14499402079304820211730),(385,619044377214654560521313239220),(387,311994743918519630106273644550),(392,11678236816),(393,132504104607902),(394,131403519107230),(398,16040419373),(400,508960090381361169),(401,869295894964846688),(402,436896998315237396),(403,219),(407,132507191599206),(408,824256599484973158),(412,8154447287659701805158),(417,72846488431842334396964966),(421,7933059333877948137574),(423,70730277996751719241498825),(424,136905707921561),(427,37783064370525570177867782),(429,1148557009375502556),(430,118210990227558),(431,7121285486199130292377),(433,103366643761306),(436,9076869997054728151076),(443,55529297059885),(444,8191327264458147430550),(446,9335178518314414874720),(451,7121267469050499432550),(454,454892702442692633),(455,139100905971756),(456,255046177048793809619652026396),(459,55529901039657),(467,2361444475503990931462),(479,67),(484,197),(485,199),(486,211),(488,436884901003075613),(491,14610384314612012646466),(495,262470492258837264976979705860),(496,262473514794747230434431090692),(497,140204511731814),(498,963870936913879142),(499,1108018015256232038),(500,1071974922304405606),(501,67627347927078),(502,125358017413317),(503,125358554259597),(506,828762948696875110),(507,172880392020399584175219408647153823268914),(508,179227241136199),(509,968384433085554790),(510,14362935495),(511,623980117296747624976764706840),(512,100617327812710),(516,5172633493303557025223474995077190),(520,6752301057431114416230),(522,572010484829143062),(526,46732801318917),(529,8412580045369423429668),(531,1139511323186798761),(532,106115154387046),(533,139100771688560),(534,2080579592),(536,1824016129241743426),(537,205),(538,9335137998012799066214),(539,1107991623487627430),(540,1648386740367253610),(541,235),(542,1135037413527871660),(543,842274297670320230),(544,139103590449196),(546,53332622811168),(548,207996898847158481117142654980),(549,17046634561),(551,106114751766686),(552,16779231410),(553,454911396825112612),(555,4169419077002918731817),(556,455608181404310030359827562588),(558,38388006913682753490141190),(560,9334921795542730481824),(562,95668317397088),(563,68726255214637),(564,53332488224799),(565,1139516821147672745),(566,941364485729419361),(567,563012082606710820),(568,1144036915529629793),(569,106114550341785),(573,16577388646),(576,9335178522162772082732),(578,12396644407632368042000),(579,12396716465226405969936),(580,12396716473473078755344),(581,631415917855529282220636446868),(582,30528955996465790372315142),(583,8892321554207039815776),(584,132505178546272),(585,76473450380646053376155735),(587,132505178087520),(588,7),(589,1026913077574344741),(590,9408978994413086113975),(594,824251651749429349),(597,14942268070955837972498),(599,1139531116745236628),(600,139102986403898),(601,8892303531561723437201),(603,117111478624409),(604,454910297178931221),(608,2089207),(609,3726656680787043393541),(611,16949563708186773108130061673681698820),(612,309515538777287487471737020422),(613,2576138394884965890809283632824326),(617,118761551708308),(624,572010484829044758),(625,824256599686324326),(627,14765695124),(628,118760746066073),(629,277327586008310771481005129734),(630,75566756119510180101988509),(632,119311441764448),(634,229),(636,139102986404027),(637,132507057365116),(638,119311441272928),(639,17614238565688953697295518918458474502),(641,119311307448416),(642,120960776331477),(643,119311307055200),(644,9335011874132683276441),(646,1121531561441140889),(647,152464613262181271276534353499174926958598),(648,119310501748832),(649,83022322073625),(650,959367338091946137),(651,9150562459341049495649),(652,138003474981012),(653,614084758264841224042658824289),(657,68726658211932),(660,436899197338927172),(661,18112780208601085385666925855263211524),(662,139101174423733),(663,76473819347059323438211168),(664,454917443333496837),(665,508963387439702057),(666,905324141758062694),(667,3984951630217771130905),(668,20771236167982058110976582817532657668),(669,1139532766214004890),(674,828762947891486873),(687,2292184664664640061592714541776902),(688,9224425999028509573298),(690,102266795630628),(691,9334921798841265365145),(692,9335178530960543547488),(693,828762948562657382),(694,1139527816331092064),(695,121510330343520),(696,139103053652064),(697,1085473625686335641),(698,139103053258848),(702,9298154428528259072097),(703,8154442781860312612961),(704,563012082338209821),(705,9298154428527721807969),(706,1139531664621174828),(707,414379000178581533),(709,66498890031610684910018708),(715,9335137998565373460582),(716,9335178522156933226537),(717,572011034249224245),(718,20771236200171219215490602880552976388),(719,12913288357382577635358),(720,140202699612256),(721,140202699579488),(722,122609976205408),(723,140202699120736),(725,17614238548354468232217242232575541252),(726,65289927318518904304894054),(727,116558434312221),(728,869298094457823328),(731,1148555360108003430),(736,122610379333728),(737,122610379268192),(738,122610378874976),(739,122610110439520),(740,122609573568608),(741,121510599204960),(742,819747494715301925),(743,8006828286427287388256),(744,999920078052524128),(745,563012079385419817),(746,999920078052130912),(747,4612235513112968929309),(748,999917878492004448),(749,990910679237263456),(754,139104060186811),(755,1532083),(756,139104126632036),(767,982961267451935292378220634118),(769,3579082704007775592465),(771,37782658402526766255284230),(772,869295345544568980),(773,1572889),(774,1085498367919333472),(775,1573016),(779,1783494180170465346),(781,116556756066369),(782,1139543212648169574),(783,16980115583),(784,62129185398829),(785,250093207523047761877972361222),(786,68727060865083),(787,21103786612794213684265169410458779654),(789,1139527817203515488),(790,8523522113),(792,60755311598650549368684640),(793,61030076661810),(797,8781541991879001047142),(798,9076626847213796319401),(799,5132068668660256973747293324361864),(800,1085497266058690656),(803,106115020071065),(804,92366560567303),(807,68726255288365),(811,4686036006804833083421),(813,68726725288027),(817,120960776315028),(818,7859218298442515480729),(819,110016824881924623630475308),(820,1085473625686343849),(821,17614096549201299611998955276368740358),(823,9408807866973765705824),(826,954863187030089749),(827,1108016362499154022),(829,62127776071727),(830,4648840740643975331846),(831,1783450743219552262),(832,15301369892),(835,1783483732595408962),(840,1751925545827958790),(843,1765436344710070278),(844,5704687621),(846,10884146518071693852718),(847,1841997538375368710),(848,508960088569225245),(849,1837526928123854914),(850,1769972933713297474),(852,182),(853,309519166071412811203846094894),(854,1144046262788374702),(858,15089873537195483340806),(865,8892402629993032056876),(866,454886104903131141),(868,1085498366040023198),(878,1806001730732261442),(882,68727060865092),(883,1126015367845945446),(885,4612194980716792684564),(886,68727060865116),(887,1751958535203815490),(888,118781131196211020866011172),(891,166075409153982029772783138995967258312708),(892,262470491963644309505084358662),(895,563012082607071317),(897,508966138030661649),(898,1126003273486491818),(899,153825742628452979832212521878988984991748),(909,74960485212607560323104916),(912,2231320101671632279791634856673286),(915,215421515808933400127878594564),(916,32039744327097051387052036),(924,188180789725234124029280960516),(935,1338770269389075937576639440928772),(938,68727060521005),(941,309521885785522507104397991942),(943,17114710238),(944,14832099453),(945,15053020599040051159106),(946,2292162374792941593433916395692038),(947,37782658402526765919739910),(948,14499438098204019703812),(949,14647012050793696116740),(950,14610384323408374276162),(951,2576175535202539399792578196013062),(952,1967557159286619224573112345477124),(953,14610114065644726231046),(954,98962824978477),(955,79791760641907464358526992),(958,3252489),(960,3350793),(962,3219725),(964,4612194980717128228937),(965,30529029805961730265759748),(966,314473947251642101741538902022),(967,1416263395516071695166875080784786096824303620),(968,277313379838514095941922979846),(969,3219781),(970,314468809833462620625152638982),(971,1139548157295591468),(972,3252501),(973,3350805),(975,3252503),(976,68916889258320926084333709),(977,262470491963644302907209203716),(978,277330608654923735874344075280),(979,3219739),(980,14610330273066020192322),(982,9076667379610442473622),(983,269901457335741924980748951558),(984,1139516820744904852),(986,869297544769175725),(987,18611342131452986346548077318835290128),(989,3252519),(991,3350823),(992,3219755),(993,14647012061240264728582),(995,563006585048506404),(996,307041169708493863709141647388),(997,106114550341728),(998,3350833),(999,3219805),(1001,8892402629995650195614),(1002,869297544702107821),(1003,3350847),(1005,9335137998013335388256),(1006,3219821),(1007,137455463784631),(1009,3252551),(1010,3556933651),(1012,17614319695326763841076423937912709126),(1013,68725986992187),(1014,32644723754743981976821766),(1015,532372554500314458727791304864),(1016,9076626847213997596774),(1017,8892303531561588949088),(1018,38084963802051399995957254),(1020,68726255484973),(1022,1867876),(1023,15053110669932885622814),(1025,1753174),(1026,1085473625686335657),(1029,869295894964674656),(1032,16510730342),(1033,76473265944725561641746460),(1034,3579091739247060246597),(1037,8892321552557503938656),(1038,990909026278735968),(1039,14610114067294798987270),(1040,1139548160719151292),(1044,60755311598650549368701024),(1046,1277980),(1056,68725181423645),(1060,990909029164671124),(1067,8855464068462991482920),(1069,1736788),(1091,50583374045252),(1108,1139543211641249949),(1111,55617339782617703767531593),(1121,50583239565331),(1131,102816686710828),(1143,202684525636100104),(1145,1409068),(1147,1148520721666203798),(1155,6789226070776260771984),(1160,1474612),(1184,6913015815),(1191,454910295165706265),(1199,138546988474418),(1204,1085473625619144864),(1205,2398315445104255746056),(1212,1139510222869700636),(1214,1638472),(1215,59380406312996),(1217,135802304028826),(1219,139104396026044),(1221,549497985189953586),(1225,14647012061241271173124),(1226,139103053717600),(1227,436899744678412305),(1229,563017030879158357),(1230,2031736),(1234,2080894),(1251,5704802324),(1253,5704687635),(1254,7121289989798959063200),(1272,4169419077551936512045),(1279,99516071190556),(1283,534854176828936409132123234454),(1285,828761848849604761),(1286,508960089374457885),(1292,8389492795),(1294,69827377856604),(1295,1139548160517480629),(1299,16980517093),(1301,116558433640501),(1302,869298094323663017),(1303,250089580671711853758600372228),(1304,117110270763161),(1306,3959857172),(1307,55528894382121),(1308,17114800312),(1311,101166882299943),(1314,55528894382125),(1315,1026915276597567525),(1316,29140413947945),(1317,563003286043754525),(1323,968380035307593881),(1325,9076798002144061595846),(1327,139104999669869),(1331,9076798002144061595798),(1333,572010485164728352),(1335,118209782390937),(1336,3763460089245669244944),(1339,116010826244244),(1347,1148557009039663285),(1348,972895729294401689),(1353,454892702174257177),(1357,1085498366040219817),(1359,833265447134036008),(1361,1523770),(1364,106115422945461),(1367,1376296),(1369,572010485097603098),(1371,982954919705794484848919207942),(1372,797230050293841964),(1373,7121258459103539544200),(1374,1966192),(1376,9334921797192333541524),(1377,436895897662758932),(1379,1572928),(1382,1139516820946329778),(1387,101167352037526),(1388,869295345141883030),(1389,2271870063785038429046003443376148),(1391,56631627382820),(1392,1245208),(1393,72845197015620544632070284),(1395,9224218816401341014189),(1396,8389361723),(1398,69827377799213),(1403,140204713017564),(1406,1139511872942653613),(1408,1139548159980765381),(1410,1085468676877262984),(1412,1139543210835943593),(1413,139105000063069),(1415,564565947767651419570452988041),(1416,1724168240415099279843836362399750),(1418,8389492835),(1419,88521223381088),(1422,9224218816401005355167),(1423,118780356360881986638880774),(1429,1139511323186798745),(1431,1697253593662491852804),(1434,572019282331623504),(1436,454899299512557576),(1438,8389361715),(1440,454914145604149284),(1441,139104396091436),(1445,40136872591377),(1446,51682885672982),(1448,61030076817476),(1449,8523849836),(1450,106115490046133),(1451,59380540940324),(1452,3959857188),(1455,905324691983769753),(1456,1085478024068276377),(1457,68725651447828),(1458,4169419074803962847252),(1461,1139548159443738805),(1462,1139531116543770772),(1464,68727664943205),(1466,8892235968219786322073),(1469,1126003273486491802),(1470,46732801245209),(1471,68726725320740),(1472,508960089106333704),(1473,32439150157865),(1474,328785314464317460),(1476,128655344099495),(1478,16980598910),(1479,382851052867067929),(1480,534852968530387177594783252633),(1482,139104395681965),(1483,328785314934104084),(1485,3578997135614385790996),(1486,968375087236792473),(1487,454914145604149268),(1489,62126769381408),(1490,454910296172298260),(1491,508963389520060457),(1493,3726679198787327926301),(1495,486444290798067748),(1496,7969961829224420925593),(1498,486445391383535689),(1499,508960090381426720),(1500,3579051196402905620505),(1501,50583374045204),(1502,53330676416541),(1506,454910297112158237),(1508,7859159753297432559769),(1510,35737148137504),(1511,9999654962),(1512,60480052568134),(1513,495452590638293065),(1514,508960088569258013),(1515,62126769414176),(1516,463926292795432998),(1518,50583239565332),(1519,414377898519330836),(1520,508960089106317320),(1521,67626139820052),(1523,108863933456486),(1526,1130504673822130342),(1527,382835107532316680),(1529,116011094679700),(1530,35736879603729),(1533,1112510068736827588),(1536,508967237810921517),(1538,454892702644117512),(1541,68727664812061),(1542,68725986779165),(1543,53332018634781),(1547,414377898519330841),(1550,454889953663721480),(1551,117110136283164),(1554,572019281996062758),(1556,8523849820),(1559,68725651185700),(1560,508966138030923824),(1563,47834460635158),(1565,67626139820100),(1566,68725651447876),(1569,3763523139640452431888),(1570,486445391383207977),(1571,1085473625417785504),(1573,2292174757820739162940200003551238),(1576,138001327235220),(1579,74355727132375414012043346),(1584,328789163828871193),(1585,436871705521192977),(1586,2576128492272046993798200480104454),(1587,8117414157133615890445),(1588,1139543211641413805),(1590,56631627399206),(1595,95668787273831),(1599,2040001),(1600,3557007379),(1602,563005485335552041),(1604,69827377766429),(1607,436895898602283033),(1610,8892199939423304261792),(1611,10847144908894574551048),(1612,563017030409297997),(1616,29140078370836),(1620,1677885447),(1627,572019282264498224),(1628,53332421550100),(1629,62129588445220),(1631,572024230469492830),(1634,1933412),(1635,1139516820946264224),(1638,508960090515742797),(1639,68725181472797),(1641,508962287860965417),(1644,8187830322),(1649,7248584771),(1650,454889953395154949),(1654,663550369827195340507324743684),(1656,9335178527112722612397),(1658,97309530832932),(1661,6571802793738510381642197017845764),(1668,2147688455),(1670,328785315336847385),(1674,508960090381066257),(1678,59380406231075),(1682,53330676416537),(1688,486444291267928132),(1689,6174711875),(1692,486444291267928137),(1693,572024230268117079),(1697,35736879570961),(1699,12953526453),(1703,454910294360227845),(1705,61026049794084),(1708,959369537115234457),(1709,2150158272886626212480041504374800),(1712,1107986675685277735),(1714,59380809375812),(1717,549493036313698323),(1724,38387305919409498479984711),(1726,3726625148993387438105),(1727,1107988325019869334),(1732,215510050996295),(1734,138550948839547),(1736,7859258841836089974932),(1739,8412688192243150422164),(1744,139104396075196),(1745,7121289990348245041297),(1746,572010485164728400),(1748,508967237810782253),(1749,4169459609948582846505),(1751,495452590436966473),(1753,3578997142212260896793),(1755,69826371108955),(1761,51682885673030),(1765,508960090515644448),(1766,106115154485421),(1770,4685981958111746515017),(1771,572019281996062790),(1773,14647106653324711231511),(1774,463918595744276488),(1778,2576145827663652890332513010057222),(1786,454892702644117542),(1790,563009333827960900),(1793,59380406329380),(1800,53330676359185),(1801,117656267792451),(1803,8389353501),(1804,8389402715),(1812,8389484589),(1814,1085498367919104169),(1816,53332622319625),(1817,9335178527112722489501),(1818,62129654865929),(1819,46857153055948558150017808277369405452),(1825,55529901039652),(1830,56631425900591),(1832,14610258206122643292166),(1834,7969822189595405746312),(1836,65288746528717261757423752),(1838,207996898847158477818741964804),(1840,68726724927524),(1841,68726255165485),(1842,563003283292266521),(1843,968391031162069145),(1844,508960090515800137),(1845,572010485097168925),(1846,486444288650280980),(1848,486444290798026772),(1849,59380406329389),(1850,8389484645),(1851,454892702174224403),(1853,16845856892),(1855,954846687443263509),(1857,534850550051423522048869318800),(1858,103915996815404),(1860,1148555360443703471),(1861,10404391531424638001170),(1878,74356833941526190629281944),(1879,563003285104205849),(1881,486445391383273517),(1882,508963389520125997),(1888,436899746289295377),(1891,58337644476375782539436084),(1893,9076640358562769789097),(1894,130299712094288),(1898,454910297112125460),(1903,16712130686),(1904,454917443333562373),(1907,463926292661215268),(1908,1144036915731415198),(1912,139104126631980),(1913,32439150026777),(1914,8389353557),(1917,1482931),(1921,68726255525965),(1925,69827176415279),(1926,1139543212648267964),(1927,486444290798067732),(1930,21103786607843360405955800021114101766),(1931,50583239335955),(1932,454910294360268805),(1933,414377900465627161),(1938,139104999809212),(1945,68726725288021),(1947,8117414157133011845148),(1950,139100905971740),(1952,106115422920873),(1954,454892702174330888),(1955,220702223016165384),(1956,563005484933226569),(1957,563005485268770889),(1965,846777347407552660),(1967,117108257234972),(1968,100617461899412),(1972,3726467505962992566307),(1973,454914145604223049),(1975,1139540462862295213),(1978,119857371897885),(1979,486444288650321940),(1980,572010484829167638),(1982,508960090515283985),(1983,7859182273494592667801),(1984,68727060668445),(1985,6044460151296494579917000215379994),(1986,463922444504809545),(1987,1338767792904755849467804898082820),(1989,101167352037399),(1992,62128917061649),(1996,139103053717532),(2002,1107988325019869207),(2007,16845856894),(2011,436884899660742664),(2022,55529297059881),(2024,72845935074565466910752913),(2028,102258138390553),(2031,121510330073116),(2038,905319193217540233),(2040,118211795673241),(2043,1139548160517644384),(2049,1085497266528592017),(2057,79791797634489647120973828),(2060,563005482315653161),(2086,125357748953229),(2094,83418980732527781374738439),(2104,6308945927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b64636851f1029 0x97c13b81ed03d2 0x82c13a41e98bba 0x1c541d6839d03d2) (w 0xc1c39c87c10b1a 0x68c0db81b5011a 0x250400e842f045a 0xe441ec83d50bba)) (q (w 0x39c1e083d300ba 0xe7412f401d93e2 0x23418387390f82 0x102c3db85bd0346) (w 0x3074308821b008a 0x8040a282b50476 0x17744a089f1003a 0x39c1ec83d30782))) (q (q (w 0x1162c68db6803b 0x17629385210b71 0x16e20f4c1eb043d 0x1ffa0f6c5250a3e) (w 0x16fc2dc81a30d6a 0x1a9438687130ac6 0x9d202ec7cf00ba 0x2d5c1358e291a4a)) (q (w 0x1a9432686371d66 0x18540f486d903da 0x101402e84071672 0xf4c1c8801d0c26) (w 0x250407383c107aa 0x3edc13a41e98bba 0x2e4071825f9c52 0x7b425586a50166)))) (q (q (q (w 0x27604e85be8173 0x2740d181b70cfd 0xbd405b825f0d46 0x2e436c81eb0ed2) (w 0x7a43de87bb0f7e 0xf541e0894100ba 0x18541c883d907a6 0x184c2038b39080a)) (q (w 0x17607385dd003a 0x2dfc05bc1f9043d 0x2dc5ab40b98cbe 0x201c36e80b78c9a) (w 0x16fc04e80b90ac6 0x2ce402e87b9011a 0x184c30a8405080e 0xf042ee8941003a))) (q (q (w 0x7607383d307aa 0x7600e85dd02c9 0x7202ec4050c25 0x1d442cf40b9977a) (w 0x1854202822d0b7a 0x2f340738c6d17b2 0x1a7c407801d035e 0x250405c82bb055a)) (q (w 0x2dc37c41658bba 0x6bc5e6816507a6 0xaec33f87bb003a 0x39c1e080b9055a) (w 0x17205bc5dd1282 0x1762ee809d02c6 0x2c405986330d49 0x87c0d6815d0f72))))) (q (q (q (q (w 0x10e204ec1f904de 0x2d5c32686a5102e 0x10146368613013a 0xe840c481830b7a) (w 0x27c42ee805d016e 0x39c1ec83d30782 0xab400e81af179a 0x399c46d401d8172)) (q (w 0x13c444405d809e 0x13aa04ec8cf125a 0x2d443308729030e 0x250430985f5081a) (w 0x17d2059c3f30bba 0x7e400e80b30caa 0xfcc2ee86130532 0x17e41f98b4b17b2))) (q (q (w 0x2ce2ee85310bba 0x274c4fb81ef1175 0x12744d240b792e2 0x3e643a240b98676) (w 0x5761c488f281cf 0xe141a481d9076d 0x59677d831682c7 0x190c0c1c5e51545)) (q (w 0x6b61b788f2830f 0x7a62ee83f30811 0x23ca0f5c2df11e5 0x26434b41ed998e) (w 0xdcc31541ef9e16 0x87e146825a83f3 0xb0c6e5817f0995 0x17cc63086b31e2a)))) (q (q (q (w 0x191423e80470826 0xfdc26d417f8ca6 0x34ec02286d10d9e 0x11942ec422d8b22) (w 0x5ce2c9817284b7 0x20b212fc6590d71 0x9be008826b8aea 0x9d621983270af9)) (q (w 0x2082146c4f30b59 0x35e429942df8e3e 0x165439085e318ca 0x11f424184790b22) (w 0x5cc6c443078d1e 0x1c4c3c686130d4a 0x1d4c10e86cd0d9e 0x11e4022830702ea))) (q (q (w 0x5d6347847d0906 0xf8212dc49104b5 0x2d8c386844d0046 0x3bd439b873b187a) (w 0x1af414986b6860f 0xdbe67888f28527 0xe461ed8c3b1931 0x741ecc20b0049)) (q (w 0x1a5c7a38c0487c3 0x353a1fbc77b0096 0xae46d4440581ba 0x101e34f87fa8573) (w 0xe261c48a4911e5 0x2692204c3851221 0x3254479440b8de6 0x10be0ec83490827)))))) (q (q (q (q (q (w 0x244221cc5a31349 0x33ec0a1446382c6 0x8c0aa80af0ed6 0x16ec33f87930f4e) (w 0x32e42948e690132 0x1a4c559816103de 0x163438a84250ea6 0x13c46640af8942)) (q (w 0x3fc446d41439256 0x23ca0aac04f11b2 0x1e6c06f4287850e 0xb4e1698566884b) (w 0x93a23cc0870d51 0x33c5dd424f8312 0x12761ee87a288ff 0x23ba253cdcd11e5))) (q (q (w 0xabc12044a98082 0x1df42df808d0096 0x1e942f983dd0d4a 0x30f47088ef507ae) (w 0x148c1c88f4b0e76 0xe0447943918a9a 0xdee1bd88f28703 0x23ca16ec2dd11e5)) (q (w 0xdd447942db85b6 0xe56134839486eb 0x23ca145c28b11e5 0x1a447943d78d06) (w 0xb6616c88f280d3 0x1a121c9c39311e5 0x9a434444ab84d2 0x137e33888f28997)))) (q (q (q (w 0x23ca167c2cf11e5 0xa1447942e185c2 0x19e03388f2850b 0x23ca275cabb11e5) (w 0x2c24479451d960a 0x148657388f28a3f 0x23ca292cafd11e5 0xd7c47942d185a2)) (q (w 0x149e63488f286bf 0x291a227c44f11e5 0x1fbc479453384d2 0x158e6ac88f28a93) (w 0x23ca094c12911e5 0x122c47944fb89f6 0x109e21388f28917 0x23ca2b3ca0b11e5))) (q (q (w 0x3dbc47944ed89da 0x15f659588f28af3 0x6e20b4c16911e5 0x22a447941b984d2) (w 0x10ae21588f28b1f 0x23ca21ec2690879 0x4c4479459f9c66 0x178e71688f28263)) (q (w 0x23ca013c02711e5 0xb2c47945eb8c12 0xdf61be88f28597 0x23ca176c26905d9) (w 0x2e5447946098faa 0x9fe13f88f28c23 0x23ca30cc7b511e5 0x9a41ff46338fa6))))) (q (q (q (q (w 0xffe5ba88f284d3 0x23ca166c2cd11e5 0x1bf4225463592d2 0x19666678aa28897) (w 0x2b1a338c3cd1b2d 0x2b82341cae104fa 0x3b7c28686858126 0x143656386fd00f2)) (q (w 0x14340bdcefb02f5 0x9cc2f082708a1b 0x17f45d285f90ca6 0x9f457046899976) (w 0x1a4e1c0831e84fb 0x24ac49a800f1105 0x1e476f83508d2b 0x216c0078ae10dfa))) (q (q (w 0x1e60bd8ac70a1a 0x2f407083251059 0x1aa2070c0e510b6 0x38440185011762) (w 0x1aa2070c3cb079a 0x3841c7817b9eb6 0x3443f58aa2864b 0x364442d83250022)) (q (w 0x25f41e683c901c2 0x128c06384be81c3 0x210c043882e864b 0x28e21a8c8271076) (w 0x2b1c35489a5067e 0x93219fc3ab0e96 0xcfc307422f845e 0x223400789a8867f)))) (q (q (q (w 0x227c00789d88a1b 0x1c041a286a88d37 0x24da19fc6e9067e 0x70c1db4345809e) (w 0x1a7e189880a8387 0x112a03ec1d900fa 0x7ac1da433f867e 0x1db478186168897)) (q (w 0xcfc63f8ac68d6b 0x1ba629686a8867f 0x44a2e7c5cf0d95 0x3ce07980bf817e) (w 0x162440184cd14b5 0x1aa42dd8a6b0276 0x6a41e5861f0a7a 0x187a266c9951f32))) (q (q (w 0xe3c3a18b8d0dd2 0x3c2c1d346f39686 0xc040ea46fb8b1a 0xcfc4ce41d586be) (w 0x143c60b878e8e03 0x264c0b086a503de 0x2641d3450f8d0e 0x143c2c680450536)) (q (w 0xb6430c429b82c2 0x194c21686f88a1f 0x2cd416182350c8a 0x5d4022821d0d76) (w 0xed20bac68f184a 0x5740f68473059e 0xcdc46b421d867a 0x1460288310846b))))))) (q (q (q (q (q (q (w 0x262a30cc2db0c81 0x3c1c846bb8e32 0xd2e256834a8723 0xcd418d80e50d09) (w 0xbc422e431b85fa 0x18d63e586348e27 0xeac1a98a9f118d 0x1c667e68aa28e2b)) (q (w 0x51468e869d0445 0x195410081f11aa6 0x191e323882c83e3 0x3ab234ec1d31059) (w 0x15bc41645498a92 0x15472c80508adf 0x140427447218a22 0x6cc71a811889d3))) (q (q (w 0x6cc71a8bee8e73 0xd601a882c8e9b 0x14f42aa8f5f09ad 0x176c77485d88ea3) (w 0xb640ae83bc8edb 0x1e3658b882c8eff 0x1fb23c7c5dd17cd 0x2c0420b47938f5e)) (q (w 0x1ebe03b89a48f37 0x1ed61e18dc31311 0xf2410284410ff9 0x2ce1ea80b28f6f) (w 0x1ff23ddc5871221 0x25f46d78a270bba 0x16dc40186850a22 0x1d7c3458ac70e3a)))) (q (q (q (w 0x1ff23dec71d0426 0x170457b40b38166 0x2cc03b47bf8f7a 0x1444283897d10b6) (w 0x2b1c40186850796 0x170405d87bf1686 0x1de38e87bd0b46 0x90a059c6730ff9)) (q (w 0x2ee3428aaf0796 0x25f400f8bb510b5 0x2d0c3218c450176 0x7e56381590166) (w 0x96c4be81e90221 0x1d6427286a71006 0xf34563868500ee 0x3fdc42d83cb0792))) (q (q (w 0x130438e85b7003e 0x7c3ab86c08167 0x3312088c0b30b86 0x216c2d1880303d2) (w 0x3a245c8897d1fee 0x170c38e801f0222 0xf241e580b30b4e 0xf8c03b8ac70d0a)) (q (w 0x7e00f8af70e3a 0x216c03bc7bb1005 0x2ce397853d04de 0x1da088cef31195) (w 0x14f4137885b0426 0x1cbc7fb8a8715ee 0x2ca03bc01f0e3a 0x76433783b70692))))) (q (q (q (q (w 0xf3439f8995003e 0x2f720acc0770796 0x14f438e80e9019e 0x265442d872f04de) (w 0x2442074c15915c2 0x3a45b585e91ce6 0x7c03b86431686 0x8fa00fc6af0e3a)) (q (w 0x2aba03bc9950a0e 0x144420b40e9810e 0x82c5d7897d0922 0x1abc2f48b430c86) (w 0x1dc42d83c90796 0x3aa0acc4630cf2 0x118437181d30146 0xb941c283170f62))) (q (q (w 0x82c5578911068e 0x2d0c3218b57188a 0x5660ac86af0bd2 0x14b44bf83091221) (w 0x190c5f38aaf0402 0xf2c35785e91686 0x5660ac86a903a7 0x216c3fe80cf173d)) (q (w 0x261c29e826f132a 0x19044be872f0e92 0x28455141e985ca 0x2b840f483730716) (w 0x2b82050c15908f2 0x28448841e988f2 0x76407540a1955e 0xb941a384610632)))) (q (q (q (w 0x1b8c2ba8995155e 0x2841c287430e92 0xe2409c40a182b2 0x12fc36b8ac11222) (w 0x28457080eb019e 0x1cbc13785750a7a 0x1a7a109c99510b6 0x2cc27e813501fa)) (q (w 0x7644ca857501de 0x4d61098acd01df 0xe1448880ef0061 0x1b8c2f287431546) (w 0x564397826f026a 0x2a8c5ac89108063 0x1ff41b983850402 0xc427a85270e92))) (q (q (w 0x1592018c0a102b2 0x265442d40ef8a66 0x84e5c180a0826b 0x60e10981590305) (w 0x2b84109c33d0d51 0x4d43fe820516fa 0x2840c1852709ea 0x1bcc48840a18062)) (q (w 0x1d0c0758c50826b 0x265448883850692 0x10243a440eb8aea 0x56401880a101d6) (w 0x177c32685f68063 0x3ae17286408143 0xf541ed83dd0ded 0x60e336860082b3)))))) (q (q (q (q (q (w 0x8fe2ba838b1e19 0x24240cf85cd0611 0x36c0cf830a862f 0x3fdc50f8909126a) (w 0x8fc416866d0e3e 0x151218ccda106e6 0x1db41c4c08518ee 0x76400f84910a22)) (q (w 0xe221c5c33d010e 0x173a1c4c33d010e 0xe2c03e83890626 0x19b418c8087067a) (w 0x3fc50343198062 0xc2c4844389867a 0x67c336871f143e 0x287c1c489090cea))) (q (q (w 0xc6427e866d0e3e 0xdcc336871f1fee 0x764018823f1b42 0x53e38f814e8633) (w 0x165c15084350c75 0xa863ed83fd0cda 0x172c150833d00f9 0x18743ed8435029e)) (q (w 0x53e544838680fb 0x9940a782a307cd 0x187424b807d09fa 0x19b418c8597086a) (w 0x3284088407d8062 0x287c4888ae11cfe 0x20b4336871f1fee 0x36840ae8373047e)))) (q (q (q (w 0x33c5858b9e829f 0x287c42d8913123a 0x60c7ec8ff701d6 0xdcc03e8ae1029e) (w 0x1c7c11f882d1b42 0x274a018c0310cda 0x187a03ec9710016 0xc9c00f89a50062)) (q (w 0xc6005885a803f 0x2c486853712c9 0x1a6c4bb400b80fa 0x9843e5813080fb) (w 0xb645c4828681d7 0xdb409c414f89d6 0x60e00f89b48273 0x400a11fc38d1221))) (q (q (w 0x85c19842a1892a 0xc662b3882c8547 0x20b2057c53f015d 0x48606680d50242) (w 0x8f2198c6e317d9 0x1b6211ec029005a 0xbc466c436d8e16 0x9841b242f18e22)) (q (w 0xdee1bd882c8713 0x11f41d6867b0119 0x15346998357176e 0x1cc03a83a886af) (w 0xc242f9830706ae 0x113435287d11222 0x3ccc61e8b3d0e1a 0x1fac30d87371c32))))) (q (q (q (q (w 0x1d642d854d1a66 0x1102183cc37009d 0x13c3fe859f042a 0x7dc0fd81f3155e) (w 0x49c5ac8c0f105a 0x26920f9c00f15c2 0xe4c24042158c5a 0x2f429e848a86af)) (q (w 0xe2e4e38d33128e 0xac01783070c91 0x1aa437a875c860f 0x162442d8127042a) (w 0x421d6c0750022 0xa5467643e380ea 0x207c1d781b7011a 0xbcc4c987690f0e))) (q (q (w 0x179c22841b78612 0x3dc5a6804f1196 0x7dc0fe87690f3a 0x49c6078771036e) (w 0x3c10a86f515c2 0x9da07bc9cb083a 0x251c14a837f18ce 0x7f4708867d0332)) (q (w 0x233c5e682b51706 0x370c05e853d009e 0x3dc1e189c71a66 0x2b843a58c0f105a) (w 0x20ba07bc00f042a 0xb4838804f12d6 0x9cc07141b78052 0x2d3402788df0936)))) (q (q (q (w 0x14f455e818506b6 0x68c5e685bb17ae 0x10744e581b701ee 0x216c007821515c2) (w 0x3de24f817281c7 0xb0460284050095 0x1dec07b804f155e 0x2b8434083570de2)) (q (w 0xdbc29f806f001e 0x2af46e58393024e 0x20b42dd853d0b1e 0x68c42d80e3181e) (w 0x616131835680df 0x1bc0c280f7009d 0x20b40d185bb0a7a 0x3c5708127181e))) (q (q (w 0x2a8a037c0e310b6 0x2b8407bc34111ee 0x61642d8215001e 0x61451a81f31621) (w 0x1ed4078885b001e 0x13c26c9071169a 0x1bc42d800f15c2 0x38c3db8aae830b)) (q (w 0x24441d683e3030a 0x32e410c8b1e830b 0x1e0437886910ec6 0x101402583f70ef2) (w 0xb0411d8c051c62 0x1a1a0d1ccbb001e 0x32e41868ba5156e 0x3241398458836f)))))))) (q (q (q (q (q (q (q (w 0x1540db80bd01ba 0x2d3407888f71296 0x68c5578341009e 0x33341838cbb091a) (w 0x49c2c78357157a 0x2b845ac838b00de 0x20b40718215001e 0x3da0d1c85b181e)) (q (w 0x3de0278b4d01e2 0x1de43b482190d21 0x8ec120804b0ef6 0x3c183847d0582) (w 0x3bc42768aa28097 0x3dc557804b157a 0x16e44618bdf01ba 0xe2c0d1853d0132))) (q (q (w 0x38c037818516b2 0x303c416800f15c2 0xf8c10a8127075a 0x12e354885b1222) (w 0xbf421b80a70655 0x3143d1406f8666 0x16844d2409981ae 0x38e1c78910814f)) (q (w 0x2ce3a280a30165 0x4a07bc01f1579 0xcf42a240138116 0x49e19a87f08117) (w 0x11220bcc1eb02f1 0xe0404140198032 0x61625085288107 0x96a0d1c15d01cd)))) (q (q (q (w 0xf041ef41f38a22 0x5e049801683ef 0x131a10acd3304e1 0x5840f74219a0e2) (w 0x146232805083df 0x269212dc4f314cd 0x1c944d242638dea 0x99e13389a484e3)) (q (w 0x2692101c2031349 0x16a44d242738d4e 0xc1e2d389a484ef 0x1ab219ac75f1349) (w 0x1d2c23843578e96 0x59e0b3882c86b7 0x20b20a4c1491059 0x15dc416436f8af6))) (q (q (w 0x1a6034882c86ff 0x20b21c1c3831059 0x724416437186e2 0x73e0e7882c8393) (w 0x20b20b8c1711059 0x6fc416406780ce 0xe2e1c9882c837f 0x20b21c9ce851059)) (q (w 0x54c0a6417782ee 0x1ae0a9806a829b 0x160a1cac1530729 0x54c2bf43ad82a6) (w 0x54e0a981de87bf 0x77e3458bd30405 0x2aa1fbc2730399 0xbcc3d140ab80ce))))) (q (q (q (q (w 0x376187830901ba 0x135a0cac19506b5 0x7321adcf5f0ade 0x14040ff441d9f5e) (w 0x10e412d8378886b 0x96e25684f10816 0x1d22124c2030491 0xde629e854f028e)) (q (w 0x2eac0a3836f0e91 0x11b21b7c01f0cf2 0x2d0c28f828b013e 0x51c172848d0416) (w 0xefc3118bab155e 0x1ff400f836f0932 0x25f4488885b09ea 0x2e7c05e8c50813f))) (q (q (w 0xdbe1c28a1f06f2 0x2f410087b1155d 0xdbc3218e710bfa 0x216c3fe897d07aa) (w 0x13d400f809f0de6 0xd4c09983bc813f 0x2da1bcc2e506df 0x13e427a8aa306ee)) (q (w 0x1abc1d581471f32 0x159221bc4b50e5e 0x2b82169c2d3010e 0x380a220c7231fb2) (w 0xb4c22087430c86 0x11262b98ae085a7 0x20bc46788c9002e 0x2aba169c01f05a6)))) (q (q (q (w 0xb4c1b98fd903d2 0x24ea0f4c4370416 0x264400b8899010e 0x237c00f84f510ca) (w 0x1cbc35783ab016e 0x7a427a809f096a 0x61c70140b7813e 0x4841b98448830f)) (q (w 0x2e0c0c389571276 0x13d405b81fd061e 0x2b842b986a8816f 0x3f7c24c83bf002e) (w 0x1cbc05b852702ba 0x115205bc09f003e 0x19842a9806107a6 0x7a605b840880c3))) (q (q (w 0x1b6c28484cd15c1 0x244450f87490dc6 0x7f604f80b703d2 0xf3439e86e70d51) (w 0x2abc1728a2c85a7 0x307c04781a9172e 0x25f416984e7017a 0x7a4488801f03fa)) (q (w 0x1d4a047c09f016e 0x13cc34588030926 0x1c2426783cb0412 0x1d141e486e10db6) (w 0x2de00b8910813f 0x7c2b98ae100de 0x1b6c24c83bf0d52 0x7a6047809f1f32)))))) (q (q (q (q (q (w 0x3d61a5819501e9 0x15cc37380b715c1 0xf3424c83bf0d52 0x7c04f8f9903d2) (w 0x5b420b409f811e 0x1aa42b98be70a2e 0x27c047801f067e 0x6fc35f83b8816f)) (q (w 0x15c18883df0836 0x2f9c0e982a10e92 0x15e197801f0ae6 0x40c277818f0771) (w 0x14c17284e90622 0xd7419780570456 0x10cc05b826502d6 0x23c1e683cb0792))) (q (q (w 0x912029c327013e 0x3f3448840578456 0x23e5518aaf0ffa 0x13d404784290d51) (w 0x14e0298373070a 0x23e10182671021 0x98c019409f80a6 0x40e1398334816f)) (q (w 0x2a6a0b6c031158d 0xe0c1de41958922 0x14f439d41d38d3a 0x3941e684d283d3) (w 0x7c00841fd8a0e 0x8ae1a4880a8413 0x23944fb82571369 0x95e13381cc848b)))) (q (q (q (w 0x40e2e281030f95 0x732132c42f1221 0x190c0f442a184c6 0x3fb20f4c01f0022) (w 0x2872169c41f060e 0x22c34f43278a7a 0x413479b432f867a 0x141419c80f48697)) (q (w 0x6c00840f589e6 0x13cc25b85ac8037 0xd7630f80108673 0xef638f84df0ad1) (w 0x198a1e5c4f71b2d 0x110c0fb43cd9ebe 0xd2e1a5835a87a7 0xeca1efc30109c5))) (q (q (w 0x1e8479b440986e2 0x105e2b784f10d3a 0x3b2a20fc0871285 0x75e180822503ae) (w 0x3bcc0768fa512b9 0x10de043833b113e 0xeea221c2030399 0xe3c3a242e985d2)) (q (w 0x10e401944498dc6 0x18623b8060889b 0x16ea228c093113d 0x7642ec44558352) (w 0xdec0a4836688b3 0x11861c98f5a86cf 0xd9a1c4cfaf0711 0x6e419443679f5e))))) (q (q (q (q (w 0x76e0ed8da28373 0xed2231c1cf0621 0x11b61db81bf089e 0x45a037c26300dd) (w 0x1a479b41179f16 0x102c0c9406986fe 0x64e7d78335039a 0x1a7a1bfc2ff0711)) (q (w 0xeda238c335060e 0x7cc74144778266 0x3f627e85a501fa 0x138a240c0a7016d) (w 0x7140a6448b84a6 0x15bc1e6414d8baa 0x141c7af834a838b 0xb644e6434b8ade))) (q (q (w 0xd8c0b38286879b 0x3cda0b3c31104c2 0x59a130c06704ea 0xfb20b3c1cf037e) (w 0xeda13ac81b091e 0x96a143c69d06e2 0x9cc16940ff81fe 0x98c7d782a10066)) (q (w 0x7ca12dc4910a22 0xcf440541f3860e 0xe5407d8d7e85a7 0xfb619e85730d3e) (w 0x123602a83c90fe5 0x412247c1e90ba1 0x2b6419880b70872 0x21c0e387cb044a)))) (q (q (q (w 0x75c3e542258676 0xcec04381ad079a 0x1c3422387a48663 0x384470c87370b7e) (w 0x111e0d785550512 0xeba1fbcfaf07ed 0x6f42ce412b8256 0xc420dec6d30946)) (q (w 0x2442249c37f06ce 0x126655e87fd031a 0x5ee4ff839302f5 0x1262249c3930925) (w 0x3984484417b82f6 0x126e7d782a08933 0x126c7308a191215 0x12665ab82030932))) (q (q (w 0x2864101849b1215 0x8144898909176a 0x2cf224cc7fd0932 0xc2418783970976) (w 0xafc1cd810e8943 0x126c485812b0732 0x244c4848ee70406 0x43e250890f106e)) (q (w 0x3b5405887310db1 0x244c0de8539042a 0x81c0fa890f106e 0x43c10285f30bde) (w 0x42c24c864b0cba 0x126c02b40b18ffa 0x80c133839306fe 0x2ebc50c894a80af))))))) (q (q (q (q (q (q (w 0x1b2a087cb5700ae 0xbfc249849705c2 0x93c0568b4c837b 0x103441f818107f2) (w 0x88c2448361002a 0x4f415782bf043e 0x1fdc3e281770256 0x10c429e87e10f72)) (q (w 0xf1c2f084bd0d4a 0x17e425c86d50d9a 0xf547738ba50442 0xe4c4ff878d0216) (w 0x24c200ac65d0c96 0x190c0de80151eb6 0x27fc35787fd021e 0x24a200ac0b10726))) (q (q (w 0x24c45da8a1900ae 0x4f47c140578ffa 0x5dc3e282f90732 0x3bd429e84310f46) (w 0x24b44948d8d187a 0x19742f981bd1076 0xcdc02b86430c96 0x5410381f5063e)) (q (w 0x1e3405889ff0726 0xc4200ac7fd0e5e 0x18cc1398fed0156 0x17640f4830705a2) (w 0x5428884910bb6 0x56563878d02f6 0xa7c37787b30421 0x17d46b280210bc2)))) (q (q (q (w 0x861ea8f0f0bfa 0x231c72181e704f5 0x232202bc82f119e 0x2ae4ff83931eb6) (w 0x84325868700ae 0x234c1ea80950442 0x5441788cf0ffa 0x155c38681dc80af)) (q (w 0x7ec107873b0e6a 0x233c46380b188de 0x2af442b80ab105e 0x1ff400a80570176) (w 0x1e3413a4015958e 0x15e283835b0ade 0xf3c02b86e51579 0x5442d850706b6))) (q (q (w 0xad409540158ffa 0x2b1c00a8aaf0402 0x193a00ac7fd0216 0xe2c3a240ab87aa) (w 0x1d12087cb8d04d6 0xddc551412b9e7a 0x5ee3298214827b 0x90435e8e3505d5)) (q (w 0xb042fe83db07ba 0x5408780108303 0x1ff432a8244821f 0x6f42018180837b) (w 0x1ff432a82010216 0x544bb8a0308ae 0x95a0c0c7fd021e 0x2b1c6008b570d16))))) (q (q (q (q (w 0x1ff41008abd0caa 0x8240878181171a 0x18844634181802a 0x7c1358abd0256) (w 0x43c0c088e5171a 0x5630787fd002a 0x43e1c989ff1eb5 0xdaa042c08503e5)) (q (w 0x98c7d7849b0372 0x6062ad86ec8257 0x6e63fe82050295 0x6f642d80151222) (w 0x132a0eecb8d0065 0x1fcc1f3860d08b6 0x25f20f3c2670406 0x1cea0f4c55b1e92))) (q (q (w 0x80c30681f38c86 0x10641f78ae2840f 0x184c7f6831107e2 0x18cc345827308ca) (w 0x1cec321865f05a2 0x124404282070bba 0x60455e81e90a22 0x1ff442d80150ab6)) (q (w 0x81e0a0893683d3 0xbf419b852513c9 0x25f45d182070282 0x162419a41418ffa) (w 0x14407882a7169a 0x434131832b0652 0x27944a182fd066e 0x34746698b2e80a3)))) (q (q (q (w 0x31c1d781ab0336 0x200c4438bbb07ba 0x1d0c3a286430a7a 0x5040288b8d071e) (w 0x2792028c2c10ffa 0x55c0e68bbb171a 0x99c5d1828102b6 0x19546008b570d16)) (q (w 0xb043fe80510402 0x774537894280a3 0x146028840b0872 0x144063c0f70021) (w 0x216c563801503d2 0x216c0078ae1037a 0x334c3354051958e 0x2e8c3248f81121e))) (q (q (w 0x385c5fa818d0dca 0x24b430341419cea 0x1be20abc9091076 0x20dc1cc8ae90aba) (w 0x2fd438c890b121e 0x200a0adce751c2e 0x66e3fe897d03be 0x1c64485839b02b5)) (q (w 0x7fc12d819a82b7 0x55c07f849b0406 0x50455e87fd02b6 0x2b1c02880150ffa) (w 0x17e2ae805e8283 0x1440a08a310d51 0x56e7d7837c8283 0x37d41d782970ee5)))))) (q (q (q (q (q (w 0xb04492899f0466 0x28c2cc80e28337 0x19240cd8b8d132a 0x5406384b508ae) (w 0x1ff4563814100a2 0x2b1c342805103fa 0x1e8c04c87e4802b 0x7ec1078e171cea)) (q (w 0x2aba028c05f0ece 0x2a7c18f4015802a 0xbfc24940e393fe 0x66e10185e28283) (w 0x5320d5c0a70065 0x18fa0a6c9950a0e 0xfc407888290b92 0x14442c48dc309ba))) (q (q (w 0x3daa0dec49f00aa 0x7762ad85d70d9e 0x2c20efc2630c79 0x24443288ce31076) (w 0x7a61a683188163 0x1cd413d85570c2d 0x272c6718e030e76 0x24dc3fa8930840f)) (q (w 0x81c32186190336 0xc42108cabd1076 0x8561bd83670712 0x7a405882111221) (w 0x244c3218640843f 0xb6c7a482110e76 0x87c2ad86ed157a 0x2af40b489308423)))) (q (q (q (w 0x156c7a482110302 0x81a108c943043e 0x1fd44be421f8ca2 0x2af410386430336) (w 0x2af405d804f043e 0x7a4488813f043e 0x18644be42078462 0x3d243768abd03e6)) (q (w 0x1c820f9c2070ab6 0x81e232804f0682 0x216c10881f30021 0x7ce42d800f15c2) (w 0x1cea058c1e90161 0x136402780b10ab6 0x24c2058c85b0ca2 0x136402782310176))) (q (q (w 0x123c32040bb957a 0x14f47a442118922 0x13f43c680bb0baa 0x3d2449840bb8872) (w 0xb6c10880bb0ab6 0x10e442d80b1157a 0x7cc26c804f09fa 0x136402789428163)) (q (w 0x5456381f30162 0x80a058c6830ffa 0x21412186c903fe 0x2ac49840bb8922) (w 0x1e344ff863103e7 0x1884488834d0302 0x213c4bd8062843f 0x2af405d81f280c7))))) (q (q (q (q (w 0x1540f340bb843e 0x18c55e825d0a22 0x2ac32f86211d66 0x18e3fe80150176) (w 0xbf40ef820712f9 0x2ac03189110682 0x4400a87fd0176 0x13c274893080c7)) (q (w 0x2ac00a806309b2 0x2c442d80110ffa 0x592031cac704fa 0x1132058c38f069a) (w 0xe2c05940bb8816 0x13c26c857d171a 0x3b2c24582a082cb 0x1e8c55182ef0c52))) (q (q (w 0x28d418589c703f6 0x2f1406d814b0a8e 0x272c34c81650b0e 0x136424f8911027e) (w 0x98c1a0804f0afa 0x2b845c687fd0d52 0x7c563885b001e 0x25f20a5c01500c6)) (q (w 0x2d34078811f1f0a 0x1aa413181cb0b12 0x6f419a411f893e 0x1a2c488834d023e) (w 0x2b845c683451802 0x2b1c310885b001e 0x7c55e87fd0296 0x2e3405d801500c6)))) (q (q (q (w 0x53429d400f80c6 0x1232031c077014e 0x7f400740778a0e 0x14f45e784d6823f) (w 0x2dc437683cf0da2 0x4b44bd414b8dca 0xf0c002800d0782 0x5362ee894100a2)) (q (w 0x534124825d0d51 0x1420a6c23107fa 0x3fc04e81659076 0x15c03b814d09b2) (w 0x8c43fe814b157a 0x440078507002a 0x15e570811f1222 0x19da04ec31b1101))) (q (q (w 0x24c02b40ff8406 0x18844884057958e 0x28c1c58f3d023f 0x53600f8abd171a) (w 0xf5c26f815b00c5 0x18e3428b8d1fee 0x141c48880e50b15 0x7c55e8621132a)) (q (w 0x15c0a680630d0a 0x1ff400a8ac7001e 0x565ac8aa2801f 0x1aa202bc33d08d9) (w 0x1ba031c38300de 0x12047ba406f8702 0xbb47d783010256 0xedc13183ed072a))))))))) (q (q (q (q (q (q (q (q (w 0x4ae0ec833d0776 0xb4a0a6cc45011d 0x84c1dd415b83d6 0x6f60ec8307089e) (w 0xb3c0f58253070d 0xeec371827105ba 0xcd4354833d016e 0x24820dec1d9037a)) (q (w 0x3a0adc90902b6 0xd41dc41bd837a 0x2b820efc69d0397 0x31dc04541bd837a) (w 0x216c0ee893083cf 0x24220eec5070a22 0x189448541f38c8e 0x9a414383b70706))) (q (q (w 0x3c0ec85d303e6 0x1ff2103c7fd037a 0x2f6448c421fa032 0x21407e82031226) (w 0xba423882d7042e 0xe0c490832f0d3e 0x7cc19e83b70776 0x3c0ec8207043e)) (q (w 0x216a042c7fd037a 0x1aa409581fd0302 0xc1c35f845881fb 0xd24115869f08e2) (w 0x606484893f03ba 0x1eb407d869f1579 0x98c19e812b05fa 0x21407e90190302)))) (q (q (q (w 0x2abc00781bd0ffa 0x1ff2042c01115c2 0x33c37540fb831a 0x2a4c0ef40fd8ab6) (w 0x3c0428307089e 0x1aa403789110ffa 0x3ebc38c4085801e 0x2dc03787fd1222)) (q (w 0x2abc042800f0d52 0x7343848b70810b 0x4ae13382b90d16 0x606100865f16ae) (w 0x60432f814d127d 0x60455e41bd8ffa 0x7ce622820283bb 0x1b4c17e833318ad))) (q (q (w 0x25fc1848c851242 0x534100865f13c6 0x60432f85890872 0x6f413187fd001e) (w 0x7cc0ee414d810a 0x21432f814d066a 0x2160088aaf0ffa 0x6b40758f7506c5)) (q (w 0x1a741b883b8829b 0xed40e383148303 0x3acc48841bd876e 0x2a8a0f9c08f03bb) (w 0x398c48841fd8c4a 0x77c1dd8347040f 0x1a2c12f421f8d3a 0x8860cb8307066a))))) (q (q (q (q (w 0x87e10f82a905b2 0x71c36f81ab0299 0x6b4075813106ca 0xd4c10380eb9f5e) (w 0x5367a0821f0dfa 0x3d040a682070a1d 0xeec1548220829b 0x7f20d5c085001e)) (q (w 0x21400787fd029a 0x197c0ee414d8e02 0xd4c075808f038f 0x1bf417281811e82) (w 0x3ac0e3850e81d7 0x2442075c08f1e82 0x77c44181819fb2 0x3c172834706a6))) (q (q (w 0x3ae00787fd01d6 0x3ac32f834703e5 0x1c04042814d157a 0x732075c7fd001e) (w 0x216c5fd84cf0dc2 0xf3c441893703ca 0x190c3fe85dd0bea 0x10e42e385c90d8e)) (q (w 0x9cc34e8103066a 0x3ac191880b0776 0x53455e82e5011e 0x2af2075c085001e) (w 0xeec16c82e50356 0x3c075833b044a 0x2ca042c011010a 0x113c18380330816)))) (q (q (q (w 0x2e34007815d0772 0x3c9425540eb810a 0x12aa081c2df0bca 0xdcc081414d8c72) (w 0x3ac5c681cd062e 0xd24042801f03b2 0x3ad448441ab801e 0xd2400f8267127e)) (q (w 0x76407587fd0356 0x6ae042800f0692 0x9ac42d847f1005 0x57405187450a7a) (w 0x2e3405d81ab15c2 0xc0a0e3c085001e 0x287a0f2c7430c72 0x15c408181e5029a))) (q (q (w 0x1ff2081c01f0e8a 0xe144888373027a 0x734081800f010a 0x71c042800f171a) (w 0x1e4c46940a7814e 0x24c2081c8cf105e 0x1e6c0818201175e 0x9ac2e085c310b6)) (q (w 0x2dac05186430a7a 0xd640ff8385143e 0x1ff40538edf04ce 0x3c5c680bb0356) (w 0x532051c1c7010a 0xe1450f80a79e4a 0xcd40198edf06b2 0x3c0d581c70146)))))) (q (q (q (q (q (w 0x28e042801f171a 0x1a743e585210301 0x2145c6815d01d6 0x29c3a140eb801e) (w 0x2e3415080eb003e 0x1ff2053c08515c2 0x3ac0538147047e 0x28c19e833315c2)) (q (w 0x2ca051c085001e 0x2ec5c6815d068e 0x21400780a3171a 0x28c55e8347023e) (w 0x21400f800f0ffa 0xcd42e287448147 0x29e5c683b7037a 0x3a059c43b0955))) (q (q (w 0x28e0518085014e 0xe14551877502b9 0x21400780a306e6 0x41456b400f8ffa) (w 0x28e75a8910810b 0x29e00783e3158d 0xa6437c808d08d1 0x185c352877d0eee)) (q (w 0x266c32d83210d72 0x2543248d330a46 0xb042a687890ca2 0x2b1c42d8943011b) (w 0x2ee3fe800f155e 0x50413089ff15c1 0x1fac49440eb8726 0x386470887a48207)))) (q (q (q (w 0x3ac0d785bf1e92 0x25469985230206 0x250c42d854d026e 0x29c56380bb1192) (w 0xe42053c7fd001e 0x15343fc40bb907e 0x12c22380ea8207 0x4dc05283d50176)) (q (w 0x2342a68d330fd6 0xb045de8318814b 0x12c03e8337157a 0x114c31784fe81d7) (w 0x7d468e82f71ed2 0xca43b489e5042e 0xebc708869714de 0x8d44ae839b0732))) (q (q (w 0x153c0d784c3064a 0x21cc17e82630632 0x8ea082c337133e 0x41415a82011ac2) (w 0xbf4052807d066e 0x216c00787fd0096 0x2abc0538ac704c6 0x385c7a487a4814b)) (q (w 0x22629180890392 0xdd40a08b1d02a5 0x22405d8faf05fe 0x1fac69980950206) (w 0x1a540cc854d0b7e 0x216c007804b011a 0x250c56380a50ffa 0x54c08d8460814f))))) (q (q (q (q (w 0xcdc08680890656 0x34cc04a82fd04c6 0x2b840cc854d0b7e 0x216c0818075011a) (w 0x2361f1800e8113 0xbdc7b482590ccd 0x1f7410b81f51a3a 0x394434b83290ed6)) (q (w 0xe6c2df8bbd0732 0x153c19284c317ea 0x1abc11a895d021e 0x21cc131819901d6) (w 0x1f419b82fd133e 0x2240468bcd10b6 0x2940cc800f0ffa 0x1f655780a7158e))) (q (q (w 0xf0435185550849 0x386417a8b3d0046 0x197451b830f1c86 0x8e1028e610c96) (w 0x3c3fe84b51222 0x4bc18c408980fa 0x1354285904d1e6e 0xe4c0728bf3006e)) (q (w 0x2365748928806f 0x1ff409b80370a7a 0x2942aa808c814b 0x3c3fe81370ac6) (w 0x236441808900fa 0x2240468a3100f9 0x1f6557801115c2 0x22635a85ff1431)))) (q (q (q (w 0x25408381a50f49 0x148c0678bb901fa 0x2362aa81a90b7e 0x16fc29183d31bf9) (w 0x182c03e40958cb6 0x11c1148d0c80fb 0x36c2a78bde814b 0x2ee1c58796814f)) (q (w 0x36e00784b50095 0x2b1a05dcb8d0175 0x30c407040db81b6 0x5ea075c2c10c86) (w 0x2f845a8803f03ea 0xf545a08d391b56 0x3ac3a3853d01c2 0x2af45638649071e))) (q (q (w 0x1f45c680db0de6 0x2b1c34287fd001e 0x2e341c580e6807f 0x3ae350800e81b7) (w 0x3ac21587191221 0x216c56387fd01b6 0x1c6a06dc07d007e 0x1e47cc8c1f006e)) (q (w 0x2edc0704037871e 0x6bc1c787450a7a 0xdc570800f171a 0x2b1c01f885b01b6) (w 0x3d6c49f403780fa 0xe3c01b889d01ca 0xfc42d80db0de6 0x1664488403780fa))))))) (q (q (q (q (q (q (w 0x2e34007804b1f32 0xfe3fe8ac700fa 0xfa03cc2670885 0xdc15a800f177a) (w 0x7c4600403f958e 0x36e32a820116ae 0x2d5c133820306d1 0x2e3455e87430c86)) (q (w 0x2b1c15a80db1e7a 0xfc3fe80370402 0xdc56383d100fa 0xde557860b001e) (w 0xfe388808916b1 0x216a03ec7310eb5 0x37741a240899e66 0xacc35b80490d56))) (q (q (w 0x1df4618847d1f22 0x1c3430b84f703ee 0x15442a083c1041e 0x1b9423787350296) (w 0xc1437f80750dda 0x2442024c6510462 0x1554376407583d2 0x220a024c04900ea)) (q (w 0x2b8206dcc1f024a 0x3c01b87fd0092 0x386404d4049958e 0x34cc0d78bbd0b7e) (w 0x19c0a0409b8a9a 0x7a41c988850516 0xb6c3f58f4b0136 0x190c325865d157a)))) (q (q (q (w 0x26e42d83e30112 0x164c1d782910751 0x2b41a284dd0b6a 0x1a8c3cc87d701be) (w 0x196c50c8ce30d0e 0x1b3c730820f0aa2 0x39d439a86d10616 0x17d41e7875109ee)) (q (w 0x12d439d8911162a 0x2b6570828903d2 0xa2c03385e70429 0xfcc2b5406786f6) (w 0x19c4948341009e 0xb6c118877d2026 0x251c09683de81c3 0x38435a83c3125a))) (q (q (w 0xc2477085f303f6 0x2ba439b8b3d0d9a 0x3863218abd0462 0x404c06f85f3061d) (w 0x1e640178001000e 0x635a807d0efa 0x4b41a0803903a1 0xf041e3892d081e)) (q (w 0x41e18005001a 0xb6c118891101c2 0x1605684b5157a 0x3864148818900b5) (w 0x6bc5de8a4b1d82 0x7a400240078aaa 0x2b4325865d000e 0x19c44240058462))))) (q (q (q (q (w 0x1c32184c90073 0x209c444864b0cba 0x37e06d888080b7 0x1974003800500b6) (w 0xb6c11880ad0c96 0x7dc2fa4005957a 0x15442a086cd0e1a 0x398439d8735041e)) (q (w 0x1c1448074800f 0xa2406d405b896a 0x12d4003805b1102 0x16e1a083fe800f) (w 0x2ba403389291296 0x19e003864305b6 0x9418782f520b9 0x250429a40758612))) (q (q (w 0x17bc2ff883b109e 0x1d635a879900ea 0x25ec496834116bd 0x2444033873100ea) (w 0x1c25a82db03d2 0x2b64cb879080cf 0x1443e6806d0591 0x16c496406d8d46)) (q (w 0x8c470c806d12f6 0x6bc1d78291157a 0x5a47b0893080b7 0x19c02d891101ca) (w 0x14003865d0c96 0x1c4401c405b957a 0x190c01286b50bfe 0x12d406f88271112)))) (q (q (q (w 0x14404e88828073 0x16c44488270072 0x2af416d8005000e 0x3c3fe80490136) (w 0x24c0088ac7006e 0x98c07f4005958e 0x1f8c3d48292800f 0x103402183f91886)) (q (w 0xf5423e818517c2 0x34c42a580208073 0x3a010c3d5030a 0xdc0f48ac70096) (w 0x141c58b8d01ce 0x1352024cac70d0a 0x16e5b688490ac2 0x2e3435482630fbd))) (q (q (w 0x7ec59740679546 0xe6c5ac80d7018a 0xb141598067146a 0x2c448881af075e) (w 0x642fa40678d0a 0x26e049888280db 0x3c3fe80670091 0x1265638005006e)) (q (w 0x25041cd82910159 0x1d04551853d075e 0x177405d81af0856 0x12455e8b430336) (w 0x1ff40028b8d158e 0x1601b8231001e 0x222024c9ff0795 0x25f2033c0110caa)))))) (q (q (q (q (q (w 0x5c45e440899862 0x199428584d11df6 0xd3453b8089013b 0xaf4488806713fe) (w 0x195401b8ac70c42 0x19e00780050ffa 0x2b1c15e8d2515c1 0x19e002800f00ce)) (q (w 0x9745ac843f12b9 0x21cc1f089430682 0x244425a820b1cc6 0xff43d7408987c6) (w 0x29dc4be8049003a 0x27fc1a6810310b6 0x19c55e8ac70112 0xdc3fe800f000a))) (q (q (w 0x40c42d8a77013a 0x2b1c044834d13fe 0xdc3fe800f000a 0x77400340498022) (w 0x1432003c65f0136 0x146a04dc85b0156 0x1fe4327853d079e 0x26c60f809b0dfa)) (q (w 0x19f436781728137 0x8dc41d89370e6a 0x28641d782ad0576 0x80c0b58ae1036a) (w 0x15440fb864e813b 0x1cec106870f0e1a 0x2ae32f87c70e6a 0x100c13e84b5013a)))) (q (q (q (w 0x114432f80070136 0x19c55e8ac70092 0xdc00787fd0e02 0xf2402d4049800a) (w 0x2e343a086790cda 0x3c0258f991ebe 0x47c55e40678092 0x25e400287fd00ce)) (q (w 0x183c5638049006e 0x1e44a083e08093 0x24445c68a450daa 0x12c25a87fd000a) (w 0x1142025cabd001e 0x2af40258089000e 0xdc00787fd17aa 0x106a003c049000a))) (q (q (w 0x11d4025c421086a 0x19e69883cf0b7e 0x22602a8b8d00f2 0x1fa423a83cf0095) (w 0x17744a08d330b7e 0x193403c809b8a9e 0x2e342a780890cc2 0x3f440a9408980aa)) (q (w 0x12bc2688e5505aa 0x394332850b14ee 0xd3402a808910b6 0x22655e81af0c1e) (w 0x99c0938f331285 0x2240d7854f00ce 0x8bc1a1406780aa 0x1fc24a84b3087a))))) (q (q (q (q (w 0xb540a983ad049a 0x142c72a81090506 0xd3407286650a2a 0x49c4a1407f80aa) (w 0x197c326809b04ce 0x1fc42d80670cc2 0x22455e81af00aa 0xdc0028049000e)) (q (w 0x1142033c7fd001e 0x1fe0a884030156 0x1fc14482371285 0x1fc32f845080ff) (w 0x1401b808900ce 0x3c3fe80070092 0x3c024800517aa 0x7600e897c80cf))) (q (q (w 0x250a03ccb8d00f2 0x12403380790512 0x1fe3fe800f000a 0x250a044c267024d) (w 0x74044807f0cbe 0x1c002803700f2 0x2af4033800f0ffa 0x124002800f17aa)) (q (w 0x1e6078024800b 0xa22002c005158d 0x51c1db401d8cbe 0x24441c180e2806f) (w 0x311c55e83ab1d6a 0x12611883530266 0x2af2033cb610009 0x1e63fe80670146)))) (q (q (q (w 0x9dc30a8197147d 0x17740e680330d16 0x102c00283530ffa 0x22622f80b280ff) (w 0x145c68a1f16d6 0x27600e89428137 0x19c03c809b010e 0x3c3fe80050092)) (q (w 0xc4c16b81e68093 0x297c5ab40678776 0x1ff41058147171a 0xcf40334079800a) (w 0x1402481330d52 0x31144634067957a 0x19c051c6551d6a 0xc42033c0490ffa))) (q (q (w 0xcf423982e903ce 0xa845c683948157 0x15cc055827307ee 0x12455740ad84c6) (w 0x2ee13980aa8163 0xa8405d886d0049 0xe52062c403171a 0x98c055857307ee)) (q (w 0x2ac43680068157 0x80420180a7018a 0x3140568920818b 0x12403380b10d52) (w 0x28c3fe800f000a 0x2d5a024c0490ffa 0x19e5c68a1f0c86 0x28e622865f0021)))))))) (q (q (q (q (q (q (w 0x28a056c24b1285 0x1ff4058820100ce 0xa82024c049000a 0x11e400240678176) (w 0x28c03388c88147 0x28e0028abd171a 0x3ba033cb8d00cd 0x1ff40028c4500f6)) (q (w 0x36bc73389e280f7 0x19c34589b313ae 0x1e4053807b0542 0x1240f185dd001e) (w 0x8041188b8d000a 0x19c48440798ffa 0x28c11880791242 0x1fc48c4067800a))) (q (q (w 0xaa4123821717b2 0x2e9c46387150d7a 0x195475a891308fa 0x140078b8d00ce) (w 0x250a033c7fd0092 0xde41b8892908ce 0x1e6043809d010e 0x1e44638e6311c9)) (q (w 0xdc42b94079957a 0x250c4ae8a030156 0x1e411890191706 0x1ec3e3892480f7) (w 0x102203cc0790402 0xaa448587150266 0x30c43aa8ba7003a 0x195475a8913124a)))) (q (q (q (w 0x3c3fe806700f2 0x26a024c049000a 0x141c283490386 0x7400840678092) (w 0x3c32387fd00f3 0x12600280670092 0xee4019818f08c5 0xce7d7837107ee)) (q (w 0x82c5708121061d 0x19e3fe80491222 0x153c06783250b55 0xd9418e819280f7) (w 0xdc401986df1306 0x5245bd407f9f5e 0xdc403f83130d52 0x25747d7838d1406))) (q (q (w 0x3ad4731889f06ee 0x3c3fe80671222 0x19a2033c049000a 0x31145578347070a) (w 0x2cc5c68a1f0c86 0xe147928a1f0ffa 0x1fe5c6800500ce 0xeda04dc3830769)) (q (w 0xd1c04d8197037e 0x1e4557809b8706 0x1ff4002806700fe 0x2e9c5014079801e) (w 0x3c405f8e5c813b 0xbf4199832b014a 0x40403d80ad04c6 0x1934330820115be))))) (q (q (q (q (w 0x28e0d480cb188a 0x28c4ae818b1285 0x18c439889f133e 0x1fc03c824b013a) (w 0x3c3fe804900ce 0x19e0478049800a 0x1404f86211579 0x2af203cc7fd0092)) (q (w 0x398c008407f80ce 0x118a03cc0790ffa 0x1e4488408f837e 0x2dac04f808880f3) (w 0x1240028b8d143e 0x26c03c408980f2 0x16040084079800a 0x2240078067157a))) (q (q (w 0x42033caaf00f2 0x12403f812b0112 0xed2024c0670ffa 0x2abc16c899d06aa) (w 0x19e0028049006a 0x2abc01a80b90d51 0x1aa203cc0050092 0x1fe0028049043a)) (q (w 0x2b84488894f10b5 0x1e63fe807900fe 0x22601a82d906dd 0x4202bc03500ad) (w 0xd4c094407980f2 0x231c60788d88137 0x14024809b001e 0x814053885a8137)))) (q (q (q (w 0x242404d800f0ffa 0x1240028079043a 0x153c73f8bdc8137 0x115204ec00f1212) (w 0x27457080b70b12 0x2760078b8d0a9e 0x27446c80b91269 0x28e024800502ba)) (q (w 0x27603c809b0139 0x36cc36a82f30a55 0x39dc7bb830d0196 0x216473f82050352) (w 0x28c04e89171126 0x1e400787fd0136 0x27620f88e48137 0x10da051c205014d))) (q (q (w 0x14472894304c6 0x24944ec80a3001e 0x3c3fe80790136 0x162405b86a880f3) (w 0x14f403f8ae108aa 0x2e340ae87450346 0x440248005001e 0x1bc354407980f2)) (q (w 0x1e603c80050092 0x11dc1da82d910f9 0x1b7c20e407f806a 0xb7435c82150d16) (w 0x26e01a83b90552 0x28e0028353155d 0x4c436f81cf0429 0x59a053c0350066)))))) (q (q (q (q (q (w 0x28c57040ab806a 0xd405583b28147 0x14051807e815b 0x20bc028407f8092) (w 0x28e1a98715119e 0x2204444882700a1 0x143fe80a30163 0x2a8a059c07900fe)) (q (w 0x1400782cb181a 0x2cc05880790092 0x1fe03c87fd00fe 0x2c657082130009) (w 0x112a059c03508ed 0x2cc57040b7806a 0x2cc2aa8c2e8167 0x1fc0588911040a))) (q (q (w 0x124002800f0ffa 0x3f343fe407f80f2 0x7ac01940b180ce 0xcfc1ac8a0104c6) (w 0x1fc08580b11546 0x19c1188049000a 0x26c1d880aa80cf 0x19c32886251546)) (q (w 0x1ff403c8049000a 0x19c01a846c80cf 0x20ea033c049000a 0xfa04dc82f0676) (w 0x7ac0e5403f85e2 0x42c0538aa28163 0x232a053c1eb0dfa 0x9cc053833b0936)))) (q (q (q (w 0x2c40df81cf0622 0xfe55e809b007e 0x7ac4ad83010429 0x29e0e5809b85ba) (w 0xce13180331545 0x29c01980ab12b5 0x8141ac8b590136 0x1bf4085803f0462)) (q (w 0xfe31289288067 0x14354833b155d 0x1240028033031a 0x1e403f80670ffa) (w 0xb644644033801e 0x2dc55e803f015a 0x241c28982cc807f 0x6640df81cf0622))) (q (q (w 0x189401a88cb079a 0x8540e7854880cf 0x19c7d7830116f6 0x42c55e803f04c6) (w 0x1aa201fc0b7006a 0x2dc4ad80ad0136 0xfc1028b5908de 0x1e402480050066)) (q (w 0x1e4732807f0ffa 0xce488807f001e 0x17aa01fc3490631 0xfc5704067983e) (w 0xfe0248033000a 0xd240e186ed1579 0xfc57085550702 0xcc3fe8079001e))))) (q (q (q (w 0x2aba01fc0050092 0xe04225407f868e 0x2864551409b80fe 0x26c55e86511552) (w 0xcc03c87fd00fe 0xca03fc0050092 0x232031c00500c6 0x1be037885b125a)) (q (w 0x1940af80b51d15 0x121c3fb87850f4e 0x44c13680950cba 0x2ba40658b9b18c6) (w 0x3abc0d48a4b0aaa 0x17ac068892880cb 0x1bc25a8065017a 0x252032c55515d2))) (q (q (w 0x19432880fd176e 0x18c2aa81a90196 0x1e4019803f00fe 0x1ff400780050092) (w 0x166c29e8812800b 0x11d40a1849f1b4a 0xf3c4b280550096 0x2d5c32184231dce)) (q (w 0x23343fe85dd0416 0x1d02007c005003e 0x3d7c5ab86430a32 0x25dc007885b1f32) (w 0x1400d87fd0416 0xcf401b88e4801f 0x3c3548133010e 0xf957a))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1393944954803612546314406973625589685127708696),(2,1867902),(3,30528955937907998959312902),(4,66498742336049359281422377),(5,4624914336662613199070052888518681),(7,4624768236765435125650009478201372),(8,2064508),(9,1207009233309114377),(10,12482682916),(11,38386973738381490360885254),(12,25390246441303525526994953),(13,8523841601),(14,563005485268443165),(15,16980516960),(16,2190750330401903453548180507262982),(17,37782658542155397939404824),(18,3726620644844004212742),(19,9334921798841734996012),(24,125358553686081),(26,106115556016156),(28,18777414496334716735144814416173973529),(29,508929300297293829),(30,869294245227429932),(34,69826371133531),(37,7674750865950683234407),(38,9740205152083120300036),(39,100616656592982),(40,4612140918277193048070),(41,1139543209828933734),(43,869295343664463900),(44,109961968525449),(45,626473226376195468948147830932),(46,7859204788742070648872),(47,68726255362077),(48,3726679194389281349661),(51,7859182270745812500508),(52,64382863906313925277614108),(53,112159850864669),(54,2190750330704098028477787530199049),(56,973051398690409051113929097220),(58,15438817221476806064634440232280909748705691926552),(59,8892290020760895037536),(61,17614238548354468232217247180847628292),(62,2535571101913979048387922683666438),(64,1139516821147656361),(65,959372835649953836),(66,7896035226495579570328),(67,106115154387097),(68,869287647083069468),(69,869295344537821337),(71,106114550341660),(72,76471310360148176395403288),(73,532505),(75,980482362844958496334863867910),(76,2150158270166174214993048353546246),(78,1135013219238117416),(79,139104395731046),(80,58830650449956),(81,58337496780832599456415773),(82,609121814252024140090914897945),(87,38387564173824331994382342),(96,14765719765),(99,8322416736),(101,184665178854596613),(110,2150158272886626302564679173685254),(116,106115154255912),(118,436878302859436054),(121,391830761713639443),(122,7933059328925179363425),(123,16979460192),(124,1252047977422446610),(125,1026889442100944937),(136,6862945429297094172697),(138,529870376669163829950157144080),(139,6789226069118536589320),(145,135251071197286),(148,1139516820946231340),(153,106113677860892),(154,139104394575916),(156,8892199941072773095520),(157,1139516820879220884),(159,14361993223),(161,864775246866546728),(162,58830650449961),(163,139101174472732),(164,102815008776220),(167,4746561748936031561917209710231596),(170,824242850220376104),(171,6715425559489458544669),(172,20272877121229046041751966401144438790),(173,58337312313384715199873068),(174,139101174472748),(176,69825498677279),(177,1139516820744773728),(178,6715177848313464922141),(182,125358554218623),(183,55617339782617703834640457),(186,2576145825246207174048469183832070),(187,8117414157133414563868),(188,66498041319215767084171292),(191,21103786615272209641261161795102646278),(193,1085477469681352776),(195,9334921751554345574436),(198,563012082606710825),(200,117658147291287),(202,8892402610753190043744),(206,314470925711950906702401085446),(207,102266795630643),(210,184663529318678545),(214,106115557187628),(216,454916894383251476),(219,17614319707706164233921212340219576326),(220,1026867447841759261),(221,549494685379813411),(223,106113677910044),(224,25994340245071138465660932),(226,972894627768827932),(233,7121271974300937355292),(234,7121285486197787639852),(235,56826413432934087079043224),(236,106113677860960),(237,7121289990348244918368),(239,869291491548561436),(245,132504104607788),(246,1139516820946157612),(247,118479416344720868509450246),(251,32039855012065095822385156),(252,9335011878531535167584),(255,14362927207),(260,16174252128),(264,8892330561406026252384),(268,2069038538597018201676032919150596),(270,1139516820878991404),(275,454910296507981849),(278,314470019202098680161142112322),(284,55314997836400238071971892),(286,2751758343),(298,2080579604),(302,100616656707686),(306,8892199922375168786476),(309,139103052759068),(310,53332488216599),(311,121504357154844),(316,76471421103678956757155880),(317,119989614136321549866778630),(319,1085497266528395308),(322,130304007315500),(326,7933059328928870760550),(333,428039346854966105814751755025409368820727469903204619408014997241860),(337,824256598410838055),(338,139102986395829),(347,69827377766485),(355,158471136067117589551607054342),(357,869297544768987180),(364,106114751733804),(365,132503030800428),(369,50583642480660),(371,2292182186669716159834600509743110),(381,14499402079304820211730),(392,11678236816),(393,132504104607902),(402,50583239368723),(403,121504558719084),(408,7121285486198861332524),(412,7933059328928870899814),(421,564565040593572278542518714396),(423,70730277996751719241498825),(424,35187056640007),(427,1080995317913337983),(430,12885942396),(431,7121285486198257819692),(438,572025878730129458),(440,106115557187612),(445,103916398542876),(448,106115557138476),(453,139100904849436),(457,103915995889692),(459,55529901039657),(467,2361444475503990931462),(478,9335110964320070795308),(479,67),(484,197),(486,7121289989798489227308),(492,3726620644844004286470),(498,963870936913879142),(500,1071974922304405606),(501,67627347927078),(506,828762948696875110),(509,968384433085554790),(510,14362935495),(511,8892235968219517755436),(512,100617327812710),(514,454910295165706245),(515,1517738365204692998),(520,6752301057431114416230),(521,8892199939423304155180),(522,572010484829143062),(523,4624921768232153031584759398793244),(531,1139511323186765868),(532,106115154387046),(534,2080579592),(535,8892199937772157141036),(537,205),(541,235),(543,842274297670320230),(544,1139548704635002909),(546,53332622811168),(548,1139531664151961644),(558,38388006913682753490141190),(565,1139516821147672745),(566,869298094523908124),(567,563012082606710820),(569,106114550341785),(573,16577388646),(578,12396644407632368042000),(584,132505178546272),(590,17614319690375003683939406437205295110),(594,824251651749429349),(595,106115154485292),(596,202684525636165649),(600,139102986403898),(604,454910297178931221),(624,572010484829044758),(632,119311441764448),(636,139102986404027),(637,132507056963628),(641,119311307448416),(643,119311307055200),(650,959367338091946137),(654,1085468676608557100),(656,9224218816401341014060),(657,68726658211932),(658,1139511872942653484),(659,1139543211641413676),(662,139101174423733),(663,76473819347059323438211168),(664,454917443333496837),(687,2292184664664640061592714541776902),(694,1139527816331092064),(695,121510329843740),(697,1085473625686335641),(700,1139540462862295084),(702,1139511323186634796),(706,1139531664621174828),(727,116558434312221),(728,869298094457823328),(757,869295345544364076),(767,982961267451935292378220634118),(769,3579082704007775592465),(771,37782658402526766255284230),(772,869297544702107692),(775,1573016),(776,139104395681836),(783,16980115583),(784,62129185398829),(787,21103786612794213684265169410458779654),(789,1139527817203515488),(794,8892199941072101310508),(811,4686036006804833083421),(812,102262970687517),(824,1026939476592099476),(831,1783450743219552262),(832,15301369892),(834,1245249),(835,1783483732595408962),(836,18777394204017965327564128991555141636),(841,869295895300177964),(843,1765436344710070278),(846,106113677393948),(852,182),(861,481940690969255986),(865,8892402629993032056876),(866,454886104903131141),(878,1806001730732261442),(884,16980123829),(887,1751958535203815490),(888,118781131196211020866011172),(889,139104395632684),(892,262470491963644309505084358662),(893,2576168106353156497966812926967814),(897,508966138030661649),(898,1126003273486491818),(899,153825742628452979832212521878988984991748),(905,38388006913682753892818950),(908,102261359812649),(915,215421515808933400127878594564),(916,32039744327097051387052036),(924,4169450602746106511377),(934,34156139337729092104691729),(935,1338770269389075937576639440928772),(944,14832099453),(946,2292162374792941593433916395692038),(948,14499438098204019703812),(951,2576175535202539399792578196013062),(958,3252489),(959,9334921797191528087596),(965,30529029805961730265759748),(966,88520954478620),(967,891813342875525219),(970,314468809833462620625152638982),(975,3252503),(977,262470491963644302907209203716),(980,14610330273066020192322),(993,14647012061240264728582),(996,307041169708493863709141647388),(1022,1867876),(1026,1085473625686335657),(1038,990909026278735968),(1056,68725181423645),(1060,990909029164671124),(1069,1736788),(1111,55617339782617703767531593),(1121,50583239565331),(1160,1474612),(1184,6913015815),(1191,454910295165706265),(1199,138546988474418),(1214,1638472),(1225,14647012061241271173124),(1226,139103053717600),(1251,5704802324),(1286,508960089374457885),(1294,69827377856604),(1301,116558433640501),(1303,250089580671711853758600372228),(1304,117110270763161),(1314,55528894382125),(1323,968380035307593881),(1333,572010485164728352),(1335,118209782390937),(1336,3763460089245669244944),(1339,116010826244244),(1361,1523770),(1367,1376296),(1372,797230050293841964),(1374,1966192),(1377,436895897662758932),(1379,1572928),(1389,2271870063785038429046003443376148),(1391,56631627382820),(1392,1245208),(1398,69827377799213),(1415,564565947767651419570452988041),(1441,139104396091436),(1449,8523849836),(1450,106115490046133),(1451,59380540940324),(1452,3959857188),(1458,4169419074803962847252),(1464,68727664943205),(1469,1126003273486491802),(1470,46732801245209),(1472,508960089106333704),(1473,32439150157865),(1474,328785314464317460),(1479,382851052867067929),(1483,328785314934104084),(1485,3578997135614385790996),(1486,968375087236792473),(1490,454910296172298260),(1493,3726679198787327926301),(1499,508960090381426720),(1501,50583374045204),(1512,60480052568134),(1519,414377898519330836),(1521,67626139820052),(1541,68727664812061),(1547,414377898519330841),(1554,572019281996062758),(1556,8523849820),(1569,3763523139640452431888),(1573,2292174757820739162940200003551238),(1584,328789163828871193),(1586,2576128492272046993798200480104454),(1600,3557007379),(1604,69827377766429),(1607,436895898602283033),(1611,10847144908894574551048),(1620,1677885447),(1627,572019282264498224),(1629,62129588445220),(1631,572024230469492830),(1650,454889953395154949),(1658,97309530832932),(1668,2147688455),(1670,328785315336847385),(1674,508960090381066257),(1689,6174711875),(1697,35736879570961),(1699,12953526453),(1703,454910294360227845),(1709,2150158272886626212480041504374800),(1714,59380809375812),(1717,549493036313698323),(1724,38387305919409498479984711),(1726,3726625148993387438105),(1765,508960090515644448),(1770,4685981958111746515017),(1771,572019281996062790),(1773,14647106653324711231511),(1778,2576145827663652890332513010057222),(1793,59380406329380),(1800,53330676359185),(1801,117656267792451),(1803,8389353501),(1818,62129654865929),(1819,46857153055948558150017808277369405452),(1825,55529901039652),(1830,56631425900591),(1838,207996898847158477818741964804),(1841,68726255165485),(1842,563003283292266521),(1845,572010485097168925),(1846,486444288650280980),(1848,486444290798026772),(1850,8389484645),(1851,454892702174224403),(1853,16845856892),(1891,58337644476375782539436084),(1894,130299712094288),(1898,454910297112125460),(1904,454917443333562373),(1913,32439150026777),(1927,486444290798067732),(1931,50583239335955),(1932,454910294360268805),(1933,414377900465627161),(1947,8117414157133011845148),(1954,454892702174330888),(1965,846777347407552660),(1967,117108257234972),(1972,3726467505962992566307),(1979,486444288650321940),(1980,572010484829167638),(1982,508960090515283985),(1983,7859182273494592667801),(1987,1338767792904755849467804898082820),(1996,139103053717532),(2028,102258138390553),(2038,905319193217540233),(2040,118211795673241),(2086,125357748953229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24ac0a184d907c9 0xce002801b119a 0x1401980530139 0x12007c00f157a) (w 0x2df4570403386ba 0xfe06a81b6806f 0x216a01bc20b006d 0x440a387491f32)) (q (w 0xcc01b8b570c86 0x3e3fe800f0416 0x14c354842911c9 0x3c55e80050066) (w 0x1260a38572801f 0xc4c11d82170115 0x25741b883b30552 0x18e19e81330092))) (q (q (w 0x26cc7f680a90095 0x524457829d0622 0x1c145bd89e30766 0x256c0a3872314ae) (w 0x1aa419e80631406 0xf3c5c180330266 0x1ff4105800515be 0x2e0c10581868097)) (q (w 0x17744a083d880cb 0x86c216874e80df 0x343402385310556 0x227c254806f18c2) (w 0x17744a0803700ca 0x1ff41058adf0782 0x1aa201bc04b0066 0x1ff45c1820b00c6)))) (q (q (q (w 0x85c67a40478066 0x1aa419e843f0766 0x11c501895b028e 0x2e0c10580330266) (w 0xfa023c0370ffa 0x227c01280d50362 0xdc0298873133e 0x140a280470066)) (q (w 0xe9a01fc7fd0416 0x318405282ab0342 0x1aa423d8301007e 0x21cc44f895d0952) (w 0x2e0c00d820b00a6 0xcc01b80050ffa 0x3c0638abd008e 0xde57687fc801f))) (q (q (w 0x2444007803f800a 0x11e0eb808e801f 0x1da42c6854303dd 0xbcc06b86870097) (w 0xc3c3e180a10da2 0x1c0308c810612 0x1ff410589611086 0x1e002801b001e)) (q (w 0x262029c1871285 0x2172025c0d70096 0x295c025802b082a 0x2a8c1e0866100a6) (w 0x1b4436b82f305ea 0x2d6472180a11c06 0x1ff41058a45061e 0x1e0078007000a))))) (q (q (q (q (w 0x2584421801715c1 0x267c00b889e8097 0x2d640c3401790e6 0x82c003804b002e) (w 0x1400d800f0ffa 0x1c00e87fc800f 0x1e0638911001e 0x24440038e630ff9)) (q (w 0x3e3748032800f 0x1e01f8011000e 0x33c0d4854f15b5 0x39453b8b0e803b) (w 0xd1c17281d2807f 0x18606a8e6c80a7 0x1ff2031c1470c55 0x196002870b16e2))) (q (q (w 0x244400386210ff9 0x24d419c8936800f 0x3c003406f9192 0x16c435440078022) (w 0x1e60b18010801f 0x1e0028037000d 0xde3288b530009 0x1d4a03fc2b70009)) (q (w 0x934345821707d6 0xd042c886c30822 0x24ac0a18b4300aa 0x14003897712ca) (w 0x21c094894280ab 0x156003805506a6 0x1aa4045c33b08d9 0x2b8400e808d806a)))) (q (q (q (w 0x2ae455e8055158e 0x7600380050062 0x745d5808d158d 0x143fe8031000e) (w 0x1c09a401d955e 0x7455e801100ab 0x3f6401a401d90b6 0x1c35488050662)) (q (w 0x53a046cabd15c2 0x10cc02c843b00d6 0x4e4029841303b6 0x24441c0803d068e) (w 0xf655e808d000e 0x84434585890ea5 0x1c2c01e8503032a 0x1c16d8005018e))) (q (q (w 0x1c132403d957a 0x1ff4496816480a7 0x1c044808700a6 0x183c55e80c7007a) (w 0x140b7897c807b 0x19c2029c341009e 0x974200832d023a 0x1e3c029847b0822)) (q (w 0x2af416d87fd07fa 0x13641a080070a0e 0xd041ff803d009e 0x13e01e8007157a) (w 0x67a029c78d0695 0x14422e805306f6 0x1c3fe892d1076 0x1472028c911000a)))))) (q (q (q (q (q (w 0x31c028834d007e 0xf42838007157a 0x2af401e8077009e 0x3340ef403d955e) (w 0x440ae800e807f 0x14bc79b400f800e 0x1124292404f8ade 0x13c826805a80a3)) (q (w 0xef44ca8f3700d2 0x3a027c0070716 0x3e01e87fd006e 0x3c3fe80370065) (w 0x1a3431b400f807a 0x3c557403784a2 0x1b84396834e801f 0x1c9c0be81c0807b))) (q (q (w 0x2e145cb8ee10562 0x26d2029c20518c2 0x1b5417980530ada 0x3340d6830d034a) (w 0x1a0473b80070e32 0x14e3fe800f040a 0x21246ea82a31a19 0x41340c889e5136a)) (q (w 0x3cdc0bb8417009e 0xd434e830f017a 0x1c35480530ade 0x3c102800515c2) (w 0x6241d3404f8ffa 0x339415886b30ea6 0x17e43298e5d0076 0x1b4436a82f30bee)))) (q (q (q (w 0x2d640fc830d10e6 0xeac25a8719019a 0x3c0028e77040a 0x4201dc4030ffa) (w 0x2b84027803b00c6 0xa3c4c980968077 0x31846868b971dc2 0x1b542fc83c1000e)) (q (w 0x26ca027c7fd040a 0x13c18640538306 0x1ff41028d0d005a 0x14c63082a9007e) (w 0x1ff40078205000e 0x18aa01fc03b15c2 0xfc4a1804f82ba 0x39ec2904059800e))) (q (q (w 0x16400a81ad0c6a 0x280c3fe800f040a 0xfc01d8007009e 0xee07d800e802b) (w 0x33417988270131 0xc2470b8e750782 0x8141cb805f061e 0x5e400381de807f)) (q (w 0x2d6401d856f000e 0x3c00a803f040a 0x129c35440158ffa 0x5600380151222) (w 0x161201dc56d0021 0x13e501815d132a 0x63438c81ad0075 0xee00787fd000e))))) (q (q (q (q (w 0xe047bf89950891 0x30202cc9110022 0x1419380150a0e 0xec02c87fd0ca2) (w 0x17aa01dc007002a 0x13a02cc91101ca 0x13e01d80070412 0x1c00a808302ad)) (q (w 0x13e027800f0ffa 0x1ff41af871902b5 0x5404181d9001e 0x714027803b000e) (w 0xcc00ac0150a0e 0x5600a8ac68067 0xcc00287610181 0xb47a288368077))) (q (q (w 0xbec4af402d8052 0x1e5434b80f3001a 0x385c68483a1022a 0x350c1cf805f1cea) (w 0x1ff4397839d034e 0x2b8401f8015000a 0x1ff401d84f10a0e 0x52006c033001e)) (q (w 0x1cac01e400f8d0a 0x3c7af881c802b 0x5b4006c00d0ade 0x33c12a400f800a) (w 0xbcc2a387a28067 0x194c32282e7182e 0x3c647bb82051cee 0x151c24e403b819e)))) (q (q (q (w 0xbcc17a8f1b171e 0x194c32282e70dae 0x18a41ab83e8807b 0x2eec17187a312da) (w 0xfe42189611186 0x13e00286570ff9 0x1dfa02dc0d91a9d 0x764464894306a6)) (q (w 0xcf40f688e480bf 0x3c02f81d9010e 0xb2c32c405f800e 0x3c3fe80070146) (w 0xd7c354405f80be 0x764003871900c7 0x24443fe805f001e 0x1a607b892480bf))) (q (q (w 0x13c007807900bd 0x1c02f842f157a 0x574258404f801e 0x1c48989b51de6) (w 0x17e0278ae1001e 0x190c4928ec70e91 0x1ac654876480d7 0x17c7878ed50dae)) (q (w 0x33c00787fd138e 0x14a02fc04f15c2 0x14f402f8069044e 0x17e0278ae10ffa) (w 0x234c7ec83310d51 0x1c26283d51226 0x2b84067800f0ffa 0x44202fc05f009e))))))) (q (q (q (q (q (q (w 0x1aa42d888c709f2 0x250a03bc53d001e 0x23944928fd90662 0x13c570800f000e) (w 0x1e40ae807680f3 0x13c570800f000e 0x239427d827e80ef 0x7e55e801f0922)) (q (w 0xf438280370d0d 0x44460b844104f6 0x1b4c35485b1118e 0x271c5f182e316ca) (w 0x5746548f17097e 0x33c3fe800500f2 0x1c007804f15c2 0x1c02f801f00ee))) (q (q (w 0x32a401d8910803f 0x33c3fe801f138e 0x14a01bc04f15c2 0x1ff401b80691afa) (w 0xf600f804f15c2 0x1ae424282b1080d 0x1ac0198de50d6e 0x694654800f0076)) (q (w 0x1ff4002801f138e 0x151c0278ae1019e 0x14f401e84030ab2 0xcc4a780688067) (w 0x13c570801f0ffa 0x1a41028bde8067 0x33c00f8033006e 0x7e02787fd15c2)))) (q (q (q (w 0x7e00f88411221 0x1c00685af0d25 0x13c007801f1a8e 0x1aa200fc00d10b6) (w 0x1a740038035079a 0xc45638aaf003e 0x1482019c005001a 0x17cc5be40378e46)) (q (w 0x1ff417386d7171e 0x4413582a48077 0x341378008807b 0x26019801f0d3a) (w 0x7c004803d1221 0x24441a480508013 0x7c003801104d6 0x253c3fe40098012))) (q (q (w 0x3cdc14281de807b 0x15c0cf830d017a 0xd4008826b0e92 0xf4570869d000e) (w 0xcc3fe8009040a 0xf45708063003e 0x1a7401980070012 0x77a004c065003e)) (q (w 0x7c0038abd03d6 0x3442d800f0012 0x2442006c07f0013 0x34008400f8a5a) (w 0x1a241ed80dc803f 0x1ff434080af1976 0xc32019c009000a 0x1a22027c2f50192))))) (q (q (q (q (w 0x14665d84b902b2 0x1014027823d0065 0x3a4019c7fd040a 0xc45638ae10d52) (w 0x2442027c005096a 0x13c354803516aa 0x12d40188ac7000e 0x1c43784053800a)) (q (w 0xc94057869700bf 0x16c2a78d151a66 0x1ff400483a50746 0x29bc41b405b800a) (w 0x9c551805b027e 0x13c0298007003e 0x12d40188ac70d52 0x231a013cae1000a))) (q (q (w 0x1c00f80870afa 0x2b1c01386a9009e 0x14e00284b50062 0x14c44f809110f9) (w 0x1c02786a9004e 0xb0c64b4027801a 0x1063dc86970082 0x1c0c35d81b11ab5)) (q (w 0x1c1c25180c305f2 0x104378805f03ea 0x2bc78c83a3074a 0x1ff4004802702ea) (w 0x18244ae4041800a 0x3c0068007124a 0x10635480330082 0x344cf852d121d)))) (q (q (q (w 0x4ea027c6a90066 0x21cc6548837017a 0x9c006804f0082 0xc456386a90066) (w 0x2aba019c005096a 0x22c47240418102 0xd43548033001a 0x11ac557404f800e)) (q (w 0x254c72683fa80a7 0x37942c8855f0d72 0x1aa425a80310c4e 0x844a588cb015e) (w 0x2400380050066 0x95401340218ffa 0x841d1855e80b7 0x17c4029805b1bca))) (q (q (w 0x6c43a680611ce2 0xc400380d50076 0x1aa40198027096a 0x243fe8005015e) (w 0x10413c4021809e 0x2bc02840419222 0x1438b80090ffa 0x14601380c301a6)) (q (w 0x309424f80390471 0x1447c381e10376 0x1c5c01380d30186 0x1aa40278041074a) (w 0x143fe8009000e 0x1460108033118e 0x164402fcd6b01f1 0x1ce42de81130bda)))))) (q (q (q (q (q (w 0x356c625879d0366 0x9c65d86f1174a 0xe941d18717015e 0x1ff400280090362) (w 0xb1c65b86f880c7 0xcc25a8031000e 0x241d283a3015e 0x17a032c0050ffa)) (q (w 0x1ea42f785910f3e 0x6cc39c85bd0226 0x6c403180650906 0x1c5c057802700a2) (w 0x13c0108041074a 0x2400380330d52 0x13c29680050ffa 0x17cc7b440218d52))) (q (q (w 0xa5465b86b900f6 0x37941d382970522 0x1b5c1ee816100ca 0x323c5618d15141a) (w 0x842a781a9019e 0x2425a8031015e 0x8601380050ffa 0x375c1fd8039109d)) (q (w 0x1cc417813f1ef2 0x24010802b005e 0xcc01380050ffa 0x109c48740218d52) (w 0xae4cf88cf1456 0x1ae42d98e4d007d 0x189c35b855f094a 0x251402d80371bca)))) (q (q (q (w 0x1940fd820f0be2 0x1d34030800b1ce2 0x2bc357838b0076 0x243406a81b11086) (w 0xc44bb88cd084e 0xcc354802b0042 0x1c25a800d0216 0x1ff40028009004e)) (q (w 0xf741368a2e8017 0x323c56180ed182e 0x243406a800b0a9e 0x844668977084e) (w 0x42c01986a90056 0xc43fe8007004e 0x24002800d096a 0x1c3798abc8017))) (q (q (w 0x2c55e40218016 0x9c0248ae0804f 0x9c01e8910804f 0x2c00e801f0042) (w 0x1aa400484b5001a 0x2af402a801e8043 0x2c00e80210372 0x2b1c00484b5001a)) (q (w 0x2e00284b50062 0x1c02b400d90b6 0x5200fc6a915c2 0x197414d40158a7a) (w 0x1c2c0038a1d0a46 0x1ff400280090e26 0xd402383cc8043 0x129c48840278676))))) (q (q (q (q (w 0x2a8a015c6a9000e 0x42c0038027804e 0x1ff43548713155e 0xbe002801f0056) (w 0x1aa40178429105d 0x1a1c2ff8024805f 0x2c3fe864b00fa 0x15442a080050e16)) (q (w 0x42c01340318012 0x1c2ee89410e26 0x2abc3fe8005003e 0x9e354802b005e) (w 0xbe00380671221 0x81411e80311c05 0xa3c36240338ffa 0x197437d86f919ca))) (q (q (w 0x148c0b086030042 0x8f423780330e66 0xbc1028e7716b2 0x1ff435483ab004e) (w 0x14385801f0012 0x212006c011001a 0x149a008c3b3037e 0x1c00e8abd1f32)) (q (w 0x1ff200ec72f0012 0x1ca410c40219c06 0x24c40378591088a 0x9e00480050016) (w 0x3435480531545 0x2abc19d83f4805f 0x1c01a87470dc6 0xce0068f990d52)))) (q (q (q (w 0xde0d98e35022d 0xe600381230abd 0x217407a8b81109d 0xdc62180390052) (w 0xe8c1d5833b04ba 0x7c00483a5003a 0x190c354847b000a 0x2abc006802f0066)) (q (w 0xcec12e80108053 0x1364557803505b2 0x1c354810b0052 0x6cc5db4011803e) (w 0x19146bc8c650f92 0x2504022855f0ca6 0x17743478bd1197e 0x1c5c1d183a50022))) (q (q (w 0xeac005801d005e 0x2400680070e5e 0x4600287fd003e 0x8f4010817f0049) (w 0x2c0078abd040a 0x340038f990a4e 0x4400287fd0012 0x2c42d86a9003e)) (q (w 0x3e307800d877e 0x46002801b12ed 0x244200ec00d158d 0x216c0078aaf0a2a) (w 0x1dba00fc6a90016 0x861cf8e110742 0x1ff400481b51a12 0x843fe4025800a)))))))) (q (q (q (q (q (w 0x12010c009000a 0x82014c00914d6 0x945708a31106e 0x1aa4005885b003e) (w 0x7e00e800d0022 0xc40008075105d 0x14570870b1852 0x2400580930046)) (q (w 0x4400f801d0ffa 0x140088b53001a 0x34002861f001a 0xe4c7ad892c8003) (w 0x3c7af8001000e 0x384a008c00b10b6 0xbbc4968341173a 0x243c011836d119e))) (q (q (w 0x6c007810b0022 0x41e283c712c2 0x2400287fd001a 0x7d42fd40018016) (w 0x1e2c3d186b103ee 0x8b407985bd0d1a 0x283414689370b22 0x32c005893f1262)) (q (w 0x40d48e6b1a12 0x3600480050ffa 0x250a007c02b158d 0x4600480011cca) (w 0x40088c89113d 0x38da008c009000a 0x9b402680130006 0x1eac3c18d150b7e)))) (q (q (q (w 0x1b74377877d0a7a 0x190c32287a90e8e 0x283473587fd000e 0xe00480050002) (w 0x7ec1078d65004d 0xc39c8e6d0032 0x3bcc41d87fd0016 0x283406681190226)) (q (w 0x1c7ec8611157a 0x4e00480010352 0x14f46f28ecd0af1 0x372c5db80430b2a) (w 0x2834735800708fa 0x2400081a9000a 0x1ce42ee806c8033 0x283400c80030026))) (q (q (w 0x20ec3fe800b157a 0x33408c81131de6 0x247ec86110352 0x32001c0070002) (w 0xc5cd893f02ea 0x20ec2208fd90c22 0x2400287fd019a 0x3c008815d0002)) (q (w 0x140258ae1000e 0xe00780010012 0x140048c89002d 0x14c7ec400d8002) (w 0x460068ae10002 0xc344c987a91579 0x3340658e6b1eee 0xc1401682050352))))) (q (q (q (q (w 0x43fe87190c22 0x2b840038009000a 0xc025800d0022 0x3c0008009000a) (w 0x136a001c00b10b6 0x29c433f84e11bb6 0x3df400280090b22 0x3e0038058801b)) (q (w 0x1438b8c0b0011 0x400381d51546 0xe940ce800c8023 0x2af446d85910746) (w 0x44472809f1fe2 0x75438c8aa306a2 0x143fe8001000e 0x3c043810b0012))) (q (q (w 0x552006c0030d52 0x1ff426c8a570e32 0x217430340118016 0x43fe805d13ca) (w 0xa400a85208027 0x6b41af819908e6 0x23944da87190a16 0x1c00988af1912)) (q (w 0xcf400480050002 0x440ff87fd010e 0x1c006821d001e 0x216c56386a90006) (w 0x322400d40038016 0x600480050002 0x181400083bf0005 0x792)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z877,Z4162,Z877,Z877⟩,Z1817,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z327 71),Z3942,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1102 u30 30) u150 150),Z2030,Z2797⟩,⟨⟨Z538,Z4012,Z538,Z538⟩,(R u121 Z1274 121),Z2258,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4083,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1537,Z2378,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z942 u27 27),(R Z1870 u116 116),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R u71 Z365 71),Z3960,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R u57 Z2070 57),Z2834⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,Z1377,(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨⟨Z765,Z4100,Z765,Z765⟩,(R u31 Z1563 31),Z2411,Z3427⟩⟩,⟨⟨⟨Z158,Z3908,Z158,Z158⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z1905,(R Z2748 u113 113)⟩,⟨⟨Z443,Z3978,Z443,Z443⟩,Z1200,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z609,(R Z4047 u27 27),Z609,Z609⟩,Z1428,Z2332,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z788,Z4120,Z788,Z788⟩,(R u37 (R u1 Z1666 1) 37),Z2462,Z3519⟩⟩,⟨⟨⟨Z267,Z3925,Z267,Z267⟩,Z1051,Z1957,Z2772⟩,⟨⟨Z478,Z3994,Z478,Z478⟩,Z1224,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4065,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R (R Z1472 u30 30) u157 157),Z2353,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u1 Z814 1),Z4142,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1735,(R u57 Z2497 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,Z881,Z1825,(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨⟨Z334,Z3946,Z334,Z334⟩,(R Z1124 u82 82),Z2035,Z2804⟩,⟨⟨(R Z545 u73 73),(R Z4017 u27 27),(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2263,Z3105⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4087,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z1541,Z2382,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u37 Z1880 37),Z2700⟩,⟨⟨(R u71 Z370 71),Z3964,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R u57 Z2083 57),Z2843⟩,⟨⟨Z583,(R Z4034 u27 27),Z583,Z583⟩,(R Z1389 u95 95),(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,(R u31 (R Z1579 u27 27) 31),Z2427,Z3445⟩⟩,⟨⟨⟨Z162,Z3912,Z162,Z162⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1909 37),Z2757⟩,⟨⟨Z450,(R Z3982 u27 27),Z450,Z450⟩,Z1205,Z2145,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z628,Z4052,Z628,Z628⟩,Z1432,Z2339,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z795,Z4128,Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2470,Z3547⟩⟩,⟨⟨⟨Z293,Z3929,Z293,Z293⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z2778⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3999,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1228,Z2219,(R u121 Z3026 121)⟩,⟨⟨Z685,Z4069,Z685,Z685⟩,(R Z1497 u95 95),Z2361,Z3319⟩,⟨⟨(R u1 Z823 1),Z4147,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1755,Z2511,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3767,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z885,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨(R u7 Z339 7),Z3950,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u31 (R u7 Z1137 7) 31),Z2054,Z2813⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,Z1317,Z2267,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z742 71),Z4091,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1545,Z2388,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z395 1),Z3968,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1189,(R u121 Z2102 121),Z2862⟩,⟨⟨Z593,(R Z4038 u27 27),Z593,Z593⟩,(R Z1393 u95 95),(R u101 Z2307 101),Z3166⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,Z1649,Z2435,Z3475⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,Z1023,(R u37 Z1914 37),Z2764⟩,⟨⟨Z454,Z3986,Z454,Z454⟩,Z1212,(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4056,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1436,Z2343,(R u31 Z3231 31)⟩,⟨⟨Z799,Z4133,Z799,Z799⟩,Z1723,(R Z2482 u128 128),Z3608⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3934,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1089,(R u101 (R u71 Z1999 71) 101),Z2788⟩,⟨⟨Z493,Z4003,Z493,Z493⟩,(R u57 Z1242 57),Z2250,(R u121 Z3036 121)⟩,⟨⟨Z694,Z4073,Z694,Z694⟩,Z1529,Z2369,Z3325⟩,⟨⟨Z865,Z4152,Z865,Z865⟩,Z1765,Z2551,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,Z918,Z1866,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z343 7),Z3954,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),Z2059,Z2829⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4026,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1337 u122 122),Z2273,(R u57 Z3123 57)⟩,⟨⟨Z758,Z4095,Z758,Z758⟩,(R u31 Z1555 31),Z2401,Z3415⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z402 1),Z3973,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1195,Z2126,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z597,(R Z4043 u27 27),Z597,Z597⟩,Z1424,(R u101 Z2320 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,(R (R Z1656 u95 95) u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3921,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1041,(R u101 Z1936 101),Z2768⟩,⟨⟨Z458,Z3990,Z458,Z458⟩,Z1219,Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z665,Z4060,Z665,Z665⟩,Z1444,Z2347,(R Z3258 u128 128)⟩,⟨⟨Z803,Z4138,Z803,Z803⟩,Z1728,(R Z2486 u128 128),Z3613⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1098 u30 30) u150 150),Z2025,Z2793⟩,⟨⟨(R Z519 u27 27),Z4008,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u57 Z1254 57),Z2254,(R u121 Z3040 121)⟩,⟨⟨Z702,Z4078,Z702,Z702⟩,Z1533,Z2374,Z3351⟩,⟨⟨Z871,Z4157,Z871,Z871⟩,Z1791,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,Z4163,Z878,Z878⟩,Z1818,(R (R (R Z2590 u82 82) u113 113) u116 116)⟩,⟨⟨(R u71 Z328 71),(R Z3943 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,Z2031,Z2799⟩,⟨⟨(R Z540 u73 73),Z4013,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1282 u73 73) u81 81),Z2260,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4084,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1538,Z2379,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z943 u27 27),(R u37 Z1874 37),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z366 71),Z3961,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u57 Z2074 57),Z2837⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,Z1381,(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨⟨Z768,Z4101,Z768,Z768⟩,(R u31 Z1568 31),Z2414,Z3428⟩⟩,⟨⟨⟨Z159,Z3909,Z159,Z159⟩,Z1002,(R u37 Z1906 37),Z2753⟩,⟨⟨Z444,Z3979,Z444,Z444⟩,Z1201,(R (R Z2142 u58 58) u170 170),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R Z620 u5 5),(R Z4048 u27 27),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1429,Z2333,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z790,Z4122,Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),Z2463,Z3521⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3926,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1058,Z1958,Z2773⟩,⟨⟨Z479,Z3995,Z479,Z479⟩,Z1225,(R (R Z2196 u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4066,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R Z1494 u95 95),Z2354,(R Z3263 u95 95)⟩,⟨⟨(R u1 Z817 1),Z4143,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1749,(R u57 Z2499 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,Z882,Z1831,Z2594⟩,⟨⟨(R u7 Z335 7),Z3947,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1128 u82 82),Z2048,Z2806⟩,⟨⟨Z546,Z4018,Z546,Z546⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2264,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z733 71),Z4088,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1542,Z2383,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z964 u81 81),(R u37 Z1882 37),(R u37 Z2703 37)⟩,⟨⟨Z386,Z3965,Z386,Z386⟩,Z1183,Z2086,Z2855⟩,⟨⟨Z588,(R Z4035 u27 27),Z588,Z588⟩,(R Z1390 u95 95),(R u37 Z2294 37),(R u121 Z3149 121)⟩,⟨⟨Z772,Z4106,Z772,Z772⟩,Z1606,Z2430,Z3446⟩⟩,⟨⟨⟨Z163,Z3913,Z163,Z163⟩,(R (R Z1020 u82 82) u116 116),(R u37 Z1910 37),Z2758⟩,⟨⟨Z451,Z3983,Z451,Z451⟩,Z1206,Z2154,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z635,Z4053,Z635,Z635⟩,Z1433,Z2340,Z3211⟩,⟨⟨Z796,Z4130,Z796,Z796⟩,(R u101 (R u65 Z1698 65) 101),Z2472,Z3550⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3930,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1077,(R u37 (R u7 Z1974 7) 37),Z2780⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4000 u27 27),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1229,Z2220,(R u121 Z3027 121)⟩,⟨⟨Z688,Z4070,Z688,Z688⟩,(R Z1499 u95 95),Z2365,Z3321⟩,⟨⟨(R u1 Z825 1),Z4148,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z1760 u66 66),Z2541,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,Z887,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z340 7),Z3951,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2055,Z2815⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4022,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1320,Z2268,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z746 71),Z4092,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1546,Z2389,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,(R u101 Z1890 101),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z396 1),Z3969,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1191,(R Z2112 u73 73),Z2863⟩,⟨⟨Z594,(R Z4039 u27 27),Z594,Z594⟩,Z1421,(R u101 Z2310 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z776,Z4110,Z776,Z776⟩,(R Z1653 u95 95),Z2437,Z3488⟩⟩,⟨⟨⟨Z186,Z3918,Z186,Z186⟩,Z1025,(R u37 Z1915 37),Z2765⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,Z1213,(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z652,Z4057,Z652,Z652⟩,Z1437,Z2344,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z800,Z4134,Z800,Z800⟩,Z1724,Z2483,Z3609⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3935,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1092,(R u101 (R u71 Z2000 71) 101),Z2790⟩,⟨⟨Z497,Z4004,Z497,Z497⟩,(R u57 Z1244 57),Z2251,(R u121 Z3037 121)⟩,⟨⟨Z697,Z4074,Z697,Z697⟩,Z1530,Z2370,Z3326⟩,⟨⟨Z866,Z4153,Z866,Z866⟩,Z1773,Z2560,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,Z921,(R Z1867 u116 116),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u31 (R u7 Z1149 7) 31),Z2060,Z2830⟩,⟨⟨Z573,Z4027,Z573,Z573⟩,(R (R Z1338 u82 82) u122 122),Z2274,(R u57 Z3124 57)⟩,⟨⟨Z761,Z4096,Z761,Z761⟩,(R u31 Z1556 31),Z2404,Z3420⟩⟩,⟨⟨⟨Z153,(R Z3905 u27 27),Z153,Z153⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R Z410 u137 137),Z3974,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1196,Z2135,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z598,(R Z4044 u27 27),Z598,Z598⟩,Z1425,Z2325,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z782,Z4115,Z782,Z782⟩,(R (R Z1657 u95 95) u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3922,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1046 u5 5),(R u101 Z1937 101),Z2769⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1221,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨Z667,Z4061,Z667,Z667⟩,Z1445,Z2348,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z804,Z4139,Z804,Z804⟩,Z1729,(R Z2487 u128 128),Z3632⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1099 u150 150),Z2026,Z2794⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,(R Z1256 u27 27),Z2255,(R u121 Z3041 121)⟩,⟨⟨Z704,Z4079,Z704,Z704⟩,Z1534,Z2375,Z3352⟩,⟨⟨Z873,Z4158,Z873,Z873⟩,Z1799,(R (R Z2566 u58 58) u178 178),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,Z4164,Z879,Z879⟩,Z1819,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z330 71),Z3944,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1118,Z2033,Z2802⟩,⟨⟨(R Z541 u73 73),Z4015,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1288,Z2261,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4085,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,Z1539,Z2380,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,(R u37 Z1875 37),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨(R u71 Z367 71),Z3962,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z2839⟩,⟨⟨Z579,Z4032,Z579,Z579⟩,Z1387,(R u37 Z2287 37),(R u121 Z3142 121)⟩,⟨⟨Z769,Z4102,Z769,Z769⟩,(R u31 Z1569 31),Z2415,Z3430⟩⟩,⟨⟨⟨Z160,Z3910,Z160,Z160⟩,(R Z1017 u82 82),(R u37 Z1907 37),Z2754⟩,⟨⟨Z446,Z3980,Z446,Z446⟩,Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2908 u116 116)⟩,⟨⟨(R Z621 u5 5),Z4050,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1430,Z2335,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),Z2465,Z3524⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3927,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1072 u69 69) u81 81),(R u37 (R u7 Z1962 7) 37),Z2776⟩,⟨⟨Z482,Z3997,Z482,Z482⟩,Z1226,Z2217,(R u121 Z2944 121)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4067,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R Z1495 u95 95),Z2356,Z3317⟩,⟨⟨(R u1 Z819 1),Z4145,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1750,(R u57 Z2503 57),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,Z883,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2606⟩,⟨⟨(R u7 Z336 7),Z3948,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1132 7),Z2049,Z2808⟩,⟨⟨Z547,Z4019,Z547,Z547⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2265,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z736 71),Z4089,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1543,Z2385,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z966 u81 81),(R u37 Z1883 37),(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),Z3966,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1184,(R u121 Z2093 121),Z2856⟩,⟨⟨Z589,(R Z4036 u27 27),Z589,Z589⟩,Z1391,(R Z2299 u173 173),(R u121 Z3150 121)⟩,⟨⟨Z773,Z4107,Z773,Z773⟩,(R u31 Z1614 31),Z2432,Z3469⟩⟩,⟨⟨⟨Z164,Z3914,Z164,Z164⟩,(R Z1021 u116 116),(R u37 Z1911 37),Z2760⟩,⟨⟨Z452,Z3984,Z452,Z452⟩,Z1209,Z2156,(R u57 Z2923 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4054,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1434,Z2341,(R u31 Z3226 31)⟩,⟨⟨Z797,Z4131,Z797,Z797⟩,(R u101 (R u65 Z1703 65) 101),Z2476,Z3551⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3931,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1083,(R u101 (R u71 Z1988 71) 101),Z2781⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4001,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1231,Z2221,(R u121 Z3028 121)⟩,⟨⟨Z690,Z4071,Z690,Z690⟩,Z1527,Z2367,Z3322⟩,⟨⟨(R u1 Z828 1),Z4149,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1761 u66 66),Z2547,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z889,Z1848,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z341 7),Z3952,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u31 (R u7 Z1143 7) 31),Z2056,Z2817⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4023,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1326,Z2270,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z749 71),Z4093,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1551,Z2392,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,(R u101 Z1891 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z3971,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1193,Z2117,Z2869⟩,⟨⟨Z595,(R Z4041 u27 27),Z595,Z595⟩,Z1422,(R u101 Z2311 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,(R (R Z1654 u95 95) u128 128),Z2439,Z3489⟩⟩,⟨⟨⟨Z187,Z3919,Z187,Z187⟩,Z1028,(R Z1931 u166 166),Z2766⟩,⟨⟨Z456,Z3988,Z456,Z456⟩,Z1215,(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z653,Z4058,Z653,Z653⟩,Z1438,Z2345,Z3251⟩,⟨⟨Z801,Z4135,Z801,Z801⟩,Z1726,(R Z2484 u128 128),Z3610⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3936,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1095,Z2011,Z2791⟩,⟨⟨Z500,Z4005,Z500,Z500⟩,(R u57 Z1245 57),Z2252,(R u121 Z3038 121)⟩,⟨⟨Z699,Z4075,Z699,Z699⟩,Z1531,Z2371,Z3327⟩,⟨⟨Z868,Z4154,Z868,Z868⟩,Z1787,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,Z924,(R Z1868 u116 116),Z2639⟩,⟨⟨(R Z360 u136 136),Z3956,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1158 71),Z2064,Z2832⟩,⟨⟨Z574,Z4028,Z574,Z574⟩,(R (R Z1339 u82 82) u122 122),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨Z762,Z4098,Z762,Z762⟩,(R u31 Z1557 31),Z2406,Z3424⟩⟩,⟨⟨⟨Z155,(R Z3906 u27 27),Z155,Z155⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,Z1197,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z599,(R Z4045 u27 27),Z599,Z599⟩,Z1426,Z2329,Z3192⟩,⟨⟨Z785,Z4116,Z785,Z785⟩,(R Z1658 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,(R Z1047 u5 5),(R u101 Z1938 101),Z2770⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4063,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1446,Z2349,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z805,Z4140,Z805,Z805⟩,Z1732,(R u57 Z2490 57),Z3633⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1100 u30 30) u150 150),Z2028,Z2795⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,(R u121 Z1265 121),Z2256,Z3052⟩,⟨⟨(R u7 Z710 7),Z4080,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1535,Z2376,Z3353⟩,⟨⟨Z875,Z4160,Z875,Z875⟩,Z1813,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,Z4167,Z880,Z880⟩,Z1822,(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3945,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1123 u82 82),Z2034,Z2803⟩,⟨⟨(R Z543 u73 73),Z4016,(R Z543 u73 73),(R Z543 u73 73)⟩,Z1296,Z2262,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4086,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1540,Z2381,Z3375⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z952,(R u37 Z1876 37),(R Z2646 u113 113)⟩,⟨⟨(R u71 Z368 71),(R Z3963 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z2841⟩,⟨⟨Z581,Z4033,Z581,Z581⟩,(R Z1388 u95 95),(R u37 Z2290 37),(R u121 Z3143 121)⟩,⟨⟨Z770,Z4103,Z770,Z770⟩,(R u31 (R Z1574 u27 27) 31),Z2418,Z3443⟩⟩,⟨⟨⟨Z161,Z3911,Z161,Z161⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1908 37),Z2755⟩,⟨⟨Z447,Z3981,Z447,Z447⟩,Z1203,Z2144,(R Z2909 u128 128)⟩,⟨⟨(R Z625 u5 5),Z4051,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1431,Z2336,(R Z3209 u122 122)⟩,⟨⟨Z794,Z4125,Z794,Z794⟩,(R u37 (R u1 Z1678 1) 37),Z2468,Z3545⟩⟩,⟨⟨⟨Z287,Z3928,Z287,Z287⟩,(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1971 7) 37),Z2777⟩,⟨⟨Z485,Z3998,Z485,Z485⟩,Z1227,Z2218,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z680,Z4068,Z680,Z680⟩,(R Z1496 u95 95),Z2359,Z3318⟩,⟨⟨(R u1 Z821 1),Z4146,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1752,(R u57 Z2506 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2607⟩,⟨⟨(R u7 Z338 7),Z3949,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1135 7),Z2051,Z2811⟩,⟨⟨Z551,Z4020,Z551,Z551⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2266,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z740 71),Z4090,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1544,Z2386,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z969 u81 81),(R u37 Z1885 37),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z392 1),Z3967,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1187,(R u121 Z2096 121),Z2859⟩,⟨⟨Z591,(R Z4037 u27 27),Z591,Z591⟩,(R Z1392 u95 95),(R u101 Z2304 101),Z3158⟩,⟨⟨Z774,Z4108,Z774,Z774⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2434,Z3470⟩⟩,⟨⟨⟨Z184,Z3915,Z184,Z184⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1913 37),Z2762⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,Z1210,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4055,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1435,Z2342,(R u31 Z3227 31)⟩,⟨⟨Z798,Z4132,Z798,Z798⟩,Z1712,Z2479,Z3555⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3932,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1088,(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4002,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1235,Z2222,(R u121 Z3029 121)⟩,⟨⟨Z691,Z4072,Z691,Z691⟩,Z1528,Z2368,Z3324⟩,⟨⟨(R Z833 u145 145),Z4151,(R Z833 u145 145),(R Z833 u145 145)⟩,(R Z1763 u66 66),Z2548,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R Z1865 u116 116),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),Z3953,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u31 (R u7 Z1146 7) 31),Z2057,Z2824⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4025,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1336 u82 82) u122 122),Z2272,(R u57 Z3118 57)⟩,⟨⟨(R Z754 u95 95),Z4094,(R Z754 u95 95),(R Z754 u95 95)⟩,Z1552,Z2394,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,(R u101 Z1892 101),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z401 1),Z3972,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1194,Z2124,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z596,(R Z4042 u27 27),Z596,Z596⟩,Z1423,(R u101 Z2317 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z778,Z4113,Z778,Z778⟩,(R (R Z1655 u95 95) u128 128),Z2450,Z3495⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3920,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1030,(R u101 Z1933 101),Z2767⟩,⟨⟨Z457,Z3989,Z457,Z457⟩,Z1217,(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z663,Z4059,Z663,Z663⟩,Z1441,Z2346,Z3254⟩,⟨⟨Z802,Z4136,Z802,Z802⟩,Z1727,(R Z2485 u128 128),Z3612⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3937,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1097 u30 30) u150 150),Z2022,Z2792⟩,⟨⟨(R Z514 u27 27),Z4006,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u57 Z1253 57),Z2253,(R u121 Z3039 121)⟩,⟨⟨Z701,Z4077,Z701,Z701⟩,Z1532,Z2373,Z3328⟩,⟨⟨Z869,Z4156,Z869,Z869⟩,Z1788,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z938 u27 27),(R Z1869 u116 116),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨(R u71 Z364 71),Z3958,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),(R u57 Z2067 57),Z2833⟩,⟨⟨Z575,Z4029,Z575,Z575⟩,(R (R Z1340 u82 82) u122 122),(R u37 Z2281 37),(R u121 Z3136 121)⟩,⟨⟨Z764,Z4099,Z764,Z764⟩,(R u31 Z1562 31),Z2408,Z3425⟩⟩,⟨⟨⟨Z157,Z3907,Z157,Z157⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨Z441,Z3976,Z441,Z441⟩,Z1199,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2895⟩,⟨⟨Z605,(R Z4046 u27 27),Z605,Z605⟩,Z1427,Z2330,Z3204⟩,⟨⟨Z787,Z4118,Z787,Z787⟩,Z1659,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨Z261,Z3924,Z261,Z261⟩,(R Z1049 u5 5),(R u101 Z1939 101),Z2771⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,Z1223,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R Z674 u142 142),Z4064,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1447,Z2351,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z808,Z4141,Z808,Z808⟩,Z1734,(R u57 Z2493 57),Z3635⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1101 u30 30) u150 150),Z2029,Z2796⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,(R u121 Z1268 121),Z2257,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4082,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z1536,Z2377,Z3357⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,Z1814,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3704⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
