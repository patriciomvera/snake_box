import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2443091 : Store4 := (node (node (node (node (node (lf 155653) (lf 417827) (lf 1876069) (lf 14362402902)) (node (lf 1543675923) (lf 1614019) (lf 68726792429645) (lf 13087637548)) (node (lf 1286173) (lf 1827023) (lf 16980599019) (lf 16643981391)) (node (lf 1384489) (lf 6376104027) (lf 3178801) (lf 1384489))) (node (node (lf 2508919334607006007301) (lf 4161159190) (lf 468430992672604198) (lf 94568200896536)) (node (lf 15944596496389) (lf 125358017388738) (lf 9298240007368015970476) (lf 116560715481146)) (node (lf 2080595991) (lf 5839151123) (lf 9408965512754617893054) (lf 131955757547606)) (node (lf 58827831877675) (lf 53332555767885) (lf 3227975) (lf 58827831877675))) (node (node (lf 40134926016521) (lf 4501284809600976371738) (lf 62129454227497) (lf 92369446043676)) (node (lf 1677910035) (lf 468418346611146760) (lf 62129722499121) (lf 15301640259)) (node (lf 10805829789) (lf 50583239688212) (lf 3195139) (lf 138553901154406)) (node (lf 129754184655018) (lf 139103053717709) (lf 3211615) (lf 129754184655018))) (node (node (lf 1695889) (lf 12819325103) (lf 4501501009324950700074) (lf 17046929436)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 1728691) (lf 15435874376)) (node (lf 55528088969251) (lf 51682885550102) (lf 3293455) (lf 55528088969251)) (node (lf 26941189365801) (lf 1843297) (lf 10200743943) (lf 26941189365801)))) (node (node (node (lf 1335431) (lf 1532083) (lf 486445941139456068) (lf 15301927012)) (node (lf 5570224147) (lf 46734412161093) (lf 110016382146554406048989228) (lf 123156845821996)) (node (lf 88521223397517) (lf 62128917192781) (lf 17114816731) (lf 2080847)) (node (lf 26940786647049) (lf 14832853203) (lf 3277117) (lf 26940786647049))) (node (node (lf 319495) (lf 1515673) (lf 135255433986214) (lf 10201137176)) (node (lf 10182981046450943836164) (lf 98531217785703672605851654) (lf 62129856929839) (lf 131953878499386)) (node (lf 6375858207) (lf 14698586323) (lf 2089185) (lf 126458870415456)) (node (lf 96218878664867) (lf 53332555702301) (lf 3244363) (lf 96218878664867))) (node (node (lf 83572548509830) (lf 1126004372998013082) (lf 66528037642313) (lf 13087506460)) (node (lf 5838659603) (lf 1679555) (lf 508966138500743216) (lf 16107044931)) (node (lf 15100813469) (lf 119311307415701) (lf 3260675) (lf 17047617648)) (node (lf 3288719399) (lf 9298167940976811344076) (lf 3228003) (lf 3288719399))) (node (node (lf 1695919) (lf 17114325151) (lf 16846250155) (lf 13892911144)) (node (lf 1269787) (lf 3984911095072614285324) (lf 16712130775) (lf 2080840)) (node (lf 55528088969221) (lf 9076770979996205891734) (lf 3211543) (lf 55528088969221)) (node (lf 62125695672337) (lf 53332622934096) (lf 11275395112) (lf 62125695672337)))) (node (node (node (lf 106663500726406) (lf 12550824083) (lf 15839568068) (lf 16107233392)) (node (lf 12013707411) (lf 55530236715013) (lf 139104127639725) (lf 136350985551916)) (node (lf 990879889489084556) (lf 62128917192721) (lf 2072701) (lf 125358553464916)) (node (lf 468400752277372936) (lf 9224371956933029675162) (lf 3277119) (lf 468400752277372936))) (node (node (lf 1368199) (lf 16711622809) (lf 57731273498665) (lf 117657945423896)) (node (lf 14295408787) (lf 44535120453701) (lf 140203907735783) (lf 589891)) (node (lf 14966579351) (lf 1744981) (lf 2072817) (lf 17047486560)) (node (lf 1053944579064422562) (lf 68725718556701) (lf 3178833) (lf 1053944579064422562))) (node (node (lf 95118293082253) (lf 68723570860061) (lf 1925227) (lf 116558702215196)) (node (lf 18143619768341) (lf 1925327) (lf 811091) (lf 16913031292)) (node (lf 1335331) (lf 972894631594852500) (lf 3350935) (lf 1335331)) (node (lf 7449468971) (lf 53332690034719) (lf 3211631) (lf 7449468971))) (node (node (lf 5435957257) (lf 12416589985) (lf 68726792478821) (lf 125355600674856)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 2039929) (lf 14362992726)) (node (lf 25841275035683) (lf 136903762043093) (lf 3326235) (lf 25841275035683)) (node (lf 11879702701) (lf 15101321377) (lf 1105987) (lf 11879702701)))) (node (node (node (lf 4630618117) (lf 1458324) (lf 15839568068) (lf 2080775)) (node (lf 1220629) (lf 97926681079912863791333380) (lf 139104127590605) (lf 13087752250)) (node (lf 2214846491) (lf 5839167571) (lf 68727664902204) (lf 138552693194836)) (node (lf 96768366002312) (lf 53332555816989) (lf 3227973) (lf 96768366002312))) (node (node (lf 40133852209157) (lf 2287666513556575436826) (lf 66527500754985) (lf 131951596797976)) (node (lf 14295474325) (lf 468418346611163204) (lf 1974385) (lf 14227767363)) (node (lf 53328528777241) (lf 51132995510293) (lf 1974497) (lf 138553766936676)) (node (lf 59927477755949) (lf 121510733455517) (lf 3227987) (lf 59927477755949))) (node (node (lf 385055) (lf 1564735) (lf 7449960547) (lf 126454307012636)) (node (lf 17593863946260) (lf 1053962173398220994) (lf 2023635) (lf 14227767368)) (node (lf 2886000675) (lf 52232641372183) (lf 3162383) (lf 2886000675)) (node (lf 4058562945784431853606) (lf 140202833862871) (lf 3342703) (lf 4058562945784431853606))) (node (node (lf 2951695242168969035784) (lf 565315) (lf 62129722662989) (lf 138549740404776)) (node (lf 120409073885339) (lf 647239) (lf 8389615707) (lf 15302516836)) (node (lf 6912548903) (lf 136903762026649) (lf 3326241) (lf 6912548903)) (node (lf 16174686381) (lf 7181492323) (lf 1105999) (lf 16174686381))))) (node (node (node (node (lf 286739) (lf 417811) (lf 59930162520133) (lf 15033171975)) (node (lf 1812111379) (lf 1630403) (lf 68726792429613) (lf 11543314476)) (node (lf 51131384602653) (lf 1958095) (lf 16980599003) (lf 16644694136)) (node (lf 26940786663461) (lf 6376087635) (lf 3309873) (lf 26940786663461))) (node (node (lf 1105927) (lf 3355754518) (lf 495453140528185382) (lf 102264782405656)) (node (lf 46731190542357) (lf 1630279) (lf 9298240007367613317292) (lf 123157785346106)) (node (lf 4228112411) (lf 6107586579) (lf 2089213) (lf 138552827412566)) (node (lf 32438747488291) (lf 68725987057749) (lf 3342663) (lf 32438747488291))) (node (node (lf 40134926082057) (lf 855786745484361882) (lf 66527500738633) (lf 94568469331996)) (node (lf 47830433718291) (lf 876635) (lf 508967238281003088) (lf 15302418532)) (node (lf 10805829785) (lf 117112149942421) (lf 3219847) (lf 17047535718)) (node (lf 1062946280693907596) (lf 121510330736797) (lf 3244383) (lf 1062946280693907596))) (node (node (lf 1302663) (lf 12819325087) (lf 16040960235) (lf 102265856147496)) (node (lf 7969822190145161576596) (lf 6241755205) (lf 137455463973042) (lf 16107044936)) (node (lf 55528357404707) (lf 9076798002144061571270) (lf 3326223) (lf 55528357404707)) (node (lf 62125695688745) (lf 53332690051153) (lf 10201653272) (lf 62125695688745)))) (node (node (node (lf 1335443) (lf 1466531) (lf 486445941139456036) (lf 15435874311)) (node (lf 3025491222364862709779) (lf 55530505183301) (lf 132507057873125) (lf 125355869110316)) (node (lf 88521223348365) (lf 62128917192777) (lf 17114816699) (lf 2080975)) (node (lf 216195324652584968) (lf 16846135515) (lf 3309885) (lf 216195324652584968))) (node (node (lf 581639) (lf 2039993) (lf 1108016365720617126) (lf 10201194520)) (node (lf 10268876947) (lf 98531217821735768159698950) (lf 62129856897071) (lf 136351925076026)) (node (lf 10671579287) (lf 14295916691) (lf 16980582641) (lf 131956428636256)) (node (lf 102816082665643) (lf 68725987057693) (lf 3260747) (lf 102816082665643))) (node (node (lf 1155085) (lf 1126002723126591642) (lf 66528037642281) (lf 10469572636)) (node (lf 84023517438318590189256710) (lf 1794253) (lf 1007715) (lf 16107724912)) (node (lf 10805780625) (lf 121510330671253) (lf 3285391) (lf 138555109113976)) (node (lf 4228259887) (lf 9298167940976811278492) (lf 3342691) (lf 4228259887))) (node (node (lf 927837191354318982) (lf 140200551866543) (lf 1941613) (lf 116559507521576)) (node (lf 32437539397651) (lf 14832738501) (lf 17114783975) (lf 14227767375)) (node (lf 55528357404677) (lf 9076798002144061472918) (lf 3227927) (lf 55528357404677)) (node (lf 62125695639569) (lf 53332622934048) (lf 11543830572) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 1507506) (lf 1933541) (lf 16644104312)) (node (lf 10403111059) (lf 55531042086981) (lf 139104396091621) (lf 138550008840236)) (node (lf 990878240020267148) (lf 101553310987325458780586000) (lf 68727732019293) (lf 126458065109076)) (node (lf 468400752277356552) (lf 1810525) (lf 3350935) (lf 468400752277356552))) (node (node (lf 1630343) (lf 12416524441) (lf 66528037642343) (lf 123155503644696)) (node (lf 10537345173) (lf 40136939708425) (lf 140203773485287) (lf 1597512)) (node (lf 1318945) (lf 51132995625029) (lf 2072801) (lf 126459138850916)) (node (lf 1417261) (lf 68725718491165) (lf 3211601) (lf 1417261))) (node (node (lf 112711552966797) (lf 68723570745373) (lf 7449976939) (lf 117658213859356)) (node (lf 13745439023113) (lf 1794243) (lf 811059) (lf 2080835)) (node (lf 2617548835) (lf 990909030104334484) (lf 3178761) (lf 2617548835)) (node (lf 4228243495) (lf 53332690001951) (lf 3244399) (lf 4228243495))) (node (node (lf 3288604689) (lf 1515697) (lf 59930565189677) (lf 126455112319016)) (node (lf 102815008792731) (lf 14832738445) (lf 136905708208312) (lf 15033172047)) (node (lf 2751782947) (lf 119311441764505) (lf 3178785) (lf 2751782947)) (node (lf 11879702697) (lf 6913040483) (lf 1597575) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 1507476) (lf 1892455) (lf 2080903)) (node (lf 15944596496403) (lf 97926681115943859833552900) (lf 139104127590573) (lf 12482838586)) (node (lf 2214846487) (lf 6107603027) (lf 68727664771132) (lf 17047388244)) (node (lf 101166412513416) (lf 68725718605909) (lf 3293509) (lf 101166412513416))) (node (node (lf 40134925950981) (lf 4501284810151336230938) (lf 57731273269289) (lf 136349643374616)) (node (lf 954848893111279762) (lf 360328107062231048) (lf 62129856946257) (lf 14228676692)) (node (lf 53328528744465) (lf 50583239802948) (lf 1144052860462170336) (lf 17047519332)) (node (lf 59927477723173) (lf 139103053766813) (lf 3277139) (lf 59927477723173))) (node (node (lf 647199) (lf 4228341807) (lf 8255299691) (lf 131951865233436)) (node (lf 13745371906056) (lf 1679437) (lf 2023603) (lf 14362001480)) (node (lf 6644097059) (lf 51682885648454) (lf 3211535) (lf 6644097059)) (node (lf 16040452267) (lf 140202699612375) (lf 3252619) (lf 16040452267))) (node (node (lf 10805715085) (lf 581699) (lf 62129722662957) (lf 17047027752)) (node (lf 120409073868947) (lf 778319) (lf 8389615675) (lf 15435874383)) (node (lf 6912532515) (lf 1117015867454570648) (lf 3178789) (lf 6912532515)) (node (lf 11879653521) (lf 6913024035) (lf 1695879) (lf 11879653521))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959840803) (lf 55531981545509) (lf 15033491552)) (node (lf 5570207763) (lf 1728707) (lf 59930162339885) (lf 13892943916)) (node (lf 3394345040695296950284) (lf 53331750395977) (lf 16980598971) (lf 16912449615)) (node (lf 22542605918217) (lf 4501428942933745877018) (lf 3178813) (lf 22542605918217))) (node (node (lf 73735) (lf 4161060886) (lf 135255904018630) (lf 10201096216)) (node (lf 46730922074117) (lf 56630687899719) (lf 1957999) (lf 125356808634426)) (node (lf 4228112407) (lf 102157552558725185994768402) (lf 2089209) (lf 17047404630)) (node (lf 58827831861283) (lf 53332555767837) (lf 3162443) (lf 58827831861283))) (node (node (lf 79791760533807327459983364) (lf 1126004372998078634) (lf 66527500738601) (lf 102265050841116)) (node (lf 2080579607) (lf 12175328519692063703106) (lf 508967238281003056) (lf 15435874371)) (node (lf 10805813401) (lf 121510599237829) (lf 3227907) (lf 136355548954736)) (node (lf 129753983303820) (lf 139103053717661) (lf 3277151) (lf 129753983303820))) (node (node (lf 1433735) (lf 17114325179) (lf 15906726059) (lf 13087604776)) (node (lf 7969822186296669536392) (lf 7315497029) (lf 17114800375) (lf 16643981384)) (node (lf 24741763391493) (lf 8191327264458147414166) (lf 3227925) (lf 24741763391493)) (node (lf 26941055115281) (lf 53332690051105) (lf 10469212167) (lf 26941055115281)))) (node (node (node (lf 1597587) (lf 1466515) (lf 468429893160960036) (lf 15436144742)) (node (lf 10134659219) (lf 55531042054213) (lf 139104127639781) (lf 126455380754476)) (node (lf 720662262378037388) (lf 53331750363153) (lf 16846250171) (lf 117661971955796)) (node (lf 468400752277372964) (lf 14832853147) (lf 3326269) (lf 468400752277372964))) (node (node (lf 1122439) (lf 12416524441) (lf 66527500755045) (lf 13892780056)) (node (lf 117108257235091) (lf 963883583311200390) (lf 13503521126143666798638) (lf 138550948364346)) (node (lf 12819095707) (lf 14698602707) (lf 2072825) (lf 136354475212896)) (node (lf 102815948431523) (lf 68725718556749) (lf 3293515) (lf 102815948431523))) (node (node (lf 24740957888517) (lf 33539064438813) (lf 62129453998121) (lf 10469629980)) (node (lf 711652314142883974) (lf 1925325) (lf 1007699) (lf 16644595832)) (node (lf 15100813465) (lf 990910679573217476) (lf 3293443) (lf 17047683192)) (node (lf 7449485359) (lf 1826911) (lf 3195245) (lf 7449485359))) (node (node (lf 2214731785) (lf 140200551866527) (lf 62129722712165) (lf 117659019165736)) (node (lf 50031738724379) (lf 15906480325) (lf 17114783959) (lf 14228774996)) (node (lf 10773348923200854310916) (lf 9076798001593970114710) (lf 3277079) (lf 10773348923200854310916)) (node (lf 11215841098488869093392) (lf 53332622835744) (lf 12482723847) (lf 11215841098488869093392)))) (node (node (node (lf 2483101701) (lf 12349489300) (lf 15839568068) (lf 16912449543)) (node (lf 12013756563) (lf 55531042021381) (lf 132507057823917) (lf 17047060524)) (node (lf 990879889489035404) (lf 101553901283135817486237712) (lf 68726792364093) (lf 131955623329876)) (node (lf 828759099802173576) (lf 53332555817045) (lf 3178821) (lf 828759099802173576))) (node (node (lf 1122313) (lf 1531963) (lf 62129454243913) (lf 125354526933016)) (node (lf 117108525703317) (lf 44535120453641) (lf 8855513644349823500462) (lf 1597519)) (node (lf 53328528793625) (lf 51132995624981) (lf 2040049) (lf 131956697071716)) (node (lf 26941055131685) (lf 123709890978005) (lf 3244369) (lf 26941055131685))) (node (node (lf 112160656195725) (lf 1423171021246398492) (lf 7315742819) (lf 123155772080156)) (node (lf 18143619768329) (lf 1925315) (lf 679987) (lf 2080963)) (node (lf 2885984291) (lf 990910679573102740) (lf 3211529) (lf 2885984291)) (node (lf 7449468967) (lf 12913148743045081579550) (lf 3285391) (lf 7449468967))) (node (node (lf 5436088337) (lf 1515681) (lf 68726792478765) (lf 131952670539816)) (node (lf 102814874558611) (lf 15906480269) (lf 2056315) (lf 15034081376)) (node (lf 56627600613411) (lf 123709622509721) (lf 3211553) (lf 56627600613411)) (node (lf 11879686313) (lf 7181475939) (lf 589831) (lf 11879686313)))) (node (node (node (lf 4630683653) (lf 4228177943) (lf 495453140528414790) (lf 85772107743256)) (node (lf 46730922074131) (lf 125908377247941) (lf 130307497500845) (lf 12482895930)) (node (lf 4228128799) (lf 5704933395) (lf 68726725247036) (lf 125358687682646)) (node (lf 1400875) (lf 51133398294557) (lf 3342661) (lf 1400875))) (node (node (lf 22541666230281) (lf 4501284810151336165402) (lf 66528037642341) (lf 138548666662936)) (node (lf 1237015) (lf 468414498119122952) (lf 62129856946225) (lf 15033172035)) (node (lf 10625473221738958618640) (lf 50583239802900) (lf 3162371) (lf 131956831289446)) (node (lf 97318390292621) (lf 123709890928845) (lf 3342675) (lf 97318390292621))) (node (node (lf 9961593105864873607174) (lf 4228341791) (lf 7449960491) (lf 136349911810076)) (node (lf 17593863946248) (lf 5436448837) (lf 2056403) (lf 15033172040)) (node (lf 3615787041520735256611) (lf 51682885648406) (lf 3244303) (lf 3615787041520735256611)) (node (lf 16040452263) (lf 8265145767599913156766) (lf 3187075) (lf 16040452263))) (node (node (lf 11879456905) (lf 680003) (lf 68727060930637) (lf 102266124582956)) (node (lf 981871590655615122) (lf 909391) (lf 8255266875) (lf 16107044943)) (node (lf 6912598055) (lf 1117015867454554264) (lf 3326245) (lf 6912598055)) (node (lf 1466419) (lf 7181459491) (lf 14227767303) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 3959840787) (lf 59930162274341) (lf 15301640199)) (node (lf 1812127763) (lf 1613893) (lf 68726792233005) (lf 116559775957036)) (node (lf 88521223397525) (lf 62127843418185) (lf 17114816747) (lf 16913129596)) (node (lf 26940786663433) (lf 14967087323) (lf 3244349) (lf 26940786663433))) (node (node (lf 188423) (lf 1515689) (lf 135255904018598) (lf 13087473688)) (node (lf 46731190509573) (lf 98530627489893313900199942) (lf 62129856929895) (lf 126456320278586)) (node (lf 6375596055) (lf 14430150867) (lf 2089201) (lf 125359358771296)) (node (lf 10994736874783114616866) (lf 68725987057741) (lf 3195211) (lf 10994736874783114616866))) (node (node (lf 79791760605864921497911300) (lf 1126004372998078618) (lf 57731139051561) (lf 10469531676)) (node (lf 5838675991) (lf 1695949) (lf 508967238012370992) (lf 15436636262)) (node (lf 10805813393) (lf 121510599237781) (lf 3252619) (lf 138554572243056)) (node (lf 129754184654988) (lf 139103053652125) (lf 3318163) (lf 129754184654988))) (node (node (lf 1695903) (lf 17114325167) (lf 16040943787) (lf 11274879016)) (node (lf 7969822190145161576584) (lf 7315628109) (lf 16712130791) (lf 16912449608)) (node (lf 55528357437477) (lf 9076798002144061571222) (lf 3277077) (lf 55528357437477)) (node (lf 62125695672361) (lf 53332555735073) (lf 10470088732) (lf 62125695672361)))) (node (node (node (lf 1597603) (lf 12550824099) (lf 486445941139210276) (lf 16107044871)) (node (lf 10403094675) (lf 46734143692805) (lf 130307900350637) (lf 131952938975276)) (node (lf 990879889489084564) (lf 62127843385361) (lf 16846119099) (lf 123159530176596)) (node (lf 468396903785332744) (lf 14967070875) (lf 3211583) (lf 468396903785332744))) (node (node (lf 1237127) (lf 16711622825) (lf 57731273498697) (lf 116558433779736)) (node (lf 10537312403) (lf 1035941177349128326) (lf 13503516619794991923246) (lf 17047175226)) (node (lf 14966579355) (lf 14698569875) (lf 16980517089) (lf 138553498501216)) (node (lf 129205167038635) (lf 51132995575837) (lf 3342667) (lf 129205167038635))) (node (node (lf 42334217805837) (lf 68723570860077) (lf 66527500509225) (lf 13892812828)) (node (lf 1253401) (lf 1794255) (lf 1007667) (lf 16912449603)) (node (lf 8264866511433774596240) (lf 990910679573217428) (lf 3326211) (lf 17047715964)) (node (lf 3154468903) (lf 53332690034775) (lf 3309933) (lf 3154468903))) (node (node (lf 3288473609) (lf 1564857) (lf 68727060930667) (lf 123156577386536)) (node (lf 50031738707987) (lf 13758931085) (lf 16577781975) (lf 14362001487)) (node (lf 1368103) (lf 123709622509781) (lf 3195163) (lf 1368103)) (node (lf 11216124826914795126800) (lf 53332488618016) (lf 12483354682) (lf 11216124826914795126800)))) (node (node (node (lf 4630585349) (lf 12349489300) (lf 1876164) (lf 16912539772)) (node (lf 14161240211) (lf 97926090784102505085681668) (lf 139104396091565) (lf 12482797626)) (node (lf 1302559) (lf 1728595) (lf 68727664902236) (lf 136353669906516)) (node (lf 101166882300070) (lf 68725987057755) (lf 3195205) (lf 101166882300070))) (node (node (lf 22541666164741) (lf 34638710399003) (lf 66527500755017) (lf 126454038577176)) (node (lf 14295441557) (lf 44535120437257) (lf 9372026984762365821102) (lf 1695939)) (node (lf 18143888220177) (lf 46734814781461) (lf 2040033) (lf 136354743648356)) (node (lf 33538393350181) (lf 139103053766869) (lf 3342673) (lf 33538393350181))) (node (node (lf 112161729937549) (lf 1423205656064000028) (lf 7315742763) (lf 125354795368476)) (node (lf 18143619751945) (lf 1925339) (lf 67076786634802) (lf 647240)) (node (lf 6644080675) (lf 1761367) (lf 3326217) (lf 6644080675)) (node (lf 7449600047) (lf 123710025195735) (lf 3309935) (lf 7449600047))) (node (node (lf 5436219409) (lf 104465954111648) (lf 68727060930661) (lf 136350717116456)) (node (lf 120407060603027) (lf 663631) (lf 8389615723) (lf 15301640271)) (node (lf 3154452519) (lf 123709622493337) (lf 3277089) (lf 3154452519)) (node (lf 11879686289) (lf 6778806307) (lf 1105992) (lf 11879686289)))) (node (node (node (lf 4630814725) (lf 4161159206) (lf 495453140528414758) (lf 92369177608216)) (node (lf 46731190509587) (lf 116561924366530) (lf 9298240007368016167084) (lf 13893058618)) (node (lf 6375612447) (lf 6107619411) (lf 139105000063196) (lf 126458199326806)) (node (lf 32438613270563) (lf 68725718605853) (lf 3211591) (lf 32438613270563))) (node (node (lf 40133852274697) (lf 4501275802401721630746) (lf 62129454227529) (lf 17046896664)) (node (lf 17044108140563) (lf 468418346611163144) (lf 62129856716849) (lf 15033983072)) (node (lf 10625756950164884652048) (lf 46734747664404) (lf 3187075) (lf 136354877866086)) (node (lf 96768634470540) (lf 123709890928797) (lf 3162463) (lf 96768634470540))) (node (node (lf 1187975) (lf 1432179320012783646) (lf 7181459499) (lf 138548935098396)) (node (lf 17593863929864) (lf 6241787981) (lf 2056371) (lf 15301640264)) (node (lf 24741763391523) (lf 47834259308566) (lf 3260687) (lf 24741763391523)) (node (lf 1450033) (lf 9371954918371161129118) (lf 3219847) (lf 1450033))) (node (node (lf 1204243) (lf 811075) (lf 68727060930605) (lf 11543273516)) (node (lf 981886983952621714) (lf 1695943) (lf 17114833147) (lf 16107823216)) (node (lf 127004935774371) (lf 1794139) (lf 3244331) (lf 127004935774371)) (node (lf 483379) (lf 106993846205060452603936802) (lf 14228185172) (lf 483379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfba3a8c4db0425 0x107a3a9c3090752 0x87a3aac17d0956 0x5e420f875789a6) (w 0x15642ee85808eb3 0x142a8854e8b03 0x1d7627d85188eb7 0x16a23afc46b0825)) (q (w 0x1416285450bb6 0x1d8e04c82188ec3 0x151c2a24765867a 0x177c2ad4767800a) (w 0x1da6002805d0a82 0x85a3b5c1670815 0x1254209476d816e 0x1dc61d583ea8edf))) (q (q (w 0x154602e85510ac5 0x8b410d45638b46 0x1dd602881c68ee7 0x1dde20f84d30445) (w 0x154a3bcc0b90431 0x17402385590bba 0xc641d8833c8aa7 0x1df61d8851a8ef7)) (q (w 0x2b6056832b069d 0x107a3bfc32706c5 0x24c066478182f2 0x13a427940938256) (w 0x83405882148257 0x1e1619383688f07 0xde6118837909e5 0x169a3c3c48f0825)))) (q (q (q (w 0x174162855b0bbe 0x1e2e10582128f13 0x84a3c6c20b0431 0x17bc008478f89be) (w 0x1bb403546998d32 0x1aec00847918bfe 0x1e4e10482128d77 0x6560fa82270329)) (q (w 0x8343cac0ab0429 0x15be2ef856e8f2f 0xcfa3ccc3a50681 0xca41a7479b8632) (w 0x94c12686ac8f3b 0x1e7e1328246849b 0x1aa0f9c1f300d5 0x10b4206426384c6))) (q (q (w 0x133428d47a187e6 0x1e9627d851a8f47 0x423d3c49b0825 0xfba3d4c211041e) (w 0x140c16c47ab8746 0x2e410b47ad8a02 0x98e13082628f5f 0x9023d8c1ad0495)) (q (w 0x169c16247b388be 0x4bc1c783de8b4f 0x1ede18884c88f6b 0x10223dcc3f30815) (w 0xb123ddc4d70666 0xd4a29fc53f0b4a 0x11dc28c45a58652 0x157c2ea85908f7b))))) (q (q (q (q (w 0x1efe11487928b23 0x16923e0c38d01f9 0x10ec0c745a5876e 0x5e40c647c382f2) (w 0x132c28c47c58862 0xa411147c78816 0x31c39247c9804e 0x1f360bc821e8f97)) (q (w 0x1f3e226830b057d 0x1ba23e8c4cb0815 0x10c06d47d38086 0x1f5e209873a8fab) (w 0x1740bb825b043d 0x142a085430ab6 0x150e0ff80c1018a 0x16aa3ecc053038d))) (q (q (w 0x1ba22a5c2c50a96 0x5940c945ab851a 0x1f7624c84128fb7 0x714074819d047d) (w 0x1f7e02180de833b 0x1f7a3f0c2870681 0xa341a047e38272 0x1034268833e8fcb)) (q (w 0x1fa61d287e48fcf 0x10223f5c3e501b1 0x16a416247ed87e6 0x1e3e113878e8fdf) (w 0x11b43f8c5310e91 0x15142a385a9058a 0xc6c18e87bb000a 0xd040b0816909a2)))) (q (q (q (w 0x86404c87e7067e 0x186438484f509be 0x1c2c3d682db0da6 0x7fc27f867b0daa) (w 0x1e3c14685050d5e 0xc2c1f742db89fe 0x151e14687e68a8b 0x1d222d4c30b0581)) (q (w 0x110c21f874d0a56 0x1eb216dc4ff05b6 0x1cec36a870b0fba 0x1f8a16dc4ff05b6) (w 0xbbc20c452b8146 0x89c10947ad838e 0x1fce18c833c8f77 0x37c06c803d0a85))) (q (q (w 0x13fc16d86e88feb 0x1fde063822085b7 0x1982097c12f01fd 0x8ac10947f98172) (w 0x156e2ad805c8ff7 0x1f8c299c5330e61 0x264374878f0cf6 0x2dc31f80b90cc2)) (q (w 0x105a3c7c2db0e36 0x4e41f747fd8692 0x7b42c0805c8fff 0x7dc0f8806a83db) (w 0x200615284208b03 0xa1c401c46b0831 0x1fb2402c3410a2e 0x3043b447ed851a)))))) (q (q (q (q (q (w 0x133419e4807818a 0x202e1d1833c9013 0xd4610b84e106a1 0xafa406c4e10431) (w 0x11ac28f480f861a 0x204e10482189023 0x86a2d7c5af0589 0xeac28d4815844e)) (q (w 0xc9c1bd481789f6 0xf7a40cc35306aa 0x206e1b4836b065a 0x207627584b10849) (w 0x36a40fc0c101b5 0x176c2cc4821818e 0x177429e80048b33 0xc7c1e7835a8a7b))) (q (q (w 0x17be2f7806a9047 0x109e27584b1084d 0xcea258c30b0991 0x7ec0f94825899a) (w 0x17a422785f683e7 0x134419b840c83f7 0x209e1438414866f 0x1ea41c5838d048d)) (q (w 0x1ea623585168717 0x90e12484df0485 0x92618881eb098d 0x1722afc5d50abd) (w 0x7ac2c8c25f0b22 0x14fc2ca482983c6 0xd9426c836a9057 0xdae24a841486cb)))) (q (q (q (w 0x20b62ac85dd0ae5 0xdb209ec05d027a 0xf341b2482f89b6 0xac41ad48318c02) (w 0x20b402e42b187d2 0x20ce19b833a905b 0x17ba41ac1af0489 0xbcc0e145ef8d3e)) (q (w 0x143412241c385e2 0x20e60d68244906f 0xffc2a785930b95 0x674088454f800a) (w 0x172e1d18516833b 0x20ee222844b0e69 0x63a2a0c5410009 0x157c02e483d803e))) (q (q (w 0xc64063835c8abf 0x2106404851a907f 0x24a421c3f3083d 0xc043da4093805e) (w 0x13fe27f878e8f6b 0xab2157c283055d 0xc041ee42838506 0xf7618184b6855b)) (q (w 0xf7a150c2810541 0xc0c25a43df8602 0x33601780cc896b 0xa7a024c02d0091) (w 0x9c065429f8502 0xc4e17b83128197 0xaa2153c02b054d 0xac15542a98056))))) (q (q (q (q (w 0x11601280448557 0xa5a023c025008d 0x9e414d429784f2 0xf5617d83d48537) (w 0xa62257c2fd095d 0xbdc18a429984f2 0x12b617e84ac862b 0xc921ffc27f07fd)) (q (w 0x10b43dc432584fa 0x154e0128552896f 0xe2a3c7c027100d 0x1524002438b85a6) (w 0x162a680048a93 0x1722a6c55d00b9 0x158402e45598ab2 0xb162d682c480bb))) (q (q (w 0xc922aec5bb0649 0x16e419245618b7a 0xffe2e483fe864b 0x15622d6c5dd0b7d) (w 0x177c2cb45598bba 0x16e62ef85cc8b2f 0x169a2a0c5df0a81 0x176c2d045a78bbe)) (q (w 0x15962ed85648b43 0xc922b5c5db0ad5 0x176c1ff43258bb6 0x15262ea854887ff) (w 0x122cdc5c70b35 0x171c02e40058b8e 0xb162e382c480bb 0x15c22abc5930aad)))) (q (q (q (w 0x164c2bc45718b26 0x15f62c9857c8af3 0x422c6c5930b19 0xb2400842818502) (w 0xa1614280108593 0x4216ac2d50021 0x1ad400842d385a6 0x16ee35b80108b27)) (q (w 0x422dec6b30021 0x199400845bf8d02 0x172636a80108b8f 0x422e6c6c30021) (w 0x1b1c00845d58c92 0x177636680108bb7 0x422efc6270021 0x1afc00846278da2))) (q (q (w 0x4636580108c93 0xb62006c00d05b1 0x17cc16c400f801e 0xa9e13d82a685b3) (w 0xaaa154c27b0551 0xbe415342ab84f6 0xaa617c82a8854f 0x16ea155c2f90555)) (q (w 0xbfc15745bb8bf6 0xa0e17f8282855f 0xb6217fc5f90b25 0x17dc2de42d98bf6) (w 0x16f62f585be8b27 0x17222dfc5e90b8d 0x18242e645c78c36 0x17362f385d48b93))))))) (q (q (q (q (q (q (w 0x1aea2eac60d0bb5 0x184c2ee45db8bfe 0x177e2f185de8bbb 0x19222f1c6170c4d) (w 0x184400845e78c0a 0x150e01385428023 0x6ac0d685bb00d5 0x17ce14083528bd7)) (q (w 0xb4a2ffc00d0bb5 0x13841a940fb81f6 0xecc27b87ee8c0b 0x183628e8519073e) (w 0x98c03580f30485 0x19c423b86748c4f 0x19961fb84d68c93 0x189a340c3f509ad))) (q (q (w 0x1e7a0f8c1f103ee 0x142c12246278a16 0xbc417683528d67 0x84410782d28d6b) (w 0xd9c27782ae8d6f 0x143c1c8436786ca 0x6b441b800e8723 0x7d411982768d77)) (q (w 0x1afe26e834e8467 0x1b0e0ff8177043d 0x105c20982ed053d 0xbe42b182aa8d8f) (w 0x5cc0af818e8ac7 0x5dc0f081908d97 0x79c26446cd8f1e 0x1b5614783408da3)))) (q (q (q (w 0x17723cfc1730f1d 0x1b0a3dcc00f001a 0x5dc3cf46c384b6 0x17fe00785fe8f3f) (w 0x1732403c0430f9d 0x1a6241bc00f001a 0x84a422c00f001a 0x1e2c34c8847841a)) (q (w 0x212e10584e29093 0x1f7c160833907dd 0x2136021844d0616 0x37a427c3090f11) (w 0x2bc10a4851814a 0x82c2f14853841a 0xa3420b873890ab 0x11342d44857850e))) (q (q (w 0x216e04c821a90b3 0x862428c03710a1 0xc7419e485d89be 0x218601b818e90bf) (w 0x1b92196c32d09c5 0x11340c94863889a 0x4ec06f48658086 0xc4403c4867807a)) (q (w 0x14b4291874c80f3 0x10c42b885890d3 0x1cbc29a87470dce 0x151a42bc74b0a6e) (w 0xfcc2104547888e 0x15342d082a890b3 0x1c6442b863c90d7 0xe842d7485790d2))))) (q (q (q (q (w 0x11ec2584869872a 0x7741ee486d83ce 0xcf20eec4250852 0x16c21eec0a3074a) (w 0x36a437c3150a7e 0x147a438c027004a 0xcf2439c501091a 0x102a43ac31b072a)) (q (w 0x12c243bc46d07ea 0x8342df4879889a 0x21f6106821890f7 0x215c33c852d0ced) (w 0x21fe14985a690af 0xc7426b8405067d 0x22060b081690a82 0x220443b887f0fcd))) (q (q (w 0xcfc14a854090ff 0x21fc26a8205040e 0xfdc19b84d690ff 0x1e2440c20502c2) (w 0x135a03cc03d03d6 0x169a441c27d04fe 0x20b409f488587f2 0xcfc1718298905b)) (q (w 0x16542a0831d067a 0x8fa443c5590ab6 0x8140af815504ae 0x1e609d807882ab) (w 0x135a43fc87510fd 0x30c14482ab110a 0xc2c16082bf063a 0x15042d080430faa)))) (q (q (q (w 0x21c42ad854d110e 0x30e22588751106 0xcfa144c5230fe1 0xcfa3f8c27d04f2) (w 0x30a442c33d05c6 0x30e0018001040e 0x8fc26281e704ad 0x169c22c845f08aa)) (q (w 0xf7426b888501e2 0x22262b788750fe2 0x222e18483a107d1 0x3c40aa817302b9) (w 0x14ac14c8798911b 0x1fc42a081a5111a 0x22362b7887110ea 0x95c10e81e70321))) (q (q (w 0xd02447c23f0482 0x8ec1f3821d107a 0x115c22e82570986 0x4e4078888f0342) (w 0x223401b80db01be 0xc641ea888b0b4e 0x15bc43a888909a2 0x21c43f8844b10fe)) (q (w 0x1fc443f80c303fe 0x15642ca85850896 0x21c42af85c50ab6 0x13f444285a68187) (w 0x1fc42ad80c3099a 0x1c22061c87110ea 0x10140c644578a46 0x78c25581d507fe)))))) (q (q (q (q (q (w 0xc2c201829887ff 0x16541ff84c7098a 0xffe0f1853f0fde 0xffc22c84550989) (w 0x410384d707ff 0x632201c1e30006 0x64a202c17102ae 0xffa22ac037003e)) (q (w 0xa621ffc1e3080a 0x131c262830b08da 0x14f43f785950952 0xffc26b82050ece) (w 0xcfc442840308aa 0x78c43888750fe2 0x1e64078815487ff 0x63402181610532))) (q (q (w 0x1fc43ad81710322 0x5562c6857110ea 0x552201c1770321 0x1fc42d7853f0b2a) (w 0x2044262415590ea 0xdc0aa44058952 0xc741ea84031116 0x21c443a83ff0632)) (q (w 0x5562e081e30896 0xffe0eb81d5043d 0x21c0e781d30471 0x11ec06c818d04ae) (w 0x131c26283e7080e 0xf7419e829907fe 0x112c0f1833f08aa 0x14fc2ca85af0b1a)))) (q (q (q (w 0x73e43a87f1110a 0xc2c0c881d5098d 0x572255c1e30086 0x101c2c2c1a302e2) (w 0xffc0e784c50eb6 0x16bc29f85950532 0x133419f888508aa 0x1fc40aa84cf0996)) (q (w 0x12ac0f1887110ea 0xb941a041558896 0xc241d084c9039f 0x78c20281550b4e) (w 0x115c144844b0186 0x55643a87f105b6 0xffe17b82fb07d9 0x165410286650531))) (q (q (w 0x10162d7853f0eb6 0x1312332c7b309ad 0x95c11e818908ba 0xa6443b846d02ce) (w 0x1d9c29e85870b2a 0xcfc2028665040a 0x67c12b46658fe2 0x162a0cfc58d0eb6)) (q (w 0x6840d28257000a 0x90411d819f0b5e 0x163f8866509aa 0x63412b81590471) (w 0x58420584c108f6 0x16343ad85950532 0x13f419f85af0a7e 0x1426784cb099a))))) (q (q (q (q (w 0xe843f882890896 0xdc1f683eb074a 0x49409380bf0242 0x4d43ef80d901be) (w 0x21d4438815500b6 0x63420384c4800b 0x16e0f181d303ae 0xd020aac49b0e69)) (q (w 0x14ca0acc2df05ba 0x16002819f8a46 0x215c0028867033d 0x6861e883ea800b) (w 0x74e3c6887d0b8d 0x372299c0990a46 0x10822c5c027004a 0x7fc441466587f6))) (q (q (w 0x2046021818e8f67 0x1241ec45d0481 0x12a43f740058a66 0x14ce2a087670ab6) (w 0x560c680150321 0x1443fc5230c7d 0x220e09280d8800b 0x642444c1610815)) (q (w 0x5cc100822301a6 0x54443e86989117 0x148c357488d8132 0x124c3454005800a) (w 0x125c0aa488f8d1e 0xf409b80de82ab 0x17fe37685fe9123 0x1600285230e35)))) (q (q (q (w 0x1c1c007800d0bc5 0x3be077808a9127 0x1d6c18e809d067d 0x11e423684070b5e) (w 0x11e62e884ae88db 0x225604e80bf01b1 0x3140ff825d0441 0x30e43380c2912f)) (q (w 0x1c1406184ab0dcd 0x215610688548187 0x226e04c88998432 0x1d3c29480c30e5d) (w 0x1c6435688971136 0x30e42b80050c7a 0x88a44dc4a90989 0x7fc2a6854302ee))) (q (q (w 0x1d1c293874e913b 0x30e00280c3113f 0x54e0c981530321 0x14061844f0dcd) (w 0x5a40c9400590ae 0x15ec0b640c3806e 0x87c3cf822090af 0x57c0b9818c9143)) (q (w 0x1f6e01b87da9147 0x1072452c8a30ece 0xff426b48a7894e 0x19e4291867a9153) (w 0x181c3c448ab800a 0x1e22456c6f70d82 0x1562457c8710fe2 0x1d9c2d380bf0952)))))))) (q (q (q (q (q (q (q (w 0xc4c2da85b30b62 0x101205fc4c9098a 0x103c2688789112a 0x78c0c4840b10ee) (w 0x37c01b803d017e 0x169a458c7df01b2 0x4fc41685750952 0x81c18e808a8aeb)) (q (w 0x1062459c5b50ece 0x11ac28a87e18fc2 0xc4c01b88b2916b 0x46c08c87d501b6) (w 0x132426280750aea 0x22261fb88889167 0x22242c587f11161 0x9fc1fa87609163))) (q (q (w 0x27405283390812 0x22c6444858b1162 0x22de17b82fd0985 0xe8c1cd83ad1162) (w 0x22c627d84770a2e 0x22e639385290e75 0x22ee27d85170746 0xdc14c48bd9162)) (q (w 0x1d6a45fc0df0682 0x27405288c19116 0x16bc29f8595117e 0x230e36086f70b16) (w 0xa642ca888b0a79 0x21d419d809d014a 0x213426088c30636 0x11f4360858b0f56)))) (q (q (q (w 0x1f7c45f48c388de 0x145446188b8917f 0x1012458c8b1117a 0x103c26984d10116) (w 0xdc0c4840b10ee 0x46c08c87d501b6 0x22cc0f181eb105a 0x22e44488710fe2)) (q (w 0xfd42d787c90eb5 0xce420484d304fe 0x2224045809d014a 0xe8c1cd83ad116e) (w 0x94427d84770a2e 0x101622a82988117 0x29406b81530eb5 0x12ac2028341013a))) (q (q (w 0x4d409d88ad03c6 0x14fc2ca85af0c0e 0x22b645c86c10dee 0x5cc0bc854f09ad) (w 0x29406881ff0446 0x22b418d833d013a 0x22ec23e846f0a2a 0x22c404586c10c0e)) (q (w 0x135441e408b89f6 0xa64189833f0986 0x48429e85950b62 0x78c4438895024a) (w 0x3643ef858b017e 0x2fe06f803d006e 0x48609281210481 0x13240c4818702b9))))) (q (q (q (q (w 0x4842ac85b10626 0xff40d284610952 0x1f7c2c580bf040a 0x2fe06f803d01b2) (w 0x13441538421095d 0xcfc3cd81e3030e 0xc4c14c84c30992 0x175c2cf85b30b2a)) (q (w 0x2fc16285a70a7e 0x37c01e80370fbe 0x10c2a180dc817f 0x7f410c415d8626) (w 0x16dc0f58312834b 0x11643ad84c50986 0x572230c4d707fa 0x22dc2c5875b0b6e))) (q (q (w 0x10c160830f1152 0x5760d2858b08c2 0x55c0c780d30445 0x1d6c26b846182b6) (w 0xcd40d2815d0b5e 0x26404e80a50672 0x22dc2c58401017e 0xe8c1cd83ad0f66)) (q (w 0x22fa05fc4fb0a2e 0x5763f888751056 0x29404e88c10b5d 0x68c12d81d88a9f) (w 0x165429e855902e2 0xc6c1e8833b080a 0x29404e84010a9e 0x9f413c833a82e3)))) (q (q (q (w 0x13040b8815c8347 0xffc42683110976 0x162c20087ab07d6 0x14540d1846f08fa) (w 0x1bcc294870882bb 0xc6c2ca853f02e3 0x7660d1833d117e 0x78c0f581250f11)) (q (w 0x5cc445821f0446 0x14f213ec5af0eb6 0xa6426b859508c2 0x69c09044618802) (w 0x21940f181eb0ab6 0x15042bf857b02da 0x158a090c7670a7a 0x31415f84d707f6))) (q (q (w 0x78c0f584c1018e 0x10c06e812102a6 0x9f418d833b08c2 0x2740d1858b0802) (w 0x5c404c81a5014a 0x11bc28a815d03b2 0x93c27d80bf08fa 0x165420240bf8802)) (q (w 0x1e2429f81e30956 0xbdc17d83e882bb 0xd0443a815c834f 0x5760d381a310e2) (w 0x14f42ac81e302a5 0x12f40ba877683b3 0x15041e781530ac6 0xc2c3e7855b07d2)))))) (q (q (q (q (q (w 0x7642ca82990956 0x68c13e831b0676 0x574052809d034e 0x3440d287c90802) (w 0x11bc0ae809901ae 0x4d409d851708fa 0x57620084fb0746 0x46c06d81870449)) (q (w 0x21c40f1882d023a 0x47408c824082eb 0x15d422e82050233 0x22dc43884c51166) (w 0x13220ecc8b702ea 0xc4a230c1eb00ea 0x169c0a985b30086 0x5d40ec84c91166))) (q (q (w 0x145c45b839b08c2 0x7663f8887109f6 0x4fc202811b0fa9 0x115409044ab82ea) (w 0x7ac06d8153080a 0x15e42ca84ab007a 0xc7443885af0a7e 0xd0419e84d50636)) (q (w 0x93c0ec846f0a2a 0x1fc427d817104a2 0x76623e85168243 0x15cc09f4405875a) (w 0xff422f853d0232 0xe6c19a84d704fa 0x944202851708c2 0x29404e84fb0f66)))) (q (q (q (w 0x46604c81a50f92 0xc6c19ac8270675 0x11ac237851504fa 0x2940d287c90232) (w 0x1ecc0908099013a 0x100405f815d02e2 0x22e27d84050116 0x228412e87671139)) (q (w 0x2bc2f340bf83fe 0x96c3c441198caa 0xf401b88a104ba 0xa6419f84d50243) (w 0xdc3f8853f0b2a 0x21c43ef80df0dae 0xa640f5886482bb 0xc740b6833f0956))) (q (q (w 0x7ac0ba40038006 0x814090815282eb 0x21c4001875a88bf 0xe2be85790fe2) (w 0x1354078821d0475 0x5406d833f0236 0xc000803708aa 0x15c4438817508be)) (q (w 0x1fc429f85950b5e 0x9f2001c15d02e2 0x6943d981710f92 0xc04c809d014a) (w 0x11bc1d883a30736 0x1ef428c851b08fe 0xe27d84050116 0x1bac35c85fd0fe9))))) (q (q (q (q (w 0x1322045c0df006e 0x4d41f3878903c6 0x1c3c294871a8237 0x96c2a8856082bb) (w 0xdc1fe88a109ae 0x22c06080c7018a 0x1ae42fe80d901be 0x5d616181ff0dd6)) (q (w 0x69606d81870445 0x69406080c70ac1 0x12a422c855109ae 0x4d41f384c30992) (w 0x1bac2fe886702ea 0x5d60ae82c303fe 0xe5c090811b01bd 0x145c0ff8867074e))) (q (q (w 0x145c0ba815d09f6 0x1bac35c85fd09f6 0x6340ab84d68237 0x130409081730706) (w 0xfac1f780df0116 0x7fc37586b90bfa 0x1e240f184028117 0x3ba0bac1ff0242)) (q (w 0xdc06a80bf0646 0x1f3c36c40bf83fe 0x17f40bc81770ac6 0xf34233852081df) (w 0x7041f485ff08d2 0x77c26082590fb2 0x13b40778015043e 0x36c06385430e1a)))) (q (q (q (w 0x1bac35c85fd017e 0x4d4433846b03fe 0xe0c26b40bf86fe 0x63c260815707d2) (w 0x5cc11180d502a6 0x22c09a8175017e 0x13c41f088670a76 0x1bac35c85fd0972)) (q (w 0x10c15e408b83fe 0x1454045815c817f 0x144408d847d08de 0x1944127868709f6) (w 0x31406e408b84a2 0x82c2ed40ef826a 0x46e04c8219041a 0x4d406f408b8116))) (q (q (w 0x1e41cb81750242 0x674025815d03fe 0x1ae42fe865103fe 0x11f4235851b0dd6) (w 0x146423f868708de 0xeac0ae407989f6 0x46c27d851b00f2 0xe45580030116)) (q (w 0x1e630186bd0f11 0x22e30c86d30f11 0xfbc1f4813507a9 0x169c2d985c1062a) (w 0x21d43f988670fca 0x48618d833a8237 0x1cc20a9c07301bd 0x5d6395815d8a4e))))))) (q (q (q (q (q (q (w 0x5d429c85290e91 0x69643e85e6833b 0x145c11dc3a30339 0x106439a427d89f6) (w 0x1cec1b586948647 0xd0414383230a4e 0x83410580108647 0x171a1c1c21906d7)) (q (w 0x149c0e943fd8416 0x26419144038706 0x93c23584710806 0x1222191c27d0a2a) (w 0x69c16285cf0236 0xd0418d82e5033a 0x173a08dc1a3067a 0x7ba0d3c489058a))) (q (q (w 0x264201445f8b06 0x93c28a83230236 0x14e40ae411b84fa 0x46c11d851a84fb) (w 0x149c38d411b89f6 0x22ac001811b0e2a 0x18cc294863e8007 0x8ee28b811b8746)) (q (w 0x8ea191c20d0bbd 0x82c2ef423b89f6 0xd02201c219041a 0x106414384030132) (w 0x11ac28a84770c6a 0x46c28d423b8476 0x18fa08dc4fb0476 0x46e08d86390a4e)))) (q (q (q (w 0x8ee14a81690fcd 0x22ac001811b0c5d 0x83410586988007 0x1a8c29486ae8237) (w 0x80c26b44038746 0xc243684461863a 0x1d9c2c387ef04aa 0x27405286a3111a)) (q (w 0x1abc19e85290146 0x145c26684f709f2 0x1a7434b85ed0806 0x12a629386ae88d3) (w 0x1aa423484030a39 0x46c10c44698952 0x1a9445a84ab8132 0x12a4354453988ee))) (q (q (w 0x642234c4690a72 0x100c42044a9843a 0x1a8445584690956 0x1e22001c0030c46) (w 0x1d9a201c5e50c8e 0x1612234c7ef07ee 0x816102816107ee 0x215a255c1e31135)) (q (w 0x134421045398a7a 0x153e1fa84088a87 0xbdc17c82b90dad 0x15c625784c68ac3) (w 0x15ce27d82510ef9 0x15d60ea81cd0319 0x1daa2bcc0af0bb5 0x7dc3ba457d87ea))))) (q (q (q (q (w 0x161614384168aff 0x162e32c80af0ba9 0x146a2d9c76f0dbd 0x17fe27d85cf8746) (w 0x146203cc6f300f1 0x1b7c341824f0ebe 0x113c22286e30b66 0x22ac00184fb0896)) (q (w 0x111422786de8b67 0xcbc10684e28d2f 0x113c2d9869a865f 0x96c2a640038006) (w 0x11dc2e545b384ba 0x116622c84d68d3b 0x1ae6188813b0f55 0x1c36106820b0bb9))) (q (q (w 0x16f23bac0af0431 0x14623bec64310a6 0xe6c28d479b88fe 0x1024268833a8f57) (w 0x1f9e14684470f7b 0x10223b5c4830ed5 0x1a7414687f18996 0x8ac424469d88ee)) (q (w 0x20ae05b8812904f 0x20f614b85970aa9 0x210610082030a81 0x1f160b381e70f89) (w 0x37a2bec4730af9 0x91a424c0370142 0x20e2426c21101ea 0x167c1534839841e)))) (q (q (q (w 0x15b406548578a82 0x88c10f8549024a 0x8341058280910f 0x362445c21706a2) (w 0xc9c271488d8272 0x226e3aa878e912b 0x1fb244ec0b10d31 0x113426347ed885e)) (q (w 0xa9420e48a98616 0x1fdc26a835c9157 0xc4442748ad818e 0x22c605e8364909f) (w 0x332459c3270699 0xda41b18131011a 0x22de18583ec811b 0xd3a1a8c0b706a1))) (q (q (w 0x132c28b48b98172 0x10d415282be9177 0x11ac2668334917b 0x202a19ac51d0a36) (w 0x13dc28c48c18632 0x22ec20448c388de 0x231e1cb87ee918b 0x232628d851905ce)) (q (w 0xe5c465c4f90a35 0x12a625480dc919b 0x1502467c09d01b5 0x36c468c09d014a) (w 0x11c40b0876091a7 0x235e0bc822491ab 0x88a46cc8410ab5 0x31c152835f09aa)))))) (q (q (q (q (q (w 0x33609880cc89ab 0x1da2098c18501b5 0x4aa0c2c17702e6 0x1e8c405412b86e2) (w 0x11d428c47698746 0x150c1ad47a389ee 0x1c403683ec8a87 0x1fc63f8851891b7)) (q (w 0x132246ec0170535 0x15a46fc06f00e2 0xbce087810d05e6 0x23860a3814100d5) (w 0xfac03b81290a99 0x662471c1cb07de 0x165414b419982de 0xf3c158453d8a7a))) (q (q (w 0x232e1cf88ca8563 0x1022234c3f508d1 0x1462472c33f09a2 0x145a473c4f708e2) (w 0x4c411148099012 0x83411487948263 0x1424276832c8f2b 0x1abc1288660865b)) (q (w 0x133445a85ce91d3 0x13361d1880b1012 0x20da475c4630825 0x82412348378c9e) (w 0x65c03e819a91db 0xd34058828080fb 0x141447648ef869e 0x4e41d583ee91db)))) (q (q (q (w 0x66a479c30b11e3 0xc3416040498092 0x232647388c88337 0x200621783f31001) (w 0x2162024c07d0091 0x28c3f4407d885e 0x216623b8516885f 0x171a141c0330505)) (q (w 0x23de42988f58f16 0x1c2c007800d0b8d 0x23ee0bc84d491f3 0x8c433d863f0dd2) (w 0x139c3a18751045e 0x8be27284e90e4a 0x10d618584350571 0x104a272c0c71119))) (q (q (w 0x6bc125448b8916 0x1d4605585c689d3 0x223601e803711b1 0x168c2d782a7114d) (w 0x229e18d831d0eb6 0x43c46cc0f50b8d 0x1aae41386aa91fb 0x152157c033055d)) (q (w 0x82408d482785de 0x1ee638187b88237 0x223a422c69f1089 0x2e42bc415582aa) (w 0x158e01585628af3 0x1eaa3bac20d0ee9 0x94440b47ab89f2 0x1aee10786ba902f))))) (q (q (q (q (w 0x100a002c1810009 0x1c2404544038c9a 0x14f613c853c8117 0x213a0c2c0290309) (w 0x94446484f85ee 0x21b6226886c911b 0x238a02dc44100b5 0xc7c158488f87fe)) (q (w 0xc7e17e85328563 0x127e24f82cd0945 0x142c28385091089 0x14ce21f869c8947) (w 0xe4201fc03f101d 0x264409469d81f2 0x23fe1d3851c91c7 0x10c43b549018902))) (q (q (w 0x241610487789207 0x175a483c1ab037d 0x46c10c490980ba 0x4ec01e80dc9217) (w 0x243e3028218921b 0x2392488c3a30681 0x244e22188e5851a 0xcf20d4c1a9037d)) (q (w 0x9841214915862e 0x1ace13286b284c3 0x146a48bc2750005 0x27442f4919916a) (w 0x8ee052823a90bf 0x1ec241ac2091069 0x1ec607c850f0d6e 0x15a48dc2090429)))) (q (q (q (w 0x1ee087811300f6 0x103a020c041101d 0x111c371411388ee 0x113436f480f8e6a) (w 0x3a226c80f0882 0x144131480f893a 0x123c407491d8012 0x14c48e86ba901f)) (q (w 0x6fa35dc0090f62 0x240d686bb03e2 0x7c60bb84ae837f 0x44a35dc0430321) (w 0x44e2208169052a 0x1b8a3d8c0d50321 0x4ac141491d91f6 0x247e113878a8257))) (q (q (w 0x1bfe37f85270e15 0x248610180c10445 0x88a491c3ab0a39 0x89c3c949258102) (w 0x24a61278518924f 0xa34207492b89f6 0x1dfe1b9877e925b 0x1aaa497c08f0431)) (q (w 0x8342dd49318f26 0x1eba499c7fb0416 0x8a43b647af8412 0x24d611482128edb) (w 0x1c1e38385230e15 0x1c2a49bc26f0f25 0xe8c37a89398a52 0x17ac342847f1012))))))))) (q (q (q (q (q (q (q (q (w 0x1de437682190132 0x17ec0338061109a 0x82412286ff0e0e 0x28c1d888088bd7) (w 0x23c40945fb8e0e 0x19c2f580fd1277 0x128c38545eb859e 0x8d416389370bd6)) (q (w 0x24f60c282228bd7 0x17ac07f8095125d 0x86a033c2cf00ce 0x17ae05980958452) (w 0xc0c25182650a41 0xb3c16388450602 0xecc28e430185a2 0x844313430388fa))) (q (q (w 0x146427d870b108a 0x19c16782d1058e 0x1540e243b38e0e 0xb1c1068219015e) (w 0x1a416881b100c2 0x11fc342846b0016 0x1a638386ff0766 0x8440d8c6270e15)) (q (w 0x20da034c06700d2 0x2bc31686ed0bf6 0xb4416380ab0162 0x145410c83b3859e) (w 0x1a610680690e0e 0x11ac23b87e10df1 0x26405883b30dda 0x1c1c37f806910fa)))) (q (q (q (w 0xc059810e80d3 0x1de441343b38292 0x10641398917038e 0x16ec105878b0452) (w 0x11fc1c986f90d0a 0x146428d846b08ee 0x1bfc034818100c2 0x1c1c27d89330e06)) (q (w 0x8a448b40618d3e 0x16ec105878b0ef2 0x104c23585170726 0x13ec49987030302) (w 0xb3c1688251106e 0x1c1c34f8061058e 0xecc37a44a380d2 0x82c3bc86ed0b96))) (q (q (w 0x11dc28b83930b76 0x94441b84a30df2 0xb1c34f84fb00c2 0x19c0c082cf05a2) (w 0x24cc38186ff00d2 0x8240d840618e0e 0x16ea030c06100ce 0x184334406790a6)) (q (w 0x89c3c5806680c3 0x19e2b9864f00c2 0x14a437a88e31015 0x1bc418c80670d3e) (w 0xc02034c70b09da 0x19e385806900ce 0x1bb403080b91029 0x249c34f406780ce))))) (q (q (q (q (w 0x1bd4030864f102e 0x18638380671272 0xa9a033c071098d 0xd5c1bd40698b42) (w 0xfac16f83ec8363 0x1a4c24a8746858f 0x1104205415582aa 0x4541c680fe859f)) (q (w 0x18403542d1821a 0x98e030826280d7 0x3a16fc0611035 0x1842c0400f80c2) (w 0x36030800c8603 0x203a1c6c06111c1 0x1840f943b380c2 0x18603081be83e7))) (q (q (w 0x6fe1f7838107a9 0x179a066c0cd06c5 0xf3445b44a38422 0x160604c80d88a2b) (w 0xda22ddc12501b9 0x1b8a2fdc02f0066 0xaf2316c44f0896 0x127420a464f8ac6)) (q (w 0x3c2ea4415853a 0x3c1404669801a 0x1a1614e82d9001a 0xede1e083b711f1) (w 0x1b7a1e0c685082d 0x1b8a34fc449087a 0x1a7e34f87350886 0x1062376c50709c5)))) (q (q (q (w 0x12cc21546f1891a 0x1be6141881c8deb 0x17221c5c38b0d39 0x1aa34ec00d001e) (w 0x21320a1c14b0286 0xf6c290414b8a16 0x123c20c46ff8a12 0x1c1e1c983ea8e07)) (q (w 0x1772385c2ab0579 0x20cc3f247e18156 0xbbc15047e5851a 0x206e17c886a901f) (w 0x23e2419c2a50c95 0x1e2c2ed4853878e 0x17ce14285f290d7 0x240a470c07707d9))) (q (q (w 0xb4072490387e6 0x1a2c146868281cb 0x24ce14a840c925f 0x103a470c07311c1) (w 0xb64142493985ce 0xa4112493f801e 0x540224941804e 0x24ce0b489329287)) (q (w 0x198a4a2c8130d55 0x5e442149479026 0x252604c84cc9087 0x108c3bb82a31161) (w 0x86a458c1790872 0x13a400642318462 0x3f2108c21101ea 0xc74065412d825a)))))) (q (q (q (q (q (w 0xa3415c44e98632 0x8c605b82309297 0x4b6122812d0495 0x150e21d82a50a85) (w 0x1dca4a6c1190435 0x1f8410d47738166 0x1e5c2ed47e18f16 0x2546116894f8f16)) (q (w 0x1e5c3c587730b99 0x8b43f04773845a 0x25563cb85e692a7 0x82c2f349578f16) (w 0x17442b84959841a 0x1e2c3cb85c68ae3 0xff24aec22d12b7 0x24e21fec2190eea))) (q (q (w 0xa4c1a0493985c6 0x258646d80dc92bf 0x16da4b1c309063d 0xc5402385b78aae) (w 0x37c0388159056e 0x147a0acc34107de 0x111c3f244998932 0x6600c81588fcb)) (q (w 0xaec16084370555 0xaee42088a082b3 0x25324b2c20d0b79 0xf1c24c494d8f16) (w 0x12662408516878f 0x64a4b3c4710a2d 0x178a4b4c043089e 0x1b1c345496b815e)))) (q (q (q (w 0x1df63c5877c92db 0x188a0d2c78d0349 0x9fc20e496f8f26 0x1e2c2e4441d84f6) (w 0x5ac01c802092e3 0x162c4094021809a 0x32026c65900c2 0x2132108c2110a1a)) (q (w 0x9fc204458b8a1e 0x25ac32f484d84f2 0x5cc0b0818e92d7 0x12661d6849892e7) (w 0xc4a110c8410441 0x25d626284c705c2 0x1de24bbc44b0321 0x10040aa49798416))) (q (q (w 0x1bd627586f482ab 0x206a37fc4ed0dfd 0x10c4421481b8056 0xe0c080028863) (w 0x11a2421c06111f9 0x60448b446984fe 0x86148802091fb 0x8248bc4431259)) (q (w 0xc6445340218142 0x229e08d82128143 0x1082496c4810811 0x177a014c02b0052) (w 0x13843bc497b8162 0x20341a7497d869e 0x84c105857892ff 0xa4415e49818436))))) (q (q (q (q (w 0x261602187c29307 0x178a4c3c7830b99 0x9415f49898f06 0x143c34240258056) (w 0x263605885e69317 0x16ba3fec7fd042d 0x121e1cb848708ea 0x1a122eec0b10bb9)) (q (w 0x1c343bc498f86fe 0x21c06c49918cba 0x264e1d681a6810f 0x4824cac0070bbd) (w 0x235420441218736 0x23560908469081a 0x88a206c4690819 0x1604409415b82b6))) (q (q (w 0x16063b180de88d3 0x210c088808f0b8d 0x1f54374499780a6 0x266e3ba85c69333) (w 0x135a3bdc0a30ef5 0x56e468884102b6 0x257a441c11d1105 0xc6c19e495f8742)) (q (w 0x267e18c83dc933b 0x76e23381db0969 0x105a25ac86d0dcd 0x14ac37342ed85da) (w 0x80c100876090db 0x146c4c985189343 0x1eac26583f307f2 0x268e23b851c9327)))) (q (q (q (w 0x20224d2c3931011 0xecc20c49a788d6 0x26ae3b188089353 0xe841ca83390819) (w 0x103605785c68743 0x138a108c2110b8d 0x10d4362470d8e1a 0x10d613d82790d62)) (q (w 0x11ac23b84130d15 0x23ce47986e4935b 0xbf617e89090959 0x10822ddc11d0b75) (w 0x1f1a484c2a5086e 0x3924d7c1670906 0x14b434840e5805e 0x26c604d80de8a5b))) (q (q (w 0x1daa4d9c0b11025 0x6ac13049b5888e 0xe9c3f74261871a 0x18724dbc7a30a3a) (w 0x2e408a49b9920a 0x16d62cc85b49377 0x14724b3c4f712cd 0x1e224dec47f04a6)) (q (w 0x262a4dfc1eb03c6 0x23c123450d8a1a 0x10ee21d86ba9317 0xe8235dc0a50da9) (w 0x8ec3f28547013a 0x225c49e4547888e 0x234c2cf46d583fe 0x4a440d82a9007a))))))) (q (q (q (q (q (q (w 0x1fdc0b9817902ee 0xc641af883f0446 0x13ec26b42a9818e 0x206e0f581908fcb) (w 0x88c10f81250195 0x150401d82be8197 0x1043c4855b060a 0x27061d589bc927b)) (q (w 0x270e0f181eb0abd 0x1d82097c38f025d 0x102a4e2c15f02ca 0x13ac37649c79176) (w 0x75c064893c8ddb 0xfec1fc87570446 0x208c21183d309a6 0x5e415285431212))) (q (q (w 0x5e42b14543889e 0x126414688d49047 0xfbc03b8192927b 0x25a24e4c13b007a) (w 0xa624e5c1b90376 0x10fc20449cd803a 0x121c28c49cf88ee 0x26a414244878a36)) (q (w 0x1b2c36649d18656 0x142428386688d9b 0x446130811093a7 0x1b824eac20d0ba9) (w 0xd0c4e846e18616 0x26446049d18652 0x1ffe1d287fe9183 0xa642ca85ad07a9)))) (q (q (q (w 0xadc062801705ba 0x1e6443a83eb0ffe 0xe9405180df01b2 0x16560e485628533) (w 0x16b63c589d50425 0x1aca3ccc5290e85 0x241438946b38412 0x1e6e127879a8fff)) (q (w 0x1b424eac1e70fb5 0x4d41f746d188fe 0x17642d38551074e 0x132425781eb0ba2) (w 0x225c35349d78986 0x70426381af137e 0x11f42d385d1095e 0x1b1430589d708d6))) (q (q (w 0x1a3422882730df6 0x18dc3cc87290da2 0x8ac39f844b0452 0x148c3a085270e7a) (w 0x16b411386730e86 0x148423381c093b3 0xf3c235871f09da 0xe5c1f48517079a)) (q (w 0x274c139826f09f2 0x1ca4368868d059a 0x8ac39f844b0f32 0x148c3a085270e7a) (w 0x16b411386730e86 0x1b0c41a86a688cf 0x1b44346846713b2 0x112c16689d304de))))) (q (q (q (q (w 0x89c33985270e7a 0x1cfc3a185230e82 0xe12233c5ad0456 0x21427c839707a2) (w 0x169c2a888830246 0x17442ec8221114a 0x1f6c257878f0ba6 0x11fc0f388a3098a)) (q (w 0x1cf437084668247 0x1e6439487430a4e 0x43c07b866887a3 0x2e44dd80530baa) (w 0xeac389865912f2 0x11bc28b85cb0726 0x1ca41e8827509ee 0x15c2233c5ad0f32))) (q (q (w 0x275c23e85a7137e 0x11a43534571909e 0x15c409a8897018a 0x112c37d86c50c16) (w 0x18dc39482270ce6 0x16b4115873f0452 0x412234c4670f32 0x204c09c83ab0132)) (q (w 0x11ac0e3804b009a 0x82431380e904e6 0x18dc39486c30d4e 0x14ec11386730452) (w 0x1e642d6822b0a22 0x268410f404b8972 0x1324262830903ae 0x5dc0f180150096)))) (q (q (q (w 0x1bec362860b08d2 0x1ca411386730896 0x16b4115873f0f32 0x1eb4399404b88ce) (w 0x19a428b846b08ee 0x12c1bf84f9072e 0x16b439483d104e6 0xe5c28b404b8f32)) (q (w 0x75c091404d89f2 0x131426784f71142 0xc440f387db08fe 0x1a9a091c6d10612) (w 0x48c3cd85cb0ffe 0x1a344e0847f0cb2 0x1bec362860b0096 0x1ca411386730896))) (q (q (w 0x1cfc11486370f32 0x1d0a025c5ad0456 0x12e02587410a46 0x12c39e85270e85) (w 0x48e2ab85d88097 0xf461938373069d 0x11e2233c10704c1 0x230c28e83a70b4e)) (q (w 0x11dc4044469809a 0x201a2b8c3a308f3 0x225c43386c30ac6 0x175623787608b5b) (w 0x176618881eb0991 0x1e6a305c06d057d 0x2474390463789f6 0x171a32cc6390cea)))))) (q (q (q (q (q (w 0x2400386698a46 0x2dc11480e48ce7 0x1fcc41883ea8d1b 0x17341d28033005e) (w 0x39409981450132 0xb4017822901ce 0x1c34685db0bce 0x4d406c40e58012)) (q (w 0x31c3f540e7818a 0x148c16f468d907e 0x18c019802f09b2 0xc5c2bc834e85bf) (w 0x17343c883e506ba 0x31c272868d01b2 0x18c02f8009000e 0x186a1aec39300ca))) (q (q (w 0xbc3c2868d89da 0x1a342fd46a78066 0x176c1d1861705be 0x2400385e70d4e) (w 0x148421481da85bf 0x138412285c70a4e 0x1c1d18791069e 0x17c01980310012)) (q (w 0x76e1c9806500c6 0x1e42214c6730c2d 0x148c30b83a312fa 0x19402f814f0b8e) (w 0x18041ae80990726 0xb7c03180070bce 0x17ee00480e5132a 0x185c40b810f0b99)))) (q (q (q (w 0x1a6407f85c70a46 0x19ce0318009000e 0x19cc12c81db0c2d 0x26403182ad0bf6) (w 0xe4c16f860106ba 0x1c2f380e5132a 0x3f447641db8012 0x15a156c063000e)) (q (w 0x147c17a82d90922 0x19cc0ed82ad022a 0x2641c9805f0bf6 0x265416f860106ba) (w 0x2400385e701ca 0x19a430b41db84b2 0x1e74156c5db0746 0xd7404c839303b6))) (q (q (w 0x3944ca82df0c02 0x76e00480070bce 0x176c1d182db0c2d 0xe4c00480070d7e) (w 0xe8c291861685b7 0xbd600480070bce 0x3f430b826511d9 0x2a43ce81010756)) (q (w 0x15242b382f50f22 0x171c2f780dd0026 0x80410181ff07ca 0x17c401187f7115a) (w 0xe4c032806300be 0x179c3008099018e 0xab217ac009000e 0xbd40ed84d9069e))))) (q (q (q (q (w 0x18041ae809905b6 0x1c2f3839305be 0x76e00480e5132a 0x96c27d815b0ab5) (w 0x2942f885f90046 0x171c29186171216 0x17520adc009000e 0x133c1008517080a)) (q (w 0x184435c815b0fee 0x17c42fc80230a4e 0x2740528319018e 0x148c30b83cf07a6) (w 0x24003883f0b8e 0x76c00385e70fe6 0x56e00480e5132a 0x91c07e87c10f39))) (q (q (w 0x205c2f7811b04ca 0x18c02f80070202 0x20542f440fd80ca 0x8640fe822302f2) (w 0xee416c86f50096 0x3f42e6897f0786 0xcc01885230c2e 0x265406380070bce)) (q (w 0x56c3c8800901ca 0x186c02f806500c6 0xf7c1c3810e81fb 0x20341b4415b8f6a) (w 0x4cc031815b09da 0xf341f581390b9a 0x76c019802f06ca 0x242f380e5132a)))) (q (q (q (w 0x3f607e8601000e 0x13943f985790b99 0x96e04c8009000e 0x1e1404689150bb5) (w 0xcc004802f000e 0x96c300868d0132 0x3944ca80070bce 0x3f2046c1db0012)) (q (w 0x2582046c08d10ba 0x13c40d840e58276 0x4bc41740fd811a 0x89c17987af042a) (w 0xb40178007032a 0xc9c02f80330062 0x65600483310af2 0xf0c4dd82ef1031))) (q (q (w 0x204c07f41b18172 0x2e40318007021e 0x12b4218804a81ff 0x17437a84770bae) (w 0x13ec361815b0a2e 0xbc26d811b06da 0xcc01885f90046 0x18243bc845100c6)) (q (w 0xc9c02f80570e06 0x185c1c980b90c02 0x24141684057878a 0xb6407f834500ae) (w 0x2e409a813b00c6 0x3f430081950bd2 0x1734046837d0362 0x265400385e70272)))))))) (q (q (q (q (q (q (q (w 0x15e27881330012 0xe3c07fc82f0431 0x15c1dc815b821e 0x17341be83270172) (w 0xcc01781330272 0x23400385e709e2 0x3f43008009132a 0xbc05c815a80af)) (q (w 0x71a0adc3270066 0x18442de849503f2 0xb04186830b0d9a 0x7ec021884901ba) (w 0xa1c15088150bd2 0x13c42f885f91032 0x17342fb89950bce 0x17c02a80070012))) (q (q (w 0x89c018804880ab 0x15404c87df0bd2 0x18042fb805702b6 0x244ca82cb01fa) (w 0x1f0c2ca818e8063 0x16ca02ac04312d2 0x2a4450811b0aca 0xc3402a801b0ef2)) (q (w 0x3bc16082bd0182 0x7ec02187df01ba 0x206414388150bd2 0xc40a781010172) (w 0x17c2f885f90046 0x1c2f384f100c6 0xcc402b8009132a 0x3fa011c0fd0bee)))) (q (q (q (w 0xbc0118347070e 0x180404683270066 0x149c308402381fa 0xdb41e683df116e) (w 0x179c0318033005e 0xc61938009000e 0x26411387df0bd1 0xc426d82190426)) (q (w 0x17dc02b8009132a 0xdf401180fd0c02 0xdf2011c08d09e2 0x7f404684f1112a) (w 0x142c07e860109da 0x17bc00480070b8e 0x17c032802303fe 0x2dc04a402380c6))) (q (q (w 0x634037818e8063 0x2cc11480e08067 0xb60a2802d005e 0x1732017c4cf0b95) (w 0x240038023005a 0x8e49a8022805b 0x8c08d88170851 0x2400385e7005a)) (q (w 0x1c29485c68047 0x2672003c0230012 0x82431340098736 0xb6115821a8047) (w 0x1c30985250c35 0x15e20d82ae800f 0x12a02fc4250095 0x139c02540638856))))) (q (q (q (q (w 0x1be277804a80cb 0x12a046c4eb0095 0x5fc02540b38966 0x3f640e804a81c3) (w 0x12a0a2c1dd0095 0x106c21a414f8df2 0x5fe213804a82b7 0x171a025c6ed0095)) (q (w 0x3341b441958a4a 0x6c60f384c4819b 0x19920edc5350289 0x11ac4d541dd854e) (w 0x1cac3a383a30412 0x7e629185290e2a 0x6b425082ed093d 0x1ad400641fb88ca))) (q (q (w 0x4407d808f012e 0x23e23281fb000e 0x98a035c00700d5 0x1c1b34097800e) (w 0x7ee00382c881f7 0xb520fec0070509 0x1c169425b800e 0xa06003828084c7)) (q (w 0x1ada142c0070601 0x1c44542a1800e 0xabe003838c855b 0x7ca164c00711dd) (w 0x1c0a141f3800e 0xb2e003838a8287 0x982168c0070be5 0x1c0884261800e)))) (q (q (q (w 0xb4e00389d08223 0x8a003c00708cd 0x7e429186b3011e 0x1bc271408f8d52) (w 0x23c3a4406f864e 0x6b4030812c811f 0x26cc008400b8016 0x63c0db8190825b)) (q (w 0xb563ca801083f3 0x128a16cc0b707a1 0x6dc26242db841e 0x25c12342df8376) (w 0x36c09b878e85db 0x1e0c2f342ef81be 0x255408c81010176 0x211c113891f102a))) (q (q (w 0x263410c40bb844e 0x18e151806285e7 0x255a17ac19f0e5d 0x12c34243018452) (w 0x2564109404b865a 0x7fc3f243198456 0x2643c787d4865b 0x59437986bd0432)) (q (w 0x10c0c881d510ca 0xc3c0f3847f098a 0x112418086330da2 0xbd434483190e5a) (w 0x19ba180c20b02a2 0x82c36e83010f76 0x24ac35143018e56 0x11fc08c82190412)))))) (q (q (q (q (q (w 0xc0417a872b0d12 0xec4179870e868b 0xd144ac8301137a 0xbce395868905ea) (w 0xb7414b85b50625 0x1cc429382f28603 0x64401e854c85e7 0x123c0e24313914a)) (q (w 0x42c0d441c5835e 0x27449e41a9855e 0x23521a2c8510fbe 0x4cc3fa809d0672) (w 0x222428b83930006 0x112c11a84770226 0x6a2089c4fb080a 0xe4c40241a984e2))) (q (q (w 0x26408c81a90006 0x13ec11a80bb0cde 0x1c3c2b9894d0caa 0xbcc17a83190e5a) (w 0x18cc0898727034a 0x19bc37986bd0c06 0xc64396870f0176 0x17ac17a815d0e56)) (q (w 0xbd438785730caa 0xabc14289068227 0x24ec31341198282 0x99441c82db0bce) (w 0x506398850b05e6 0x1e2089c1130d46 0x1b0c44b88cb1122 0x94428c847d08de)))) (q (q (q (w 0x2e405b86550c66 0x2ec33781130132 0xbd40a086a309f6 0xfba03cc175034a) (w 0x231a05dc305074e 0x44e1ff888f074e 0x1e20a0c14900f1 0x14dc03c41498a52)) (q (w 0x5d6297807882bb 0x1e20d2c37700f1 0xef403c41a9877e 0xa161ec807884e3) (w 0x1e2157c3f100f1 0xdbc03c42db86ea 0x5360a6807885e7 0x1e217ac3b500f1))) (q (q (w 0xf841bd407987ae 0xce61f083c88633 0xdf21a3c3e10795 0xf8429d435d87c2) (w 0x76e29281da86cb 0xbfa14cc1390531 0x8ac3c58213041a 0xbdc221894a86cf)) (q (w 0x1d7c261436f85f2 0xdde063836086eb 0x12a1bdc4430dad 0x82c17f404b864e) (w 0x12c0a742ff841a 0x1b5c22484370dfa 0x1b5c38482ff0572 0x12e17c82f7050e))))) (q (q (q (q (w 0xc5c193835b0ddd 0xeac32680b906a6 0xbe417b83e90726 0x115c382817105f6) (w 0x12e0258416829f 0xdec0a782870ac1 0x13ca025c04b0dee 0x12c38083710456)) (q (w 0x12c1bc8700829f 0xbec17c837682e3 0x53c0b886ef0c56 0x12e0258701045e) (w 0xdbc375414f8d8e 0x1bdc1b387010096 0x2022025c6d7029e 0x2694001414f90b6))) (q (q (w 0x14404b41718662 0x3c1408416845f 0x1f742818501001a 0xbde0258552801f) (w 0x20a217cc04b0f1d 0x12c30642fb8096 0xd6e025854c85ff 0x1e7a1b3c04b0fdd)) (q (w 0x12c2ac436f8096 0x176025805c86e3 0x157a1bbc04b0ab5 0x12c2a843798096) (w 0xdf602585ae86f7 0x152a1c5c04b0b4d 0x12c29f438d8096 0xb1602582c4871f)))) (q (q (q (w 0x69a1dac04b115d 0x12c3c441a78096 0xefe02588a0877b 0x16ca1e4c04b1059) (w 0x12c23643cb8096 0xf5e025889a87a3 0x6121ecc04b0b21 0x12c43441858096)) (q (w 0xf8602588c887bf 0x22320f6c04b03d9 0x12c05043e58096 0x4f6025813c8143) (w 0x1d8215dc04b0575 0x12c46a43f18096 0xe8602583a087ff 0x271220dc04b1325))) (q (q (w 0x12c2a344258096 0x10a6025886e884f 0x26fa215c04b0da9 0x12c4e144358096) (w 0x119602589b688af 0x11a2233c04b0a85 0x12c24344698096 0xbbe02582ee88db)) (q (w 0xd12189c04b0625 0x1d9c1ad404b8096 0xd8401c832107a6 0xa9418588bd06be) (w 0xd162cb82968073 0xd9a1afc83d008d 0xf4e14b83618b32 0x8242828937048d))))))) (q (q (q (q (q (q (w 0x21cc1e3800c890f 0xbd447c400d801e 0x122c1e0427184e2 0xf061bd846c85eb) (w 0xbe2236c229129d 0x1b2c0b281e103ca 0x5e402189850876 0x124624184b68917)) (q (w 0x11dc28b84cb059d 0x10e40638776859f 0x9443ae449f82f2 0x128e3ca85da8943) (w 0x232a259c28506c5 0xadc18044d984a2 0x103c26488df002e 0x11ec0b381e70326))) (q (q (w 0x3b41f842b7887a 0x166c2eb40eb81d6 0xc2400b84af052e 0x15d42be840f0616) (w 0xadc26484c50326 0x79c0b3843d08f6 0x5bc03140ed8f8a 0xade04b824480c7)) (q (w 0x1e5a180c4371155 0x22ec4e7422d845a 0x58c1f8443788ee 0xc6c18e80a7066e) (w 0xdf2053c33b0682 0xcec3ad839d075e 0x13441fb801b013e 0x1024472840f0a9e)))) (q (q (q (w 0x23da19bc443051a 0x67c3a7439d844e 0x10bc1a083b1075f 0xe7433043f78146) (w 0x1ba44ae863f07ee 0x139414c43f78b56 0x28c2b9874f033e 0xe743c986610d5e)) (q (w 0x257431f822707ee 0xfde4828660873b 0x1c6c113878311e9 0x1034086439d873a) (w 0xeee1dd885289cf 0x332275c4b90511 0x612066c4e1041a 0x7ac0b982f9119e))) (q (q (w 0x3bc0c9818f03c6 0x21d407383b489c3 0x13be18e809d110a 0xdda279c03d1035) (w 0x5840f182f911a6 0x8ec07784e10322 0xf92270c44109e6 0x88c11283eb0252)) (q (w 0xe8606980d70742 0x21d44af80e70869 0x62443b84ef0742 0x1104279823b03c6) (w 0x258c26243a189c2 0x8921e8c3d10992 0xe54069833b00b6 0xd6c1e8831b10ea))))) (q (q (q (q (w 0x24843b384e109e6 0x8ec1d0818d02c2 0xd2c0e9405b8882 0x126c28f83b70e06) (w 0x5a443043a1801e 0x171c2c588f887a3 0x1843ec81c1035e 0xf0c1dc88f889c3)) (q (w 0x13be03088d88773 0x138412181bd09cd 0x984030857f012e 0x184206409789de) (w 0xb2c117810c837b 0x23e41c48387037a 0x13bc130809705e2 0x9840848118812f))) (q (q (w 0x265a084c0971086 0xa84176411980c2 0x143c07c811100a2 0x424003811911f2) (w 0xb5c1084007812e 0x1e0308007059a 0xd0414389a70831 0x10640fb882680c3)) (q (w 0x6bc24781c50382 0x4260778184812f 0x1024499829307e1 0x259c44485170996) (w 0xddc1ec82ba8223 0x150208cc6d30c32 0x88410f80c102e6 0x1f3c0cf41af9082)))) (q (q (q (w 0x10c0c881e30ac6 0x6f61ce867b0dd2 0xd6c17c85a103b9 0x193a0e2c0c7018a) (w 0x540c781e3003e 0xd320eec44b006e 0xc9c179870304e2 0xa3c0f3871b0d2a)) (q (w 0xaf43e7828708aa 0x3140ee81771046 0x31c392844b006e 0x8462c282c083bb) (w 0x58439d841f097e 0x26141fd80430896 0x5e436981e305f2 0x47408c421f8dd2))) (q (q (w 0x1b4c490842b11ae 0x36c06e801b02f2 0x1b1c4c7837c823b 0x12fc20f83f9082e) (w 0x1cec0ac8787060e 0xdec0b4801f0b46 0x1a5408e80c5043e 0x10ec27981e303ce)) (q (w 0x18640bc88fb130a 0x1ba4021844b0da6 0x7741e8873a823b 0x77608e86e90896) (w 0x145c14d833309ad 0x1d3c18384c109f6 0x4640de82bd057e 0x21040c7815702c2)))))) (q (q (q (q (q (w 0xddc0ee859d05f2 0x78c0f5856306f6 0x10c22586d30c32 0x31c062811d0dd2) (w 0x4761ce867a8233 0x11dc0dec4130cad 0x1e2c4c341dd88d6 0x6440fc81ee843f)) (q (w 0x90e03a83e8845f 0x7bc0b286cb0a81 0x90c1f541ef8312 0x8a4113861e8487) (w 0x246048898a84c3 0x18ba147c9270c81 0x8041f842bb9372 0x2e430287788597))) (q (q (w 0x25e443e82d0859b 0xcac0fe42d78172 0xc9c27684b283fb 0x75425642ed85e6) (w 0x8e4267823c85e3 0x1e2c2ee88148473 0xc9211ec677044e 0x1042044c089018e)) (q (w 0x60c262432b8f52 0x5760ae86908307 0x2442199c4770961 0x23ac0a2438790b6) (w 0x205c498414580be 0x14b434986910456 0x1a44115877d02ba 0xb9417082c082bb)))) (q (q (q (w 0xe26227881085cb 0x1a2a0e7c3ad039d 0x244413e44118ebe 0x69c200868f125e) (w 0x73e004867f039e 0x104220fc4390f01 0x73e4d681cf08e2 0xcc40ae891312d9)) (q (w 0xffa0aec683039e 0x1024499851308c2 0x24920e7c3ad07e6 0x6c0c742038406) (w 0x24b41ff40138026 0xd9a1ffc4d1063a 0x2592208c4f709f2 0x26410c84558416))) (q (q (w 0xfcc257415d82ba 0x1a52230c4090a9e 0xb142eb44ad8a46 0x12ca270c4af0967) (w 0x10dc230854f074e 0xe42259c4770892 0xbcc03c80fb0126 0x83c27140798652)) (q (w 0x3ee29386948127 0x259c28b848106f9 0x68609a81a08723 0x7b626181cd03d9) (w 0x2d611480b50435 0xa5c00e801701bd 0x12064a18976852f 0x1a4a22cc45b08b1))))) (q (q (q (q (w 0xbcc1a7415d82ba 0x10f43f8434f864e 0x694156445b88ee 0x1a520d2c229016e) (w 0x20ac33e44e78292 0x2d605a8643102e 0x23c432184550ef1 0x139c18580b50c42)) (q (w 0x3ec34740b58d06 0x12b434940b5816a 0x3e424340b5816a 0x1a1c256815c81f7) (w 0x61411140b5816a 0x1156193831882bb 0x16941a9800d127d 0xd52006c3c510e6))) (q (q (w 0xb421a9c35308aa 0x1a1407b87790416 0xf1c05c800d00f6 0x3600783c510e6) (w 0x29a03dc1e90f6d 0x11cc221828d0346 0xe5419d40a7890a 0xfbc1c083ec8347)) (q (w 0xb361e282cc86ab 0x24aa1c0c4590715 0xd8414d43958906 0x14c439c429b84f2) (w 0x148c33043c58e6a 0xa3414980a08887 0x272421440a187e6 0x217c026811088ab)))) (q (q (q (w 0x13e408844878746 0x1a41ad41118a2e 0x12b62d0835a80d3 0xe2230c4610989) (w 0x1354063817b02fa 0xbe201cc2a5007e 0x5e43c0877707f6 0x5f646887f282f7)) (q (w 0xa3411d83ff0675 0x118c02f433b888e 0x7661d381d880bf 0x12c203ac0750c15) (w 0x98c19c43ff8892 0x1f8c374444783f6 0x243408444638132 0x113c0bf86e28213))) (q (q (w 0x139e3b780b489ab 0x1d12277c2290fc1 0x5e40b7817f10c6 0x14063a6817f8a4a) (w 0x1132281c6c70899 0x19429a812b028a 0x5e4280817f0456 0x51628085350a06)) (q (w 0x113c0b784d50dd1 0x5160bc81450896 0x5fe114878b05a9 0xae615f88dd0571) (w 0xafe26481cd0985 0x2d216ac253135d 0x25e4191444d892a 0xc8e30e80b90432)))))))))) (q (q (w 0x125614988250931 0x1d920d8c1b10169 0x1e1431784d58746 0x134431f84ed019a) (w 0x107c2698223017a 0x21fc31e84230546 0x1222280c43902f2 0x540fc82e508ae)) (q (w 0x15b42dc85410076 0x1e3201dc0cb0ad2 0x1fc20c85df0692 0x146c45d846b0076) (w 0x134c31a85e10c4a 0x3b8996 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336049359281397801),(2,8117522257817988202537),(3,139650527502493),(4,68725584338964),(5,9224353924389826568355),(6,1139536614101713053),(7,16980599013),(8,131952268165232),(9,468396903785209861),(10,468400752277372933),(12,18611159562527035880692046929577803789),(16,3726571090403085459461),(17,17114292378),(18,57179973951495),(20,57181517660167),(22,2039956),(23,563009333559468083),(24,1745049),(25,468396903785332753),(28,2292169807874229032283523499892742),(29,10898354412583418130589157739807946242211323897718175330189336),(31,3837359656632313913361),(32,3837359656632314044433),(34,9740205143287027277828),(35,9740205152083120300036),(36,101166412513432),(37,170161456297025640058825646385346237374470),(38,68726725288027),(42,20106683019793384624309872410663002128),(43,1630311),(45,18777394204017965253664563806349762566),(46,1823983139865886726),(47,1108015816233238630),(48,1031393040319291412),(49,1108016357062533159),(50,16712130662),(51,4169459613795195428873),(52,25994561772642005755756550),(53,11678236816),(55,1126018118638256230),(58,468414498118836241),(60,66499000721099919816065120),(61,4169450606599229251601),(62,463926291855884326),(67,144130033160716307),(68,14647120164676905934871),(69,76770700660638330011238416),(70,17114783846),(71,131957301051450),(72,1126004372997841043),(73,1126035160867233955),(74,1253524),(75,1058471819064221852),(80,153824911901547668148586909644805583716356),(83,2454441463499187863222598154559494),(86,990910679572750483),(89,140203773485158),(90,1409068),(93,563003284903239712),(95,3837251568591855493145),(97,3837377657284981891077),(101,10256777042040805589010),(102,9076770979995400429720),(112,92919941062758),(114,436900842579345425),(115,53328394526740),(117,2150123604822501335320604474130436),(118,4464621028126579073065),(119,53328394526728),(125,139102919286941),(126,140203907399782),(127,8191322758108935274644),(132,1967557152032326311008954965098500),(136,20771378191898561837415890003217760262),(137,8032143720095996018362022384369670),(140,628910114132201381763928498199),(141,1466426),(142,2080808),(144,68725584339012),(145,3006729),(149,136903493476536),(150,1080981021107961968),(151,122608030015634),(152,1844859075298320367636),(158,13903864545800483934175238),(160,10805813344),(161,11678261401),(162,7046766631),(164,2089056),(165,1148522371134759059),(166,10805780576),(167,828731058161418325),(169,220690126978818056),(170,1067479014090604588),(172,98531918798011668768522248),(173,62129319977027),(174,163423198271183513280208568324),(184,3772924373035575396911426730008596),(186,16980516960),(189,2231322579062130138213932094062596),(190,973048679382276343621683978246),(191,16107380848),(193,34156213174255427399245861),(194,19948788832312304915841028),(202,16711434386),(204,96768365756455),(205,3837359656632179630088),(206,917600),(207,2072672),(208,436899747496976409),(209,436899197338927172),(210,14295441504),(211,277331515939669833294700625964),(212,121510330343520),(215,118779397026600764638806020),(216,6346188928594366758953),(222,129752841879580),(223,105784588312519601408966686),(225,995408229403304106),(226,141574579910053045044782404648479039209476),(231,20771297059784267189056922913023008774),(233,2080916),(236,563017031214702669),(237,1121531562850566246),(238,702630268930727964),(246,18777536198214839580902550391497031686),(247,4382510233480744783493838322721027626377543686),(248,13503516619794991620135),(249,11879653534),(252,3837197511650619736072),(253,13758644370),(254,14295916706),(257,2550308883),(258,454896001111892003),(264,1031381494641795080),(271,117110337667100),(272,14499438113597450928132),(278,11342651539),(279,6166129849513229754007018300112904),(280,16711852185),(281,855779048298905753),(284,279256166205571098),(285,3837377677625947004933),(286,136353737015336),(289,53332622934033),(292,4169459613798483959825),(294,1135009364772757533),(301,15771910290),(304,12415467544),(305,14698168466),(312,1144042963045359712),(318,1974368),(320,13221773458),(321,1753287),(322,140202699579488),(324,2072688),(327,102814806507548),(331,97926090784102505085403161),(332,3689785711190469746713),(333,32040223973972566092587012),(335,14228750533),(336,14698373299),(339,179226167279687),(340,215427259165951390382534369286),(341,179227241136199),(342,118761551495316),(343,14966595680),(344,3579082731498989232197),(347,1126002723126591632),(348,802216581217963559589350285382),(349,842256698839367704),(351,508966138500743215),(354,1824016129241743426),(355,53332622811168),(356,990910679573217442),(357,262470491963644312253058039812),(358,139102516707485),(359,4612194980716792324132),(360,990909026882715794),(361,1031441426817589397),(362,4612154448316991873053),(363,14765695133),(364,120960709206169),(365,119311441272928),(367,4169459613796068073509),(374,1148536116775272544),(375,163421989087104979668874362884),(376,1648379043718709287),(377,119311441764448),(378,132506520862933),(379,21762362033678585266511876),(380,19948973277232295430979588),(381,34154478955102280763031558),(382,33854018603800831694340102),(383,14610384315709443768349),(384,4464607518428148457545),(385,563012080996155421),(393,141568431743745191417538003266524261007366),(394,12396716465226405969936),(396,1117012018962038881),(399,153826074712310752356334116195437035700228),(401,117108189134872),(402,14647120165776485146642),(405,1031432075196973148),(406,68726054076475),(407,137455464046739),(409,37783101295547713162125360),(410,1031393040319291452),(411,299614134230816770507564883974),(412,9298154428528259072097),(413,2535551292152824576236997109293062),(418,14499519186090680950788),(419,9298154428527721807969),(423,990910129816895584),(424,972894630655230105),(425,74961518342873924005691489),(426,53332421509152),(429,1783450743219552262),(430,1117012018827821153),(431,207996898847158481117142654980),(432,1463728159052103746),(434,1144052860462170209),(435,1783483732595408962),(437,16107593840),(439,19948788832309556472315908),(440,1751925545827958790),(442,1031386444457640016),(443,1765436344710070278),(444,1805968741356404742),(445,1841997538375368710),(446,1837526928123854914),(448,118781057359690731476238386),(449,16107339888),(451,828731057423163460),(452,4464440851153048338457),(453,1769972933713297474),(454,1806001730732261442),(455,1751958535203815490),(456,123315045836205289259089986),(458,68726255214637),(462,2080937),(464,1144053408942694573),(471,17046667360),(473,1067479020399337635),(474,2150158272886626212480041504374800),(475,1144053409278304469),(476,1144042963045359773),(477,1144053409278304413),(478,262470491963644309505084358662),(479,19949563645109044401799172),(480,20771662128291273129117600762380288006),(482,125352647983204),(483,1139548160047816861),(484,29015916919841163728519174),(485,1783460091014545414),(488,3837377653436489867269),(489,262470492258837264976979705860),(490,1576312102422495262),(491,18777455066105985688982614147023896580),(492,2324550987356571828230),(494,436895898602283033),(495,15053020599040051159106),(496,119688268377361402070319164),(498,19949157798725024617799689),(504,262470491963644302907209203716),(507,139652272447516),(510,17046937748),(511,4464621031975742414896),(513,386269332112014665571836854288),(514,563017031214604365),(518,139648849649813),(520,1783494180170465346),(522,125908377247917),(525,309518863544769460622623997996),(526,60480119693379),(527,544996034964373545),(530,2150158270166174178968100162125830),(531,250093207523047748132936032262),(532,277330608654923735874344075280),(533,163425918354255128197714804740),(535,3726679198787327729689),(536,60480052568105),(538,2292174755704602402217194485432326),(539,4612194980716792586308),(541,3800358068347996520473),(545,16979820572),(547,9298154425226368270433),(550,132507057823788),(554,10231693542385425945216125354382350896506226376729),(555,14794797680813739851782),(556,61030076661810),(557,4612231016111485255740),(559,14905473641656705450000),(560,906206264896267624312755060782),(561,9371617079117996072985),(562,980486294030817753449386967085),(563,299612622925977306830674927622),(564,2535581008457013749381907209486382),(566,14228332628),(572,4612194980716792684564),(576,43866978312270149264300195031229333520),(579,20771378191898562021883330740313333766),(581,257522660704736070959030804503),(584,4612231010613926928420),(586,563005484933226573),(588,563017030409297997),(591,4464607518427409883161),(592,68726724976669),(593,116559105433684),(596,31434395815928970195705864),(597,4169450608248966471721),(598,1472702368930988038),(599,1648378493627318318),(600,4169450606599229481008),(601,170161290326092617014581105108527362883630),(602,76166901937214207715287081),(603,544994935452770340),(614,1031393040654835732),(618,801709459658940498),(620,68725584125981),(624,33551602663466231138893870),(626,436896994557108244),(627,16175112236),(628,10256772556582583205911),(629,2072817),(631,16644251768),(633,4169432557562143907857),(639,16980598933),(640,4381532834549299277965149621002264),(646,1130529414847176891),(650,1004364845820747808),(661,3579051196402905620505),(665,4612194980717128228937),(668,247607956756579826726766428164),(670,207996898847158477818741964804),(672,14499438098204019703812),(674,508960090381426720),(676,14794586003383372529668),(679,486447590608248900),(683,3350793),(686,14757800630218742456338),(689,3763523139640452431888),(690,3252501),(693,3252503),(695,3219739),(696,4612194980717128228884),(697,68725181472797),(698,499956736397221924),(702,481942341511651369),(704,97858682560520),(710,3350845),(713,10872832072),(716,3252549),(720,3252551),(724,4169432588350818648072),(726,2292164854300277269912765488898068),(731,2760969),(733,34636696854536),(735,92369849565224),(739,17046978706),(740,125355198398564),(741,563017030879158357),(742,89070912028700),(743,563017030140862524),(748,4169450606599229218833),(749,116559105376340),(751,89070643593240),(753,138549337931900),(757,1286297),(767,563003285440004155),(790,131949516365865),(795,68727060521005),(804,8855464068462991482920),(812,8855401018070020259943),(832,549497985189953586),(834,1053968221517553861),(843,125352446599209),(844,102265454215226),(846,1053967671761666148),(847,131956697145449),(853,12483231802),(857,17114292394),(860,4612194978517299175441),(861,414377899861417989),(865,3959808041),(867,1876180),(869,468399103009906696),(872,4612194982365254492201),(888,139103993372868),(895,1148548761561784510),(899,121502545199136),(901,98531291680774055216578568),(902,1126036262794969208),(936,139648849617045),(937,508960089374457885),(938,508963939410526255),(939,6644285478),(940,495453140528119849),(941,15089733908562725355524),(943,1876077),(945,1458197),(947,14647012050793696116740),(948,563003285440004116),(949,4612154448320548675625),(950,14295646361),(951,16175112365),(952,563003286043754525),(953,11342651420),(954,1286291),(955,495453140527923222),(956,14295646365),(957,562997787881611289),(959,9076798001594171441305),(961,14295695507),(962,9076770979996407218326),(963,15772459181),(965,1507491),(966,1335444),(969,1532088),(970,1253523),(976,544992186539212836),(977,68726657876013),(978,68725651243067),(979,16980418733),(981,68725584339004),(984,31433842382079912317231127),(985,8187830331),(988,1117021365079736440),(989,1458345),(990,3984965149814021595204),(991,1532057),(993,463910896545333256),(994,508963389520060457),(995,4612172464368527048740),(996,409607),(997,139652338229271),(998,56629009989673),(1000,554002134774620196),(1001,139640728395785),(1002,328785314464317460),(1003,17047584868),(1005,3837138964855463813125),(1007,328785314934104084),(1009,3578997135614385790996),(1011,3984951634066867298345),(1012,3726679198787327729684),(1014,486445391383535689),(1017,50583374045204),(1020,139652272136220),(1021,2039986),(1022,1031443625975152818),(1024,463926292795432998),(1025,15369535597),(1027,4169401049959085973529),(1028,563009333223923732),(1029,563003285440184340),(1030,1728660),(1031,15302434957),(1033,1532052),(1034,1384596),(1035,68725986779165),(1039,13745237680136),(1040,47830433693704),(1049,702618172557680668),(1051,1053962173263609884),(1052,1126004372998037667),(1053,1080989263015518249),(1055,51682885672985),(1056,1769950940862922756),(1058,1053962173263855674),(1059,1507475),(1060,184665178854596613),(1061,137455463973027),(1062,59380608049219),(1063,2292174757820739162940200003551238),(1064,382828510462550021),(1066,16912900220),(1067,212947450041573385342862540804),(1068,563017031214735452),(1069,1507349),(1071,50583239335955),(1074,4169292949822187536409),(1075,436871705521192977),(1077,116560581771348),(1078,76166901865147813826109465),(1080,1677885447),(1082,53332421550100),(1083,508965588745101348),(1084,4169450602749327966249),(1085,98417566302248),(1086,1212563),(1087,16979787800),(1088,302088805383567908729929359381),(1091,1744450649112204177523799582883844),(1092,486445941138989091),(1097,1135035763589218428),(1099,3959676953),(1100,16912646268),(1102,959368986084155450),(1103,16912449648),(1105,468400752545832995),(1106,8052374124126931631161220175904774),(1107,1507386),(1108,4169459609948582707241),(1112,67103352950392209443446825),(1113,990910679707459780),(1114,8449171795641484419092),(1115,508960090515644448),(1116,990910679573217437),(1117,68726725304412),(1119,6571748327399428433339004699746324),(1120,671105070465212501),(1121,68727060914236),(1122,4612172464368527310916),(1125,68725584134173),(1126,68725987041340),(1128,118780098020886115820675078),(1131,56629009915926),(1133,53332622319625),(1136,53332622581777),(1137,1531925),(1138,3984965149813551734804),(1139,68726658211900),(1140,1144016570403495997),(1144,563003285104205849),(1145,74958013042619520420913177),(1147,17047158941),(1148,139653681987788),(1150,66498742336063103176745001),(1151,563009333559402556),(1152,563005485268705340),(1153,563006585048506409),(1154,14295720093),(1156,4464575990481239482406),(1157,1212474),(1158,436871705521209361),(1159,120960574849172),(1163,4464598510128509558820),(1164,69215615408455031737458708),(1165,12550865044),(1167,1384611),(1168,2550341651),(1169,563009333559263261),(1171,1532073),(1172,563017030878847021),(1173,68726724976685),(1179,1564859),(1180,468429892825489444),(1184,507911),(1186,9933094970),(1187,92368909320232),(1188,1031406236673515605),(1192,116559575195732),(1193,136350784495736),(1197,17047158937),(1199,454916894383251476),(1203,68726658211932),(1204,4464440855001540362265),(1205,1134996176539451420),(1207,101165270777880),(1208,125356674793572),(1209,468429889335484424),(1210,831929862612931781365135179792),(1212,14295523485),(1213,959355791273533464),(1216,12349317204),(1217,3837377671030823256069),(1218,463910896545333273),(1220,1135024216435081340),(1223,1053968221181878363),(1224,136353737015324),(1228,1143936847018377236),(1229,17046978717),(1231,436896998315237401),(1233,563012082607030332),(1236,1031444174590025891),(1237,801709460397195349),(1240,144131132672335880),(1241,14295720083),(1242,4612140935870721400873),(1248,563012082338209821),(1251,4612172464368527310884),(1253,36574027762346912140042265),(1254,11953940561512800755733),(1258,4169432559761368489989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443091,get4 s2443091 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443091 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c03f878d0bbd 0x18741c580b90ad2 0xec1cb83ab074e 0xd5c280835d0c52) (w 0xfec218862509e2 0x5e4111812507f2 0x10e420f84d30f9a 0x18a201dc87f0c7a)) (q (w 0x189401d863108ce 0x7941de403b8bc2 0x1f0c0c8816d0396 0x4040833f0566) (w 0xe3c2b4857b0196 0x4941cd83ad0716 0x10e43e681790446 0x80c4434001854a))) (q (q (w 0xa94000833d0026 0x1894314843902f2 0xfe41fd84d10bc2 0xbb431f400189a6) (w 0x18bc31482a50c62 0x108c151803b0002 0x21fc31e8431083e 0xbe2000c1790872)) (q (w 0x34400984a90396 0x5442b403b81a6 0xc9c45c40cb8876 0xe5c388865705e6) (w 0x181c21a87ab1196 0x1cea0b6c2e70726 0x69c388839705da 0x80e17383f90836)))) (q (q (q (w 0x80c24581e500d1 0x1c7406581cb02da 0x314151851b0a32 0xfec1fc8607018e) (w 0x1d643bb84230996 0x248420e841f0862 0x1cd2034c1790872 0x4c3ef416d84fa)) (q (w 0x44c2d08767054e 0x1742c1822e8227 0x5b4089813b01aa 0x31c06280cb0396) (w 0x1ddc21183fb07f2 0x181c490841f0eb2 0x5e421c84310d82 0x22ea089c00100d2))) (q (q (w 0xb0409f84c10206 0x63c3ef801f0b52 0x168401b8013054e 0x115c1ad82f90aee) (w 0x31c06280cb03c6 0x108c27983fb0c0e 0x107420f84310eee 0x10e403481131242)) (q (w 0x1ce2034c00102f2 0xb02089c431033e 0xa9c0c7830b003e 0xd6c0bd85a1006e) (w 0x3141fd80cb03c6 0x108c2798027018e 0x24843bb841d083e 0x44e0bc84390226))))) (q (q (q (q (w 0x219a0b6c4310789 0x168c2a0837b0026 0x44c0b642038b3e 0x552034c00100d2) (w 0x1b243bb84130916 0x40bc84390dc6 0x1d1a089c17500d2 0x2d2089c11304fa)) (q (w 0x5e421d81e70f4e 0x1b6c17686e882ab 0x12b20aac15500ae 0x32c15380c503c6) (w 0x108c3bb83fb0056 0x13cc490841d083e 0x1b1a015c43902f2 0x556000806902aa))) (q (q (w 0x105c3c3898f0779 0x7c0ac83070d8e 0xd6c05a817b0b42 0xfe4062848b03c6) (w 0x1ddc021843b130a 0x13cc034802b083e 0x185421c800102f2 0x44e08981550d9e)) (q (w 0x13041de839f0a2d 0x5ec00f82c1060e 0xec06f81e30792 0xfe4021843b130a) (w 0x9c06284cb07f6 0x107c3ac84f30056 0x5e421c8777083a 0x37e02e845e8057)))) (q (q (q (w 0x1cc3ef80130a71 0x261424580df02ab 0x31401381790872 0x4c0a941598396) (w 0x168c2a0837b006e 0x3140ac82a70b3e 0x5e401380cb0396 0x1d641fd80138872)) (q (w 0x1ddc20e841f0846 0x10040bc84391242 0x4089802b00d2 0x16a400f817a8057) (w 0x1a4200801302aa 0xa9c24589850086 0x1d6406581cb0406 0x9c062841f07f6))) (q (q (w 0x127c01584231242 0x10e43bb8001083a 0x15c3c2400182f2 0x1cea009c37309da) (w 0x1c42015c4310a46 0x86c04c80b71016 0x107c26880010452 0xae218802b0e72)) (q (w 0x1e543c580b705a1 0x146c1c9822908da 0x126c0d840698b9e 0xa0420c40cb88d6) (w 0x44e114878b0f2a 0x44c24980cb02fd 0x8a43ca878b0bc6 0x32e01584390002)))))) (q (q (q (q (q (w 0x107c265800100d2 0x1c8c23386e680d3 0x1d1a089c7190026 0x1dbc01541538a46) (w 0x17ac32d4155816a 0x1aa43a48153102e 0x155c24041538f7e 0x131c15383110b46)) (q (w 0xc2c1ba41599152 0x7ac1bd85a3054e 0x56621c81590396 0xfa41f681030279) (w 0xe141cc825682db 0x5b4260884f009a 0x115c17d8589046e 0x14e20b6c1cb03d6))) (q (q (w 0xd640b6818d002a 0x33c0a981590192 0x108c218841d0002 0x5e43bb8125004e) (w 0x134426584390eb2 0xac20f83f907f6 0x1e2a015c15500d2 0x24ac42241538452)) (q (w 0x7ec12d80cb0f7e 0x6ec000815304c6 0x221c03f802b00d2 0x9c20e8001019e) (w 0x134c0bc84390eee 0xac0b2841f07f6 0x155446d804482ab 0x119c06483590a82)))) (q (q (q (w 0x4067816502aa 0x1ddc0138423083a 0xac0fc841f07f6 0x11621c817900d2) (w 0x9c1ec824f0195 0x1a40158777024a 0x1140c681cb0066 0x9e21c875902f2)) (q (w 0x1d62015c1bf07d9 0x26a405a40458872 0x326152842280d3 0x32e390802704f9) (w 0x10e40bc80c90dc5 0x32601380cb04fa 0x9da033c1eb00cd 0x77c02282590452))) (q (q (w 0x1160008027029a 0xad424085b712e9 0x1142118067098e 0x406781790872) (w 0x642033c0c9004e 0x10e40bc8067008a 0x19e16d88b0808b 0x11416d82851161)) (q (w 0x112064c001004e 0x19e000802700ce 0x8a43c5875101c5 0xb6c0bc8223017a) (w 0xabc0648001008a 0x107a000c02700ce 0x1982000c00109a6 0x9e0a485730bd6))))) (q (q (q (q (w 0x11630e80c70ca5 0x2426b83fb0075 0x18fc279808b0636 0x425381790872) (w 0x9c0ce84050292 0x9740bc82230d86 0x13ec3d981ff0f9a 0x46421d86e8804f)) (q (w 0x18fc0bc827d0e92 0x7fc0bc82230292 0x5240d2871a8077 0xeba013c0270076) (w 0xd5201dc0270292 0x1d4c0e283bd0616 0x4e40bc84a709e6 0x4e4424828900cf))) (q (q (w 0x431f86d30e9e 0x1f240bc82230d86 0x205c0ff87cd04ba 0x148c064c4390076) (w 0x19c29387468197 0x18f436781391092 0x1b0c00080c90196 0x9743e481790446)) (q (w 0xec40b81ff0f9a 0x540e240678872 0xfb445b84bf002b 0x100a064c17909e6) (w 0x32e32f804d074e 0xfa41c9800305ae 0x38e25384bf097a 0x160c07186c903dd)))) (q (q (q (w 0x1741bb8191031e 0x10e4099813b01aa 0x1162092c00102f2 0x7fc1e583bd064a) (w 0x2384254413384ba 0xe5c099414d807a 0x1b0c00080c90e8e 0x88c06389210f92)) (q (w 0x53416383eb02f2 0x10e40ff87cd0076 0x9ec13f84208267 0x4cc1d1874682ab) (w 0x149c09283eb0192 0x1b0c11a80010a46 0x1f3412e87c90446 0x19c21c815503fe))) (q (q (w 0x49601d81791242 0x12ec25e87b10055 0x7641c585c5009a 0x13cc27d837706f2) (w 0x148c3908723094e 0xdb2099c4390a4e 0x13b429084dd00ae 0x129409283cd0266)) (q (w 0x9643e486c30002 0x55405e87cd04ba 0x7fc11180c70872 0x8fa092c03b02f2) (w 0xc540788043045e 0x15bc16184fd08ba 0xddc17e85830b62 0x534064805d06e2))))))) (q (q (q (q (q (q (w 0x9740ff83ed058e 0x642064c17902aa 0x1b609e806d00e6 0x1ce0f585270c71) (w 0x149c1e680e30c71 0x137c4c0852104ea 0xcc4291877909b6 0x1b0c12e8073046a)) (q (w 0x425282590c3a 0x5e40c881ff0f9a 0xec03381250872 0xf7c25f83ee81c7) (w 0x18bc274845905fa 0xf2c1bd856b01c6 0x88c000819100e6 0x49403681550076))) (q (q (w 0x1f243e6825d00ce 0x10e40bc86c303fe 0xf34383810e80e7 0x834290812f04ea) (w 0x1de44c084db09be 0x187411a83310172 0x12ec03882fc81c7 0xe8c2e583ef08a6)) (q (w 0x129427d80e30c5e 0x1c60ff87c90d86 0x1c4071c87f0c79 0x4092806d00e6) (w 0x97412c87c90d86 0x5e401d81ff0f9a 0x52038c0670872 0x13cc0aa84bf0616)))) (q (q (q (w 0x4640c8401582f2 0x171400a802b01aa 0x414484f306f2 0x1f3412e87c90d86) (w 0x7fc11180c70872 0xec0bc80710c7e 0x7bc25c836480e7 0xddc0c8818f0b06)) (q (w 0x13c409d80d500ba 0xe0202ec1790872 0x17041d383a30112 0xac1f783550b86) (w 0x1dc2544089818e 0x145c22982fd007a 0x32404483e3002a 0x1cc3a784fb00ba))) (q (q (w 0x19c038863f1242 0x1f2411186c30002 0xec0ff87cd04ba 0x5621c817902aa) (w 0x8a442d405d8bd6 0xf541214067802a 0x15b42b583790b86 0x1fcc43a833d09d2)) (q (w 0x1b0c1d2806700e3 0xec12e87c90446 0x7fc3e68015019e 0x1760bc805d0cc2) (w 0x5402e80310e35 0x19e3ca85e280bb 0x88c05e87c90225 0x205c0bc815503fe))))) (q (q (q (q (w 0x5401d85230872 0x216c038407380ba 0xec0678073074a 0x88c3e487cd04ba) (w 0x8a4361817903fe 0x119c3254071802a 0x1f2432880130ca6 0x5540ff8223017a)) (q (w 0x1c42f5843902f2 0x4e01d801500ba 0x12ec039c5270cb5 0x13ec1d185cb07de) (w 0x148c00985eb0cbe 0x33c02e807100da 0x1f2412e803b002a 0x5e421c86c30f9a))) (q (q (w 0xa02009c1ff0002 0x2d200ac8b3015a 0xdcc00a403b8356 0x1760e080b4802b) (w 0x1392036c36b0f75 0xc5c26a40718ec6 0x39421586a8815b 0xda41e6850b017a)) (q (w 0x334056836309c6 0x33c03686750d92 0xbe40af80de815b 0xbc1df82230396) (w 0xe240c8841908d6 0xaf401f8287030a 0x1aec39a80ad0546 0xd74077885f0676)))) (q (q (q (w 0x13c4364860f0746 0x10c316808d019e 0x1b433a87150dc6 0xfe04e881e805f) (w 0xf62017c02f0291 0x10ac0c882250396 0x47c0a4890d030a 0x20fc41080dd014a)) (q (w 0xfc0178721018e 0x183c371862d0086 0x1c5403686750d92 0x16ec1ad402f8e92) (w 0x235c0f281e10ece 0x122c21d86cb02ca 0x2b60bc8043130a 0xa9c41f812904bd))) (q (q (w 0x167c26981ff0842 0xc4a064c1d70b1e 0x88c06282f903ca 0x5942a081d70192) (w 0x3560af81791242 0x89421080c7054d 0x15042cf80d50eae 0x5e4490816502be)) (q (w 0x88c42080c881ab 0x15d401b81c511ae 0x2b406a818f0066 0x5e421c89210002) (w 0xcec14681ce8067 0x10c03b8210815b 0x3142dd88d680ef 0x2b439a807701be)))))) (q (q (q (q (q (w 0x1b8c021843b039a 0x10e40bc80010066 0x19d4364860f005e 0x1d2017c71500da) (w 0x10c41087df0556 0x1de144874680eb 0x5fc31c402f805e 0x2d2017c02f015b)) (q (w 0x125c05a40c983ee 0x37e0e380b481ab 0x2d2072c49d0169 0x7d405a405380a6) (w 0x44e0d680b481e3 0x2d208cc48f0169 0x70c05a405180a2 0x49611980b4823f))) (q (q (w 0x2d2099c4150169 0xecc05a413d9072 0x55616980b4829b 0x2d2005c00b0169) (w 0x25c05a41598742 0x1e00380b4812f 0x21f2006c1b30019 0x2dc4bd40b58162)) (q (w 0x5960fe84e282bf 0x5b626e800b03f9 0x652050c2950141 0x5d611588470f16) (w 0x27e18e809f0679 0x15720bdc06d0ce9 0x24042084085810a 0x50408a417f87c2)))) (q (q (q (w 0x67600386ae832b 0x1cea0d2c7d301b9 0xa1c1a941ab89ce 0x1c6c20780b90726) (w 0x1f4424386610a2e 0x1b4c30c80cf05aa 0x19ec0b3874d088a 0x13ac3a741ad873a)) (q (w 0x14d413e81ad0363 0x6b424181b0835b 0x94c28e846b0fae 0x9f4275874f0756) (w 0x24841658222835b 0x3140778037030e 0x61e36986190116 0x6ce46681b90099))) (q (q (w 0x172c35789050e35 0x6e623a84f71256 0x61a05dc0bb0dd1 0x6ee0f281e10366) (w 0x18641bd87d301dd 0x1b4c1be839d0cf6 0x31c1008222837f 0x10a401b802b07e2)) (q (w 0x248421289690316 0x18640df805902ee 0xe342e2839d0cf6 0x5140c541bf8da6) (w 0x24340608425114a 0x18641b381bf007a 0x1d3c0dc81bb0da6 0x1ba20a2c39d0cf6))))) (q (q (q (q (w 0x2334026818b9396 0x6b433080bb028a 0x19ec25c84eb0e9e 0x14d43a6827d073a) (w 0xe220a2c4e70177 0x76203801d030a 0x7415e82a301fd 0x20438d80bd064e)) (q (w 0x12c18680dd0132 0x111437480430fbe 0xf3c39281450e76 0xd540d083eb079a) (w 0x186427c8397009a 0x9f41ce867b0da6 0x1d3a00ec5350e9a 0x7625c801d0512))) (q (q (w 0x10a4015812707d9 0x171443387df01b2 0x49c1ea404b871a 0xa443d0870a817b) (w 0x2f43b880a90036 0x1ba402180dd0102 0xd9c2b285a10096 0x9f400e838d0b8a)) (q (w 0x11140d886d30972 0x14d43a6839d0cf6 0xe740d2867a8037 0x12c063801a8097) (w 0x6c0a2873a8037 0xcec0b084548037 0x952025c3a3088a 0x147428b80a309f6)))) (q (q (q (w 0xfc402581a7117e 0x1d3c1d183ef10be 0x163400d828910a2 0x741b3837d0b32) (w 0xe7433d86d30c32 0x14d43a6827d0176 0x259c0d5401b8972 0x2ec144874f0746)) (q (w 0x243a00ec4b904fa 0xa1c1c983ab0ff2 0x1114238854f12ce 0xe7433d81450e76) (w 0x1c6c29a874d04fa 0x13fc10c404b803a 0xedc28f808189be 0x1d3a054c45101aa))) (q (q (w 0x7438d80a90096 0x1114462401d8176 0xb8416e81450e76 0xe7433d83a707de) (w 0x6c29a874d04fa 0x64200dc1b1003a 0x1b4c1ce867b030a 0xe441c982d6803b)) (q (w 0x1b4c30c86c306f6 0x12e00386af09f6 0xe443ad82050115 0x8ec42f849912ce) (w 0x13ec025871b0746 0x1b4c30c80070d5e 0x7840bb818c8097 0x103c4e382e30116)))))))) (q (q (q (q (q (q (q (w 0x12c0b384830afa 0x25e44cd404b888a 0xdda054c1390cc2 0x63c46881930392) (w 0x48406b8881080e 0x1abc054871b0012 0x13e40268483000e 0x111436986190096)) (q (w 0x4d409d81390cc2 0x13ac3a7827d0036 0x12e08e85350e9a 0x9f400d813907ed) (w 0x13ec36183c08153 0x62c33d40bb849e 0x294267815c817b 0x2f4404851701a2))) (q (q (w 0x1c6c1d1885f066a 0x186405d86af0152 0x1cec09d81350da6 0x1d3c1ce867b0096) (w 0x9f429a874d09d6 0x12c39d84e70036 0xefa025c5270037 0x296322864703fe)) (q (w 0x1940ed805f0825 0x11ac24181bc80bf 0x9542c6837c80cb 0x2ee10489aa8153) (w 0x198205ec4fd0d01 0x120c45d40d5811a 0x120c48b40d78ed6 0x149c33040ff82ce)))) (q (q (q (w 0x172a090c65b023b 0x2392093c4f708de 0x53a0a2c43d10b6 0x22d432b418b8746) (w 0x2643b485711012 0x197c1d181211026 0x172a0c9c1490886 0x197c09084fb03ba)) (q (w 0xc3c16041218886 0x191409081488343 0x243a090c6610326 0xca40b64193850e) (w 0x5ac0b1853c82db 0x17320d2c40b0812 0x2c609086510162 0x3f448482f10601))) (q (q (w 0x20cc23440fd8972 0x112415f84c30572 0x175c07e865b0616 0x132c1d38599058a) (w 0x146428e84650cc2 0xd5c325828300ca 0x233420081210c8e 0x1960ba865d0f46)) (q (w 0x32c29081350a29 0xafc26181e9094a 0x144418583ff0892 0x1974495864504ca) (w 0x5430e807302ea 0xe4c27680930c96 0x1474322866109ea 0xc9c3d1892b0a32))))) (q (q (q (q (w 0x48432880650ca6 0x143c17a40158ebe 0x1f54022848b00de 0x191c04c864b089e) (w 0x249c32081750cba 0x1944104876d0c3a 0x191410482190242 0xffc3254045849e)) (q (w 0x11432d847f03ce 0x93c32289270c82 0x560ba865d002a 0x143415b80c900b9) (w 0x11620c8113041e 0xd3202ec227043d 0x158c14383570632 0x201c0f580130b52))) (q (q (w 0x18743208043112e 0x87c15f8229044e 0xc2c22483ff0652 0x145c32d88370726) (w 0x11ac22680e50232 0x194432284fb0826 0x540ba865d0242 0xa8427140658c96)) (q (w 0x20dc287832901aa 0x484328809701ca 0x194a039c01500ca 0x198413286ff08ce) (w 0xc2c26184a500e6 0x1134072865b106e 0x25c32385e508d6 0x192c227801500ca)))) (q (q (q (w 0x204a039c1750cba 0x194403980450162 0xa3c03280150242 0x56330814900ca) (w 0x5600a84430cbd 0x176090805d0ca1 0x95411a83cb0149 0x13cc3b3858702fe)) (q (w 0x2224323892107a2 0x8a430e8477087a 0x4840768651043e 0x47432d84430cbe) (w 0x5432b81750cba 0xc8404240658bca 0xde443b80bd0262 0x225c21585170196))) (q (q (w 0x13421e84fb03fe 0x1941b7817708ee 0x194410f82290c3a 0x196c221865f0242) (w 0x195c0ba865d023a 0x1ce32385e5002a 0x44c3b3807f0b99 0x191412a86b30b0e)) (q (w 0x2224330864700e6 0x4840768477087a 0x47432d84430cbe 0x5432b81750cba) (w 0x3bc21a40738bca 0xdc43b82cf1272 0xde21e81690186 0x11dc3e384690305)))))) (q (q (q (q (q (w 0x1fc2ec807280ff 0x1940bc8177006e 0x179410f82290c3a 0x10f409086510c8e) (w 0x47432d8477009a 0x5432b84430cbe 0x19040a481750cba 0x1e9200ac66100ba)) (q (w 0xec4088403784a2 0x17ac00a405d88ee 0x1ce0ba874c80cb 0xc2b981410029) (w 0x1c6c1ce867b0d5e 0x27c02e400380e6 0x1c00a83b100bb 0x1d2423b84870006))) (q (q (w 0x1b4c30c863f0036 0x1cc1ce867b088a 0x8a44ad407f8e36 0x27e00d863f010b) (w 0x26422883b9121d 0x23c43ea8187002a 0xa2c148863f05f2 0x7ac2598085050e)) (q (w 0x12c402684c3057e 0x222437486d30616 0x111404f874908ee 0xe7433d874f0e76) (w 0x204c47440a580e6 0x243c1c981a90a3a 0x78c00e40b188ee 0x314060813705de)))) (q (q (q (w 0x2e43ea87df002a 0xa1c14880b10132 0x1d2423b88890da6 0x1cc3748043088a) (w 0x1cec04f839d0cf6 0x1f7c0818014803b 0x23a205ec0990172 0x2c4409880f032a)) (q (w 0x10dc22d8393017a 0x1ba439d863f003a 0x27c3a4839d0cf6 0x21405280730e9e) (w 0xe4c2f5807e803b 0x186419b87e7002a 0x1cec1ce867b0da6 0x1fe37480730e36))) (q (q (w 0x18fc114838704f9 0x1fc23b87490036 0x7438d828d01fe 0x19ec3a786e90e76) (w 0x243a00ec073073a 0x4e404c85450726 0xb3400a407f8fc6 0x67c2d4828700fe)) (q (w 0x1cc00e873b088a 0xe7433d86e90086 0x18fa03fc01b0e92 0x1fe38d807f0062) (w 0xa2402185a9033d 0x1fc14680850c7e 0x1cec22286e9003a 0x76039839d0cf6))))) (q (q (q (q (w 0xe6426484530535 0x151418588a90b52 0x4e43a986e90086 0x340f380150fb6) (w 0x74200871b02b2 0x6c3a4844b033e 0x1cc1ce867b0c7e 0x23e407d8004801b)) (q (w 0xa1c1e386f10776 0x10c29585a9002a 0x67c00e800f0a22 0x18fc00d87490896) (w 0xcc4039839d0cf6 0x1604286e9001a 0x74a006c4cd0e35 0x18fc1ce867b08c6))) (q (q (w 0x2e4006400f810a 0x74c04c800f002a 0x36002874f003a 0x186401380330339) (w 0x341ce867b0da6 0x3e03980050e9e 0x168c2bb8075027d 0x1a013c75b0a92)) (q (w 0x1aec1c9800313aa 0x1f7c01f80c5004e 0x3c37480430faa 0x2e4206871b02a2) (w 0x5400686d30c32 0x1d2422580050e9e 0xe7433d863f0036 0xe4c48c400780e6)))) (q (q (q (w 0x1abc001817109f6 0xe7433d801d1026 0x340a080050e9e 0x2662001c0730e36) (w 0x6a41a78725018e 0xe7433d80070006 0xe31f8015001a 0x54001809907f9)) (q (w 0xc11488f68007 0x5e40f84003802a 0xe2c45285d11242 0x230c46582ff098a) (w 0x94c23f81e70606 0x1e43e587d4800f 0x171c022814d0dd2 0x34471809704e2))) (q (q (w 0x112c05a80070202 0x21431f801b0e92 0x74002874f0006 0x1b4c1ce867b00e6) (w 0xa1c0d040078c32 0x22c401803d0dd2 0x128426c83031186 0x1abc47488970d86)) (q (w 0xc080801d000e 0x1d2422580050e9e 0x19ec042863f0036 0x182003c073073a) (w 0x1c38d83b10146 0x1d3c00e80850c7e 0x21e2001c003000a 0x922002c1e708fe))))))) (q (q (q (q (q (q (w 0x1e2e9835b095e 0x23fa006c2f701b5 0x29c19b400f88fa 0x7642582808037) (w 0x1fea013c1630ecd 0xce115878b10f6 0x149c0bd8637128d 0x5ea022c6790172)) (q (w 0x17fa030c9c10a4e 0x11fc05d4073849e 0x1cc331852702f6 0x54022866b0746) (w 0x16fa022c67900c2 0x1acc08982650296 0xd042b8801880c3 0x28c3bd81050532))) (q (q (w 0x19aa00cc1390746 0x18400a801902ca 0x142c011811301d2 0x6630f82090d66) (w 0x16fa011c5270c91 0x205c00a8979016a 0x16fa030c0190cc6 0x19c44a487750f1a)) (q (w 0x1cc200802280e7 0x13ec030866b0b96 0x643318817002a 0x19aa00cc679008a) (w 0x19b43bc82191182 0x8c03880148047 0x6426d84ed0cda 0x66001861f0cf2)))) (q (q (q (w 0x102a011c0b90029 0x19c2022c3f508e6 0xc8401340618d2e 0x9e26b840b0042) (w 0x1b92038c1150029 0x6242c040738a66 0x1e640a867680eb 0x1b9a03fc3430831)) (q (w 0x131c262830b08fe 0x22e0ba84ee810b 0x2a04bc20902d9 0x1b432c400b841e) (w 0x27e26d80cc80db 0x68a00bc01706bd 0x10fc19940a58636 0x2c613c83d2814f))) (q (q (w 0x125205cc4490b51 0x250411040bb875a 0x30e4a081ae817b 0xa02ac44f00a9) (w 0x13b400140cb8a16 0x3562838002819b 0xa06dc5090005 0x148c001408d811a)) (q (w 0x3a6293800281cb 0xa07dc3db0005 0x9a400140fd84ce 0x40e136800281ff) (w 0xa082c26b0005 0x52400140b38166 0xe29080028223 0x5207ac0f50029))))) (q (q (q (q (w 0x3cc00a40f781ee 0x3e607c801481e7 0x5208ac3c30029 0x2bc00a405380a6) (w 0x4660a38014815f 0x52085c10b0029 0x14400a4107820e 0x43e087801480a3)) (q (w 0xd1a00ac10d0029 0x3e412541018202 0xef2005c1130016 0xa2c174410d8516) (w 0x13e24283a9009e 0x1a7206bc44501ad 0x1aa08ec0db01aa 0xa7a07ec0ff01fa))) (q (q (w 0x204c35640ff8696 0x4de16e80b08243 0x91209fc78b1311 0x1e2c033403b8076) (w 0x2e602180b880cf 0x42027c305009d 0x178c27d804b10b2 0x8341c985c90236)) (q (w 0x25cc2a440118416 0xde4486803d0182 0xaac02086e68283 0x1ab42d180130083) (w 0x18540b088130eb6 0x51e33c84450d9e 0x5e4061859f0081 0x10606386cf043a)))) (q (q (q (w 0x3040208147031d 0x1114486803d018e 0x260c0c240418cf2 0x314063818f00aa) (w 0x8a061c0430182 0x46c10c80750272 0xdbc17c81910d86 0x10c061816902c2)) (q (w 0x30e33c86cf0dce 0x1722062c0f3048d 0x41401d414781ea 0x40c062403b8196) (w 0x1436f40c58196 0x416011821a8207 0x1c440a4c78312e1 0x5363c986a48297))) (q (q (w 0xef405289cd0011 0x201c36f41518d72 0x181c00385a10556 0x49c0a5415986ae) (w 0x4c39a883b02b2 0x1cdc08886c3112e 0x5f20a5c0e902ea 0xddc0a487110746)) (q (w 0x88c0888173121a 0x1c7406388970d86 0x7fc36086070296 0x14407e8276818f) (w 0x172c23580df0216 0x205407881490e22 0x19c427d87350c6e 0x444063881701d2)))))) (q (q (q (q (q (w 0x37e011891a818f 0x532078c99f0531 0xf940ae40c7818e 0x241da403d807a) (w 0x8c4338711024e 0x1b0c44b88170132 0x89c33884fb03b2 0x3f63c68009818e)) (q (w 0x55c40382b100a9 0x1664468832d02a2 0xddc05288750636 0x49c35c83bd000e) (w 0x1a72003c0130746 0x243c029828101ee 0x145c1c98071021e 0x138a02ac45108de))) (q (q (w 0x1c2052c08d023a 0x43a029c11500a6 0x8340088003025e 0xdfc34e80a50166) (w 0xe08e808d0a22 0x4ec4868089098d 0xc21a83bd109e 0x1c44406805500a6)) (q (w 0x76400480fd000e 0x4c40b88970d86 0x181c11a84fb03fe 0x31c11386710d82) (w 0x1722001c1750e6e 0x51c07887111366 0x8240658247027a 0x44408180030d4a)))) (q (q (q (w 0x89c338873504ea 0x82401d4003818e 0x7940d983bc800f 0xfc4060890c8013) (w 0x243ed88a3077a 0x5dc49088a48013 0x261b3800903c2 0x31c13780e90005)) (q (w 0x1cdc063822700c2 0x25431a400382ea 0x54c2e440118006 0xc31a80110156) (w 0x46069803c8007 0xe00180e50e71 0x111a01dc20f0015 0x3d419c811f0226))) (q (q (w 0x144038801501f2 0x13e427d80a8802b 0x231428b89670526 0x1c062806a807b) (w 0xee065803a80a3 0x19da01ec03d0a39 0x11dc0a740338066 0x82402840558762)) (q (w 0x58c27c83f080a3 0x271c4b38517052a 0x2ec241885f0f7a 0x5d4045863a80c3) (w 0x1c606a87b880d7 0x22606d80d51125 0xec4045c0a308f1 0x28e11e8716812b))))) (q (q (q (q (w 0xe9c1fa8361052d 0x1344e3840f0816 0x259c09b88c4814b 0x432054c04d07de) (w 0x23144b3813b026a 0x11dc026843d07de 0x7b426440ab8616 0x2a4184813b026a)) (q (w 0x271c4b3801f0162 0x11dc026843d118a 0x2ce1188952803f 0x2ee2308123008d) (w 0x3ba006c0e70019 0x23442aa8377008e 0x363aa83d7001a 0x11e1f981930811))) (q (q (w 0x30624182531245 0x26c2050c0a107b9 0x1ec05081a5002e 0x12dc0b184090ea6) (w 0xfcc21e847b0272 0x3160ba86e48143 0x1d2c29980b30e2d 0x3a40bd80c502ea)) (q (w 0xcc001811101ca 0xd4417581008167 0xdcc16c877f01f6 0x3161148111019a) (w 0x1b9c063c0c100c9 0x34e088800301ca 0x30438c80c50e45 0x65c0b7880100ca)))) (q (q (q (w 0xc2c3f684c903be 0x3a40bd847b01a6 0x39411480570222 0x2ce0598003085a) (w 0x2cc062c0c70cf1 0x2ce07281110006 0x227a063c9030e95 0x5d406387c50922)) (q (w 0x39405980d382ce 0x14cc00640b38006 0x5a006c42d07e6 0x35605480dd074e) (w 0x2f61ec80bd06ed 0xd4159819900f9 0x4d407781f301aa 0xf5c00680bd022e))) (q (q (w 0xfcc20481110eaa 0x360bd8003085a 0x7cc03c810704ed 0x24dc104824701e6) (w 0x1d2c31b86ab0196 0xce019822702ea 0xcc0ba89c10e95 0x5d4063403382f6)) (q (w 0x44400180e90066 0xe8c030403381ca 0x1860a286e6806b 0x89c40a80230e32) (w 0x205203cc47b0cf2 0x31e317807d8046 0x35630f82610316 0xfcc014800d0031))))))))) (q (q (q (q (q (q (q (w 0x10b408880d5109a 0x58c0b5807b0006 0x10b403c8491072a 0x394074817b08f6) (w 0x44401980030166 0xef40948238801b 0x1ab425381b501d6 0x130c26482bf049a)) (q (w 0x1e4c45b835500f6 0xc2c0108163009e 0x4e40508227096e 0x185431e86cf0cf2) (w 0x34060847b085a 0x2cc08880e902f6 0x34c019800301ca 0x292006c00301ca))) (q (q (w 0x2c2010c9c707ce 0x5ac16f845b11ce 0x13426183090042 0xafc1bb40298906) (w 0x840ec838b026a 0x1343e88045014a 0xce01a848300f6 0x116c473800f0161)) (q (w 0x3bc00b80ba801f 0x132418482f9017a 0x754490831e802f 0x1324184801700b2) (w 0x58c0b5800f036e 0x13431b80290066 0x3e01a848300f6 0x59c16783a301d9)))) (q (q (q (w 0xa60398716802f 0x28c08880730005 0x5ec07281750e96 0x89c030403381d2) (w 0x1f438c403588f6 0x37c2f64035806a 0x114270404f8bfa 0x2ac23483a7036e)) (q (w 0xc2c05382bf0986 0x2134026804f001e 0xd40c580d51256 0x5ec34f847b00ca) (w 0xcc072811101d2 0x3600682270006 0x18541d2801b0dcd 0x215410b400f8d9e))) (q (q (w 0x89c0078951016e 0x444074817b1382 0x34001803301ca 0x13f401383d4801f) (w 0xd6c1de85c507ea 0x1ab40ff889706f2 0x22dc1aa82bf0f26 0x1d4c03d86e70616)) (q (w 0x1854367863d0272 0x3c4e0847b044e 0xcc34f800d0222 0xc07280e902f6) (w 0x3407280c4801b 0x3400c81110006 0x1d12006c11101ca 0x1da007c0e902ea))))) (q (q (q (q (w 0x24a4354401b81d2 0x9e017822901be 0x120c1d588bb1369 0x3bc2be8008806b) (w 0x10c06b8397074e 0x1f4401a80270c72 0x3a4364860f0dc6 0x3c222801b0906)) (q (w 0xc00681670222 0x5d4072874a8013 0xc0ba8028804f 0xd60048111004e) (w 0xb431d88650dc9 0x59c01a802300ca 0x24001800d03ce 0x2408880271382))) (q (q (w 0xc07284b4805b 0x5c0888009001a 0xc0068009005a 0x1e542df40098222) (w 0x5e188802a801b 0xc3b987e90dcd 0x205409f87190132 0xae08880e5044e)) (q (w 0x2054113878b12d5 0x1b9a016c0e50cf2 0xac31e802d085e 0x19e4113813f0e32) (w 0xae07281110006 0x39431e822900cd 0x66c17c842a805b 0x109c0218161007e)))) (q (q (q (w 0xd611d86c3051a 0x21da01fc0231131 0x21d41da82f90262 0x5a022c86712be) (w 0x44084818501a2 0x5cc2e28045013a 0xd402d81410552 0x1b0c0ff84450476)) (q (w 0x25ac00a4011912e 0x44356803b00a2 0x1d2c36786150662 0x30c215401782ea) (w 0x11140c086cf0082 0x5c01f8718806b 0x3a413982750e8e 0x219c06180d8802f))) (q (q (w 0x48201fc4450302 0xfc04c809b006a 0x4e4424886d0e32 0x5e0ba874b002e) (w 0x5606481190029 0x1ab401d805112d6 0x1b3c30a83310022 0x3a43a381750e96)) (q (w 0x4408287188023 0x216c01f4011802e 0x4409c886d0e32 0xb400b81750e96) (w 0x44400180e50056 0x24dc09240118012 0x17200bc66b0d42 0xef2015c3ab088a)))))) (q (q (q (q (q (w 0x8443b813b057e 0x11dc21e804d014a 0xddc1a2854e8043 0xf9c15f802d877a) (w 0x20c04340358276 0x7440eb82070482 0x78c25584c507e2 0x840b48035005a)) (q (w 0x17640268889090e 0x11dc27d851703b2 0x22c00f4021887a 0x7e09c83ab0a8a) (w 0xb603280c70c3d 0xb201ac84d0079 0x3a40bd84770316 0x444008800304c2))) (q (q (w 0xfe07480ac805b 0xaec28b84fb0c45 0x11dc0358445007a 0xc8c317403d8c4a) (w 0xfc032803d0746 0x440048003005a 0x1c0a1402d8222 0x46c3b680170d42)) (q (w 0x5e23b818a800f 0x1c01ec2511345 0x25ba003c3ab002e 0x5ec00389a304a2) (w 0x24001826101d2 0x44088802d0756 0x24dc09e84a2800f 0x46c3b686a10196)))) (q (q (q (w 0x2b423b818b007a 0x5e1d5822901d2 0xac317815f0431 0x82409e80e90c72) (w 0xdc31180cb126e 0x1c00b86250bc2 0x444035802d0756 0x1e00480030022)) (q (w 0x21aa00bc2270031 0x4143358815015e 0x3a40bd84770316 0x1c06780170006) (w 0x6608880110a22 0x5ec02a85fd003d 0x1444067801701d2 0x1e4c250889c803f))) (q (q (w 0x11dc00f878b0436 0x5c00c80e902f6 0x144408880030066 0x1c06780090022) (w 0x145c1c980468033 0x8c27d844108ee 0x14200fc1750e2e 0xe8c01a4015802a)) (q (w 0xb622084770057 0x1c5c00f80231289 0x1c200fc175005a 0x5d4386402d81b6) (w 0x7c0468023101a 0x4440088019001e 0x9d4029802d0006 0x240ba80230436))))) (q (q (q (q (w 0x4408880030052 0x23ca00fc00f02ea 0x7c008800f02ea 0xe0a007c111000e) (w 0x3c025802f0046 0x20842d6401f800e 0x1a8400980210086 0x21c42b885db0076)) (q (w 0x26401180af01ce 0x862228477109a 0x145c1c988fd0435 0x11dc067823509f6) (w 0xa400a86a08053 0x111423b802b0a22 0x64c2a740158042 0x145c3e483bd0726))) (q (q (w 0x7fc361889703b2 0x11dc026884d09f6 0x111423b85d91216 0x2400f8021002a) (w 0x3c00c80030022 0x4b200ac0070222 0x1aa40658937027a 0xeac01b804b005e)) (q (w 0x2542a280a8803f 0x4e4424801f08ee 0x3c22280150756 0x2400880070032) (w 0x4fa001c0030222 0x1e0c2c94007844e 0x32004c227123e 0x8a4453400d8f16)))) (q (q (q (w 0xe241048074801f 0x100400140118876 0x66074817a802b 0x7e10480cb00dd) (w 0x204c05a878d0d31 0xe4c19540218046 0x8427d82d10502 0xc011878d016a)) (q (w 0x23c03f84e28043 0x1aa410480cb1026 0xc04680e9102e 0x139400f86da8053) (w 0x205c34d88130132 0x4e41d580290a8a 0xa62098002803f 0x7c088402b88d6))) (q (q (w 0xcbc00e401f8042 0x1e342f1401d8652 0x4cc044402d816a 0xb40aa885509c6) (w 0x642019c003011a 0x10c40384a500c6 0xd60f386e7010a 0x3841a180ff0591)) (q (w 0x12414e82170ffa 0xc113841710aa 0x112c0468034806f 0x19e407487470222) (w 0x1d2c0678033006e 0x143c034401f803e 0x25c271815f0a1a 0xce00182091026))))))) (q (q (q (q (q (w 0x188c010802b0941 0x442010c08d0066 0x188c40980231382 0x3a431c847f1256) (w 0x8600f80310042 0x8431e80b70059 0x105c001401f803e 0xae24680028043)) (q (w 0xa016c6850005 0x17c00140318d8e 0xe3fe80028067 0xca00ac01501e1) (w 0x7e00f822b0256 0xb2019c44f017d 0xa4010802b003a 0x7600f808d0102))) (q (q (w 0x9e413d80330d61 0x7600e8030803f 0x852014c2870041 0x1892015c20d015e) (w 0xac2c9401f803e 0xc2016c2270f16 0xa011c21b0046 0xa0405b82ad0416)) (q (w 0x3411680210062 0xb433340038452 0x1ab409c8010801b 0x27a008c01d0c7a) (w 0x249c34d402186ba 0xb600688170cce 0x592011c8170045 0xc9c10480cb0126)))) (q (q (q (w 0x1b401786a9019a 0x6400980e9003a 0x1e4c34c402f803a 0x25ba015c02b0f16) (w 0x144400b802b11e2 0x5c016830b0046 0x1092011c1110a22 0x1b44026818d0612)) (q (w 0x74219847f03ce 0x4f404885928057 0x24dc065802b1026 0x17d4314869b1242) (w 0x4253801302f2 0x600e8023003e 0x177a00fc0290171 0x32c409813d0122))) (q (q (w 0x1400f8623126e 0xbc01180130002 0x1b62000c111003a 0x18a40068009002a) (w 0x8410940058cce 0x1c8c00e8057000e 0x56c01c8679002e 0x4002830b004a)) (q (w 0x7400c84f10866 0x1600080e301ca 0x204c0f3800b12d5 0x4421d82090196) (w 0x74373863d0d5a 0x5e400d801301ca 0x44400e8001000a 0x3a001c0030003))))) (q (w 0x7400180010026 0x18ec47889908003 0x1b9407487450616 0xe018800102ea) (w 0x4440018001004d 0xba800109de 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h58 h59 h63 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2443091 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z1250 27) 57),Z2541,Z3924⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1692 65) 101),Z2770,Z4004⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121),Z4126⟩,⟨Z970,(R u37 Z2278 37),Z3545,Z970⟩⟩,⟨⟨(R Z61 u130 130),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2618 u59 59) u179 179),Z3941⟩,⟨Z451,(R (R Z1761 u66 66) u100 100),Z2803,Z4056⟩,⟨(R u7 Z716 7),(R u57 Z2080 57),Z3263,Z4143⟩,⟨Z1032,Z2340,Z3645,Z1032⟩⟩,⟨⟨Z160,(R Z1473 u157 157),Z2660,Z3960⟩,⟨(R u27 Z496 27),(R (R Z1844 u44 44) u164 164),Z2875,Z4091⟩,⟨(R u96 Z787 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319,Z4160⟩,⟨(R (R Z1124 u82 82) u94 94),Z2372,Z3752,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨(R u71 Z322 71),(R u96 Z1581 96),(R Z2722 u181 181),(R Z3979 u63 63)⟩,⟨Z593,(R u37 Z1908 37),(R u121 Z2944 121),(R Z4109 u100 100)⟩,⟨Z868,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3388,Z868⟩,⟨Z1183,Z2435,Z3895,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u90 Z1268 90) 121),(R (R Z2562 u58 58) u178 178),Z3928⟩,⟨(R u1 Z402 1),Z1723,Z2776,Z4010⟩,⟨Z680,Z2025,(R u121 Z3143 121),(R Z4130 u63 63)⟩,⟨Z982,(R u101 Z2307 101),Z3602,Z982⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 (R u90 Z1432 90) 96),(R (R Z2644 u113 113) u116 116),(R Z3948 u100 100)⟩,⟨(R Z465 u26 26),Z1788,Z2810,Z4061⟩,⟨(R u7 Z725 7),(R u121 Z2096 121),(R u128 (R u96 Z3300 96) 128),Z4148⟩,⟨Z1050,Z2344,Z3665,Z1050⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R Z1497 u94 94),Z2664,Z3967⟩,⟨(R u27 Z509 27),(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),Z4095⟩,⟨(R u96 Z800 96),Z2158,Z3323,(R Z4164 u63 63)⟩,⟨(R u7 Z1135 7),Z2376,Z3769,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z332 71),(R u96 Z1589 96),(R u101 Z2746 101),Z3989⟩,⟨Z599,(R Z1931 u166 166),(R u121 Z3028 121),(R (R Z4113 u63 63) u100 100)⟩,⟨Z880,Z2220,Z3424,Z880⟩,⟨Z1198,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900,Z1198⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u121 Z1280 121),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3932⟩,⟨(R u65 Z421 65),Z1728,Z2788,Z4014⟩,⟨(R Z702 u94 94),Z2031,Z3158,Z4134⟩,⟨(R (R Z995 u28 28) u148 148),Z2325,Z3610,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1436 90),Z2651,Z3952⟩,⟨(R u90 Z476 90),Z1819,Z2837,(R Z4079 u100 100)⟩,⟨(R u71 Z749 71),Z2117,(R u128 (R u96 Z3305 96) 128),(R Z4152 u63 63)⟩,⟨(R Z1075 u69 69),Z2348,Z3689,(R Z1075 u69 69)⟩⟩,⟨⟨Z287,Z1510,Z2700,Z3971⟩,⟨Z547,(R u101 Z1896 101),(R u57 Z2926 57),Z4100⟩,⟨Z811,(R Z2167 u122 122),Z3328,Z811⟩,⟨(R u7 Z1145 7),Z2386,Z3820,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1649 96),Z2758,Z3993⟩,⟨(R Z621 u5 5),(R u101 Z1939 101),Z3052,Z4117⟩,⟨Z918,Z2252,Z3449,Z918⟩,⟨(R u96 Z1210 96),(R u128 Z2471 128),Z3913,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z2592 u82 82) u113 113) u122 122),(R Z3937 u63 63)⟩,⟨Z440,Z1735,Z2796,Z4052⟩,⟨(R u7 Z707 7),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4138⟩,⟨(R (R Z1019 u82 82) u116 116),Z2333,Z3635,(R (R Z1019 u82 82) u116 116)⟩⟩,⟨⟨Z156,(R Z1468 u157 157),Z2656,Z3956⟩,⟨(R u90 Z485 90),(R (R Z1839 u44 44) u164 164),Z2859,Z4085⟩,⟨Z771,Z2135,(R u128 (R u96 Z3310 96) 128),Z4156⟩,⟨Z1091,Z2362,Z3701,Z1091⟩⟩,⟨⟨(R u7 Z314 7),Z1553,(R u37 Z2712 37),Z3975⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),(R Z4105 u100 100)⟩,⟨(R u1 Z823 1),Z2188,Z3382,(R u1 Z823 1)⟩,⟨(R Z1151 u151 151),Z2414,Z3825,(R Z1151 u151 151)⟩⟩,⟨⟨(R Z360 u136 136),(R u37 (R u1 Z1666 1) 37),Z2765,Z3997⟩,⟨Z635,(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57),Z4121⟩,⟨(R u27 Z926 27),Z2265,Z3475,(R u27 Z926 27)⟩,⟨(R u96 Z1223 96),(R u57 Z2499 57),Z3919,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u27 Z1251 27) 57),Z2547,Z3925⟩,⟨(R u1 Z392 1),(R u101 (R u65 Z1698 65) 101),Z2771,(R Z4005 u100 100)⟩,⟨Z668,(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121),Z4127⟩,⟨Z971,(R u37 Z2287 37),Z3550,Z971⟩⟩,⟨⟨Z88,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨Z453,Z1765,Z2805,Z4058⟩,⟨(R u7 Z719 7),(R u57 Z2083 57),(R u128 (R u96 Z3294 96) 128),Z4145⟩,⟨Z1034,Z2341,Z3651,Z1034⟩⟩,⟨⟨Z161,(R Z1494 u94 94),Z2661,Z3961⟩,⟨Z497,(R u37 Z1885 37),(R (R Z2880 u64 64) u184 184),Z4092⟩,⟨(R u96 Z790 96),Z2152,Z3320,(R Z4161 u63 63)⟩,⟨(R Z1126 u94 94),Z2373,Z3753,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1582 96),(R u101 Z2729 101),Z3983⟩,⟨Z595,(R u37 Z1910 37),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z4110 u100 100)⟩,⟨Z871,Z2217,Z3390,Z871⟩,⟨Z1189,Z2437,Z3896,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u90 Z1270 90) 121),(R (R Z2563 u58 58) u178 178),Z3929⟩,⟨(R Z410 u137 137),Z1724,Z2780,Z4011⟩,⟨Z689,Z2028,(R u121 Z3144 121),(R Z4131 u63 63)⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z2310 101),Z3603,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u90 Z1433 90) 96),(R Z2646 u113 113),Z3949⟩,⟨(R u90 Z469 90),Z1791,Z2813,Z4062⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),(R u128 Z3301 128),Z4149⟩,⟨Z1051,Z2345,Z3666,Z1051⟩⟩,⟨⟨Z247,(R Z1498 u94 94),Z2665,(R Z3968 u100 100)⟩,⟨Z515,(R u101 Z1891 101),(R u57 Z2923 57),Z4096⟩,⟨(R u96 Z801 96),Z2161,Z3324,Z4165⟩,⟨(R u7 Z1137 7),Z2379,Z3774,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1594,Z2753,Z3990⟩,⟨Z605,(R u101 Z1936 101),(R u121 Z3036 121),Z4114⟩,⟨Z883,Z2221,Z3425,Z883⟩,⟨Z1201,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3934⟩,⟨(R u65 Z424 65),Z1729,Z2790,Z4015⟩,⟨(R Z703 u94 94),Z2033,Z3166,Z4135⟩,⟨(R (R Z996 u28 28) u148 148),Z2329,Z3613,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1437 96),Z2652,Z3953⟩,⟨(R u90 Z478 90),Z1822,Z2843,(R Z4080 u100 100)⟩,⟨Z758,Z2122,(R u128 (R u96 Z3306 96) 128),Z4153⟩,⟨Z1076,Z2349,Z3690,Z1076⟩⟩,⟨⟨Z293,Z1520,(R u37 Z2703 37),Z3972⟩,⟨Z548,(R u101 Z1898 101),(R u57 Z2927 57),(R Z4101 u63 63)⟩,⟨(R u1 Z814 1),(R Z2168 u122 122),Z3351,(R u1 Z814 1)⟩,⟨(R u7 Z1146 7),Z2389,Z3821,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u128 (R u96 Z1650 96) 128),Z2760,Z3994⟩,⟨Z628,(R u101 Z1940 101),(R (R Z3102 u116 116) u122 122),Z4118⟩,⟨(R u27 Z919 27),Z2253,Z3469,(R u27 Z919 27)⟩,⟨(R u96 Z1213 96),(R u57 Z2490 57),Z3914,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2594,(R Z3938 u63 63)⟩,⟨Z441,Z1737,Z2797,(R Z4053 u100 100)⟩,⟨(R u7 Z710 7),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4139 u63 63)⟩,⟨(R (R Z1020 u82 82) u116 116),Z2335,Z3639,(R (R Z1020 u82 82) u116 116)⟩⟩,⟨⟨Z157,(R Z1470 u157 157),Z2657,Z3957⟩,⟨(R Z488 u66 66),(R (R Z1840 u44 44) u164 164),Z2862,Z4086⟩,⟨Z776,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3311 128),(R Z4157 u63 63)⟩,⟨Z1094,Z2365,Z3703,Z1094⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1564 27),(R u37 Z2714 37),Z3976⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1905,(R u121 Z2938 121),(R Z4106 u100 100)⟩,⟨(R u1 Z827 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3384,(R u1 Z827 1)⟩,⟨(R u71 Z1171 71),Z2420,Z3854,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z362 71),(R u37 (R u1 Z1672 1) 37),Z2766,(R Z3998 u63 63)⟩,⟨Z644,(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57),Z4122⟩,⟨(R u27 Z932 27),(R Z2274 u100 100),Z3488,(R u27 Z932 27)⟩,⟨(R u96 Z1225 96),(R u57 Z2503 57),Z3920,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1253 57),Z2551,Z3926⟩,⟨(R u1 Z396 1),(R u101 (R u65 Z1703 65) 101),Z2772,Z4007⟩,⟨(R Z674 u142 142),Z2022,(R u121 Z3138 121),Z4128⟩,⟨Z973,(R Z2299 u173 173),Z3598,Z973⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2641 u113 113) u116 116),Z3946⟩,⟨Z455,Z1773,Z2806,Z4059⟩,⟨(R u7 Z722 7),Z2086,(R u128 (R u96 Z3297 96) 128),(R Z4146 u63 63)⟩,⟨Z1041,Z2342,Z3661,Z1041⟩⟩,⟨⟨Z163,(R Z1495 u94 94),Z2662,Z3964⟩,⟨(R u27 Z499 27),(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),Z4093⟩,⟨(R u96 Z796 96),Z2154,Z3321,Z4162⟩,⟨(R (R Z1127 u82 82) u94 94),Z2374,Z3754,(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1583 96),(R u101 Z2736 101),Z3986⟩,⟨Z596,(R u37 Z1911 37),(R u121 Z3026 121),(R Z4111 u100 100)⟩,⟨Z876,Z2218,Z3415,Z876⟩,⟨Z1194,Z2439,Z3897,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u90 Z1271 90) 121),(R (R Z2565 u58 58) u178 178),Z3930⟩,⟨(R u65 Z415 65),Z1726,Z2784,Z4012⟩,⟨(R Z699 u94 94),Z2029,(R u121 Z3149 121),Z4132⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z2311 101),Z3604,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u90 Z1434 90),Z2649,Z3950⟩,⟨Z470,(R Z1813 u100 100),(R Z2830 u63 63),Z4063⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),(R u128 (R u96 Z3303 96) 128),Z4150⟩,⟨Z1054,Z2346,Z3668,Z1054⟩⟩,⟨⟨Z264,Z1508,Z2666,Z3969⟩,⟨(R Z540 u91 91),(R u101 Z1892 101),(R u57 Z2924 57),Z4098⟩,⟨(R u96 Z803 96),(R Z2164 u122 122),Z3325,(R Z4166 u63 63)⟩,⟨(R u7 Z1139 7),Z2382,Z3811,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1595,Z2754,Z3991⟩,⟨Z609,(R u101 Z1937 101),(R u121 Z3037 121),Z4115⟩,⟨(R Z889 u26 26),Z2222,Z3427,(R Z889 u26 26)⟩,⟨(R Z1203 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3935⟩,⟨(R u65 Z430 65),Z1732,Z2792,(R Z4016 u63 63)⟩,⟨(R Z704 u94 94),Z2034,Z3178,Z4136⟩,⟨(R Z1017 u82 82),Z2330,Z3632,(R Z1017 u82 82)⟩⟩,⟨⟨Z141,Z1447,Z2653,Z3954⟩,⟨Z479,Z1825,Z2855,Z4083⟩,⟨Z765,Z2124,(R u128 (R u96 Z3308 96) 128),Z4154⟩,⟨Z1077,Z2356,Z3691,Z1077⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1521 u26 26) u32 32),(R u37 Z2706 37),Z3973⟩,⟨Z551,(R u101 Z1899 101),(R u57 Z2928 57),(R Z4102 u63 63)⟩,⟨(R u1 Z817 1),(R Z2169 u122 122),Z3352,(R u1 Z817 1)⟩,⟨(R u7 Z1148 7),(R Z2408 u63 63),Z3823,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u128 (R u96 Z1651 96) 128),Z2762,Z3995⟩,⟨Z631,(R u101 Z1941 101),Z3105,Z4119⟩,⟨Z921,Z2256,Z3470,Z921⟩,⟨(R u96 Z1219 96),(R u57 Z2493 57),(R Z3915 u100 100),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u27 Z1358 27),(R (R Z2615 u59 59) u179 179),Z3939⟩,⟨Z444,Z1755,Z2798,Z4054⟩,⟨(R u7 Z713 7),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4141⟩,⟨Z1023,Z2336,Z3641,Z1023⟩⟩,⟨⟨Z158,(R Z1471 u157 157),Z2658,Z3958⟩,⟨Z493,(R (R Z1842 u44 44) u164 164),Z2863,Z4089⟩,⟨(R Z779 u32 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317,Z4158⟩,⟨Z1105,Z2366,Z3706,Z1105⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u27 Z1565 27),(R u37 Z2716 37),Z3977⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1906 37),(R u121 Z2940 121),(R Z4107 u100 100)⟩,⟨(R Z833 u145 145),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3385,(R Z833 u145 145)⟩,⟨(R u71 Z1174 71),Z2430,Z3866,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1677 1) 37),Z2767,Z4001⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1974 7) 37),(R u57 Z3123 57),Z4124⟩,⟨(R u27 Z935 27),(R Z2275 u100 100),Z3496,(R u27 Z935 27)⟩,⟨Z1235,(R u57 Z2506 57),Z3921,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1254 57),Z2560,Z3927⟩,⟨(R u1 Z398 1),Z1712,Z2773,Z4008⟩,⟨Z679,Z2023,(R u121 Z3142 121),Z4129⟩,⟨Z976,(R u101 Z2304 101),Z3601,Z976⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 (R u90 Z1431 90) 96),(R (R Z2642 u113 113) u116 116),Z3947⟩,⟨Z458,Z1787,Z2807,Z4060⟩,⟨(R u7 Z723 7),(R u121 Z2093 121),(R u128 (R u96 Z3299 96) 128),Z4147⟩,⟨(R Z1046 u5 5),Z2343,Z3663,(R Z1046 u5 5)⟩⟩,⟨⟨Z164,(R Z1496 u94 94),Z2663,Z3966⟩,⟨(R u27 Z503 27),(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),Z4094⟩,⟨(R u96 Z798 96),Z2156,Z3322,Z4163⟩,⟨(R (R Z1128 u82 82) u94 94),Z2375,Z3756,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨(R u71 Z331 71),(R u96 Z1588 96),(R u101 Z2742 101),(R Z3987 u100 100)⟩,⟨Z597,(R u37 Z1913 37),(R u121 Z3027 121),(R Z4112 u100 100)⟩,⟨Z877,Z2219,Z3417,Z877⟩,⟨Z1195,Z2450,Z3898,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1279 121),(R (R Z2567 u58 58) u178 178),Z3931⟩,⟨(R u65 Z418 65),Z1727,Z2786,Z4013⟩,⟨(R Z701 u94 94),Z2030,(R u121 Z3150 121),Z4133⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2317 101),Z3608,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u90 Z1435 90),Z2650,Z3951⟩,⟨(R u90 Z472 90),(R Z1814 u100 100),(R Z2832 u63 63),(R Z4064 u63 63)⟩,⟨(R u71 Z746 71),(R u121 Z2109 121),(R u128 Z3304 128),Z4151⟩,⟨Z1058,Z2347,Z3670,Z1058⟩⟩,⟨⟨Z267,Z1509,Z2667,Z3970⟩,⟨Z546,(R u101 Z1895 101),(R u57 Z2925 57),Z4099⟩,⟨Z806,(R Z2166 u122 122),Z3327,(R Z4167 u63 63)⟩,⟨(R u7 Z1141 7),Z2383,Z3816,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u128 (R u96 Z1639 96) 128),Z2755,Z3992⟩,⟨Z618,(R u101 Z1938 101),(R u121 Z3039 121),Z4116⟩,⟨Z917,Z2250,Z3443,Z917⟩,⟨(R Z1206 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3936⟩,⟨(R u65 Z431 65),Z1734,Z2794,Z4051⟩,⟨Z705,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4137⟩,⟨(R (R Z1018 u82 82) u116 116),Z2332,Z3633,(R (R Z1018 u82 82) u116 116)⟩⟩,⟨⟨Z155,Z1450,Z2655,Z3955⟩,⟨(R u90 Z482 90),Z1831,Z2856,Z4084⟩,⟨Z769,Z2126,(R u128 (R u96 Z3309 96) 128),Z4155⟩,⟨Z1087,Z2361,Z3696,Z1087⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1526 u26 26) u32 32),(R u37 Z2710 37),Z3974⟩,⟨Z557,(R u101 Z1901 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4103 u100 100)⟩,⟨(R u1 Z821 1),Z2170,Z3359,(R u1 Z821 1)⟩,⟨(R u7 Z1149 7),Z2409,Z3824,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u96 (R Z1653 u94 94) 96),Z2764,Z3996⟩,⟨Z632,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z4120⟩,⟨(R u27 Z922 27),Z2262,Z3472,(R u27 Z922 27)⟩,⟨(R u96 Z1222 96),(R u57 Z2497 57),(R Z3916 u100 100),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z3940⟩,⟨Z447,(R (R Z1760 u66 66) u100 100),Z2801,Z4055⟩,⟨(R u7 Z714 7),(R u57 Z2076 57),(R (R Z3209 u94 94) u122 122),Z4142⟩,⟨Z1028,Z2339,Z3644,Z1028⟩⟩,⟨⟨Z159,(R Z1472 u157 157),Z2659,(R Z3959 u63 63)⟩,⟨Z494,(R (R Z1843 u44 44) u164 164),Z2869,Z4090⟩,⟨(R Z782 u32 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318,Z4159⟩,⟨(R (R Z1123 u82 82) u94 94),Z2368,Z3750,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1577 u32 32) u63 63),(R u37 Z2719 37),Z3978⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u121 Z2941 121),(R Z4108 u100 100)⟩,⟨Z865,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3386,Z865⟩,⟨Z1182,Z2432,Z3868,Z1182⟩⟩,⟨⟨Z387,(R u37 (R u1 Z1678 1) 37),Z2768,Z4003⟩,⟨(R Z651 u69 69),(R u101 (R u71 Z1997 71) 101),(R u121 Z3132 121),Z4125⟩,⟨Z947,Z2276,Z3521,Z947⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2511,Z3922,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
