import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 286725) (lf 286725)) (lf 2885984291) (lf 5704884293) (lf 1859763)) (node (node (lf 9961593105864873607174) (lf 117659287601196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068262641749675245580) (lf 1531274456545771588) (lf 9408965512754617893054)) (node (node (lf 117108525670533) (lf 1695846) (lf 117108525670533) (lf 117108525670533)) (lf 12148170917) (lf 68725718491165) (lf 3326245)) (node (lf 10404369013426501148690) (lf 35738356244511) (lf 16040960235) (lf 3539291))) (node (node (node (lf 2483101701) (lf 14227767303) (lf 2483101701) (lf 2483101701)) (lf 3557072931) (lf 12175328519692063703106) (lf 2105591)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 52232641470487) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 855784546461073558) (lf 6376054815) (lf 3522869)) (node (lf 1302559) (lf 106115691405495) (lf 8389501005) (lf 3424613))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012479320070) (lf 14027432133) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 14564384981) (lf 3211535)) (node (lf 18143619768341) (lf 11585104751532957843482) (lf 23623073824) (lf 3375425)) (node (lf 14966579355) (lf 9371810785588751548574) (lf 7449927727) (lf 3408241))) (node (node (node (lf 10268778629) (lf 10469629980) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 14027440332) (lf 1153060609606910172)) (node (node (lf 83417800140907063963435012) (lf 1695939) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282405043) (lf 14967070931) (lf 3490073)) (node (lf 119307280507029) (lf 12953493661) (lf 1603340847549022244) (lf 3244363)) (node (lf 4362346521) (lf 141300197744817) (lf 974931) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 12214255623) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 112163408068740) (lf 8523800679)) (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (lf 15906218125) (lf 1531274456545656852) (lf 17249050817)) (node (node (lf 7822122132367603810436) (lf 17047347326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638441930791) (lf 139103053717709) (lf 3326247)) (node (lf 981886983952621714) (lf 69823350956087) (lf 16040943787) (lf 3277151))) (node (node (node (lf 4630683653) (lf 835591) (lf 4630683653) (lf 4630683653)) (lf 3557072901) (lf 1925325) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 12618104422856248672278) (lf 3514795)) (node (lf 118207768879251) (lf 1107989974220062870) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 6375612447) (lf 140200686117047) (lf 7315497005) (lf 3359079))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (lf 12282355879) (lf 15906480325) (lf 17114816699)) (node (node (lf 46730922074131) (lf 139650460008506) (lf 46730922074131) (lf 46730922074131)) (lf 11879686289) (lf 119311374647448) (lf 3326223)) (node (lf 31338296188951) (lf 9224227823600260169882) (lf 811043) (lf 3506497)) (node (lf 1318945) (lf 35738356228145) (lf 110621361574202983892762670) (lf 3506545))) (node (node (node (lf 24740957888517) (lf 10469818396) (lf 24740957888517) (lf 24740957888517)) (lf 58827831894059) (lf 5704933395) (lf 14093884496544902398014)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 8389369947) (lf 3277083)) (node (lf 119307817394325) (lf 16980123805) (lf 61029808136231) (lf 3375445)) (node (lf 106113677910173) (lf 581699) (lf 1007667) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 12885426183) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 98531217821735768159698950) (lf 7986798647)) (node (node (lf 1695903) (lf 13087703092) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 119311307415701) (lf 3195139)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 93696104730989123407855654) (lf 995415378645057692) (lf 3391789)) (node (lf 51129505521685) (lf 69823216705591) (lf 893035) (lf 3408225))) (node (node (node (lf 10000343173) (lf 17046683655) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 1925315) (lf 8389615675)) (node (node (lf 1812127763) (lf 12214648886) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 119311441748119) (lf 3178761)) (node (lf 100615985488019) (lf 35737953558553) (lf 1004422578034032798) (lf 3359035)) (node (lf 4228112407) (lf 105015911309471) (lf 138554371817676) (lf 3506535))) (node (node (node (lf 1368199) (lf 139648178307096) (lf 1368199) (lf 1368199)) (lf 1368229) (lf 1695823) (lf 208915598884972)) (node (node (lf 29139004497941) (lf 13893107776) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 6241869851) (lf 3211543)) (node (lf 31338296188937) (lf 16980123835) (lf 15772442787) (lf 3375433)) (node (lf 4362346527) (lf 11806208975238511067168) (lf 24696963180) (lf 3424627))) (node (node (node (lf 95117487743109) (lf 100067101294636) (lf 95117487743109) (lf 95117487743109)) (lf 102816082649251) (lf 14698586323) (lf 141304358985919)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 6241820749) (lf 3440925)) (node (lf 972861642219094152) (lf 16979959965) (lf 13208400242012120989734) (lf 3490133)) (node (lf 106113677893777) (lf 1630403) (lf 13651140118577370775602) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 1597575) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 22012280900) (lf 2023607)) (node (node (lf 1140957193) (lf 117659824472116) (lf 1140957193) (lf 1140957193)) (lf 4228243495) (lf 990909030104334484) (lf 3260675)) (node (node (lf 47830836387863) (lf 16912449638) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730988573316399126) (lf 1826911) (lf 3391797)) (node (lf 10478164982626875768844) (lf 69823216672799) (lf 68726792478765) (lf 3514795))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 5167947789) (lf 8255266875)) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 9076798002144061571222) (lf 3178765)) (node (lf 7895918115861830975622) (lf 34638576050203) (lf 193520355475488) (lf 3244351)) (node (lf 10805829783) (lf 140200551833775) (lf 1957999) (lf 3457387))) (node (node (node (lf 1677795333) (lf 102265050841116) (lf 1677795333) (lf 1677795333)) (lf 1450149) (lf 1712335) (lf 208915598770268)) (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 10330428900450345598984) (lf 12550774941) (lf 7315431461) (lf 3490121)) (node (lf 2214830097) (lf 11806208975238511067168) (lf 24696963120) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 13087637548) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 8043744303020015894674) (lf 9445881521099734106302)) (node (node (lf 99516071190661) (lf 14228774996) (lf 99516071190661) (lf 99516071190661)) (lf 1387139475112869908) (lf 6241755165) (lf 3178785)) (node (lf 32437673631771) (lf 1135012671294636188) (lf 7315742763) (lf 3424599)) (node (lf 864779649745649808) (lf 5704884293) (lf 2023603) (lf 10200743943))))) (node (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (lf 6644080675) (lf 46734412128261) (lf 1728691)) (node (node (lf 1187975) (lf 11543560236) (lf 1187975) (lf 1187975)) (lf 11879686315) (lf 1531274456545771540) (lf 17249067261)) (node (node (lf 117110136348821) (lf 16912449615) (lf 117110136348821) (lf 117110136348821)) (lf 12148056213) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 87421711769747) (lf 69823350956091) (lf 15906726115) (lf 3178845))) (node (node (node (lf 1409392645) (lf 14228185172) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 1695949) (lf 2023641)) (node (node (lf 10805715085) (lf 105565330604086) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 65427317907527) (lf 3416479)) (node (lf 84023517438318590189256710) (lf 1107989974220161190) (lf 8523603999) (lf 3359031)) (node (lf 2214846491) (lf 140200686117051) (lf 8389500973) (lf 3457381))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 10847144907794593103878) (lf 14832771277) (lf 16980598971)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 11879702701) (lf 119311441764505) (lf 3244303)) (node (lf 13745439023113) (lf 11585104749883086422042) (lf 1859683) (lf 3408193)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 8523735087) (lf 3441009))) (node (node (node (lf 10268844169) (lf 13892812828) (lf 10268844169) (lf 10268844169)) (lf 32438747504683) (lf 1728595) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 14227767363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 16846151899) (lf 3522841)) (node (lf 88520954929289) (lf 16980123829) (lf 195720318058532) (lf 3260747)) (node (lf 4362346513) (lf 1153027620231053472) (lf 974899) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 116561454579844) (lf 8523800663)) (node (node (lf 1302663) (lf 102266661453876) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 121510599237843) (lf 141304291885248)) (node (node (lf 7822230220957885309074) (lf 117661971955796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 31339772698647) (lf 121510330736797) (lf 3195179)) (node (lf 1286173) (lf 69823350956079) (lf 15772442795) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1106022) (lf 4630814725) (lf 4630814725)) (lf 10773132750418740527108) (lf 1794255) (lf 8523849851)) (node (node (lf 1543675923) (lf 13893025846) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 12618104419007622332438) (lf 3522821)) (node (lf 100615985504407) (lf 9076653868811560468630) (lf 140202699612375) (lf 3506487)) (node (lf 2080595991) (lf 140200686117039) (lf 68726792233005) (lf 3408231))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 819750800901554310) (lf 13758931085) (lf 2072701)) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (lf 12953460881) (lf 1794139) (lf 3522835)) (node (lf 31337759301641) (lf 12953542837) (lf 7181492323) (lf 3522881)) (node (lf 35736342749213) (lf 35738356228129) (lf 140203773485231) (lf 3539313))) (node (node (node (lf 42334217805837) (lf 138548935098396) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 117108257235091) (lf 835651) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 6241869853) (lf 3326235)) (node (lf 119307817394313) (lf 12148121757) (lf 13208400242012121219142) (lf 3391829)) (node (lf 106113677910169) (lf 680003) (lf 811091) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (lf 12013854883) (lf 963883583311200390) (lf 7986667575)) (node (node (lf 1695919) (lf 12080242740) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 990910679573217476) (lf 3219847)) (node (node (lf 30238247673875) (lf 14362132566) (lf 30238247673875) (lf 30238247673875)) (lf 93696104730989123407855638) (lf 1135028616763703452) (lf 3178801)) (node (lf 10478164982626875818004) (lf 69823216705583) (lf 8389501035) (lf 3440993))) (node (node (node (lf 11074084997) (lf 17046757502) (lf 11074084997) (lf 11074084997)) (lf 12148121765) (lf 1925339) (lf 8523833451)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 122610110881943) (lf 3211529)) (node (lf 118209782145171) (lf 35737953542169) (lf 1144036915530023070) (lf 3391803)) (node (lf 6375596055) (lf 140200551866551) (lf 138554371817644) (lf 3539303))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 11879637129) (lf 647239) (lf 208915598884956)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 8255168603) (lf 3227927)) (node (lf 10330320810210796666888) (lf 12550840493) (lf 128658095751330) (lf 3408201)) (node (lf 35736342732825) (lf 1441187619047669808) (lf 202317522370608) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 102266124582956) (lf 95118293082253) (lf 95118293082253)) (lf 129205167055019) (lf 14295916691) (lf 141304358887615)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 8389369941) (lf 3490077)) (node (lf 972865490711134344) (lf 864793395117523100) (lf 108203214782563297027211302) (lf 3539285)) (node (lf 106113677861009) (lf 1728707) (lf 2056439) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 1695751) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 180324605132808) (lf 17114783959)) (node (node (lf 3288473613) (lf 12080431156) (lf 3288473613) (lf 3288473613)) (lf 7449468967) (lf 990910679573102740) (lf 3285391)) (node (node (lf 47832447000599) (lf 17046683750) (lf 47832447000599) (lf 47832447000599)) (lf 105015642841255) (lf 6376087639) (lf 3424565)) (node (lf 14832345243) (lf 96114251527134608856825886) (lf 1024109) (lf 3539297))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 30239724199971) (lf 7315628109) (lf 8255135803)) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (lf 4362477613) (lf 9076770979996205891734) (lf 3195149)) (node (lf 7896026205551489900678) (lf 11584834533905444192282) (lf 193520355475488) (lf 3277119)) (node (lf 12819112095) (lf 140200551833759) (lf 7449960551) (lf 3285391))) (node (node (node (lf 1677860873) (lf 105563585773596) (lf 1677860873) (lf 1677860873)) (lf 1351817) (lf 1695943) (lf 17249050875)) (node (node (lf 29139004465157) (lf 139650862661696) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 14967087323) (lf 3408153)) (node (lf 10330428900450345582600) (lf 16980074669) (lf 195720318304324) (lf 3539273)) (node (lf 4362346525) (lf 1441187618644951072) (lf 24696946736) (lf 3219847))) (node (node (node (lf 918828892453707908) (lf 11543371820) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055082509) (lf 1744981) (lf 9445881521099733975230)) (node (node (lf 117108257235077) (lf 14362001487) (lf 117108257235077) (lf 117108257235077)) (lf 11363446580124630417428) (lf 8389369885) (lf 3391779)) (node (lf 32437539397651) (lf 1564735) (lf 7449960491) (lf 3473751)) (node (lf 864779649611399312) (lf 630853) (lf 2056403) (lf 10201653272))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021511) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644129827) (lf 5704818693) (lf 1126035161941164210)) (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 1531270608053633044) (lf 141304359002305)) (node (node (lf 117110136283269) (lf 16913129596) (lf 117110136283269) (lf 117110136283269)) (lf 99517749035156) (lf 139103053766869) (lf 3227943)) (node (lf 102815008792731) (lf 35738356211759) (lf 16040943843) (lf 3277149))) (node (node (node (lf 4630618117) (lf 14362001415) (lf 4630618117) (lf 4630618117)) (lf 3557138469) (lf 1679555) (lf 2105561)) (node (node (lf 10805715081) (lf 12214362166) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 65427317907479) (lf 3449251)) (node (lf 84023517546408279781031942) (lf 1107989974220161174) (lf 52232909938719) (lf 3408183)) (node (lf 2214846487) (lf 106115691372719) (lf 8389501005) (lf 3506533))) (node (node (node (lf 73735) (lf 10201194520) (lf 73735) (lf 73735)) (lf 11745419427) (lf 15906513101) (lf 17114816747)) (node (node (lf 15944596496403) (lf 12483084346) (lf 15944596496403) (lf 15944596496403)) (lf 12953460911) (lf 14564384921) (lf 3260687)) (node (lf 31337759301653) (lf 12819325107) (lf 843875) (lf 3440961)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 69826438324327) (lf 3457393))) (node (node (node (lf 684626317392527492) (lf 116558702215196) (lf 684626317392527492) (lf 684626317392527492)) (lf 32438613270563) (lf 5839167571) (lf 14093884496544902529118)) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170915) (lf 1810525) (lf 3195163)) (node (lf 119307817394327) (lf 12953428125) (lf 56631493189671) (lf 3342667)) (node (lf 87045020344130017658339344) (lf 1597507) (lf 1007715) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 12482723847) (lf 1597573) (lf 1597573)) (lf 12013838499) (lf 1630279) (lf 8523800631)) (node (node (lf 1433735) (lf 105565196386356) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 121510330785989) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 14227914836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 139103053717661) (lf 3309867)) (node (lf 18143888236565) (lf 69823350956063) (lf 9224444023324234498218) (lf 3342687))) (node (node (node (lf 78582687194285503361908741) (lf 16912449543) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11611185315) (lf 1925327) (lf 8389615723)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 12618104422856248573974) (lf 3547567)) (node (lf 118208171548823) (lf 35737953558581) (lf 140202699612319) (lf 3522871)) (node (lf 4228112411) (lf 140200686117023) (lf 139104127639725) (lf 3424615))) (node (node (node (lf 1122439) (lf 10201382936) (lf 1122439) (lf 1122439)) (lf 11879637157) (lf 15906611405) (lf 68727732019293)) (node (node (lf 46732801122323) (lf 13087801408) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 6376104027) (lf 3178773)) (node (lf 31338296188949) (lf 12953542829) (lf 6913024035) (lf 3547567)) (node (lf 35736342749209) (lf 35738356162593) (lf 131407344681134) (lf 3359091))) (node (node (node (lf 9887797112474236461060) (lf 139648446742556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102815948431523) (lf 5839151123) (lf 14093884494345342271550)) (node (node (lf 99516339626131) (lf 1597542) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 68725718605909) (lf 3375389)) (node (lf 720660063086346376) (lf 16980025517) (lf 13208400242012121219110) (lf 3424597)) (node (lf 88521223381137) (lf 811075) (lf 811059) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 1597447) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 113263053914246) (lf 2089207)) (node (node (lf 927837191354318982) (lf 13893009460) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 990910679573217428) (lf 3227907)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 93696104703966975552176150) (lf 1135028616763637916) (lf 3211569)) (node (lf 10478164982626875817996) (lf 69823216705567) (lf 7315742765) (lf 3473761))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 1053962173398220994) (lf 8523833435)) (node (node (lf 5570256915) (lf 139650191573046) (lf 5570256915) (lf 5570256915)) (lf 3288719405) (lf 9076798002144061571270) (lf 3227913)) (node (lf 118209782210711) (lf 1405158271937331224) (lf 6376103969) (lf 3440955)) (node (lf 6375858207) (lf 140200551866543) (lf 130307833036972) (lf 3391851))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 1450151) (lf 778319) (lf 1711436586065690716)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 6376087579) (lf 3277079)) (node (lf 10330428900450345598996) (lf 12550840477) (lf 7315677221) (lf 3424585)) (node (lf 2214830105) (lf 1441187619047669792) (lf 202317522370608) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 105564659515436) (lf 112711552868493) (lf 112711552868493)) (lf 1053937981860438178) (lf 14698602707) (lf 141304358756543)) (node (node (lf 99516339658901) (lf 17047249022) (lf 99516339658901) (lf 99516339658901)) (lf 31339638464533) (lf 6241820701) (lf 3522845)) (node (lf 972865490711117960) (lf 1135012671697289372) (lf 1925227) (lf 3359063)) (node (lf 725166411895472272) (lf 1859779) (lf 2023651) (lf 3506559)))) (node (node (node (node (lf 872488965) (lf 1105999) (lf 872488965) (lf 872488965)) (lf 29140078338083) (lf 22012280840) (lf 17114783927)) (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 1761367) (lf 3293443)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 8523604059) (lf 3473717)) (node (lf 14832378013) (lf 96114251527134608588390430) (lf 893005) (lf 3375461))) (node (node (node (lf 13221666949) (lf 102264782405656) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 7315496973) (lf 17114833147)) (node (node (lf 10403111059) (lf 12482895930) (lf 10403111059) (lf 10403111059)) (lf 3288702993) (lf 9076798002144061472918) (lf 3244301)) (node (lf 7896026205551422750854) (lf 11585104751532957909034) (lf 193520355475488) (lf 3326271)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 8523735147) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 10469531676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450121) (lf 1827023) (lf 17249050861)) (node (node (lf 46732801187861) (lf 1695811) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 14832853203) (lf 3424537)) (node (lf 88520954929301) (lf 16980074653) (lf 195720318304292) (lf 3162443)) (node (lf 35736342700049) (lf 12953575601) (lf 1007735) (lf 3375485))) (node (node (node (lf 253969) (lf 13892943916) (lf 253969) (lf 253969)) (lf 59926672416805) (lf 46734814781461) (lf 9445881521099197104318)) (node (node (lf 117110136316053) (lf 14362992726) (lf 117110136316053) (lf 117110136316053)) (lf 1387137825643986964) (lf 68725718556749) (lf 3178789)) (node (lf 50031738724379) (lf 35738356244535) (lf 7181459499) (lf 3490135)) (node (lf 1335331) (lf 696389) (lf 2056371) (lf 10469212167))))) (node (node (node (node (node (lf 1106053) (lf 12080701492) (lf 1106053) (lf 1106053)) (lf 87650737709102135901454371) (lf 116561924366530) (lf 2023543)) (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 12544200348022960848916) (lf 17249067201)) (node (node (lf 6641530511650192507012) (lf 17046683727) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 121510733455517) (lf 3309863)) (node (lf 981886983952629915) (lf 35738356211743) (lf 16846282987) (lf 3211615))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 3020201989) (lf 1794253) (lf 17181884632)) (node (node (lf 11879587985) (lf 13087719478) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 12618104422856248672326) (lf 3482023)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 69825364418591) (lf 3424567)) (node (lf 4228128799) (lf 106115691372703) (lf 8389500973) (lf 3539301))) (node (node (node (lf 188423) (lf 13892780056) (lf 188423) (lf 188423)) (lf 12282290339) (lf 14832738501) (lf 17114816731)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 12953460909) (lf 14564368537) (lf 3293455)) (node (lf 18143619768329) (lf 16845889723) (lf 876643) (lf 3473729)) (node (lf 14966841503) (lf 1581121) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 58827831877675) (lf 6107603027) (lf 14093884496544902529086)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 6241869909) (lf 3244315)) (node (lf 88520954912905) (lf 16980123821) (lf 65428391780423) (lf 3457357)) (node (lf 88521357631641) (lf 565315) (lf 1007699) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (lf 15235063971) (lf 6912925767) (lf 7986798679)) (node (node (lf 1433759) (lf 12080144436) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 121510599237781) (lf 3187075)) (node (node (lf 7822230220957885309060) (lf 138552693194836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 93694038668630720082395158) (lf 1135028616763703500) (lf 3326251)) (node (lf 51129237069845) (lf 34638576148511) (lf 1941613) (lf 3375457))) (node (node (node (lf 9463472261) (lf 16912539772) (lf 9463472261) (lf 9463472261)) (lf 12148056227) (lf 1794243) (lf 8389615707)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 122610110882003) (lf 3383707)) (node (lf 118209782161559) (lf 31339772813337) (lf 140202699579551) (lf 3227961)) (node (lf 6375596059) (lf 105015911309487) (lf 139104127393965) (lf 3457383))) (node (node (node (lf 1237127) (lf 138548666662936) (lf 1237127) (lf 1237127)) (lf 11208532105) (lf 14832738445) (lf 1711436586065690716)) (node (node (lf 15944596496389) (lf 12885549120) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 6241869907) (lf 3195157)) (node (lf 31337759285257) (lf 12953542813) (lf 7181459491) (lf 3342663)) (node (lf 2214846489) (lf 35737953509409) (lf 7449976881) (lf 3391859))) (node (node (node (lf 9887797121270329483268) (lf 98967589650476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167038635) (lf 14430150867) (lf 141304358985951)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 68725718605853) (lf 3391773)) (node (lf 972865490711134356) (lf 16980025501) (lf 13208400238163494748198) (lf 3473749)) (node (lf 106113677893785) (lf 1614019) (lf 679987) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 1105987) (lf 1597603) (lf 1597603)) (lf 15235113123) (lf 4765294601) (lf 2023639)) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 972894631594852500) (lf 3252619)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730989123407757334) (lf 1135028616360984732) (lf 3375413)) (node (lf 10478164980977407000588) (lf 69823216672815) (lf 7315742765) (lf 3490145))) (node (node (node (lf 10000375941) (lf 94568200896536) (lf 10000375941) (lf 10000375941)) (lf 12148056197) (lf 1679437) (lf 8523833403)) (node (node (lf 82814444134824463330082835) (lf 105565599039546) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362477615) (lf 8191327264458147414166) (lf 3326217)) (node (lf 6715326495144419672198) (lf 1531963) (lf 23623090268) (lf 3522875)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 138554371571884) (lf 3441003))) (node (node (node (lf 13745036271621) (lf 100066027552796) (lf 13745036271621) (lf 13745036271621)) (lf 1368201) (lf 909391) (lf 1711436586065690716)) (node (node (lf 46730922074117) (lf 12885737536) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 6107586587) (lf 3326231)) (node (lf 10330428896601853558792) (lf 16980074677) (lf 6644342821) (lf 3457353)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 202317522370608) (lf 3449251))) (node (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 14430134419) (lf 9445881521099734106334)) (node (node (lf 117108525703317) (lf 14227767375) (lf 117108525703317) (lf 117108525703317)) (lf 1387139475112869924) (lf 8389369933) (lf 3440927)) (node (lf 1269787) (lf 1135009372759752860) (lf 7449976939) (lf 3408215)) (node (lf 864779649745649816) (lf 1613893) (lf 2023635) (lf 3539327)))) (node (node (node (node (lf 1409359877) (lf 1695879) (lf 1409359877) (lf 1409359877)) (lf 3020202019) (lf 22012264456) (lf 16577650871)) (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 52232641470535) (lf 3326211)) (node (lf 47832447049751) (lf 105015642742935) (lf 8523604055) (lf 3506485)) (node (lf 8117288054694580748428) (lf 96114251522628260181950494) (lf 892973) (lf 3391845))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 12249124504285601103884) (lf 16980599019)) (node (node (lf 14161207443) (lf 13893058618) (lf 14161207443) (lf 14161207443)) (lf 4362477585) (lf 9076798001593970114710) (lf 3162383)) (node (lf 1253401) (lf 11585104751532957909018) (lf 23623090208) (lf 3350935)) (node (lf 10671579287) (lf 9371810785588751548590) (lf 8523735143) (lf 3375473))) (node (node (node (lf 9731907717) (lf 13087506460) (lf 9731907717) (lf 9731907717)) (lf 96768164659336) (lf 1958095) (lf 17249050845)) (node (node (lf 46732801122309) (lf 1597519) (lf 46732801122309) (lf 46732801122309)) (lf 3959840787) (lf 16846135515) (lf 3473689)) (node (lf 84122774184073) (lf 12953493677) (lf 195719646969892) (lf 3195211)) (node (lf 2214797329) (lf 12953575585) (lf 974947) (lf 3391869))) (node (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (lf 59926403915789) (lf 51132995510293) (lf 9445881518900173848766)) (node (node (lf 99516339626117) (lf 835663) (lf 99516339626117) (lf 99516339626117)) (lf 1387139475112755220) (lf 68725718556701) (lf 3309861)) (node (lf 10404368998033204142098) (lf 35738356244527) (lf 109412288176133265261609002) (lf 3539287)) (node (lf 2617548835) (lf 565253) (lf 1859795) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103c55cc5450ad52ace31e89bf1566244255bc4c709292ad649f82fc956318f44df891115622144559c5f3129d2ac631e81d503c221b41b488da953f0b4438c82f905ee03441128a9e955f17f42f9837b06fa0c8c45a4aad8e960f5a555c9970a8125164a287548ec31d842104aa983a60f524dfc65b137d25c64e68a8a8ed725c43b549bf8be6189c1fe89bf0c7a2aa43d186a70ede2aac1b7886d01a62144262891709ea11942404aab891213d41b7886c95530ff44df863d06da221c48d859f152715142ad49bf8c7a190c464889f05a22a4c4df88510666036446d83fd154e1e8c353871d05fa089453c4aa786ce2a424dfc63d123618f444f8aa7098a245c32188c905a218a4307840f07fa15144df4aa78c7a227c549864311920b44484883311ea18a42f986270d12236c199832d10a222d448d841507fa15145538917081e183c4dfc419137e1d443f687cc954f17ec2f98aa5825e12ea551c53502a92a861fe8562953f221c54ec37110d92a660f08154831302f40c44a9581ba2a32549c63d0c86232444f82d1152a03744368371110e089454982f695232a444434a958c7a190c464889f152a21b41b88a98953715142cf855c95330b4417c8a938e3a1a9c3d18a92952f157c2f58484952b18f432188c9113e0b4417c871f0f321dc45464a93910e0ff4548c59f14dd2a3e1fe89d2951b13d4545c3fd09112a261bd8322950f13143134a8582aa2a0e08883249503076c1ed4a7f825e0c9253ec963110d29ee06c848494f30d9c443416382c6097a3b1c24706451a6e210869b0ec529de151821104ed06260df818894eb1e643704a73928a1b72538c12f064d29be2ad85630a8a08944414a6d808e012418a4a6b8aba17943284a6983c2266c3284a5f8a0a297a533c0d905fd299630785bf0a3e176425387bf14c71fb43ba4a6183e60b2c1f146cd81020e7c346c6c50f761cea071c00501c61a343ec86cc94bf11c424c4a5d83920f5252dc38907a525b64b687308ebb0ea433c468f8d1e1d742104a598b7e147c3354a5785a20bda52ac5450ab9294e3ed869094a30afc2ed4a4f8c5619420fdc9610ca107de0fb808503f5293604f809d07b1292e0ff824094931194254466d81b20be42f784848cd719b42ee866a948f18dc19e4a458bc617a43344a438bca17a4520c55f147f24fc17b4a3d92a60f5a51dc7e30edb1f5c3b64a31858e28c251cc5e90ca528de2df85d0946b27642ed46f38ebe1082354c6a90de528ce30e8324876b0ed41db8094946308b412f4a2f81ee14342378494945b190c324891c9457147c3344a298c320c92513c3b30649289612483af0641288e35189ee94430dec1eb46418c7e190421a4a1f930a1f7250ec3ab075a025250dc4f30a8126b64d687a894330e841924a1784920252509c4c7142528564b58484942703dc0b84a1192d60bf2507c9c707b51bbe3f086ee941b0f6c505c9c705fd28262c784e50cc1281e30e83bb0649281622484470cc1280e31e8660940319241a449ff8c5627f62d3865093f711cc24b49f989fe27de318865293eb1f1c3f249f3848e0bac19349f18752187433c49ef8f2215024f6c7a30f8e1dba4f5c24913bb27741d289e98bf20ca24f3c24705d60c824f2c7990fcd278e4c8853893c30a7c4efc1bb012927761d283208deb1ab437a49db858a02524ecc7c113af1f843cf49d588e21252352c6a50f25274e232848493a3151446b49cf8da21b963ed86e48e231f8438849cd8a8226464c8876a92af255c3cf498193020c124e5c71d13931a9c3d1855e938f24c43a1470b8fb61c2a4e2c2c704bd270e4ab86ee93831abc3d4856a91cb239400c49bf88ca17c24dec82311f202524ddc47301811e863eb87a0917722ec407801893732234344889c936f186431349b58fd60f5a4d9c665136326143c749af8c2e130431349ad8fda1efa4d5c3910cd126a639187ed0db1269e2dd89a58102108436087db0ebd268e219851493430c8c19381c30271267e2fc8304933b1c8c357874107a9266e4a983da933314ec4cbc7490f2f1e643cb49958a76264e3ef89918fc21e424c7c46f097526364a887c0931719944bbc9850f7d1fae4bb87ea8f5b1f5c3d6472d8d5a1cb24c4c4f5130f076c29d49858fda1faa4c1c2e10649260617382e500311c9e3eb872692ff12a44bec7f112f71f5c3bc497988e218124bbc7ed0e811c86356872092eb11bc25a49738e3225c63f086da92df17c432987cd12db1fb43ee496b92be1c7a4b4c0eb08e612524b3c4ff0ca5259635784630e9f1f342f846c98e9e1a8604086a10d91258e11282f68497084412549618e361f8a4afc6a90ee1257616882f892b707844aa495992a60f524abc7e10e8525561ea865312a71d0c4a8c7e10fbd253e2638626929b1fb43d4494b8e8225263f68722928f083c2a949458fae1d124a1c00501021a443ed86c08d2f001434ac6970d2925062ae893f8e3a24f63e387a292770b3c17c474b8d5a1d2a49cc5050a1210d21b9c3a907660dca49bc7e10ed524d600284210d2a1f543b0471b8d4a1c6a499c6310ca124c63f087188e271afc3ec8712925f2304496c3fd090110c621880189257184c08d84aa925308fc2e0856c924f047c2908387095217bc189492589f21502491c4eb0a3614ea490c2bb07a5247e19683311071) (ReplayFast.packedGroup 6 0x1f6c35d46ab8fb21aaa05bc74d016d00b63a6802c8d971f5c36547558fae1d52363c7e10d8d1afe3f086be840f1f8410347338fc21cca3b3c7990ef91d663cc87588d871f1c361443f8f8e10fa3abc7c70f891bee3e387ae8def1f1c3ab45f18fa617c2365c7d10be11b1e3e785f08aff1edc2bf46c38f7215fa35fc7b50afd13663c084d8887f1d9c21f42078df6081a0dbc6f7036d02de36580b681031b1c04046ab8d7e020234ec6c3010100b6355802c800b1a7400246998d32001234fc69f000925563078954953f011c54f49278c26249a494c6111251292e0228a4a944b0ba4512424180920902090c0470241090e02482428b93115c2e4452988aa14a202ec04500b910460258410824b011c0924123808e048a4c1c3b3161d118630c898280cb0134032445988b2118209cc04f027104f6027813c826f013c09b413b809e04ea125c2a30495173622f85cc8a671174299447987e611e2203c3ef080d10261f7840888170fbc205494787ea251a2a9c3f50aa514c622e853088270fc4209441587e210520b3c04d02cd2c662df8b178a8a15b258acaaf0ca52c4e232811b09512c4636a86c58d8a0202529c00514a61b42587c61d0c921a02348c69100092c3602f825e8fdb146434042af8b720aba39bc74d0e6d1cc63f6873093c3029c4f0474f8bda1572373c13306491a563f6874e878305fc00286950dcd0efe1e0808f077d2c2e28c84b49613187c09a8324960f17f433d44df89be136c33d47cd8f9a0be2582c96105fd2c0e0278051106618741954b018b0e19ec12485fd06452bfe007804f000e0134086816c95fb08d412f4afb825e12da574c8bf15d11be610a82130c09079604081e50d7e1f6437c43c5810e02141e244bd8b7e231225bc4b70bee12f2346c62b0ca50e6e1cd868d01011b163dd86c495f3232428f88c295ef11942414a17864a0c8c0958a1695eb09241914af383de144a26ec4dd09b612d21d3c3a7074a0252578c6310679276e16589da8b0f187433e867b08be161c2e649e587720eec04a467f80c602a233ec67f0be619f23b8c77113ca1962577c65315db179c240451788ca12aa287c4330a1d144e28b84270a252bae2f185e115c92ba6407809495cf044428c84b895c309b410c4adf85a20bf2568c46b0a36129a53ec62b0cd1288e14783109303044425546b58faa1ad24aac40f0fbf1064253877994c61d42370c53b0d4b1a943bc416b897612f423a853280671b8401981bb037205ac3d4c8b50c22246a370c1c911b607a443686e1113e0d8c1a5891d1192166c27d86310caa1dd651187de8dc306ec46d81e910da07ac42881b90392015456880d102d622d41978ad482d718643d44167814a00c40b3806480670f1c05281c9106605ac428806503ee00c401980350dc2227c182860305c20b8c0ce836f116a232424c891d06620df448884f30c622552370c16b10a206ec0dc81c900aa0ccc5688ad9122201540b58851078e07dc052883300ca00c401a833303721dd40de86e1122e11bc26084b88dc301540dd816b10a20f1c0fb80a5106601940188035066606e456887750dc222d43d4c25706511c8e4a687dc8dc30ccc0e4811b02b21b6437087ed0f321c8c38f831306fa23241ac8a7c8eeb07242fb86190c2e246c45a8917081e046c0ac86d90fda1dd425584651222067424c416b83ce21b40b3816b037606e40de81c900aa20cc47a806115c2096c56f891b09ea1514488849b092a26041fb860308c617dc237889f083e0c9448b87510eb222d420787ed0f320cb43ba87a90e9212ac2b7830d07a92b9617c8ae392d6120a570c16b037a072402a84e515bf20cc47a8909123610542a087930fae1d5420e841f081e0ff448b89110c2e25d256ec6310ecb13ec32944218eca108256dc99d0e312b6606c8ad495af056453983da95ab056c569c97305f12b4616682cf145222d2567c2cf06292b36286849493bf0c9c19282a913bd2b2e190824f060928ee5598a3b0ca52b261828603092d2b1e02a821b04bd2b162f98322958717a42f6865715831a4c2ae4abf88ca0ff424289ed0ab52ace279848295630cc41be82d707a2252c38c4aaf8bce120a553c2cf05ed2a7e08b811312852a4e16782fa93eb0ccc17f493987fa2a4a3e6c5ef09051e8e328879f931a176a3afc24713411c6608d861306251c4e207856e8dc7166c2ad46dd85821c4c04046af8ca21ab6349855a8d4f07542a046a38c9e1a4e4fa87a28cb7279437046438b361942320c7d70db918fe32d849089431ab43714491956218f44df89110c86232448d85450922227c4d7891706c60db4307840f11b6221c2cf82bb0bb61efc3e286af0d4e1ea43a3856f07ae08e455744918c7a246c5598851121218fc47a89bf122224e432188c90bf612841fb8491092a130448b840f08321d4c351879f153e2a9c2bbc33311b512462f984910c4d128631e88f5121226fc488891b0a8a18fc32188c90c820b445598851156224e421b88f31062241c31485fb0926126426080c3122e183c2bb8225110e0d9c46d833305f21c5c38c86af0d461f3436d87910be20554250853e8aef103c307854505fa1c5c38c871d0d5e1a8c35387a90f9a1d4c3c887a30ad615bc2f8841d0aba0a6c2bb846b00b6108429f875f0a421a4c360c6c101012af64b9815a9577)) (q (ReplayFast.packedGroup 6 0x30c649889ce985f03643ff4c2d8ab630ae4f684808ed7074c241876b02a930a6232847b125d309e2a283fd0abd3096078810511752cc627a81db1661308e172875e9843185431e8604983f07540aa4c1d8ece1ec260dc5b918331a0c33c4c178c0611cc1828c15846e08bc45d4b318a822cc42ed4c138d06189a608c6f70f292fee5fd83da97b32f6433b4c0d89823032607c6030929303657c853a9817228431888b298131b2c3f14c07870e30160e883d4980725ac17c4ad983c20ccc56c4c018576168c5ffc3d717fb176c5fdc7570e8d2fe619983d5138e2dea5fbc94906210aa630b84c112e90a8e15482ab0cf10846151821084eb08a417d4211842209d25fac609081e147c2b5853f0f2e1ec25f9c2cf07120c4a5f8c3fd081e274c3b786f7083119b649889370cd92fbe170832294330ba450c41ad832606640d6806f0d761b025f6c4f503aa034c4b84beb87522c025f4c6fb0e512f9e01e840897cb0b841934be388d611b449a4525895612b423686970a492f8617582ed07dd14963b085250d390b6e16c82db0d21266e4cd865897bf19944bb85d097bb172c33c4bdb949e26342e94bd98b7215aa5ebc93d0fca19425eac60b0a3e19925e9c65117a326342e84bcf89122d6c1fc89a4979b156c2f5848097970cfc058833d067e15e40bf86eb08412eee5dd86529793146425349b3936614da5e3c85506ca21ba3ddc85701fe1eea5dec4f3177a193a5e2c2e106092f0e37b876e93f327e44c981d514352f06279864f083e1d543f1495b89e6256a5dfc9510ca52ef63f1876d09112eee3f1876d09012ee62348484834b06940d9853a83470e041ea81a3067d2ede2a3855a871f0b5c08b838e976b17ac2b74bb384720c8a5d8c7610a921a5a5d7c7fd10ba26925b6c6f3072e2db44d2470b8e161b025d6c3910ccd2eae372817e975320c447989a4974f07741ed4a33875228ca5d2c36106be214a5d1c1ab067d2e862d0864e973f0b9c3dd4b9d87d60f9c2404b9b94da20225ccc4570ba12e5e53184aa871f0e3c1894b958b3a16442ac84210d3e11a406484849727241400b800d002a00621ccc1e107a90e5e1cc83970d812e4607680ff11752e3e0ec8540971b076c1ea4b8b808e01140ac4b8986c62e1e1b7885a970b0db41b7885297071e5c29f4b8187e60fd43024b7f88aa14fa5bec3eb07ce12120e6c1cd07020f525bdc0d912b92de6232846916ef294c0924b598c6e06cc5ac4b7588ae11543324b7387d60fb434a4b718c6e148c5ac4b6f8c6e0e4c5b6c5c30ccd2dae36587f0969f03645a74b698b3a1d825b3c3830cd12d961c18b2a9647075427a8b2296c72cc42ec4b618b3e22125afc5bf0c1219925aec5910a8e15725adc46709ce120a5acc3950cd12d5e4bb85d296ab16e433c4b538d1e1ae25a8c871153622c2500c8d114012d3e4ae8383168d229e00688a6969b185430c88b49697011c02281569693283c4ae4b47938e0f52599cb3309752d161c5838d0d392d0e20d855f1683275c3a949c993921dba59fc7a70abd2cf631b838314552cee2c085cc96730c8c19381c3166f02e409c4b358952298c36c4b33826a14cc25a4b2396461762598c7970f912cbe06984f509052cb631b8a2a965718dc58f4b298cca25f425342a185421732593c4e709e21082592c63707060f4c3f5c7eb163d2c8e3e48b218f2e1502515c60b14552c7e30485bf0ccd1f1e08d84650e2e1c7c5318a7512be1f1a58ec7550f852a8e2a2856e8f8f1f1c551848296371d543f848cd801a2332589c51d0a462692474c00d11d12c3e344868311b5280600b8015001a1ee24e7c0d905f125162cf8aa091eb251420f48f18dee1b7a476c0050e1a09aa474c015002e1d32472c0b111c305fc4e7812291bf163c2ed48cd802e005445d48a7802e00543c546c986f6146433d441188a61b2420848918576176a43cc6171225217e3068310908713ec0ed8192903306fc05e813c902b17ec24a478d856e164c4d2473f8d421e321f2c3e50e7e250a401c2e904da08b412382190bea0c9c191812b075e025403182c904bd1ffe16787d505f224c439247e185d20ecc50047db85a60b5434b450180be02a2277c6590ca213bc280862d0ec11f662fd84968faf05d40b684c302791f5616783128fa70b3c18847d187de12623e7c6970b4a1d823e3c6131625006641780188f8b1fec3e247bb90161eea3dcc8130f711ede40387b68f6b208c47247af904e1ed23ccc82b0f5d1e2e3ff87988f0320cc3c5474d90061e0221ac81f08691cfe40e874c8087010c39f43f180a60fc21f2c81707c9092e028824a8827116c209441588b610523bec81f0ef9104622983e9082110d640c8434802f005c21a400d801a10d200ac0150869006647880188f8b210c00c47bb914e00623dcc8cd00311ede44880188f6b23a400c47af91da00623ccc85f00311e2e47a80188f0321e400c477d91c200623a6c8df00311cfe40a8018885f10bc00c43f187e200621f2c3e500310fce1f98018884b109400c43ef87de00621fac3f500311a7e39f869e8e7b1cfc39e470f8e7e1c3a384c73f0e111c0639f87008dd71cfc37546d78e7e1b5a35bc73f0d6d02063c58080800b1e2c00246998f761a62397c7d50e5d1c163ea87048da71f5436946f38fb61bca348c7db0d211b3e3ed86ce8d77) (ReplayFast.packedGroup 6 0x7ac0f981ef012a21644ee84fb047215043c78791129a25442b785e50ca530d662588c3081e183c30c827d118e31b42638625118213cc61f841d00aa05b40618c350a322be41d48b07960e0c9261fc27d118e23042798465187e1d4a636c40f04fa231c4db81730d0e015446485bf0c56107458d8bd49897131430c88bf101e26dc343841517e92c8e60e84ac94cb12ec25a81c5017204da336cc4b073112f639587270ece1fc433643d9932e14fa13ec4bd0c420f6425e8683119209f445b880f118a10545328b2311420e24196888b18da0db44394c6d8b7e0aec2cf85d90f7e1f044c289d70cd624e428c82a911812c8e13e88b7097a1a0c1ec88c514ca203c20a8625119216fc45f8bf5025e20f40f0833311160db4439836f057621642ec8b230f9223043cb82a918c7146429f4bf5896e12ec0b58603038e2c22532c8c90c12318c1e588c90c1216fc4618c63081e2fd41e485eb14c91ae6191832706f604444bf866a80db1aac35c806c87b312f431283d8932326442404c5788ca129a5b4c4190ad625343a84b638b222da21ecc3d911891ca62ac85da8c6b167462b43d9897a1a0c464827d116e0f641c5837b0e52228431088bf101e203445c88bd0b7e182420a86350a322be415484b7096a230409a8603064608e4124809518d615141fe8097162615b42c887ab13ae2eda31ac6090b7e0e2c1c6880d117222f463686650c6618d45b18c6b13492d8e0f182bf16c531b63fa87f30f2e1d5c29f83cd0bb10f6625e868304fa22dc464880f101a22e445e88c5082a16fc304854518c60f6415f82b718d631b43fa87f30f2e1bec3ab856d0ba208e42c88c6716260fdc1fe853711821394637c46f092531b62df8b1f0cd618cc5894c6b8a8a16741fd8a3713b2156a1ecc5bf0bb21efc3e587c1130a1d2c49b8b1f0cd60f642f385190a6a0aa44974c5787f6156a526c51f162610441fd84188e5312f434188c9118a16fc13e88b707121834310880f082a318c526872918ae0aa441e851903c219ac634c9b10a7d29362df860d0f661eb439687f1163e19ac2f485190626044425b4729918215142df83890c1a203445c88bd125215b411c83fd18ce2c7c33585e90bce18cc28c84b702220c4c3928729129224dc37b8741125e107c2788a4d1625319e3f787f50fe6275c3ac87570abe107c2ec8c6584360154158825e98c723242df88c315f2296420787f50fe61d9c37d84a718bb17ac2b54c57897a1a0c464860d08de263c1548111025a1464299866b0a0a1fdc24a872d01fa315a62cc0fb092e00d40b84c438a0a12525fdc6350cc919b625485e7145512f65fd8627118a12f441e894f098a230446183fd081e119420c89550ea6310c62c44bd84fa22dc25e82bb10e619b41b6888a8cdb09f445b81e117f6189c46284bd057621cc15b82bf101a22f4199866d11821304461837118ba183c207885901a2317c290851f18b21b342728c6195560f5262fc53f0f1e1e6c5318721094e17bc17c4c5997f6146428f8c588cdb09f445b833303c212f415d887307fa19b43c8854109ea0dc442c4c5d859e09f445b81e102360dc442c8c5b81a22b4e56981548f8f0b3c06c87c7139d315e3ea888a97f7185c46188c50c2a232413e88b70c3222841c48a590fe61d5c3fa879715f217cc25e82bb10e628dc2c7866106e213944c38858897b09f445b88c5097a185430c86171192228446185bf071217644bb8a58897b12f4445827d116e2fec41e81e118ae17643e487970a7e150428c84e518b2198c57c89af11822c8c1b7885898b3232424886770cf619842c08c3298af09f445b8bfb107a078446285b90b7e232424886770cf214641bd853f18ab2ab43cd4bfb918a1514313894f098a230446183fd0c1e103c2328c530fbe29942dc851915f2124433b44bd84fa22dc25e883d118a31545fd85bf0b1e23242ed86150f82253c4eb8939118131562ec87bf0f9625343a58c550c2a186446488a1065a296a62ac8c50c4e131446185450c1e103c2b54bfb918a16e42df88c90922185433b86790cc2189c0e384db098a14c225ec27d116e07841998bfb07b61d243cb854109ca31542c78661092212f42ec4c5584fa22dc0f083330bb62fee13e8bfb116d314e5ec85d896c72d8c29f4c518cee19e428c837b0a7e265c1ec4c4f8a3219da626c1db01ba0f6c625c9c705f131262cf85d2988f24dc2414c378cee19e41d6853097b326b42b5427d918a2f6441e836910b207541b1888b01a20d9c4398c3704fa18f4623427d9186183c4648af90b7e14fc3c7879b0f2a261439087570cca28dc2ec85e904fa0bf2623cc371186183c5ec883d06d221641b1888b01a20d9c43986890c2a08942cf8545081e15743ce87a7129a1c842b582ff0b720cbc3ae88a0988b0eac2e64c4389ca30fe49b892e97b330dc4618c3f098e230423286230d1223142a283fd0c1e103c20c89550ea2146457c894d0c7a2f62620c5b90ced30fe61b88c30d12189c303861511922be446285450b7e103c61ec56b0f621eb43b387f1094e30ee2f38bd4986f1a2430b8c37150e20f261bc689135e30dc4604c3992d62a2a61bc3fd118a151461b836311160da41b3885910e613d411289c91515043e27a89708217042c004810e986f03641b1888a986b119424184a7126e1dda619c2ad0b99))) (q (q (ReplayFast.packedGroup 6 0x32ee0e489dd1182262c4db89af0c32253c13e88c707be0d9442c84fb13262c1c0fa808719621d7433d8cb98a6210cc2e64cb78866186409c801305da25e62a989789963191432385310b9a19f2583c1b9037a2c1a3cfc79f0cb1277613e88c70b3627741fe8cb1098a20f406c892f0bce2ef2658c27d118e230c232892f87fa166c23d84f3125e1dbc3b6893d0fc6156c2f2864e995f0ff4656c40f08312b8e06c8ae30fd21f8c390876d0f992b8e06c8a390ca6273c2f38ae2994b09f446384f309112d4e259832493bb1864313898b9316329445b498b84fa231c6578cb109d2277441e898b101a22e445e8b530e861d143a389510eaa1d5c2c98cad196e148465c89a5118a016c6484cb9918a17042ec4cb796a61d243cb89dd107a078429f4cad96a61d243cb874312a209f44638caf09d2277441e81e11962262c40688b9117a0afc65985210a7d2d4e13e88c7195e13ec42c89dd107a07845a9898b060e203445e83db05760afc4398cad06d62314445860f081e317a657c9dd107a078413e88c719622d4c4c58307101a22e445e8caf0ca619642ee85e70c5e32dc3c7879b14c61d2c1ed82bf0f1a32b408c84a8996f277441e8cb583c21502657c9dd107a07845a987e90fce1d2c3cb83db057e32ba658c98b093a277441e827d118e13dc2d08cb50fce1e5c29b854115f207846584cb584fa19644634cb18d0e22da2c9c593196132ce15b878d134a32c63168650995b0f5465683da994b262c462860f093a09f4463868711922be431585bf194a1992657cb531316277441e8307101a22f40f083d507b614ec656c2b718f532ae2e185bd1349303623289a789e628ea4cac9950ca5264e13e88c7119218ac60689930ca51e56290851b0f2a150427b8cab0bb6174415b89a69957183c3df87cb129a1d2c2b58cab07a91e56307878f0f361e544a6874b0eae15ac1ea8a511957170463d4c5f8a7e317c3c7879314c61d5425681430839321613e8c85118d2d4e13e88c716a622dc34388c90c56262c46285bf17aa32963f987570b3628da5c8c5a310e52d4e4c589dd107a186413e88c7078e0ccc44582e1194a2d4c1938325048e0924128837b178a030c6128b91118221641ba84ff03a62bdc3b9876d0e961bd43f183d70332194c32c82b100ce18a42c786050516162c13b4b5393ba20f4199888b04fa231c1e3898b117222f40888cab048e23143078251178a030c6128b910172230442c8375021213fc0e9827900362bdc3b487730eda298c25086f50fc629240a981930332194c32c84d516a532ae4ee883d131612741708619101e268419180b906f62f1410d823310e623142a2827d118e169c15d81e10aba32a64ab83d6994b277441e833311163294231827d118e0f1c4c5849d13ba20f430c880f117222f408880bf182a308c45d8bc51952006c06180ff118211e442c8375099613fc0e9827909061dcc3b684a10dea1f8c0a981990ca619645a9c099087a01bc3168b52994b277441e833311160b8430c8327048e32a4460832506f6118c13e88c703c213cc6528540995311cc6128c15178932960f0879b0f221d2c49b83d7165e0aec64fc85906d621ca4c5c98b194a23025e1cbc3083d2f062cd83fd177a053c5e0498b84fa231c4618c9f116e1a1c464862b0c32203c26088c5082a166c2df860912ea28dc28c898a988f311c3c84ca78b361e8a652c8c3193e22dc13e88c709e61a1c464862b0ca61f8c3d0859b194724e44624ca187f2106264fc9dd107a186431281e1193b231413e88c7101e10542cd8545193623044ba846f0a3214fc3c889d712a2156c32c83f709ca124a64dc59b1272286c3cb87a49933166c50f8a4e992f166c64187238e46293a4eec62513b9325620785c118a5324e05581209923103c20e4c4b8f2e14da4eec61913ba312c13e880f0d161054647c12f154a12dc30186750649312e0978c4a93bb27744624c798c9e30fe4c9853693bb230c13e88c713ba18a42f285e70c5618b4317840f18f2230461f8c8d87fa1062645c6a5094d31e620788c90c1e186413e88c7117e203c40688b9117a321c63c84e509ee13ec210885901ee126c1fb895516d2146429085b90b821a04350809713c931e663c8658990f09f42cd88c693bb183c13e88c713ba103c45b8c8b191a230464486530fc61f9c3aa8797083215041fb81db190e125a646c4f308ca3232645c40f0c1e09f44638463191a13cc64588c0991b194c63cc7dd0fc61f9c53187550f2e12ac20e85410222015463c4c8b89ca09f446384fb10b203dc24d83f708c6180c3078619117e203c4ee840f08321a2c3a88a6309560444509832502de02944f24c8989ca13ec24a8c8781ee216255cc6090b7e2ae2642c59b04fa231c52787dd129a2314641c60b0b7e2aea640c51912e931fe24a84e50ca531f6349865898f7147c29086cc98f307240b949dd8d0e277446486090b7e044409788c315f2103c5ea897d095931d610d83f71592030c07880fd020a040c41e88bb10b207f42ac81d304fa231c45c88bd09f631d263bca4f0712256263ac02b1336196415f82b70fd22a7c25081548dfb266c32c82bf056e1fa4115874b0dfa301c3554c7386620cb441e888b098e31c607e8ac898db0fdc2ad4c3589e619624eecc4b1186183c13e88c7117e203c2078c350392) (ReplayFast.packedGroup 6 0x1d1c3ab8c870bb5327e3568b1d83c20f6a497c27d118e2c7445b892f0282228440688b9117a334a58ec92f101e230c64388c5081e107458e85da901f1ab409f8141101e33c464f4ca38c821e4c29f4b35990e328a497c92f16691a4e3498a4e99eb254449b84f3162933ce35680d306c2216259ac8c1101e0504356813f166a22dc67886ad11860504450811b0c2609f44638c87118a103c64887510eb61d4c53184a112a212b40ac85350cb133c64d78687082a31ca59ac6ad03c22cd44618c9d8982327259ac6ad04fa231c0f08b350282228440688b9117a046c0ac86db0c8225443a2879307aa0e1415f853f19de146c3c64cef8ca219642c9862f09ee2692676c22105ed33ae643865899d30afc3c6c5a10f192cd66748b3511861304460814111421ab408b81cf02b219043c9827d1436231a674c6ad039e2cd44618c9d8c2e327259ac141114233a42f786130d5a045c0e78521166a0562674c14111421ab408b8ce70db2073c0ac4ce78282228430986ad022e25245318719036a2314672c40f0959338e53184ac93270be44c9865299b725244a683150ade044420684ba998b184408d840f198a12ac2f785eb062a2fa65f4856e998b18443bf877b0e5a1bec18a85ed0add3306279853a991317bc2554c858cd226c429d4c7388de130430b82a9131e29940e28495182b136c2994b578c22046c207851695f3176c58e841e93f72c7c2df8b56931703dc24d46ad907a262c46285450282228464386ad1186321420788c919c20fdc1fe88c1098e32fc45b832d18e6222c07e89fb18291ab6262827d118e203c20a86ad11820aa466085190cb21e7c66287e711921e5c65f853d079e22da4c5c83d0282228413e88c7101e203445c88bd15f2322430a898b1116336c34388b7180e24bc46084c7190e231420a8cc90c22338c4618cc1131e0aa432c81110a321f743f389490f2e1f541e6853c99c70adc15f869d0d6a15142078ce107f60ffc02e841d0ea21d4c531895115a232ca670c55b16832d0420c4c5f8c5e2b4462f865299b718544a78c9f918224be13e88c70d5b166c1fe84f3125e19642f586ac98eb1bdc657498b9912185463a88b7197e321c34388c1131623144f6893898eb09f44638c750282228440688b9117a301c64f8cdb07b60afc64386510cb218bc66ec4f71965336e0a088a104fa231c40688b9117a0f34669cc87199131d664486150fc61db43d0898b190e05044508625118a151449c855b0aba31d44604c9f87a60f5415d81db193d322613e88c71192305e6438a4f0fca1d5c6444af9907a1d0c4a88cd315f2305c4454c89918a321c51b498b9316189a60bc27d118e321c32c84f31182131c07e8c171911334e0a088a10c22231257cc14111420b3c3a487970e8625444988741129220f413e88c7101a22e445e8cd30fa60c540d8811119b62be445b838505ee0be4055859319ba13cc50d86530cb2078c31785a113493376013827d118e203445c88bd0442166c34b84ef01c52be63a487970e86254413e88c70d0e23243158af919ba230466f876510b1337e0f780f702dd33763a1895109e6194a57cc27d118e13142638af9118213cc29b4cd38e86334c66d498b84fa231c26284c71186262c4604cdb9262050445082cf05f2030c4eb827d118e23142a2859b0ab624e41fb88c1098e253c2fb849699a71d0c13e88c719a622dc34388c919b3254466ac59b149d334e0a088a1059e1d0c4a8893104fa231c40688b9117a0bdc17c802703fe334c1c2838719aa335e274862f0ca533563a189510b261d1c3ab859b0cb213dc52889a499a71d0c4a8874112920504450827d118e203445c88bd062602ac34b869f0b263334317842119a313dc667c5a10cb133363298651087613a43b04ccb8c561c9439389510fe2194c29a8a7c9993176c3cf87a30f9613a427b862d0e96330a663c93709013316315864f131b263451b4cc387a60f6c603838503c62692660c4f3118211bc6444cbf8c2a1a1c4a74cbd838a04f265dc615194b1a1c3134c8b839205b262fc9510eed30a66458536984b148428d89a493eb27b4652498b89e630a20a0c1411116231413e88c70b36262c46089390f421f8c3d2895f0f3a298c1fe861905c232940618bc504a230541938651022204cc2ee85e71186103c255498b93160504445861905c209f446389dd135e20f44618c85119227d45e2825104660c8c439837b18020ea445b4c0183c230024fac80f184a03c461149dd8c32253a4c9c0c309ca12523cac9f505ee03543ed42ab8d821a7434887db018e0be20a0c141116e09f446389dd1182262c30c8307101a22e445e89af129e230c41e833303c20aac15f88c50b361514307840f0f2a317a155c1e104fa231c1ed87470eae05262cd85da82832774460898b0c3209f446389b7129e20f4155814110e60d9442c84fb03aa264c1d482c707c5050615589dd1182262c4d788c30c32253c41e827d118e32ec46483a907c60ac42d185db0f461efc3e587c90bd2177431485e714c61c843cb867b0a3214fc254814902820be2155ccbb11920ea41554cbb93ba23044c589af190a230a65bc67d0c8e14c2155c61913162c1c65d89dd118226bc179827d117e203c1bb81f1012a32dc2fe8647064614c4155867c996f26bc30c894f0cf60a8c2988cb70651)) (q (ReplayFast.packedGroup 6 0x7c6b98d6f8c6235ba693c763184631b633a89749593189434386831aea349c6bc88d70b3615142a7885b06aa007c3188bc10ca2234c3f181030f4231b45644d7b83c2286c67a87909af3166c198854f10ae0cc41aa836b181633fc6534d7785ce03b4182454f83aa153a693c233043635dc69388d69aef0cc467f88b10b3628d46904d7591660cc446c4d27843634843d087e30b36357432c863109f6007c693885a9ae734ec46c8c3b1ae307841eb859f17f935be2cd8d5d1a6e1e8a6b6c7b9170200643a686291ad70aec6534d6984920ee41914d678abe030c10d83049acb166c691cd231271358e30785e50bce15bc60e84aa9ac3183c2cd85450ade1eac3d889510ece19442f384aa9abf1d5402a8c909abb166c5eb8d209ab719241d982e913060c8c1928249096217345dac5850c091d7e175875e8ec70bac3b141bf976a12aa05ec0bd037d349669288969ab3226c19988d693f718242df859b13f6174c1bd87bf064625346abc239162d171e304838b0b8e199a3b8c4f305ea1dc2623c1db09ea311a6aac1db106927ee315859b13f5354e318801e9aa308bc11b87809a9f10cc2884d4d89ea2e225edc59b17b5352e05c8c3d08c1352606984ff0ee31dc424147eb8fd60f5a5b5c637167a0b5c5b54d4789ea35161b788569a87308c00c4d418796265269fc4fb106934f646a82bb11011ae623286b89a7730ec15d8b0f11b130ee4428683110d1ae6307851f187616fc11c86b89a73234c15d887e9a6f235c15d88828d27166c3498d20987716fc3058b1718761eb408887f1064a0dec52c4d3585d60bb43dc4d3399f20bf2698c89f065e22d2697cb4d065e227a696c8d30d12243a67fc33119fd34ae46d8331116934a6456832f112d349e1aa8d009a4b0ccc4694d2389e631f2690c59b14a90e5e30683970d82148c3344d1f86122c7a623cc470a75347648f883a9a23166c3158d109633182458c45778aee227a68dc6371909346627a8c849a2f0ccc46c4d1591aa0ccc44c478d85da1e32689c8af065e2262688c64f1a131824684478d874e1e32687c89506662342680cd011a06228a680c3331a0134363db83330f711e363c680949a17117c22e8676837b025450e83e3037a19ea0fac1f507c534262df87dd1a0f253458b4c3b8a3e16fc58b87b10f5a1d9c3f88c3b0951341646c88d70b361c8e2df8723162d340e446832f107d1e3609883248cab0afc0c9865502fa1e32680c91f111133fe15d88708f0f0fac1f384868137115434886970f0e14a41c1833d07ae0a3404d869c99fb078c1e6833d04020a344a141bf837e04e267dc0d500b2056a018c16f006205ca67cc71f0e36257c3f18b1487e30bac1f84cf381ba03444244cef89f626523b2c62b0ec933ae19983d4987b1a0c1d98374914f218c45349e9932214da190c9e906412ca6207860b0a3e30f42f285eb1651339e557864e993f121464ec5eb0ab5321e2ac8b9508ce121263fc4e50a81311611c825e9763151c5d84c1785960b141d3809502560ca25a3c12f0c3e130c4c74b3581860bf2561c5e90ca127d6275851d0a6d24be28d8536837305d40dc817091730a4c147856c901f088411487db0d22032c17c480d85ee17b42af41f184421a5a0f4c1f103d20252356c09f0bb5137e26d84df188a19da13ec09d0a7d05062078ce0803f09f40a088a10d5a007c197888b066222dc1b08859101a1e44353427d82822284356801f065e222c19888b706c2216413e84fb118d20360a088a10d5a007c197888b066222dc1b08859190e09f446386fd92a21aee27d86588a9f13ec1cdc7750cb10b660a18147168e0be200fc27d118e305c464801f116e0e6c16c888b190e23142a788c119e62cd41fe89f48a9f050445086110d0e1ab413e88c7135e230c08d840f0f46176c2f38b970f7d0b6600f88b70d0e24bc3568141114209f4463880d117222f4167854f118226bc4618c87118a016c02c8cc5047e08f42ed82d919de339c3df454f8282228416786ad139e1c7449e8b348737007c45b854f118a15140a088a10c22321c158892f00aa1ab408d8cc5081e08e412f821b0aba1e745318c890735153e40788c287372524497809f0d5a0504450880d117a339c38c829107350b660a088a1059e1ab440688b9117a1f743f48ce70e420aaa00fcc9f125e1ab40a088a104fa231c40688bd03c2007c16782d911160aec439836b10b2321c27d8ac300b21bf200fc8bd1172203413e88c70282228464f892f013e1ab40f080e5003e153c1c2838719ba1b043f487e70d761c8437a879705f2222c15d887306d6216427d819900b22494037454f84fa231c35681e1028222841ea87190e86230c67a8c9d11810396392894912a21d0466e83d4803f24bc35681e1193e027c0a088a1101a22f463f87dd0fd21f9c3a587210f2e301c1ea83850d421b0434e87050a821b3c356892f0286007c0618141114209f4463880d117222f427284f309f613a427b88c1084218b466988c30c260c542a7846d01ca1a442b2c1ff05ed153e3098a630d2a24ac2b2854f0485334e23784c1092931fe356892f0286030c13e88c7013e0504450880d117222f466988c119ba1c6418988c30bba11bc2608c7e99bb0e1c67584e919b933de31685990ca133ae32986590c5e1e32669c27d118e13cc6754c9f993e) (q (ReplayFast.packedGroup 6 0x241448c88b3143a151419782d7012e0b2c44e836110d62fb448789af122a103c08d892b00aa0c6409d82390602097a18cc61117d20c62495c1d50236103c3088c910ea21d6c4a48a63129a128418c892b095a24a40a9823d08da1484067894286031854117823706060c0400c89bb030e10cc3238978945b18f430a836906ce0d8c516832f113621542a28611189e05140a780d3112e26bc689840f17b332443a88a63129a2f62627c32f10de167c0ea889b0c2215144498805111e18f430a8c4f1272225c4d78d13081e15d43d8856b0b7219dc2988427086614142da86608aeb046c207859f0c2229d43ac876702a6106449584ad00b20fec28c8a550cee087c2e6857517c5313e3088545065e18543ce87a514c625344af8a8d112e26bc689840f02362f662b584ad156b16e46274a2d911222c442b887105a203440fac59f044a2ad452a41e981a62fc20decac90eba30740de81e906d207d20f4cac9183a22cc197889d06c207d20deccb10cc606f43148491145a1914323882d120623bc48c88b3003e17345c985450c220b5c33e84370a3207a448a840f02362c8c25685bb0b821dfc3bd8a630e6e1bdc37d878f0ade0c2429881a1083a016c0a889a50a72134419f41e9920a18540f48626837b185465886271a1619ec33c85190b72173421484330b0206f448c88b30a8a2c8c48a81e9898214bc487809517da0b2c43581e907c52c8e308840f02362c8c2b541bd8c2a342c330836906ce0d8c28889af0a62344c04281bd0562367c19788b110e215143078bd89b3f226c444886f0a8a18445ecc40f0b3e2f642ea4cb1901620bc1978363100d1d7630a83a90eba013c02883288ebb0ea430a86271b3e161c22e875d03d232c41f14d9f8752023c4f58d690bfa0bb433d84b30271367617681388ebb0ea40fa858708ba1d720fac087011e0b140fa475d8752161c3ae8cb18596095404a81c506411d761d485870c2a189c1f18b07012a028c3ae85fd16a632c23aec61507520f8c58385870c4e1d742e68429086616042c48531098212cc2888461064a0ca433082e904a20a2c1bb4d9b881e226a6ccc6570fc61db43d08bcc9b2f089417e4d9580a610526c9c86706ca220263ec3fd0eda1e8463e8c9e9abf17743284c7d85ea2a8260ecac9109a30744278c7d107e18f42a286151abe163c2cf8661106e13941b68371107220d40ed85410f1e1e6c3c8894d0e9624dc54a8849135e212c307840f0ad616e42e78a210cf1357e41f863d0a8a185442387fb1b1e24e442489af1096183c2078d910b7219e433b81c70a3214c421384330a0a116433085b506da0dc41428289123e20d40fb883b03b6279429f80a91abe1e4a6c8cbd90ba1363e3d287a10f2e36363e185db0ba20f3c2dc8c4f0a7d31f64268c7d0c7a151430a836306d20d9c1a88839106a20dc00f822505a229543ce87a7129a1c8417e80c319e626bc425860f081e33842b583f70b72297c6c5c6790cee071c2984c7d8b3e0d9c41b4c1d959218542cd884d0a8a348c42489af1096183c2078c650ca218a42f38631003e31f433d86790a3216e42538c1d0ad531f61d983a3107620fc6c5891e98cb166c2a287dd0fc61f944a687550f421d5c2b7841d1a42176c11c8c6498db31f449c4ac98d061a1c564884f107e31b46c5c59b073620d41b58355106e007c6c4c2bb0c62329a6c3c5190a7936162398d810c060c126c0c22f046e0fca1cdc4fb03b60e6a636cac90d0e20fc341884f18da21246bfc59b1a4d2bbe49b895115dd349e279879f0cb20f3c3f38797143531b65648687107e247c41d8d270d06213c3fd86150c4a10542cd8d7b09f620d407781010f8a0bac123876318da26826bdc79f0cb20f3c3ba4d279af61854341884f1a4e11cc3128d4a9afb086c6ae4d7b8d06213c30a80091a4d35de2858507001935b66a986509a4f1fec312884d0b3615146b9860308de212c4d0860f081e08e4670856f07ee1eac24d895109ca1962564c6870d0618543128ac91a0235642a28c011a2e35942cd8d251a4e00246b681011ae6180c2378d151342183c20782390ade35843d8814b0eb232426b9c497092a0fdc2728c7d0ab535b66b6854f10a9349e56486870d06345c6ac8d651a4a166c60084151a02189430a8d2705da11cc6a580b901de0c941d98d6d003e22343188d7e9adb0ccc2a7885a9a97125c24a84470811349e34186871592345c60084151ab2340430a8d0d05d6091c3b189a10cea0aa46b28d249a2f345c44e4c01801e001c0088d0c9593185456482e1180230f60278051064d30066be8bc50c4a1a1c34186150cc610546008c3d121e2fb44358d7706d603fc00c8d7306f61d8a61ec0f1020a349c00c4c01882a2f1406182e10d0e1a0c30a8d811a96166c6008375187a19243b18b81020a153c42d8d7b10c930063438bc50b36352c17086830c2a0d5408180ff003e35b431882470ec6308c328837b0cea1f743f184b50e621e842ff821904c20cf42f6855b07fa21fc60088d29b030d4c1b5801f0c62166c6c08d838a9e21a26c0c59b0d0e153c42d8d7f83c22e662cd86510fc61e842a2855b07f60f9c49c87e50eae2e643f3879714a22f4c2a7853f0b76170443287fd0a32309415488669a972f143438d771a9535f617086870d061854331821b04a208cc191837b0766) (ReplayFast.packedGroup 6 0x2d4c1bd8095163e19ac04b85e70c662c4c15b8b2f0bb1344e44d85bf055a34144038805111e224c33187b1129a1d643cb87bf146e17642cd85910b3a2274633889707fa2fb420f885500b605441b4853f111a0adc58943af85d209241d783229a0b2264594889a965f1f0449b8b2f06ba32c2680c493092a00f405c83f497872f0c2404a9b844a2a6a633c61908de130420a82a916662f0621384db0aeb334c5f38492855b04fc56482ad1652344c5e0832f101633c469486c317da15d41b4885697830ab45948d13027e2b244038cf11a521b0c5f6857513c70da442a492b8a8a1fcc63386fb1aad1b0e3158bc08aeb0dcc44e432980be2b2469586c30aea2ca44f189af065224ac5f68d7506de3402594c5bf165133fe0698a8c8d872b2402f8d2b19fe228c3618d750b36341400f83910c5619443ee89851a2d341602f8d2b1aea18ac451860d15920d4c43a89ff0fba26142ba8d1f1a09347650f8b2a8d87017c5648cff1a560db443a8d43056a0af41ab8b89003e228c1c8863703aa183446788111196167c68e89250a7e2c4c2de82670a8e199c36187f29a3b1e3c4c28d1c9a87017c5648cff1a56167c2ed87bf130a342c68ec8a30722345e595857499ff34ac198868b06da33fc438859f037a343e1c18d0b86ae007a680c8570662216a3afc0130ebd32c642d833310a9319623b8133097d313e0f18540985b1a9425647138a8a1c4a60ec59319992f661fd83ff12692f262a283fd16ae0b2c2af4b9991a2211c19888aa96ab147c51585e7094d274e20783fd0a8a274c2b74b53864e070c19149d38f561ec449b876713a6051428b4b5198021fea59bcd0f108d2b266808d1d107d0dce1b9884e943b18ac3324823926e2a321b9c32f1165017e09d805f0c2a2b243138c1d06e613044958a1d003e18c45e088d31046243469281e1082a2e64653836b1a7128766ad83b305d22d4a495c59b065213cc5e083fd0bca179c616475d8c920ecc33c437380be04ec30a8ac90b3630743ae8d591a2a1514307840f18ca364432885b90c52179c33b837317911d7602f813b15921d742cd864b183a24ac4f18d790a9e235c42d860f081e31942bf492b8c2a166c170892b178a086c128823306460ecc6b7801e92570b8430a8a1d020603c408283bb166e0c9c123854f0f151d7656486150992189a2f8cd7d178915fe1aa8d6c8aeb235c19888b08277017c5648c1d0eba04ea156c89b065e22c2103c2d70a8a184411e8265043e15bc10387aa83d312ac3b385f0829b16ec133857e8277166c2a7813b10ae21a419786111a462154432834b135e007c4338631081e3194328413b8b360d841a78365003e18c45e086511a521f8c4d787a11a2604ec44d860f081e319209dc32f10e208945a8405f8c2a2b243138c1d027624ac02f8d01029a278c0f488a311ae103c30785450c7a13245ec8cb116aa19ec33b85b9055a15ac3d587b113ae235c4678811119618f41b68b8910ea07542ba4b558a3214c459181c716a907a60a689e30c7a185419888b11a8a1514307840f03d222b462785b90cf219dc0e385311963109c21985050cc20db42da4c4f98a60db467f4bd9881e183c0a2814f17b1278e46a8331115d053630a8627098204e428c8329029a351c1988d4c829b05340a7815113c62a2a0a6c3fd12e2107c0a687550f2614e24b8c3fd17862a2a194c8ad0662234a09cc63d0cf619dc156897080bf18f456486150c4e307402f832905c204e46b484c1189e19dc4b8c5cd085210cc2c08970989f185431384c105c218f4259852b095e0c9c30282470aa610a42c1897186de144433043298c7a18543138d591a2a15142608d2507fa0ca420f814f02a225c42c789390f4e1e94390895f151a12142f78d8f17ff223442d82fd044a297e1b8887492e318f433084e512e1123e2148d4e86530ff43a98755126e275c3c9855b0b1e19842728a8b029a150202fc63d0c2a2b243138c1d093a04e46ac85450c1e103c02f85190652132424786610b1e0dcc25684a7008e2ffc1f587510ea633844a689d707f60ffc2b5856f14aa115c2dd81ff17c50dce28c877b14c61bdc3c78c9102a214fa02fcc1d1592127409c8d59081e183c2a28c010c2a18f468586270cf619dc1dc89e50b7217342b584290b0a16043d587b10cc224dc3ac876714be181417582ed0862017c5ff85171a4a143422c837303ee0b2403880a897ff052c6484a5f89ca118c24584ab1a4a05142414329983a2b2424e81391ab2103c30785450c2a189c28c8329047215bc3d887590ece32440a584ac865318f419484c914be14c2194c3bb038a0ca252fc4270866141452f8661081216d41428235145b00d412f41398c2a18f41708a2d060a09441178323064e0eec09c80bf0c0a154c2198be98b0a14c433b4a2d8c2a0b8431e8627143a0eec59b832700a2091c5168b81020a1322516c0f10991287630a82e11ad211842c381c5166d24ae09d8ac90c2a189c60e89191a2e23646ba82e11ad2287423083230b0e09442598bc51256245250ec61506f628b448a84c1121e2fb4435836b143928b6170892b060a08cc50ec319110924ae24e882f01862fc448780f1020a350a18cc2bb1ae10c0649c851705971d9c3d241bd83c22ffa09dcac9183a1d740de837b07560eb41d1801f145a20b448188ef105e))))) (q (q (q (ReplayFast.packedGroup 6 0x59c488846512362d3430385f90a8a0ff418587690f3a359c24243c58c2a2d340b389110c2e245c232891b0c0e0f142a2830b0ed21e7424282f50abd0c2e2078a63129a12ac1858aa28a4b331c3a943c58c2a059c1fe891082cf18540b38525078a34bc4288621898e18821e2c623078923c60ef841d0fff23c40ac43c58c2a149444f81670036185c48b891b169a1864303862110a2046c1e280c3020221b43ff894914c61f5408d8907106223cc2078cc5047e08f425684ab036a11b434886c100b62c34478841c8fff227c167871705f10f1630a81670c4221442fb8497092a0fdc01a861512362d3430b8917198a08e408d8525113e0b3c1e2854504be1ffc548855b058e166c46d891d0a1a21b40f08c5a8fff103c5a046218012185c30c85f701f6018462c85f5837204f22cbc94d154514961e28167020a267a1e2c167046e18542fb8167007e00ec24b84c710a2086c11a8525110d059e57886150b2e21440b383c504360d6444383550a4b185448d8b4d0c3234c444f82cf05ee1c7449e8a9a878b059c30a8af10b2e214448d8617122e2d3430c86070bf217d45a8810301de227c6988781059e33140fe8239047e086413683c482cf2d3430a8617122e2bc42cb88510236246c30c860711920b5c5a880c3020603bc44f8d310f021ffc66281fd11b608e411f862102ce28c41e2c887044a14920b3c25d02ce01941e283e296a317dc3118d4a8b2f17dc26380f71a95149644f840f0a8a241c41888f3018603dc17e88510e2e1c7c38e811b1a62298c53a893d02ae2954597805b0b2e16a429247ff86fa1ffa019c03303f12bc65a6861516a2227c167886d0c2e245c30c8af110a2046c69881d518b52bc65788cb0961b34c46834af1969a18545a8889f059e185c48b891b0c0e030c5788b0d065a34bc46d885101d61e0420782fd0e2e1c7c38e894d0eb224f4551841d153608e402a8a31110d2bc630a8b51113e2bc4112888695e318545a88b0d1a5e21440758781098e2d3444f832d11b6086c1678af10c2a246c30b8917081e181c2fb85450ade1eac3d889510eb210641fb85590926139432c836712392bc630a891b0c2e245c163840f169a17e42fa82390612097c10c805504c209b420e88c90ea20d9c3988af112392c360618b4d0c2a2d4444f82cf10da185c48b891b120e20c447986190c0e17dc17c87170e3e1c744a68a750d521d643cb893d0a8a31ac6838851098e03ac24984e5081e24a464884190ad62c341fd85bb033214e404c8c249a0f046c60f4c6b8c2a246c0618b4d16a2227c16782f90e3e1d6430b891707ee32b24cec99d0fa52d4630a886d0c2e245c5a68b51123a0db41b18357110e236c46481db0c460aec558885101fa17dc6a54b518c2a21b45a8888718d62df44288cb18bee321e2638d4a98d703f462ec85116fb168c2a74b518c2a185c48b8b4d0bf20d7c1a988db1192076c1be8233060a030c07e885102360cc45548a7302a92cbe1ff82290abd2c360e4813f00aa02740b9813d03421a7435a805d07fe00842af4ae396522262563c4f315c52936207881f94c6253462e84aa8e2b0ff424246c387420ba41914415846a2c32160c10101de1eda156c62b0b36193c63c87e30fca1f9c29187550eae1e5c2e885410b7a170c0ef8a4c82a71b0c1608b2f055a1864331841516a235340a984c10daf319c027881f00a6022c0b5415382a6355c4878d431ad9054e0248b290b7e182418380d9158e2df42a28c6b07fa1c54545892b090a2da451b85d90bce11a42298591051e19945938b130a4614d436b805b024a107c4788152958f16fc3b786f7127a1d5c2ec82b10a8a0ff45634b5196522cbc19982ad0cc604fc5a888d51a3e350c46c887518ce234c5f6837119612b1e20f8ac70abd1c563e087c3126e275c3aa8c8718f910561608b2f055a1c5419984150b7e182430c804f10260c8450c8b1706f6007c3d687f11655105620a8b290b7e182419986631a3e35bc58b88d50f561ec463389d70eb2234c64389388e2b16fc3048d070ed10b063618715055a014420a8239165e0b046b7c6630c1216fc6a68d43162e1eac3d8894d126e275c3ac87970f7e28dc6438d6f03aa319c487836910c935be29f85190552243c6b6c36710fd321e2a280d907fa2df45b4841f152e012c2298c8685832cbc156805104720ccc33188cb1022233c6ac86090b7e0b0458b8c670f561ec4469893713ae1d6406c83fd1272107c54b8c8780b208846434d579a3e243238acd1f0d870b04156866310563564633890d0d862fb448c836910d10b065978333058223545948d5885830ccc6a688eb105223fc489860b0a3e355c1608883044a1c5448c836906a221a400f81d501a20b4429f82fd1ab71c843cd47158c5631e44ff8bdf09ee13a465387e7057a1e5c65581cf0a7d0b06489851f0c1623fc475827906ce24643158c7917be13dc27485bd0b861bcc38a8ca7149e0b043f381df1705355e2cd859f1232353e1b388829a9b2ca468f89151a860d9c4404d438b3e2a6c4ecc9d9146d347e2df862b1a2f166c5e9427784ee0a2a4d0cc3d1341104e02984129a270e9c5848094965f226c2a286090b7e344c2b68239055a341444a8807100a223c44986190cc6319c44b86c307fa2fb4635889d125621541b4888d16ca007c17483af0646) (ReplayFast.packedGroup 6 0x26143be868112122d94480477d925e10ac45f86310bfa1df2215c5f1115624bc215842d0846233431589091b6e166c1a9887d05760d5445384fb03b628f432c48cd925e0b8c3bec77d060917c6497842b085a1174211845f05c217c44668983121218641a9887d057627ea5d9c15f04bd1df66be89008be336ec2cd86510fc61e843ee8985125e17c4480854516ca156c4848dcd0efa0ff447c477d88b6117415480fd01e204145d7877c8be324046dd85f1125f24bc4804b37881e129a497c895176622fc318859b0ca21f743988b3705a21fa43a581a30fca1d5c3908d5d044208a446e881b08a229444978847163a0adc155492f912a2ecc45f86310b3619443f2875714a215143f187a10ab60fdc59b87e90e42257406187dd0e620b443a581a30fce1e5c46e881b08b6114422e86a307f623e42ed8bd30552131c15b85bb11fa126c4d284e5125d2cde44a8bb3117e0b4431883c70c9610ac211832d166e22ac6e388fd0c1e166c2a286510fba1f8c34a87a108c611942ad88f907ee131c6b9849301ee14525d9c8951b9624246eb837b071222ac1748909120218242df859b149e1f744a6861917662c5a6ecc9510c85375e44a8dcb1bad27ee4fd89009baf24246eac59b0c56293c3ee8985163e24026e8c4c5096d373e2cd86589b97117c22e89831156373c6e582bb10fa0cb46e84dd383fe250a6e8c45f08ba260c45586151b6e108c215842d07aa076c1ac88a69b9f22ac19687410e86252449889511b4a24ec6e786111201373e1968dcd1b6e009c2c988dd103611443ea87d3015607fc34b8ccd0c5e33443b04dcd8cc6059a6e5c32d0cc60f4c0b38db698b310b42158423119a117422f8c5907461a02680cd0105fd372616b831096bf179c5af4dc788b611742628afa936b26d459546fd8dfa1d0a6e2c47307e52eee1fe8bba9b6f1174211845f1b6d370e093832694ff187c53f4dc186fa2e32676cced0d2d36e622e845f1b7136fe4eb89389b7b1c8452b46a389e61a8c49c4dbb885610b422e842308be18c431588cd130624226dcc3a90cf9217e19682cf0712217a6dbc37b06fa31643404db58c2e2a1a63bc1e118ed24fe49f8a568ba70d742e94db3965223f24ecc9d9127136c61128a351541369e15d8da69a7b16fc5718d3d1b4e36be59488809a7b0f1c5948d3c9b5b059c22f845d12121a0c33b4dab859e0cb451fca9b044a28fa6d4c2bb1536167c51a45d38ba60d3c46c45d392320d5444e8359110a2a6c3d38721044a0bbc1e38da51166186412383230766236415d859f123a16fc2e94da78b3e174e2e987c113ae2a6a6d2c2cf065a0bda6d1cb53075e02526d0caa10f421f0c2e84d9f89e6266a6c7c1b102a9271e4e3893a862f1fc458f430f862e178c1874a6b8e3a1c6c49e87e314d525ce4b981549af3182c44c4d778fc617b43d0855c8d8718643614b0b8bda177c188440d929a261455c8b5f081a2c2a649c949130a2fcc573cae70cd129c630c8a7094a7294c6494bdb8b7e2f6a6bacd6711a935be3158a2a9adb0b3c38c4d69965224626b3c8db1652235a6a6cb1f113534c649f82fe9a5f166c2b14d0381a2074c506450f8852143a51cc93112a228e417c49a38852268a680c0db0fb52e7e1728b9e998f169c1fe8d9899671b1436a8124996318ac2c98a4f0ca6169427489a4995713ec0ed851f19090a965a9832304320a941e14c9586f60df433d8649003d31ee24a8d771a9526a60ac89a9062d04de237897514ca07146a58009026d2fce3068bf298eb13d406e846515c931ae24885050cc13196031816c8cab18c432a4b6d8c1a2db23b5c0d30ed523c602d88f093a7183c4e944df8c8e137a617c32f185d1f1e19787c6975f00445d74b7987d62de2401c01110052c1e30e8b0698b70ccc5bd4c598c92191432388cc987f13cc612c62b0b6f194c28f8c3e8b6716cc21485b6979f0afc6594b6d96ea2db23c3c787179d2ffe5c48bfe8cdb0ccc33642d982960b62578c60f15e12dae3058b6a97b30f9c5ec4b558c162d52611c45518f5137e21984de97c7115c6554bc988aa30921f2c60f1929010e02183e496271154589481f8c1e207a5e3c5ff1a011e36007878c975f004c6114ba987d62f8a5bcc04716f12d5e4838ba8969f0ccc5a74b5190c22eba599c61f1665277e61e89de80670294019475f80221d7a583c3bb160d10561648414969b18746b44329827e0ca2552c61f154910460258410923f247c6814b418c3e3192586cba5178d23a643e88e8919b22fc466430b87a60f6c1bf81e30d39059e5a6830b161a18540b389110c2e245c5e4891a8ed713fc3b54b0d8c2a2d0444f821b16192d06185861502ce244430b891712362d341fe846514f61da45318b56942b0ff423284f3090231d43b7430b8c2a21440b389111682227c30b89171236181c311840f0a8a2bc41fe8225110e0c2c48e859b19c10c2e30a816712220ff430b89171682227c185846506e20d6c43688c901ba28544ae4b418c2a21440b389110c2e245c48d86070c462d0410d8af096831854586c617122e059c488891b0bf20c140618545157e167c2cd888706da2472578c40f08ca15141fe855f0f3a1e94531875912be12ac20d8485022201540618170952308e4551499f8d2a1e721e2c0f9046e0c12185c615078a227c30a8617122e)) (q (ReplayFast.packedGroup 6 0x305c6d1c5e3139e0be417b80d1044a21941b8887e894b211c303815903c20ccc31385dd0bc613046d18a170b3636e46538d5f105223ac47f8913057e0adc3f384a51b5a1e5c06a82f70a7e088429082aa9b470ccc2f186070c7a305c17c82f701a20894633ca0f06e22e6260bc1e113cb1c7c38d87970e8a14fc3648cea908f0784199842b0bc6246c30888b518ce24444ef8847123a368c44348a789ca349a252c5e305f21c7c53a879702aa129429f41598856229c0ac88cd0d0e1ea24efc42b0bc21774468891082b3056419988a7158e2f9c453860702b20ccc09f862513c9229e0ac864b114e1a1c60b89df0d0e17743038d951836130423782a9131e146433a81330ec6166c3dc8c7909ca21f260bc13f114e017c0ac8c170bba07846dbcac711ee238c4108db71219305e31281e1027e229c0ac805f182d36e630781e10bba209447d88e71b6f166c6ae8ca71abe08a411082bf056e1fa43f3874b0e421e5c67582ab036a14fa60bc5df0bc6166c6af87e90fc61f9c39087a10f2e0be42ad854101860fdc60b4dad83c21c7c38d87970e8a1f8c2a0853f163a024c2c984f7056e2f22453c159085617842ee8c67114e24424f0c71b13c1056621581591ad604fc6d6805f0d061a1c41688d9120624643078db383c2036421585e10bc62b6417c8ae500b61c7c38d84e714ea1e5c3a288ab0a7e2c740d98529056e1cfa6d6c42b05e6178c48e8689161e15dc0f088471876368e5f68a9c82b310ac0ac87a90d0631620acc42b18ce1a0c0ac868711b105662158c670d06181c48c860f122a13042378d95055219d43b1898f0266006400d81110a32240c477882d0bbe0ccc0f0853f0f361e443a587210942275c0aa81591536030c068805b1876125c43583f706b2157c00f8221039a2fd458e82910555319e4198c671afb245c307891a9ad72444341890e9a4f163c5014d1385762c7263dc90d0c1e242a62cc9190c2222ca5f3c8ad0c22243251eca3d17cd306e46a860f11ad305e272849a941f219c307886893f7030c4fd49e5941e27925fac1e107b20f5251ec61114792f9e45886131225285e50b8914973322043078882941f18443098a0e947b183c4574a178c1e246250ac37b1835283e6ca8913026f11bc09b84ba93f7139466949e58bc6279438d82f705f2031c06880d50bba22a4452880910ae166c4b1822114d2357c4388691057e0adc3ee87e90d821cc43a581a306b2007a4f2c5dd13c31f8c32149df8bc2177446c88a711a500160028da293b7001463d49a7800a276a4a0c005182d1e36002878c925f0014689492b800a2fd2006c005001900560028014900700144014017800a005a1d3c005074d242600289e0920b00144f243b5800a0ed2480c005142d23f600289de82d700140b54095800a025247cc94105ed23762f085dd11a313cc5dd48cd9146184446b48bf912a273a455c0d906662a62453c0d9134d22564b5813a90fb124c01e849490c7124c24a8a0517cd1b5e3068609116110ae30486d70c16244c260890d05e617842f186250856054c37f46d78c1a182436b88b0908f0aec50789ce8daf001430482f302a61b5c48680d90c0e182c48986630bc2177c3138d9507fa04ec5fa87730ede0444250893d1532156c46b859b10371a2448c46d78c12183445886070cc6182430586d712251df627186048dff25ac4e746fd9226334c48646a3921e21ac2858507172517c628685050a12229a25ec91519a6243a22ec38307a9116e17483268857244c4d7890d02770ff453d4005800a04ec3048900800b001448040918a3e12f2002c42b027602444688005120a116c22e88fd055223e41fe89010b7e24ac5b288bf0b62167c1ad887c8b631744216cdbf0f81024609d8005120a24041b3887d0122350c44a442b965204ea211c2bf056e16442ce8b128277001448289090c7a36b2059c2210555024e0f182bf07b502460028363120902262328bba805f166c351400592020014468813b112a347c48486871b7222ac308842b06f6024431882d1085a108c32585b10b36024c0448d5d0ca202cc10d87dd0fc621f44a487310f420b1c188833d127208e413088f904be0a2c65f802f00c9117e315830888a318c46ae413b8b360014468834b117e18c4480813b12120c262df8bd282770014468835f10fa024c343842b1b720dec45580b385ae18442a286310b36206c22886511aba1f743f1821f12921cc434a87a106260cfc19e855b0166135c1338bd88127240409d85bf0c1218ac049800511a2166c52787dd069625344c288bf162e2c7c1c8823906f622ac30c8bee82772404002813b11a1024e480800511a2024c09dc90902761a1c65f8db511f2285447e40939baa0014468837b085624240498309115624040a988471b8e36ca215c45d08be1a1c33e40939202116c22e8b2911fa0aa447c84f31a210246484816718b100162f888ab012618ac0b389091b6e18c445f800510fa0aec497859b01220f4c37e835510c502462f883c7012618ac49781670122166c5cc80fd1a4e23e2049c0051ad621f2002c9010be222ac4978353117e0df431882d70b3619443ee8731067a0cfc3f187a104f20bcc46e881b0a8a3484308855b0d2a00ac10080b5000a1bfc1154091885622fc31880910be2024c1e383bd08ba117c2cd86510fba) (ReplayFast.packedGroup 6 0xec461e8094842338341084e178d221c0c1204e15804e038a709c22f046e1ee2708c22f046e1eba6faca1f13fd2d9e6fa88c316ce1e3a707c0c3060937d6485898910cd2d564c28a6314fa2d5448a443180c203cc706816d0423079c04a412183b6147c207863707062cf41688c850fee1fd43f984f909d61d2c39b87670f2e1bec1eb833f095a129c6fa8179016217ac09086d10daa1bcc36285c5051e15ca0c2c2e91c1a279c5758321144e0c940f381850be605b41a4835900c210c41084b55881e2d523e8c3f30fa1383603181ed02d92d9e4c28b669317079c4c54c8b8186322a513caeb144e0c82705c6670b8e17145894e0989ea076c64285e70c0d2d9e31b8b669c0f23143cc80610c6e0e0c0b681c9190930ae2a283fd1856157a370c40f03b613d43708c569c0b0d5400f8b3d187e1fd448c8767081e315a68cc1db1a31380e61f89189ac7358c0f44e01898e21923e6c931126e1f326ffc4c7121537f629084ac9bf7103c4344df9808e012c2564df78a3e33be0ed8cee95ef13d406e8af68e1703cc3db45478e621a5419f83430a8e0dfc385826a9beb076429f4df3871a301262bc51f18ad340668082f69be3219c59e88589bdf245459e88c69a4f03dc6934ded99fa0f4a6f5c1d10a75264628f8465187e21ac0ed84f507fa264429d4cab8c5632aa6e3c9910a812cb628f8b2d12fa29226ddc915121e21ac6d9c51f18f5312e62587f49b4705945e54d7981ce03cc3d74d2781ce03cc3da4c7b88ca181a5e5c1ed11f92e8e5d18bca988f0c1411b8d4a958303c40828b8094f305646bc889e942f36545a348dd8b722f4a303c0dd188d177e442836510d510ae560865083d707cc0f5809482b310ac6dd8d2702b2368c65f8607098a31ec2ef88dd142d177e3038d27098a05646d18cbf18f6177c53c83fd1bb61dbc49e855f044a0d9c5cc4a7989ea29e2303c6070c4d349e0ac8de11a4e26bc4248da30c0e371c46e884f0c7a0da46d94dc782b237844d788491b46181c60988dd109d368e3038da3150e35f26ddc42b02b2181c3438da31afa371c3d44c59923a182448c4be782ea28be24b80351a952336323852b0ced009601281ac8bc70df400f44a3898628ba215c4a31b76056430388cd147a349c262842b135e304c5f388dd18b110ae0ac8d27147a13142ef85dd0bc61a0c62c859b08561fa43f187e70e421e843cb8d9511ba2f9c653855b08de35cc15483f70186146424982f909ca0f3c29e4d27907618444264c6782de05d40968063012930660f8869c94830e1415b83d2931707b404a45e18c7a30622aec50d1315128e6dd860709461784251855d135e05642f1805f10920ff446e884f1bd6290417c822519e6285641b83711069157625186070aba17866ca8de68abb1a0c25181590bbe178c02f884f0c4a10ac2cd88dd0fd22124390846f05f2030c6b944a382b2378460d85e10bbe181c2ae894f18f60ff446e8a1718ce285417a855f0f4a1e84251875912be1f0c48984190902159c2728d270ba128561fe88dd142e37ac31e85e10c0e12146f687730ede078c15f874b0eae0f5c50a85d898cf0ff46f585e314820be411280dd18cd37b646e8a1707fa05642f085df0bc60bf4242822504521dbc3b68b990dee24f43c9841f0832156c02e83e908a6164435b8b2706e215040ed8a0e9bd717842ef871f0e3a257c49e8481114e156a2aec6250ab937a661e89051201157660d8683142e05646f085df0bba181c215859b0fc61e842ad855d07ee086c1fe8ca718f60ac46f480f70736283a6f4c4970c0611cc61e8b4d1bd20c8c12f8063120937a6123825707e606e40ba8041014602526f3c4c5191e189a6f2c08703f1378e1bd85b90a3219f26f0c84b0c1e213246fc99707b5128e1fe87a50f421d644af87970f8610646ed84a309ca14fc50183cf11bd29062ef85e3148133f60e88cfc9bbf07b40ba4ddd8a621a026ddcdbb0f51376e2f0892c8f531b5c3d44dd791b618344514dd580c200c40b889090076097a6e6c60911ad372e6ca8aa49b77181c6be8dbb1b8f13146dfc12f1b2a24aa6ddc1591b4536e604f8b129b6f236c30588d49b5b167c6704d7d9afa182430589129b47214465bc6091099305e05982f68d470ecc174832a8be311ec2f886a2944f092404a43f185da0fc24f6c015002e00343cc49df85d2289a45fca6b05ed225632482e90c0912960278053097510ae2ee864282b304fc252805f02b204fc21584a5117e26bc44a89df123922fe02f8d7c894b225425281590bc217742f18c17135e27b445f890d121e166c2a78d5d10ca08941b2887e93db23644f688d2982f056444a84a50856177460d8a171afa28f41d4859b194e2f4c15885b9182e0f8a575c04f196d27b606c84f315d5225630381590c4e10ac09f85e1092227b402f88951b5a26bc6d1871f12be0da46d9813b17cd36ce1d489f10cf612cc29589eb0b9a10a42c08511140536b62ef85e306ce2e642cf822511f122564f6813f00be056425285e1183626bc46988951b4529e61b48a0e93db056421584a511b6246c3078917135e27b42cf8a78996f014419049ed8856178448d8911127227b409d4c17960e211e65b89f0894b181c0ac8627027e1294264849d108e078419985dd1b6e0ccc4878903105a36ca423c1590c0e129442383330c7a))) (q (q (ReplayFast.packedGroup 6 0x1de420c49cd836212b222dc2a50136244430c891b0a8a116c44f8d950c4e0ff44e6868b122e0db42078dad110d116e152891101360fc448b84651236151448388f310620c1c22d840f15e20ff464687510ea633845b4894d126e16442e0871309022c9c3848a4a8d7315a42ec42a581360a9424286191b2a189c4e6868b06da0dbc30c82e11a3627d428f86b91652243423284f507fa27a24fac913121625fe2df859f0b61121617088fd090a0f1247ec061009a03f4182822f1b8a352a1e2c0fd02e20c141e2804f045e36041f78496894f07e40b9448581d2049c0b842a581360a945f2445b881e04fc23283fd15e2106c11082290ea21d4c53189370a2e129c24281b30156294a152c2a501360fc468242a58c32116c04d88fd00c2018c6ca89cd12fe095c12d89f5024e04ac0af80951a960ebc2ff8603054a0fca4fac9f31b4e0c9a47ec8fd0c32116c04d897f13ba0fc43458b1b024e04ac4fa851f19ca2ca4434879903b6091c3b1853f08f20dec3cd8d371559339630c8b1b024e04ac4fa851f0222277407d8175039214fc3c78a630952118c63dc65f092927d643388fb104a239c4898d3d13ea1ebc123847893eb16fc2a281db01f608d40ba81f9012e028c20a804104720fdc58b87ab0f6225344eb87970f7e156c29f892513ea17642c88523056e269258dc17113e603ac07d8d6692ff026c47e83f112fe2bf6433890b030b076c0c2497f8a3e2ca44868c7b10d123f604d897f00aa018403188fd00c6018430c845b01ee2f846a5825704b6049c2ff860307e6001415248fd81360fc430c845b11fa04440958095075e007c1c18ce51226242c1fe8b651636107a47ec61913e62bf40b788fd1b4f0bb46b3ce190f312bf60738da692ff026c6b383f10c32116c6df89dd01ee2f840dc817502221a2c0f68acd012a118c12483af15fa007c28f897f167936fe04d861908b60fc46df812b0222359c6fa809503da05d40798de516521e644868763187e174c1e14df58c3209241d7801f07062bf4672c51f167a2cb43fa890d0ece339257ec9131a7a11e41618afd0f5d379609589131af2091c23c8d3c9b7f359c30c817113e603cc6d3cd7916521e625afcb5f09512f8607b817102de383403088fd0c062f8424b4da38b7e369a566c0f71599116e027805101160234575845b0785359e09380e702e1346e6d7888291f317a42f288f88d73219435c88689a3321946fd8c5697cb36546b389cd11a92f2e1ad886e96cf2ca44344a259652242a4e6c619025e24aa370c88b167a2262303c35311090fc630f8dbe814b187c097817102de029447e41618c060fc4552409b8136246c26289170c321b8444f860701d203e40b089cc8c0f1b8444f84c7122211945e2821b1856181c27a886c8dc3236c30c84c712221b84436860702c203cc07389cd93e61e02303c40f098e244430381110a2e1dec37b8c8c93930fdc20c46e188ca076c06e84f5139a120a303c61913e6103c3038061144a1e02303ce0d0c3227cc2638911106605b45e5821103ce0bb41248a270f0224242a283fd04be338411a859f110d11e6116825f05860b2404a41219536221a04dc09b0242359c28f84c70c0e2f14594822f046608dc486879908f22644093886906ae11840ed84f5003e0dec68d46078c320b8461e84c701d203d407c816108c227cc1bd87b517021e2c3148d1888f30dbc1aa8e05003e21fc48783479bea2cf2090c619098a048407480f902c227cc3d74121898a18645e28e11024e09445f2409b8c32131404d816113e6048446b829f96522352090c4c7098a048444d890d1226119428f860710d203cc073879882432ca426288991af2048204dc4c51aea131c262809b053e131c26286e116520486262886703b60d1a04dc09b0222131c2628121121a244c2328e030a3e12a44bd87f1167a0d7400f4121965213146ff8d3d0b7e16c42cd83711229026e2628d75098e1864262809b05da0c941bd81211392226c486891308f221a24e4c1210c320bb419384c7098a1b8412b816d03922722512c2ed04ae0c9a370c899112e215428f86e093932ca41a3c4c51bfe219c0c2c4f5139a2a52090c61905da0c9c124800f0422095c0b6409b8c3227cc26384c5030a0484030809b053f226c48689131b6621a2090c7b70f5e1ed46d9878a8137061430c89f3098e1314183816d068e007c1c18a25064a0b344e4801f0c6e0724263813f0036151404d851f167a1fbc3fa86c70ece1e5c1f584651bf22dfc44b812110c9026e26284c70a8a007c31b8dff113220944738b6710ce147429180dd09ea0a7c54a82210ed21dcc39886950e961bd4234809b033128960dd8de507850d1e0b681850c3227cc26384c505d2116c19288fd06f6028c1a389c98f6e1ebc3da878b08f3147c7044347898e13141288041080e109c21484790aa60d1c302429f898a37fc44c886707fa2a542a289c8830b18644f984c7098a061400f863707060a7c44d882911d623fc48689130f320b442328b2d0a3e2cf400d8e070fee1fbc27884e70e6e1b1c19f833d0afa08140588934853f18640c2801f13e6131c262829f00c21ebc3da8b3d081e1fd43b38c56853f18644f981851c1a13140b68da303ce289c1e1831b053e097c5128e1996521eba512c2351a790ec6124825e830b38341748a25030a) (ReplayFast.packedGroup 6 0x1db43cb8667189e0384433836b06aa220400f891305ae0cfc2e385c51c16291c1cb87870b560fe421f8265015a008c34840e189e60382051c6e10d9e227448a84650a3e240c47783890146007c6f7863705ae2cb45b587f71896047408f873709ea139c523833f0afa05fc3758b2681470d544c8402987120c3c014407f81361b841c4813f096e01fc36880a31b76007c1ac826280ff1b8419682cf071200cc09f849d098a185c12b862b09e61a3411d87dd0fd21f9c4a48985177e292c3a5879710be2fcc5cd8b7515ca301c627807e84af1314370849d071212dc019813f10d60ff4208835904ad1b8601988b3187e22bc367c4c50c2e1a2c31340e183b61dd43b2402989e61a343f3879712d61f8c3b68b9d071218ac3ee89850cce2c6c3f4874b129207e452d8c4f0526038436085ef05b62acc0148480896f076c4704411920620b4477832d071222144a18225129236943678bf2814713cc1c482cf065a30fc051823b11f6239c34687dd0fd21f9c4a489850e961c843cb8bf310be313c603893b00ff037c03f4263946a221204dc09b04c6234c1c48411121a365425b889706de0d5c1b68865003e34e40ed89b4896f16fc4698389065a1b844328b8d0e8225244c28bf30cd629640888519096e242a370c8d306ba0dc400f8d3916491046262890b0a3e104444b836f06ae219400f81db18d22cf2208c51f07120cb4208886507b3076c1ec441186ba0dc400f887f167a1fdc3a5892087b30f645c6440392162ca448642638136104446788cb10221b8444688d706ae0db45c485bf116e21d431b839105ae2c7c3fb87ef0fea1cdc49b8797148e0cfc131826504ce05e40bd84f5136615040ec818d16261a7424484030d2d1b8620888d70b7e2044465809b0b6215146a185910b3a21d41b8885b09ea037454a89710ed21dbc3b6894d0eae1e4c49485d91b7214da208c09b07121b840ed88e108221ccc3bc835706da147c00f888112260aec4da4733913227d444d44118712076c47084f5093a27243bc835706da1474291801f09ea076c1c4863310ee200420846e181361ccc4be83bf06de1b824bec13f14d91cce04d897d00662bb4399885510d225fc5c2473386de1ccc44d4aed84ae0d741ad88691b56214a12bc32d059e12741c4813f04ad25f609f84c514da1b841b7835710ce37c43fa87671a311b8642a889906ba25f437048918b3e2242536c6d1003e0d741ad8a3510a51b461c4832d059e028c36849f594b226c44fa49c98a820ff43c78791130a24dc5768d4c91c30cb44e447338b7e16c42cf8a6c877f2d9c43342af80c205c212bc3bf003e18dc47087170e82257422e83d301860724158817502de013412b811118ce1f5439287270e661fc419e866704c20aba4bec7f50ece366c62b46d19622147c2328091167a25f45b5811d0fee0fb43a587210e6e257406f86d0962318dc1c4832d059e028c47d88e711c21c5c3a0878f12ba295c22e8c0707a6037c06681e319fa1cd439987270fde2fcc03f885e95cf08946d246cf8e3e1c6c4af8745034a1b3a121c1ff0485038618880e10625238631b82cf07122524398898517e60cfc5b886690162135447049438e2e1d0449d8c07019a250a525c4630bce2b9a4b2c2cf12ca2db24b5c5231bd51b4631b845d1bda295a13ac0df080a09d44b584888d9f0f4c60382b905662c44091423b819a292a03fc07f024608ec588427581be09d2319c2bb054b31542a040e19636038424185e7172e199c36a829b0d89038658d80ab02461b4436a86cf0d8a038414d8029054906960668bb880ff1a7c34c86910daa048c03f807d034a0e5c3198b269637115c22a866a92870cb438b8741127636941e980df043a0ae41598942813700cc4518ca111120d5c6a2801f01362c6c15d8ca986da21c258dc1db1635328601988a3115a32844388a35844a25162cf82bb146a2512650c033115a228c1b8818510ad324e4578b29116132364b0893a97cb147c29b4ae79292261457387d497c307fc08e8e14977f23bc3158b7280f30dc4225807896db0e24649430f83b613ec187409181221f52208c63705ae0e242a0878f0f361e4c39889850e961d545238b1f0cce2dbc1eb857b057e2db42088ca08ef313d40ed8779190914961fe852508312e5e232846902452c6e1eb8741130a2cac4584aad86de29b61b8886e92fb114c22b88fb18ae25f433540a381462092529c62b1a8218ac53e8bbf0fdd292e2348ae493eb147c4c449c981ba271e4e383d48ef718dc00f47798c6e342a3bbc62b1bed0fc606e893a861f256434642a595da199a0fcc04700920c3a053c0390811028e023809114d9026e1c48383114100ce04d82a51066236c22d8485113e18644ee83f11236245c345864b0ef221b40ed803301d603ec3c0824705d61d8c4f98b5306f6057c23c88871a7632a454d403381360a9422d891b07e2245c4ee868b0ef2103c051805500c200cc20e8d4b02de1d442318111172d028e15288db0136116c48d83f1122e277430c868b0ef221b40ed8545081e05c40ba81b90222049c0fc80a3014e272410d825113d2180c231832309560dec3bf87770ef61d2c4eb86fb07ae29542e7856a93d3352c01f84969393097c11c824715461e043d880410eb227223bcc61910662f84088840f159a157423183f70956)) (q (ReplayFast.packedGroup 6 0x1bfc54546218d4220fc46980d906ba216c0ea86208d7316bc50046b5804600cc35088d3107e1ad427a885b14ce1c7449e8aa10b3e297a2dec5bd0ec11ad601980230d42234c41f80d91872299a1f5ca9b11ad049601180330d4220fc4698125116e2dec38b898507d5049609284f5061f0d7442d412581b21f343c887ef061e1dcc3908125139d1a8641f82f302a5117637286c0824b17a409243eb9656235a187c811119e120c2f386690cce148c2e185bd0a82077c3c34125963e235a019c1250066008c42482f31a4a243c1878389115a0e0c00f82e90c320dec19182390b361c8c486430f87321d044c2862b061d0496019802307d6007c1c1812487d700cc1f5837b071211741998ac71166186417483250646246408882390b7e22ac58b86fb0dbd1176011884f107613cc17486190646213411c8d1087d700cc01181258d42213c31584f30d1a0fac3ee40338066008c42481e105e6349422e82f31a4a0d6c1ae887f1a720494432445d803e11743a0898516ca2432048c0911a250c3e58f890c824b0894681403380460c3c0f08b4f003e1ad41ad835d071a0e241bd81e101b20ccc35c87430db61e440498d1300662a645bf8b4510a61b4c09246b981b20ccc49887cd139e13d4166885710a6344c3a286410d7104966d984f502491ae630c8a8315311ad618780230d43078406c833319d619b43a087430e8a17a42f782cf05a60b544c28931126e1904515866914f6299c10880331532148c0158b768cd713c42a0430f8046211442087f9061e0dec1c48383071a0e2c41d801f0c320ba433583c907962bac19183af047221342df8b291096176458487bf0f9202544a68797012e15b42a086a10a962c9a335c383003e0d7441a8cf303b6188627a85c78a8215f63e68790861f008c1878371106a33cc0ed84f5109a15043c78791130a24dc5578b1e87d7261458f884c861f008c41b8945044a20da13ac5e905f90496092823b85aa08ea108c3eb07ce238c53d88408067011c41088ab0ff1008e011830f02ce08440118033113e0c3c48e891109e609d43f1876d0d9e245c232892c84eb13cc32986590c6223241a985a7110d00ce1878023123a244427988db006622d413a8743126225445778da507b3156432c4275865a0b3c27982750476241c4798831180e0f643ee87e90fce252439087971b4a24ec11080a10d2e0e14627869c87b30cb416784f304ea08ec48388f31062164c32986590c5e1694210869f04420ff452140a1804e1f5405580a0861f00cc01188b511b6192c187889f02ce0f6448884c701fa0d5c4a7836f119221b41be81db06da197c4438d3b093612542cf83d707ee180c3a1830513ae104610d856287b30dbc1b6835710da221c46482bb03b613d41be82a4861f00cc01188b511b6241c4798831027e0cb418784c70146246c48b8545081e36ac443837110da076c1cb82b7057e0f6411483f90d3a01fc35a871f00ba1d6420e43f9980e047c2908ce30e810f661968da504e21c5c38e83fb1292298c49e892715a22d744d24397865a0f6c3a187450e8e24c43aa87571b4a1ca420c430f804600cc45a88db065a0b3c48388f3106204fc488891b07fa15141388229078a08841cb8c4d061e21b41be835d11910e5e15b82bf072d0f160668c0303490e5e34b86910d661a7402e88f5180d0c3e19683d30e821d143a389490eaa1d5c3e986b9083109c64e58da481430cb41e983d50fa602841478dd28397072c03f426385ce03a41824261865a095e49080918e8601e64988ae68047008c03c809103ce35d2048c079012235d210cc4711885024601184c3014501e60118079012203f426382110bf217dc62342118d16253a048c0790046079c682802300f2079c1088389065a024418781e7098e1a2c1df894f01ee026e2fb86211a9502462638919122a147c1968389013602445aa886b02221d0407b8a5d02dd0846011807903ce131c0198219129e17dc108421980f21a2a108c8af0a3e22cc3158cef10ae03dc24a84e51849079e34589ae80f3008c03c84c70146341407e813d0bf2180c63d894e827b03f447e83c508e6311a08ec8fd078901e6011803305e6131c0518c9307120b3c1968079023a076c5c6899d0e921e5c09e851f0a7d04f61c4832d171a1d044c28b1b0e8e1d5c3a189310092239c489823f0b7e19ac2ec8523057e01fa08ecb67023901e626380f7159a1574286821108e6206409e808503ce06e40cf806100f1084626380f7159a1434509816f0bfe180c239804d00c2072410887d107aa091412d82190e8209841388731148e007a08ec91310ce0dc469e40e1965222ba051cd9508de185c154898f038a14cc21385050ae9026e19683890a3e0f6203fc6c10d3a203c68040238046234c01988ad0712026c487807f112e1b3c4858d6f0fde2544655886506d627fc43f407f8046234c01988ad0712026c48788e3104204fc167832d061e01fc4858d6f0fee1c84396893b05ee0c445f08bf280ff00cc01188ad11a60cb4167809b121e0e2447b88e31042131403f87410fba0f4c1ea8c0703c6332c5118cb080ff185c469832d121e18ac4b285451219008e04d802311b230fc36788d48047026c09f86e1071201fc36780a30c5613cc61f80290d1a209447388fb1132294c3ee87e30fca1f9c2918731130a) (q (ReplayFast.packedGroup 6 0x290c1a389c69417296448a49c78cc60f1c0f387779ad22452334c33303a603444e3438d84722c621c5ca5b09290d1e5218347071a0e2c3158159193219a432dc5190b873654154438b88b60ccc3bb822104520e2a293c4731a950e361a38a0b08b629b41148221071a18ac19981590b3629e452787dd0fd21f8c4c287210eaa1e8458d86670cd2196c2e185270556012c022841c871b0884114845b07170e2c1c6862b066605642cd8d1f149e1f743f487e3130a1c843d08b750cb629e441482aa94f30afc6534a6d88b60ccc3bb4a0b9a3e244a3bbc59b149e35dc45f47298666074c0688a0b07a90d1e521845b027e0d1c3bb8a58868f0d1c44e89151232103c2df8ab9129a1eb43df87f10e522d944428a6586a6007a52fcc890e31297629f8c110839296e249887d01de0fba52ccd9514a50d1e1a38d1f078e116c194859b18ee22c21a3ca43068e1dde3318a58868f347c3bb889b122621a41aa836b003e0d1c44147778eee244a52ccd951499294e2608617026d2936260846f05522f045994a4b84721c4a521ca430c121b844864a438052355c4874a23814e1024224828a938716fc2b5458b807e0fba22dc45b1386288c1e386630b16008a2f9c94f0bee17cc4314a2382b20f1c331802293ff1b8444b49f5898a29e401147a99b2a299222dc9c308b6198c1e387a90045277e0308d4a88b7270c37083c71392198c486860908b52726263848493871b8433188491392213c04c89c31099272668f884c93872ca4425492b8b66163237dc2370df51dd602580490add16962d2855a8b8b06ac05885c48dc31b843ba815900511dd6014858b8c12226a10bc58b042e154a370c92b0dc21dd24dac00d002e2e02495c02902b2182444d80290cc61ea417080290bba198c3918c588eeb00a433187a900521dd4331860b0c12244c09784c51b2a24aa152c4f503b60a923baccb700511006200859d0ee9033e1ae835b10a500b6067802c80db0114036400585d200122cac3331a0505362ca814c85eb18746f440a185ea0282016c3ff00590fe630983f8936713a462f479583be2aaa051c3330f29026626080a280db026403649b187da2ec24d4c0071ba9001661e8004933b183c526414d8c720532495c61f1255264630f8c8e878b0b541e24431800e10c223cc01108f125f60ac8c2e81830bb406046b58c1e1ad2389c60f0e25225630e889492d70ccc563496583e631924adc04f178d1f560ac87d48fa705643e9470b81ea1c2a466c61b1199178630a85e09287185460946a38c3a1a8a225c61d13bd029e22580a692430b845cf48fd80c6097a47ac3571795217e066881985aa0be209ac04f026a02520ebc2bf03ae0f6a16dc2db0625203e0e980d302a9160e2c185528fd70b3c4e741cb8e961c841e983d5057e0adc0e547d18e0a0902391c7d104361c8a0c1c1d301a6060c4b346cf90d603b4367465b87ce0fb42ad41dd86aa21a20c1c65b02a901a60ee805b15ad00b6034822700b200b459f40c18262060c06047d1860a030c1ca43178f5a0c5a3bcc62b07291dd664e8486885b1ca42cf842c8e67018c0ba472985763122385c0e70e151c8e1fe859b0dff2f5c69746fb845e006235ac465166d13b627686528c43135c23481808c0f0d5c3034389846608bc11b874c8053188433183c708f600cc01188390052227435a866510720dec1c18389111622241748619064a04441ae835b10aa21bc36fc0d31a2629cc54c46d183c2034c27a86d08c431bec00f86370dfe00a431081e10e460db436f472397da246443585bf06d62d842d8462180520f1c33180230c42213a367c6cf10d51bee01483c70cc6008c37d46ff8052198c1e380230706007c37dc35706aa213c5f6886a8ccb054c41c40298c5613cc01486530fce1e5c2a083cf194d17160238cb2824b1dd4329402989e618ac33183c708f600cc33286fb004600a41c1801f024a0d5432988350fce076c5904125824a078450d412589e61e444a8868c805313cc3158663078e11ec01986650df6008c37f87f9108a30fc329884b0fba1fa43f187e7130a1d2c3b68797005229f43338c4f07a637cc41d851905260b846ca884d168217140928e0f0f0d1bfe315895a8df7008c41c8153113a13cc37d837b07120e0c444801f0c320ba419182391a22226a37dc89d09e618ac011883903c2321428e85230a8222743158893111e20143cd87910e9625441e98ce90c9d1b3e07f80188ccb1b3c33286e183c20db41ab801f0c6e0e0c36fc6e109ea1b7c441854113622c7a370c357003e0e0c31b836f03c22e1443482bb0fd51b7e0f084f50c651b4e0238045009226a2036c01d00d91b461ed89c303251b3e33280330d6a0dec1c483831112007c30c82e906ba0d6c192885510de044406982bb02a62a645398b1c8d6b0784367885502a61ad44cb83d48d9f0d74556801f02a60aec592889a8d6b13d465a46658066008c3108838821f076c08746219a1e0dbc41a836d03b613d43198836824b08bc11b87c4806700cc011883f11a6049446c862b01b20e562cd83fd1779049635a8125004600cc31088b707221a841ca82d10c6e20fc46986cf1862139c27882290442036440888cb0db61fbc33281550da22de43b489d10d2919960ef853517c61992368c6db0452088406c815516f204ea367c2d101b2) (ReplayFast.packedGroup 6 0x316c5a4809f0501015e19983470d9a0e7c04980570e7210b43a141818a7e016c0c042a783c20a9c01280d9086d0a9e19c801d054e22cc17488c706fe009419980d9059a273c38f8a75088a1c6c3a2879712be240c416834708bb024c22e4437803a2fc448c442d8fb630c219cc01d03c20a9c459802501b20ccc21b88c7085a0ce443586db09ea1f3221bc34702ce0364199837b18b61c7c53a8a84885b078400e8333067219043a28d1306b2221219cc01d11660d1c0b380d906660dec54242a7804a1f1c01283330fd61c6c3a2871f0f2e257c1678387070a0d1c00e8903105a03640f08ad907b6027c22e428183c21c7c3cb895f01b20d1c22e4025827e017c01242658bb214fc2dc87ec83031cfc29440d78aa61812064c37d116500960c08025093a11ec09f80bf8992250a036c589054e173201bc4350dc1009600e889d120620b40c0849d06f610b42308111017e18a43238645006e2e4c1bf843703c201b443580d3101e13d436d86410dde24dc3a281990912344c049802480db07841c0837f06f61184088801d11de240c416846503160dac4428d1305761d0c3a2874b15ae1c44320806d1532030c06480d7178a086c14082670672099449a84e70a36136205fc01d06f611840888903105a078436788c706fe16f41bd8347060e02fa367c01d06aa0d4c43586df110910b600e8903105a22cc1c2811b03c210b42dec86b01a6203c27a86db0c821bbc49b87450f2606642448d1301262494012442d803a0df41aa88c6830306041be847b027e1b3c21688af0d062aba216c37b068e1b3c4df81810da207841be88930c360dfc34185e10cf616e428c842d10aa034c27a89890f361d2c25086f5012616f2216c89b085a2ab2368c37b06fa1b422dec5bd101d1b8600a89b48da30d1c4df86d1068e26fc30d81e10d0619ec6a385190a761e6c3a58d1319511b4630d86830e511b3e0c0837d003a227448a88b30c3600741bd846102661d8c37d8bc50d8b2fb4367460780e20a2a0c0c01d006e060444c888b06f6007444e861b0d0619ec28c835d11ea215468989971311060600f818106ae00741bd81e10c0e0d54689886b0e8a034c3208155022211820c0c35703011176362878916b61b820c0c01d105a240c4598385070e078430383551a260aec43587450e92034c27a86d10c821e5c54c87950a7602c426a845d0301116e27a8192806f18f432488c6803b0d1c01b801d12d6227a0c1c13f00bd00de4b581e109e62bb400e803706f6222c27981e105d2187409f805f064a04440c1845b05761fca576c63102492b9e3f080bd08952af60438b4d1b3a289a559ca390e852a7e3f18bce888b069c6c744238222112a1c4cdd90e8500de00e8389070e0e141e3813f1592108c4b58893100a223c0f084f30a821e6c3c8874b12a213f401b442383c213cc092438992d6222201bc62f0c5a00da098c11b12e5007600e86290bfa1c8a01bc9a5179e2e9a00ec423003e0df400e8347116a0b8400f86310e450076211801f06fa0dec00e84610222007c54f8037026204fc318805f0466060c5e288670186303201bc27908c20b8423d83c7027e04cc1c48bc506d604240fb803704ef002c5a681350592140422c8445085209da54fc64b078e2a7c1ba8131868e02fe23082e102ce1d8c3dd80bf026218142a984330b0a3772557c4c9136d2a7e32583c706ea118409983470f77062c1708b0302ce1d8c5c087bb151708dc5e2472988c219ec25989b6803b0dfc1be8631138e22a40f084f30ca61fa43a583db057621c400e836b10ad108e211845503c20d5443080d30e5129b62d386588f7703fc3dd8b031701108e0f08347027e108c4b38a4581a627fe27f8cf513dd259e1aa805f10d91fce2d1899a8847108c3f985a31b3d1fce15d84228ed7089c2b04423868e04fc2118353087b017c443442388461dac3a1843d05220f6a3b5c0d319e910f6211801d89fe034c00e83db0e8624dc4a88aaf12cd00760c1804709fe034c21e87e90fc6128437a876d02b60664244809f003a10e40d6443d8306011c27f80d312ce1964557877309421bd40ad8199013e007421e81ac8307060c2f3876a8e5333d43c88cc08dc314a429f44fd89fa333a276c62f09d91a964d8855e8cdb1a5c3ed821d05ed199600780070f8917161888313047e08f454f45bd8b8a064a291c76501a22c1222dc42310aa0d64437442386aa0d4c42943838c6e05e42918a45067d0d1e1a38663084602643368383068e116c2de801f0cca0e643a0898516ca2cf448945bd8b7a0d741df45bd8cca1a945948d0511fe20a447585bc8d4b199447d88e7104a22644898da30b7a033a332c13f06661992336c423068e198c04c83470706116c1b683191a35108e4ff838308b619b400f86370dc2208447181e1121a16fc58f87f50fe61e5c3ab853f146e108c2ec466d878e0d4c370887f1a7235c22dec15903c2034439481cb17ea19b4114879b0fee14742f487db124a16f433345ab81a216aa2cac6a50a7d0e0e1a3845b0706165400f4a5f8e420bfa2cac6631a1e165404c89fe826f365409b49ff8cc60f1c01989fe8b2b0d746878d05077e16541ad8d1a8b2b0aec11285948b572af417f45998b5616642104a5b8a9615aa527c617131d290e08d894914c6297a4e3c3c7065100ce0ac8032868f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c243ed88bf044224d412081151ac112e644185451b2a1874260846f135e0aa425d8d730cea04cc08087630e990ae61aa82e102060c1400f821b0c623574441426587d20f9c20c422385762ff4689411783c2007429f8541099a1a6c3c28502819f168c15d8d1314d21d0c2f4862f1262254417c80d5044501e600e80cf0c7a1a0c1b7807910fe21c4437850d06ba007c1be8117110202460f0811b0b7901e6067836f00f222241ae801f044a295c38e893d153622c203cc0cf01220d7400f826506fa18f4341850d022e01e4159cdab1225099631e868306de14340f0811711320aec5584117898211bc4314091803a033c1b78091112d01e66b680790e49033e0678871022e0994444422399ee194432c85e909ee088a132c8b310e2169c68982bb0e8629a449885e912c5088e3b082f9018e19b208bc8b306aa168c15d8c0b14d1033e331816703c2007431980cf10fe221443782cf04460f542de87430222046c49889511102130423781170972264c32685888447033c442863310de21ec43b88010b3602cc3a1893112a224ec6d285930c86196406a80c703f3088431784f7126902ce1c383850126044c3f487211276369406a80b2822f24c44a8893b13f61962089cb1d01263372067c633019e024444e40cf83c209941ea87410e8625244988951022e044c0fc88990b4e033a089c7431262044c0fcc2cf12c5044e260866302ce11bc252874312a233dc3a0894903f2275c449888f0b4e19646af865109ca13dc27486cf0bca31bc1c5842102260fdc0fe876b0d3d087644c889b081e118208bc1e107aa1d044a481f90e8624c400e88f711c6225c3ea8aa70446045c10e82b905661b82132c66302ce07841bd837d003e192468987470e920aec3ab879704c918ce0f087110c6622141aa83d5003e1d0c3188dd88c67007438881e10e52243c1aa8103003e0aec3198ab109ca12f2394c71103c20f543a1895106aa007c391c63113f91c461be859986aa007a111c1e1163a1d0c4988951154e24ec67b821d0446031c34b869f199a18bc2cc893509ee266a37dc5a70ddf089452a46e1954e088c155456187ee158236fc2251ab91b461bd8c950cf21a9628c86738b722c8a335c3db0e8624c44b14131826224ea2dec3d512961f520f8c22903e111fe27884e708fe1a9220bc6731255060e10d8944803b0d1c1e38183003a15dc20b836d06de221c43685738576167c5984417868e060c48e8183068e007409f83c70aee271c17087230b36179c3188d4912ce232200ec3470306078400e83d50e921e5c33587450c821d0c4a8893712621d044a6816711e6241c41886d1123a16f4436836f113e056406c89cf14ce217c3f588ab02b62d6c16685ed0bde0b4c01088b5022229ec49a83270472246c2dd84170ae51b462798dce872b166c55f85e507291b3e3a087431292254418985d78bd2190a0c1cbed030517160e988b3122a341c53983d48b7b13d40e9801d18c1162628c84d993320f521e9cab307a90a0620789c08307060c140868307a60d1c14089bf003a162430e81e10a7613643a483b30f2e318c33d458987a60a0400e85bd10ae16243f545bd803a0d7429489cf0b131c6c3a2853b83c233aa294c2cf05a2228226cc01d17f2007a1e9c2810d060f4c0f08855068e0a044df801d02ce0f543a387490eae1e5c63f81e114062ab42c782bb0bae12262dc8c5087a70a0434183d288c3184c52143d385020d1c0b3801d08f604e4153c51917e90a0600e83d3054e22740f0846111660f545fc8745003e19041404461803a0b3c4be82d915b1117602d80590b8910de689842d8e8e108e3ab889087a70a9c435836b110a0aec00e89190b3e24e44ab83d287a31d041e8441b8ffe106a19cc3b306450a9e00e81e109e63182108c2bb0b460f4c4a9857e819f2b0c38c409f92b2194202bc2e11879009627e84ed179d007602b8347004a0dec1e38167003a15dc4e382e10646246c11c89d2803b033c1a3801d004a24741bd8211013e23241b6837d110e22d468984610e8a0444320880e842313d406981d3068e00942e3889e813f0d1c00e8025013d033e1a3801d004a24741e3886d019e0dbc2bb40cf804a0d1c4368347003a009448e81e1019e227c06c8210819f0d1c012801d06de247204fc3571239015e0128347013e0c1c00e891d078e033c44f857701b2015c49887cd18b613d4464835d10d9015e0f08347004a23cc48388310e861b6c58e829100ad08461ae83711192221c15d8b48819f00941a38917013e187c183801d123a26fc1bd82e1064a04cc3dd8bed10d9027e1a38025116a007448e837d11920d5c44f80d9070e0e141e38d2b0fd61c7c38d895f0f2e1d140f08347120e20c422e402588f604fc1538025093a02fa012c1e1004a033c00f8c5b0e3e1e5c4af8a7506fe027c183847b027e084406c833316962dfc02b40cf868e0dec012833301b20a9c4df81e10d06059c33d85190672033c27a87cd073f1e4429d433983c2009406c8333057608945064281884622aa04fc025013e007c1bf837d18b622a445288090e3e29d40f08056813f009415380d90666078404f835d06b6215c43884f50f9a1d0c689409f804a0ccc3f5871b0e8a0f6c38f8797068e059c1bd82a7137e1a0c33d851913120aec067405781b20ccc0ad844500ae) (ReplayFast.packedGroup 6 0x1e5c3a287e316fe07345e7401b82b602cc00f82d1022602443318167098226bc6ca898f0552044409985190cea1d8c05e890311de20b400c81e117ea01a400d853f06fe0e04388879a817b198c0b389af1b2a0aa433a87630a3213044c7813308de007c03c8631017a07844ca84e509f621f43c540bd8cc6059c4d78d95055219d43b184c1131e11bc252838b09ca0acc06189e9092e352c0538035033a09dc18e841504be0b0c09a40b382260244331816700f204fc32482e907660ebc2258763016602f43f0826f0b9a260c0e289790a6102ce331816707661d8c22584c108de22544ad855306b2268a048c15b031e02cc00f85290122229440488a91166302c45781e1052a15e406880d5018e0dfc1c0820281230df404881e103f1024604889148583046c36841f986fa16f4023811b11f6239c2bc40b382b60e3c19b818f0cc6078416080d101aa031c435885d0ffa218443388570b360b3c08d85bd01661d0c498895105ee164c32181f90cb10e7e30185ff15c10b0616088091152215c45988af09f6166c1cf83d31336148436642c185821a7c08d8914871f0d6403c4069857e01a21c4c1670c4d0b060f082cf0d3e24ec56a804702361c6c16c88fb11ce122214ac1e102b20be438b871b12921d145cd8ceb039a0df445288a90c9a22ca0c7c13f14b2044a0adc1130cc6059c03c813f02b6063c3af838f003e0f4444e863103c20e24160829487130dec1c442c18c620b04331816703c2190c2cd87e717a61e5c2dc85410a7e139428c86810cfa189440a45c58bfa1a021e8c6e106d604140788019099a1e2a0c7c66302ce130423789af094a3654154898f0a3219bc33a81330ec60f4444e87b70b3621f41cd84e510aa31e41ac8d5282b7044c03c815b0b8a007c3948739018608cc1b58305059a063c459886b122a0df432a418f81860c1416681e10c621cfc1be83d50e821d244a487310f2e1c6419f8867031e15021c4c38907a904de26081368b8b01e41c7c353113a0d6414ac4cd10a9056e089807902b622cc44e836b0c6621ac2e2865b17e9056e089866300f2175c00f87290e720dac0ad418189f615020adc1e10c6228f439f837d05ae1b4c1ea87410e8a1d244a487310c821e5c38c838f06220cfc19e815b16fe219c14a817d03011cfe26688568e73222444c837d05ae078456d4729827e29622ebc11300f20d4c44488051126223c2eb889906b221540e98d0709f61b6436d86411292298c4a887450f26249c32c83db124633a22ebc4c108de175c6698497088e0d6428a852b0b85175e260813f08de198c0b387a88227007448781130bae0074061813f00f21b8444b8cf301aa007403c86e1112e21941ac8729003d080e10186428e530b44318801d11c6208447b81e10af20dfc1c087288dcf0bb43734729803a238c41088f70b36190c53487e9057e1c463908c168dc308cc5e246558e32252c55445d7803a22b4089890f11c6208447b80790bae195400f837d03c215e232ac01d115a007409f85d719e60d6443245d7803a225c1a986e1003d044e00e890f022601e400e865511c6208447b81e10bae15e41c0864c8baf007c225811102aa1b6c49889510bae0be2089c01d121e01e400e8655115a24ec38d87e30e8a238c41088f703c2044c6754655803a225c1a9801f06d621940e9801d11c6208447b84fb0a821e6c3c8874b0dea25440e6865507b51b861be86310c8607844ac46d186fa16f2367c2d103c2257456a871f0f2e150427581808d9b0adc15f86cc84070b440ac87dd0fd21cc43a5872107b60bdc15f86c105561b9410182010d2a0d0c235817e8d3f25cc49d4607846a181a1cfc0d109f628e41cf464d92ba0acc5a4871b09ee13a454f457985a218c41ea87410e861cc44988951067a0cfc4ae8a5713ee19441008579015a134406a87ce8c670df4532441b87fe016420d458981a224ea244c7450b11088e1be8add12a62e3210eca390f2101e603c821d0d06088a1e8c2e11582311a10ec48907a2087430e8079027e1d7c319864d086e214c4408b99110621bc2a2840f01a20a9c2dc8d9116d215ac2ac8a5f0f650a9e31e82a68c9b18f430e866305c2015c5608bc51b0a09443028b530b06251c6358be8891326bc1e8c01d0d3d0ace4fb896112b90876319864d03a61b3c244821d10e2222406888b115360894698421d8d9e074c10e88810dc221ba10ec2b30576074c341866302ce18f4370889b0a8a1b4410e83d085670acc44c44898d06198c0b3863d06ae28f43888871115e22c415d8545081e12246294711803e0df416b871115b62202388c01f06fa0c62370c0d102611b3e00e813f14b21a7e21b887e8c9b18cc341866302ce01e400e813f10ca214c42b82bb03c22964433811b0c9a0d5c42a8d130b7a1d2464a879718c51936558801e8c6701e4111c223099a10dc44245898fc6044a266c59b0a9d088e43588530b46088a15cc6790d4a19ea03cc07905720dbc31e868306ba007c30e801d099a21fc43788830a1a26bc0ac85450cc222042c7840f1b2216e4153c5e10cee0dec15344cd8d0618f400e84cd0a1a19842c78222899b225c48684b9844a24fc54d42b9886e22142cd8437110a007403c887f057221bc0ac887b10ee200418388830a8a12e4440840f1366364467085c10b760ffc1fd84210ec2)) (q (ReplayFast.packedGroup 6 0x50c17d403f807e21a448c89c9099a213201fc03f06c2246c1a388d6887310e423bc91908c313cc222c3fd0b3619646cc87e30bca1e84371443991ae007442683471236250c262891308ca0dbc43484f503b60ff46e3442b85d6091c47e82f48847049c1768e0d05e9105e19f896d0ca10fae0b386870cf50f4e323864513d90f4640188b087270d1c0b34315868e01a448d42fb909a0a6602f8068814707c4051424383aa16aa063c0c71031055e0ac8475096a14ac011409d8236036416781590ed21dcc4a48a630e4212846b683150a2e0bec0ab8155088a0a6404e8081081e1c1c121412988ee04a425d438f89f629b2106cd4b092e0024106438b9ade1fbc4a88764862303dc0f78be6836311b42358ba917b21692091c315062206c4091437f85ce03c462343798c8a2ed433c43398a520bda13ac64517b9086613a8874806f086424a85f7006d0c3e00e8069122226bc48b42db8c16298c4c28b5e85b30bdc17f82d101a20c3c45b42c1917e23e42f6842a854f180c2318981064d0a7e2628a710c062a9214bc63717590a56097844a84171a0c105428386f60b6a13bc0d11a0d06de2908179095a25ec0db42758b5a1ae2137c2830691093608d8a6308c2207c6f184ac8423272c17e420b8066236a089cc090cad029608988d301fa204c6c280a511b2044c469859b098e03f4105420d806a015a105c9d11ae5029608988d301fa050c05241138416044c46c8d6511ad044e05283fd1286131446a8465041a12040898768841b13d45c3411388f6044a052c0231b6e375c26282e10149082e06180f510b62a343b7876d0dee1f8c10588d9041a198c6e68022841b0ff446d8943098a235465688d68417166c32886590c6213ec45b835510b508260ea8a448407017c46d41f9926e254458a41cd8c3a0ce20d9c5bb14b5066e168896282732e3441a411394c6185434188d311ae1ad428c813881730d1c488801d10a102ce059888d017208b40ac811301ee008c1bc8143898e250a089c0b9045a21d4059888d0186086c0a188db0d42044a0a1c05f0166223405c822d10ea030c10d811382260bfa05cc0b300761ee405c80eb0176050c5648619031f0944193414381662234061821b05fe1c7449e814311b2348446b414380761ee406180b3111a086c17f871f14ea03bc42d80eb107e02ec12888d70286130431188d51672341c451418987260cf414b866682b7166c6ae8a6b04e9050e4a188db01320a7a089c71d127a0faa06bc63d004502fe21384330b6902ce0788e12814f091c23c4079868e1a2443a40578bea05c201fc10305c2187403c8c3d007e361424c403f82060b84182803f06aa01e40538409084e110402b80be80f31874170850b0a0e01e42fd8037091611cc2ff836b0a1a040c06b8bc5136e02cc105841681af187454580c185c230f45c0407983360dac1aa850b0a0e18741b082e10206062c08980090026030400a89bb0c8a04cc30280d70b0a1a0420480788227187417081130c8a18142a88a8b05c230f41fa411389ca17c450088e90226045e21187e48227194c32c8631172101e6081847309320b840818bc5043614341d9837b06c2066c4dd8127003e01e446c845111ad01e602f836b0036213c108883680af040c1b0861d05c20d545a68057060a0dbc1b5819d1316361410d849907ee01e206bc53109c610cc06b4079803e017c0898079109e362441b411391b221d431885a30dfd02fe30e82e1033e06241928327187a2414126824f015102ce104820d064501be0d987d480d3006c341866300f20f1c09f806f06e202cc05f89af03ee07841ad801f05a201a408980d1022e139417c813596421c7a08bc683140616bc14282870512116456a805504be02a40288249120a2cec2f0411382b21a0c331816710d237ec2a282a70b7236445b4856b0ab236f43d9406985a2078441288fb10ce034403482f8817f006c03c806f0cc61a0c1b880b3027e29641ad81e10a52007c31e8167017e044c06889e505f1044e0f082c110ad02fe457886706fa19a2059c06f06da198c341837102ce2014447885503a626bc44d88990c1e151420782a70b723644629856b0b3a164415b82bf0f622f245c1406f8cc6007409f88f710420dc443281d306b6007c1b6889719e602fc24e895d00d32d2438d82b70d9e1d140e64045887201ba00dc15b012202cc00f82d10036011448a81e100d221ac48c80d115a62b54089837b05b101a60f0882d11de0b4400e818b00d214ec5fa87410e861d143a4851b0a421cc449889d70c821e5c17b895d19f6150411080c70d320f043c2833f0a06179431a406983c220b4477890305a205641bd837f0702246408980c7026a01a434e811701aa33b208bc40f0e2e1c7c40f87590f2e16ec20c83fb022d04d6207811102860c8464882390b2e1d42089c2d112ba2b4c05ec717022225345258320808b007c0f0804501aa031c08980d110ba1ff443080bd0af1044e00f8045018e03540f0863105a205640c5813503f202f429d85790e8a19045c540bd8c6207840fc815905a204d41bf8381017a063c08941f996fe37643c8418f808e012c0248d61105104d65b987dd0c85044e0f08631040502f641288fb11ce244c6ae8a79183101160f0863105a205645a4895d05662b5438b871f0e3613dc274804516e6) (ReplayFast.packedGroup 6 0x21a41be84b6843b00fc44d819511620b3c0c088d7110634dc626886906ba23141be8256832b060446b803f11360564011821d1232033c501858f032a220c69b8db0832b00fc44d88ff11d620a41b8819510d1087601f889b11ae13cc0c0827d10d2037410e816484fb09f469b803f1136235c0c084f3047623fc4758829055a0d643ee87e90fce231439887210f2e0b4431882b314ae286c06f8cfc84fb235c279827d030200a415181c903b605d443484c51226119415687e30eda24b2156c4f303ca196446285a303110a8e46f854084fb00fc44d81590132008a0f2c4f313ed0266031809905da0bd20c0c181123235fc46b4181807e226c46b839302b2008c06780d71406163c63e87931b1905a62cf8d4e82cb076c0c0410b83d605944f540998c3a20ac03080630f3224143b140339056187c097896513e627ac0f5878d02da01843cc4029807e02644868029109a042c00e88d700660da448c403381322434014884d042e00fc563889a80530ab42718099121a030c1ca8919055a026448683fd01862a3c3b786f7083e01543b687930eae24f43b4898514c604fc01f889b105600a448d8167137e250c50181690b1e176c5508a6f0ba20ac410d835b06ce0a242d685af0b72097c4f684590cf219dc151852d0cfe24141de4029921a00fc44d815911fe20a433180290066147c5f28351149214fc13e84f5118a2d645b781e4855b026448682ad007e226c0ac80cf123213cc06181f90bd2179c6998ae50b361dc20fcc4f303f21e4429b85191b2a303451d891310f2118c26284b4855b026448688ff11d620a4426801d11ae1a243438919123613cc15640cf8d121a0c01140998692244c23784c110f200fc44d80cf118a0b4406182fb11ae122410b82f90e361f8c04c8687136e1ea204cc913123618dc04c86431231122606788c505f6235c43c80f7197e253c434891b0d12246456e87dd130a244c2608879007e226c0ac8a171b2a22c44ba851903190bee48984c110f2030c01f889b068e246c17d80f710d21224196894f116236544c84489807e226c4ae871b0e8a2e3450b837d11610d2606788c5018600fc44d8349123218c42cd86430fd21f9c390879712ba085c07b886909f60e6c5f288d7197e246a1a4c03f1136033c46282d101860d24434848908731a241e8884d098e17ca1e8c03f113604fc0ea821702620be4458871f14ea1e5c0aa853f0222146428f89eb12360ea42c3434981ee213410b831504f70da446b4217909a00fc10b40cf8692213401f80cf042f054c02f891a819f0f444588619007e226c13d8883042e24641a4884d018623fc4758829019e235c50c8111069e21a40ea84fb14721b6c0aa43d1807e226c13d8883042e24641a4884d018623fc4758829065e033c21c88d707070d3c43442178692213401f8351042d0d2613d8883018600fc44d80f710d20d241c188b108720f4448c4439991a0e3a1e8c03f113605640a1835100450e0e07d80eb0f3200fc1c1889a869303ec075879901ee09ec061803f11360d24458838385de056412381cd0d86008a1a4c869110600fc44d832d059e235c1a88919071e1fa43908d9684f700fc44d8359069209ec3cc81070706200c458832d069a235a1c1c35910d200fc1a4827b020e0d6c48c84fb0f32030c01f889b0b3619643f4872112760f421a4c0fb109a0d341484343807e226c51c81310db622c40aa83a105d218645414291807e085a13dc03f01d621341a6821791ae356418a420f88de130c24a41dd85a20d0a0cac4f501ba2a543e687730e861e443908a81171a26246278291036a01fa0c4c359110504762c984fd09da330a01fc383007e24341ab8476807f0e0c1ab838305c60654239803f109a131c08e403f807e062446b83470036246a0cac919041e00fc0ca81dd09f621a20eec355070500fe21c818911ae00fc41589c70b2e21320cac5790b4e062446b838305c60e4c1a3891b0c92181410b85430cb21fa43f1874b0dea1e840ee837b06920d540bb88691086076c0ca8a81018609ec2b0849883bb0e0c0c488d7171a07722bcc88306a60e0a107c38305c6062446b8393068e246c32486050af2083c2d280fd05f516961c182e3060915e617186490c0a154c1aa89a28873062446b838307260d1c48d82fb05c61924237860501fa0d541ab830519a6268c4a343838312235c01f882b118a0e4c21c8383123218c42bc80fd098e190c3f387971b2a36142cb89df096a12540ba851909ca072429e4597898e03f46c2820c8af3062446b848b868e0bec48d4383891610e2133c4611219076631784e90c9d063631b89aa8313062448d818d069623141b189190c620d7c441836110d213ec65f8cc7121906260c4835f11060d8c48c836110d20d2c462803f11620e441c78a1f1add0636426835f11060d8c48c85a306c2360a0c4c36312320d84434834b118a244c0c4891b0d0e138c4d7884d13f224320c4c91306be220c1b1891906962314318803f11620b5c1b088690dae0e441c787dd0e6226141c18a4703120cfc53e82670a320e3c3f387970fc61db427d88ff1052170c486854103b206343c344e3922621e454344a58c3619e2250c4f50d4d00fe01f8439921a10e41a5836106c60d7c46288691232220c31884f5198d00fe01f848b86c6122646b83471236))) (q (q (ReplayFast.packedGroup 6 0x226c01b81590046235c0128029098e144c0c5890d098a244c232802109ca23ac4148a1b0a6e0f2c0e8851b01120ecc46282d113ee18c43ee81f912de1cc406f80cd067a0cfc10283c0811300a401284e50a6e146401b803f1136056401186190c4a2c0201bc0250052131c325850f098a244c2728af3006e1e4429b8be50a32246c1d4868707c60a8433e4037804a00a4263864b0a2613944a889f7031100a630c8307027e008401f889b02b223fc47580371232166c044809b078e00a404c83350f2221a4397895109dd026e48c8021004a13946bd88d6813300fc44d81590c3200dc0448a171226189c48c8687023a0c4448d878f0c06118c0c0408984ce246201bc0cf0c4d00a66ca802509ca32fc5a3809912350086044890d007e226c01b89190052213401284e502b223ac41480cf09c6119411d83fd09022f0c3b9876f0e961c8449e880d0136008411088830d221acc02e809306ce235a044c037123200a4426803f1136056404481430045026e4b182250b3e1d3a044c029109a00dc48c802509ca00fc44d8159019e32fc27189dd06ce246c458888317ca0b3c6ad8962806f00942728037118a18c4014884d0136131c262890d0112244a04dc03f113600942728037118a27dc3f187e90e420b442cd8a570f420acc06186310052213410e85571b32243404d80250052213401f889b09ca00dc46282b3018627dc3f4872114ae0b443f187e50eae166c2e885b90fce1e5c3aa863102aa12344ef8175039215020aac029109a00fc44d802509ca05643ec849708de244c5f28195123601540aa421d818600fc44d802509ca05644b786e308c611f41fb84971219065629b841d083e127c2ab896e806f00dc13e411d898e00942838cbf023a337c0e28532823b00942728cbf12363654154809997ca244a01bc037007e226c0ac8029109a0d3401188d7004a139447f88eb10520264458859b0cb21e7c3f48359057e0adc3a5872110d2301c03f4037869a00fc44d815900522134011864911ae0094272859b0cb21fa43f287e70e961c843ab879701260e4c01b82290f3e174415b85b9023a0be406181558a8214dc0e4851902ea189433b411d8c9200fc44d88ff11d620a416787db11621a741d982951306068426d8ddc806f00fc44d859b058100a60ca811d121a00a401284e502aa00dc48c868712361a343f38797004a13946ca853717ca1464154891282ab00a401284e5007e226c34486871232246c51c82b30d1a1b6c46287e90e4224ec4588619143204440aa81d507050476014803f11360074563881b11ad00de01f889b01a2036401b40298522087448689af122600a448c811d10d200fc44d80d106a2231416883d0843b047443481d5007e226c068802509ca171a08ec02912320094286890d003a09ea01bc90d0a1a21a2014c195007e226c01284e5005221a406881d5147227ba014c03f11362b1c48689af1226009427288eb1052142c28383651106168c32c87e9043a1c8448d816707a604746c585e911b9009601b8919005223142cd82ad11ae00fc44d82d1004a213410b84cd10d222fc112836511050ab6012848a805300944268217032a00a4012884d006e246401f889b042e2b1c37e834f10d213ec06881d5068509f644185a3007e226c12bc2250581087631587dd130a2f543f387970a3e2f9429f84f709d2077c0e78be2832b0c5446b4037807e226c012884d005200dc4868217062a235c1b4886901a20d4446282d108721bf2050c08f157900de01f889b004a213406c8217003a235c1a888c516f61c7c4af8b5b0e3a24f43ac803f1136036447f88eb10520ff454b8c9f083e00841108b9480671a0c6c54025805200fc44d8159004a243466984c70936205424a86030bee11c40198023014224640678a050cc2362c2c08036814300fc44d803311ae0654458832d068e00944868029098e126c1fb896919a61bf40ac88ff11d620a402b8055083e1d443ad87530eaa2524531874b0e4225443e18927012629046d2893b0b26020405087bd0b9233742ec4195804a243401484c70066235c24a803f113605644ee80cf1232008c301859b07360bd404c8ddf10d100ce012890d0052131c24a85f708c6180c37e803f113605644a78cbf019e246c48c803303021f7466a41818a3e298c4c284a91ade04441bd8324806700a401f889b02b2009448684c7092a17dc4a780cf123232fc48d849b07ee25a4669805700aa107c66c8752804b00fc44d8033123200940b4c159019e138c1b4886915ee1dbc49e83fd02d20d9c5374033830222c430c8029004a13cc41580331226119461f891b0d0e0ea4530890117760ba431888c48303009401f889b030221a406e8195110607e4318834d11890656279803f11360b3c0c0886901ba33e46cb4181804a06041a78365118a220c0f285a30fc600fc63e889a830300fc44d82cf09e6009412b818110d106261a788c483030d9444185a30cb21fa4390811d807e258c44d4025807e226c47f88eb1052235c0c081951162087448c84f30476095c434827d01be009438d87271b4a04743a1895107b22bba08ec03f1136056447f88eb1052024c6038a4101421a741be866d03122312012c7450fc6301c012811c84fb33e449d425781ba33e41f8421d832a22c446b803f113608741ad8371118a) (ReplayFast.packedGroup 6 0x1c63340c1800e2b0204dc007134d02560038940811b001c6c0408b800e24ba041c00719e1014e00383ee80a3001c217404f800e0fca026c0070849010e00383a6807f001c4844037800e2412019c007076900be0038900804b001c04a401b82c204bc018401181a2307a007c00f068e01a43c0400f800e003c00c83c707e60fd41988d0d12420d1c6108780801f04fc1a3878100be192c1a3801b0f01001e0078007002200fc3e280370f720094028878102ce3292012c011001e001c01f87c5006e1ee40108025060e0234045808300a600bc33185bf16521ebc63989bd009a16c2017c6230c4a00440078007007e1f1401b87b90042151401286110f02017c017804f01821ebc08d8cc5081e00cc15c88f1047e08f4126801906f60e8c36c875106d2007c648878b00b2075468381b7018a010a017c02f0c8a191c21a404f8022003c003803f0f8a00dc3dc804d0022001c0078781009e020c046808b137a16c4010404f8022001c0078083011a022c4de83fd007e132402f86250f8a00dc3dc80210a8a0094308802f0b72233404c8435003e191416b84a506f6013c49c8ce10f3a15a45fb404f8022003c003803f0f8a00dc3dc804d8b36167c00c83670e9900fe0088007001e00842a280250c2202340458083007e131426386250c461ebc4de8b29081e0ff404d8465019e1e0201fc011000e003c010808d0116020c026804f02e6072402887811976250c01f8019193626f2028c011000e003c010808b00a6013c3318b2900a21eba060c053009e130452740518c2e05aa019c13f0022001c0078b29081e1e0402f868700a100be2148427011a0044003800f005e1ee41a3878102ce00dc3fd80210b9a00cc417859b007e348c3da403f8116020c026804f098e284c25340338c7a250c2628032806f0044003800f068e1e040128307138e01a2017c427011600bc2988827002210a4046803f0cca00dc30a868700be00842e6840f0cee18f441780518b360084012861300a20134126879d0f7e03346904037806e20ca01fc427018200fc41540c1818200be08e802f0ff6131465d402f823a1a1c008800f000e26bc3da83fd00a201340108545005e24e42af859f043627143a6402f804a0044003800f023a1a1c04684290b9a026445d82d70042184430b89af0f6a0ff409f805f102e20743ce87a512921d644af841f19fe11743c5837b06d219e44178629005d047630b8011000e003c213808b00a6013c419853302d60aa426280210f6a19942df8011000e003c5f685b10f16166c1b4882e8183109c0458531104e0044003800f197e1ed4331809b07d60e8c45d80c1105e0d8c1b483df15fd030623284f30c622eea04dc4650c5226fc468882e81330e8c32484a4807f20cc0458053009e14cc5948dd1104d0096405861910160044003800f0132026c01f802501321a244d78827006f2ca44154025806e0044060802502a61992012c80b009e014404c80250022003c00387b506420dec31b803f00a60a7c413851f1456312c27a811c8183202c04c8037100e00941688011001e001c3da803f01821fec02880530022001c007829f104e31d408ec3690f150306405804f00a200dc40380250022003c00387b506420dec5bd8717130a047204cc011000e003c3dc83470022001c0078781007e18f40038011001e202c060880702b21ee4341805300a200842a2809900be277414f87b5104e0ff4232840f019f1f7c55a8b688133202c0298021009e0144190837b004a0044003800f00d21fec4ee829f01321ed4413875b195d026e3c083a915d500fe417809b006e201c01f80cf104d04765958020819f204c405804f00a20c841d4883306f6009416881590c62205c40e838b1456147c3fb87ef0fea1cdc4a88767067e194432984d108762e8c256840f1055026e0088007001e0d1c3c0809b0cca0f1c01f880b00a226841708c010035026e41780250c62026c3f28757004201440268d5d0b36033610d825f0562176a04dc08d0116020c0268011000e013c0078add03ca1e2c50989bc81330134027874b0e420f54645895c807f20bc405805300a20044003800f007e1ed404c87b9003a026a04cc80b00a6014404c809b853e1fea04cc03710160144027809906420ea40a98832813300440078007007e1ed40128037100e0564405805300a2013c5bd8717130a0c9c190860306f60ea425f88330a3229f201fc053009e13044c740379016001c4908c3c804b202c046808b010601440088007009e003c57482e90d4620cc012832b07420d1c3dc40258c32202a011c62b13c100860108217004a243423b8025121a00fc44d8021004622c4196816911ad00966ca803f1136008401188b1065a235c01284e502b232fc48d80990a3e2f9401b878f123226140c6835111890266010803f1136008c458832d11ae32fc2638025122621e4044c2a9131e04b460a4037804200fc44d802311620cb446b8cbf123618ac01284e50b6d00a630e863d07521a1433d402380420094272803f1136056430c8029098e131448689130046246406780370ede1db43ab879317ca246c248808911ae150429b83cf0a3231042ec4089892218644f883a909be0da41f5848f0a62023c2e6403788ca0094272892c804700a4263890d004a1394011879107fa2bba011c64b007e)) (q (ReplayFast.packedGroup 6 0xcb42a287170e3e1c7438d894d14ea1d6449e874512522cbc6038093082e1ac413b805d19210bee52982b9931e25d40ab8482852301a444f82379122167c3e089d705f5079e034889f161e244451a8887030a2a7209bc465081e1492041c159159d01a60418851026e00744888069046e2f146a8811d0042079c48e836d110e0b840b3837f0576167c26085db037a245c6be87bf06f6103c4a68a91064508de03481e7123a0db4443808310a204dc00e8911020a03c400781670ec60dec18c41e783ce086c11988870b4e0c442bf87e30f420ae20f3c069026e020c428801d12222f1408280f1001e192c1e381e7052104de46d8361046e04dc48e423786c6236a09bc86d026e236a045c61f00862bd40454137826e0d7c443413781063172034c08310a2104403488db06c221b41af8b7d110d01a60418851138e111411b8911116a04dc48b84e111920d541a9886d110e138c03483da89c710443a18951071d13861be82d715b511160418851088a21b41b081e111b5111604181d510a1104648e808310a208dc48883631a56236c45a835706de2324436837d05ae2aa43a089490e32245c09bc167026d0c464368083099a214211bc08310a2007411b88da855b24dc4eb8bcc8107020c48882ad110e0dac1b6886d123a13fc22242ad855a236c041891107fa10446da8021122e15142078dac855b020c488823786c20d8c1af886d123a221c27f85a70559020e07e811d010608dc643408381fa0c142fc8083123a0db41b1888711b610444a7408381fa0c14325811d0bf236544a783bd01061a2a074c0e9024e0c42073c0f301ce1e021dbc2eb05da1e020b2c3b711a605941b1890e89bf28dc4bb8b2a853f0c240104165876e234c0b2834b118105960b2887f076e234c14f859f1042238c3918bd30f461f743f18293057a298c3d080211a4215142dd8227043e156c1fd84a5121636d442484cd06c22192252c54503622f241e843b7876e23041a3816702ca21fc44887cb0f821f243a589510f2e1c8c487816510fe244415d84a5096f0f1c0c581db06ea0f5c29f84910d910ede0b2887f0b3e0d5c1aa83b7121d12a60bd817d093d129e1c08c04876f0e6c4324165876e0d4c460836d121e18c40b28642876f0d7c46941658fce1e5c1b5816510c909be28184350f0507061c583b70d02070413744a586de2192241c12d0a6510461e3859f0d16224424187c110da275c2b9891101fa131c32f84950936180c1fb84110609120e1b7868a8707083c4b48056852f1e5c29e4069868e0aec034888680b3103c3ac8767192212ac256805908da148434b83f281c30b440ac80dd05fa1c5c38f894d130a257c24185eb0b7e15b414b8b1f04722a24070419183220e0a0d8c191036102760c8809c894306445b1447f832211fa24fc1911269072e0c881ca80ff064403f448f832226c2246c1910a8d122e0c886dc8617064418544898322307223ec19119f911de0c88bd888bb0644593445783222f3a22ac1911991114e0c88ccc8557064415540e58322039221dc191175106b60c881ac887306444d2443583221a3a218c1910d3510be0c886f288430644210442583221b02040c1910101105e0c886aa87eb06443b043f383221a72105c68904150fc606e82f309ea054c2be84a0820f062c08343ef89c21df21f5c0f506d620dc00e8874856b170415a85d8877b03f4263820d13d22f120c8c3eb03220ef448143eb8bba064448184571a2d0e9e2378574832300840c8889307d60e9c1a389070d060a646da8844874f23ec010860f0a8a0e9c4a687bf0322224c1b6887b11220fae1b188ce813b0cbc04e43e18c62105a098c32f02610f7e197869e87b3012470b4091938e02421dec3bd00410f4e19683f087a3183c59b4277865e09da050c3b901410f3e30489c2853304fc14c43cb8cc60faa14bc60d052d0f061978d6c83370cbc3f5419182b206441de890283230f044678347120e06440ac814303350f060c881590782241c65f819a8783114c0ac8ab90f561eb44eb87f1153621ec22a8457143a0d9c481419183220bcc422805f02a6241a0cdc19b11ed06460c88159077b115c22983b58b3615146c8419b88ae114c2a283fd16d106460c8878f129a05640cd419192062dfc1da819105a2007c1ae835110c2076c46743b582b21c5c4a6819b8a8a0e9a0c8c4550a6e2dfc0cd886103220be20cdc35d117a066c1b8887a874f114c22b856a874b13dc2a04395965200821c9c68707520f8a1c5c2c9058600920b1c0cf0492058c4f543838a8a06cc551856b0ec20a6c3e84349824e112a1a1ca7705150cd61768dc2865713fc67341f383e61cca18ac2e302790c4617089eb12ca033c0218acb02d90c062a2899f14a90bee11282b994aa0082156cc6d00410a860308174853f18c414ac34b003d0a4630c8bae84fb0554516427b80c605ca133c5f70c06033c0f983a5005d093602183e284770f8404d821d82560c8210bc431040b04ac01241f98a8a00820f5c2d112c61c7449e8a9b004106fe1998068836f059c4a7419592720082041c4c10552060465d81c5149a14cc04184db01fa083a0c6c40f0c1e0c020c4c05b0839060630b84c11b2a263a0b5ca63129a06fa085c2790b65001e003810a82d3001c4c54155800e162a08ec0071b09033e00381ea819b) (q (ReplayFast.packedGroup 6 0xc40108071112e021627a813680eb279c0b6806100e901c601e89e700e201d63db82ed145101c60308084807b01d41238071006e00f4045889709ea00c409b8020811701d41238071006e018c04587b7010b03ec042408b80e200dc03180eb010b131c0b8407b867617a41a0407580ea01ec3db83350c3a01c203dc61913e501d64d4800b06f601d401b8415007a21bc263889705760a9203ac9a90073001c4fa40318072131401c807b00ea00c401c861f0376365455284751bce14ca018c075007204bc0b9803100c605845388249004a071c03dcd9515f501d601c84c514fe180c6e54071868e227a01ec8550e16383201cc0e100e200e400582eb048e0734461802107ee026c48a8143081500e6038807500a600f40aa80210072001c46a8bc51b52226203ac07101c2002417681270692039c503807b084e061c20580eb137500e603880e10c3a220401c82ed06920cd417a82c900f6094403a407b8012102203ac429089201d41a14039910201c4070807b02aa014c01c825f082a0e2c01b821c80732204070807b00e200e401e808b010a219c0b4821702ea0b240548441098e101a042c8810042151403883f7010a0d6c48a859b0ab61e843f186ba810b0084038803907ee230c04d8915010a10a42248a7704aa0a2a04dc5450b3618c4357408580e203840a1840680e3038400388d5004201c417a82e105da0bac44c807b0f5e36a444082350116009410b812b10ce06144858dff013501c6010800711aa01c4440859f010a1e843e18890810b1bbc49c8899121637fc242407180c6021400388d5014e03a411a8071008203e40b78d7915fa2262074c0e10c3a001c46a87af066a0944073886701d20614131889881d31ebc4858dff02de149a073c0e11af2108a070c00711aa0d1c48b409b8f5e05bc157407b80c2018c03d87ae81170b0c1d8407b85d60bd2021c121113d00ee16881f4805f0fec2d48ce0803718ec23581e880231a243134007800e04bc4f5802f019e07ca003c01b025600ec003802101360e4c6be84c70222004410d804301c2103c28b82cb184d010e01d801b024e004410d80211bfe38441fe85451132157c3d287a112be1f8c54a8867069e0da400f81e5122900ee00d801104360084021803b04ce05744db89e90d0e1a2403d404384b6004201dc01b0256026c008802102ea00ec021802504920c0c30c83930d861d8c04580e8807700440ba801b0256026c10d802107260944361803b01ee0da403dc0e7122e2bc4488403b803604ac04d8393002200ec09380e9046608bc026807a81d3007c008803b0036049c10d8021021a277434480e708a22472073cb290d26245203dc45900f619fa00dc9eb019e00bc0b9802f098e006a017c011049e018c0218320803727ac067816d002227ac067802f0042006c48580e196522442017c2590725006e008803b0c32286400f89f300360edc0c7401b8042022c01786371652006a045c0e7165235e2017c3bf10d9006e27a80110076186410d80210f5e245c07480bb01c22262008c021003600440f38239048e022c017817302da030c0b182051af237fc433825710461eaa102c08b002200bc0f9c4c502e505be07580fb0f5d022e0f38249011605ba0f3c08b03ce026c1ee821c82df04ac18f8a610049058e00d808b004218644a78b291222118409b891d09ea0da443640118022058a00dc08b00360bd41d48a6081171a1c312823b0472091c124816f0036033c04581f300420f1c1028b0f01ce247443684fb0b3619643ee894d0e250816312823b0472091c124816f0036033c045839503e700846bc86870d12219c48b891509f63442045c12f04f6022a0b7c0cf03e608140b7423b8476097c017c0630086006c30c802e84af2c6448b425390ca243c2cd86ba812b136c298401b8036025412f8163063a0c6c1f1862502e5093648780fb003102562fc82550129006e2fc801b04a6025200dc16305da0bac030801b07261e0200dc2ed05d601840108b290f5e131400d41e784be058c031824c83a7074c0688b4880fb11cc0274011858a033a002c35706c622da000c0011239000e2d382568003059c3448b0f00d2227c0f386250522221c1b8886d03b600846ca82fb116a000448b8a17131e25d442881110a320ccc6518010800322d40ed8069113e056420780010e2e1c7c531894d0eb21e5c38984190a8208e41fb84e5054e124a000c5450622103c45a8069113e076c0ac88f31062000c2bb885100fa000404b82bf0546298c4a68ad10e2608e4153800511920b4418c841919c21d4c2ce89d7032207fc2af431982b20fdc1fd84970322030c0ff82fc85471d043a8878f07ae10642a0837b07ee13940178603092500062a28069113e20c420b86b100021d443ce8c91165e0172000c83101021c1c20b86b1081e1514034889f02b2298c4a68ad10e2606cc1208b57000207fc1fd805d168501f6207854502b201f42908a5d0a7e1e3c3c8879314c625344eb875515a206cc597841900ba0fec21a86b080071514188840f03b60564001807f0a4214fc3c7879b14c627340e54003881e15140ed8159057e075c1518c530e8213e427585bb129a0fd40c88d01000607c2188c2b707c90bee6ca8069113e076c0b388f310620c1c19682fb122e103c188839707f20afc15b807e8623) (ReplayFast.packedGroup 6 0x1f04448802904ce0d6442a426789f6261a127c461112e166c4eb89510dc60fdc32c84e509f6093c24d417384b2091c343888d0c2a081423088970b3605cc44480211b2a151430882a91132103c6c8839b19c216e442a83f70d0203dc3ec424784b2091c102425b8a66109c26d83a684b309641c4417382e6227410282591286227a12ccdb51a09081644e868313720d1c000417386f605cc446820504af1a1c123c89f0c56166c2308897048e0082127c0f710a9091e51b8ae3043b1efc30b846f081908163138db50042059c44c85450c56103c18b83ce82e70d1c0b3889f1112223c402859b0c4e19d42308897004236542a2861105522264207839b1366338442a83f707f603dc24b849b08c61394614852102e506c62cf818d86b600a2044ca41031a1d02015c59b0c62190c3f28757146e18c41028d5d0a8a190c3ee80e7113e056416882210d2a059c418859b0c861f8c3d085450ab6357401583fd1222365423183f70a9e21445e984c70b76124c0d88089122d08160c5821d040a087e1b28028843b166c31883090c621b7c44f40e7843a091c43586310b3621743fe824f174a190c3ee87e30fca298c4a687550f421d5c073886d0d0e32fc01089af106a15145078d5d10ce156c2078227043e0fec15a81b303121292073c6310c861f744a680e706f60e4442b82e10c320582073c0e70041093e2308864848f0f1c5c4421d90aa0b44102886b0d12008410e886d049e36d4123424f8d1200844a1886702ba3804123c05f04770d9c51f8028845f167c10b415d881e15141fe815d026d0876102886b004221546a1821786ce00a2102c855066e192c1bb8279025621b401086870c62166c16881590ffa15144998d5d0fba1f8c1108229129a1a543d0855b07fa21944d78d93081e06cc0d841278fca1d5c09385d084070d341b388c683eb298c235869509a60f420f9c40f07a212b42358119087107ae28e8bfa83d307440f1842483cf139c24041d7890211a4233849e83770af42ed4035806a0da4469403f9b6a289201ac369006a0dbc446403583ae00d401f84c70ab900fe17981ba806b0bcc01a81bb01de14342398ab6806b0bcc01480350f7200fc0ddc83f00be054c46d403f8052167c01481590c96131c4a185d300422b3446d88b708c6089431b82d1060100d61fb81bb0f3a253401a8239007e128c46a8713004100fe0ac813b004216fc1014035806a0404179850d03ca00fc41f805f19a6008446d8c831a2900fe28684c7159a0e0c60781750bee00fc19141e5801609f20ddc59f0375075e014836906de0d7445b81eb111907366a18020837708942b1419b89f61a9a0c7c5eb036106364a68949125208fc1c28b0a80ff1c843a581cb03ae29041c3807e823f1744149841d0d5a01743588417023e37f20c3c62d0c5e0fd20b0c021071a0c8a09dc239162e0082097c56b0ade0a6c120408d818e0f64169856480f311bc23985f705c2023418280fd0ebe0302014c161030e00a444280790d0e221c095c62b0b360a7a093c5bf004101e60b08029110a166c03c887508c221fc0108545135e22042078ce107f60ffc5cc8d910b7604fc6d7843d10ee200426689b310a62c341fa834f05821f6c439822103e218c421d811503d101e60938160805305840c3802906c621ba014c64b00f204ec4388161027e00841b4835110a621cc0ea80d105a204ac443843d092200a417c8519025e1c7c330879709ca14e209dc13b06d2214a09dc64b00f2058409d8881135e21fc67f87730e42066a09dc16101a20754098409d813a04ea0c3c12710e905860b0883680f3221403c8c3a82c300840c6888702c2061c61d862510ea166c230887f031e17742f3862d039a118443f859b0a8a35cc2378881081e33841fb83fb0375073643a80f70736214a0ddc8771002125c24d846f09ca22043cf840f06220afc5e48c28831f118443f859b0a8a21dc40086431aba2f4c6538a790fd21f8c3f3821b0b8216ec158874b0dea1e843cb86e307ee0ffc1fd8c7110de063c24b849b08de13944408bc90a6d063e40080c301d603dc07d874d10a610ac0ed84fb10e206b419683d4831b00846ca834710ea16fc3048daf0c2e131400888850b361184315887f19022f7a0c3c68702c105ce32c879f0fba0afc4a682b7036610e20b7c40f0622058e6c885bb1791058601086150a8a253c43f83fd1b6a2204230840f08ca2214292815d914e3382097c65d004205642c78877106e049c43a835106d221cc42982d101a204ac21e82f90e2e1c7c38e8a63129a29d449e893914aa29bc43f822107f626bc440840f04ee2b440c8412b9b5e26bc1f8887e824f0d1c14c88868227049c19f84d109ae044a093c7350e621b2c3ee84cf0cad04861d4884681d3342466a40e79a3a1c8a070c71f0e3a257c49e8c9e81172e14435407584821c2421040718c3a00dc2e282f4807b00f4402888f0062008426383470c1e227c2a2840f02860c4444e859b19c20e6c6c883f707f621542dd80f70936125c272860308c630a417a8097179100f601e8111100a223c44b8347113e01c401b809700e901c61a3889f004200c444b860f081e0ff42a2846100e101d6018846507fa00840c6854512aa16442ce8311179101c644e8b690b72178201ec03d13ce0c84124807110aa05a4385807480e3))))) (q (q (q (ReplayFast.packedGroup 6 0x216c344886a811704fc00a800f02f6042200ac0c5002a0d1c007808b02ca35ac0bd817d10c9022e0c9808b058e1184459408b802a00740bd81dd0326007c230884f06fa022c27a81db0402098c18282a505ca150415880190f1e1e44030894d126e275c010825f1bb6151449c82390b9e15b2052c05111a502465ae8563152e157c2ce847f0a92075a028c19302f62364104885a801f003c062801582f6216c12b8193099a2362007c34700d2064c1a38167001e189c260800f002a0b84171817b00a1003e00a82e505ce180c048800f020a02943128c0e812303f4263819305f500560c980a5002a03f4263830112d2055424d4015832605ec0ee801f078e0a640928d3f109d003600a800d001d014600f834702ce253c0288091106a0c0c41d400f801e1f12181c05f04450c0607e830485f7029424a4231868e01a20aac23102a909e605c88d2840711242268492806b09e401a4029840600a2021c27900850bd613c84b68383070401442eb869a00a216fc2791a710b2e1c58028814f029c01442c98c0e00a2163c6e100510b161cf80288587288c01442bd88f200a215ac41500510a8e518802880e701cc014429f8b5a00a203bc077005109b6136802885170dc40144289858e00a2143c28b00510a162d78028850309e41ba423b850e00a211ac235005108b61168028846308c40144233859200a2100c233005107de1ac802882f70dac01440c586be00a205bc2df02f6031423680b70efe12aa0eec353005106d6261846f18de25a443e80528273088411488ec80df06d403740bf8062228a050c165112d023e341868910a20d1c41f4037856a214431e805f0d06008411d883f040220f404783b9006e19dc2dc8b3b0b9a19842148433027202fc4d788490a2202841b78838817f15144258de1081e2da42ac8d90806f0ad4428808f077600dc1bd86830042017c11d863d03ba1d7c04a85310cc2109c05f8583050a0a2422c837107de07dc17685010f89077628c885100be1a0c010823b107e26bc42480a110720dbc0ee883503b61362050cda9030a2852047c2b510a2017c3418021047620fc2a289430bc22c041518519107205646d480290502021c04780a10966289a140c5b910a21a0c31e8b3b0b9a1984214843306e213942888537135e1e3c140884a84030ecc174844b075e0d741008b0082730ad4428805f004208ec41f82bd06f604e441c836d06de00a4216829e82730b4417b8da90e3600a43a2837102710af615a885100be1a0c010823b107e2c04151851910720b4417b8da90e3e00a43cb83711aaa14fa11dc35106c620f441c82d104750ad61a3883f002200842df8b2910961304424822f0b610abe18582b707e50a8e1708325169a18f433d836f0403071431e867b0cf2173459d842908660de4330851108de14c20eec4f506de20d20c9c36d005105f62cd839a8103020421c870d09d605f431d81930dda1bc4398871b03ba0bfc100826a853f0aec6898a8110690a4e2ed82930ba10a6e32483a30795029605280288523185c0b3834711a90a0e3088cda84f71a1c594891c814b08cc0528353003e0d7c272829906d6049426380fd18e2365408e8447077a145429582a8814b0d7c46c80a5107e13341b5885a80a3213c02888b2824b095c42788350c62076c0924257814a20fa028c1e10662138443382231229013602680510a2905362a5814c834f14840d3853e82e713dc5d0403d8132227c0b9883900422b8c262803c82e7026444f8347111a095c42a817306d222720b9c17308c2225a12bc17317da225a0b9c257098205cc4d742578132341444f422b89e6193a04cc099107208ac44b84c7007908ae115868304f508ae0108099107200f404c883904ae223411584c711320a0c0ae88968507026441c861504f6253c44b427b88c2227212bc099107232fc44b8687007a131444c8461113a0574010424f8d0e26dc5294099813232ec12741218c920e8c33c409980420264158854504ae225c2608899081e183c13d872b0f6215ac45c85b91132093c343813f111e201402f81211112046c14181c907c60dec1d1831305ae222a141c11b11e2106c13e85190a4219f4141842484fb30b429f41218d0e0e4c583812084f722641278687027e1854447880500be099c44480a117d60e4c5838cb90241099e20787590312183c662811b047a08fc02c42598c1e103c0d988b904f5095e127846104ce22743d2895f19fe278a04cc24f0d0e04fc30a802100be151413e8149113a18f412c822f112e13242ea83fd127216e4670879d04ae19e404c85690ace2524444837b1b92222a13ec24f0d0e00842a2888f100a1efc3e087c314c625344eb875504ce225c4d788991922103c307871300b610640d9856b05360fec13dcbc903e5099e2308939045e227212cc4c10d0e1854331863d045e17542dc8c37084e10cc63583670b69095e343861513e22fac2fe84b31465093e14c888c848f164c21c422b8982131444b801d107108165f8802082e7081401e883902e6095c4464173840a192c1e382990d1500f60b9822b007a2232115c00702e70964102859b1112223c1238687111a05cc28c80210a8a1844127888b0c62026c16b837d17a6329c3288d5d07fe0fec08985bb05761f7421087310e020cf4100822a849f00842a2824f0f22) (ReplayFast.packedGroup 6 0x56423d80cd046a097c11c8b170f56177c49b8a94819b00641518245019e033410f810c81ef131406a40ed81e60a82063c00f00d3167c4ec8020805700ac000834700d234b46da840280d300ac0008347098e01a406380211b2a00e459482b911a903565948914818f00040158069018e085c1a8801f098e004401085f70d1236d44ee820d018600ea063c0010056031c6da8776818f0084263802b04f624540c085c3025a096a034c347027e00f4007825706960d8c00f8021000e22cc1c8859f09bd00e65948290805704ac000c83100d2227c0ac803902ce0004196832f10a200ac48880ed0042131c6ca891d0b3607e405c891708de12ec154812d0a66109c26e83a68173103c67083f707fe01bc32c879f0fba1f8c3f28a630eaa1d5c08f406f89ca13ec24d804381ee0052015c03900d2227c000832f10a20cb446d8461123a2c3c6da8021122e151411783fd0281000601080390172244400084c710a2130448b811b00d2227c0ac88f31062103c1338cc511e21cac3d887e70e3e1e9411e823f036600ac48e89b31276031c06a86970556127c229806f09ee179c614402b898e214401c8069113e010c14585890029000601080390002214407f891d00d2227c1678545147e043c000885100d2227c015803912761c6c3a2853b0e2e078405c891102ce0b3c09883df122e11bc1868282821f01a444f80d102130a2c00a40ff8002214401581e1078e00e4034889f11e620c4325868b061e008408d840f04ce33141fc8089083623c438f823d055500ae034889f11b60e24587891d0042000c01540ed82ce2c3c4a74001817224440b38069113e00e4167894f00420004325868b147e00ae01580ec81fb01fc3f440c5843e005205cc46101722144034891d018a27d40008388818b01a444f8039059e1a246da891706d231d400a40b9803a236c05c8015018a0da448e40c580d22b1c44f40b980d2227c06c80b90e3e1c7438d893d0fc6257c00e8069113e036407e80c5123903f62cd832a818b236c1178194817301a444f893b0071028e60383f2807303f401c891d0172236c034889f116a0564479883101fe1a2c4ee8021135e214448b857703c2031c062840f01461eac3c889b303660e941fa40ff81fe214401c80b9116a1a2c4ee40ff8072247405c88db00d21c6c3f18cd70e8a1c7c3cb88f3106215dc0f0868b07322c741d2830f034e115a07ec039123a118448840b9804200e448e88b5000e2144034859b0a9e00ac00a834f119100e632588b500d2059c0008627017200e442840b980d2227c09f80ff002a034407e81090172085c46d40fd80d2008444f8da9007603f2084c0690c9600044d78917113e03fc00a80d103aa00842a288f31062085c0c688db0aee23244ae81d30e2e1c7c15f8a63129a1e5c492825881ff01a4010889f06d2236c6d4828a81fb236c1a888c881f3103c2a2859b126618c404d87dd07f6253434a81b30875039e2f785e703f60be204cc1ff093d013607c82a0802b008400a885b068e21b414c883501ce050c263804d0132003c09e82e30501013600a885b068e059c073886d053220d40a1886b0b36131c2a28da901fa013404d855b10b21e8432487e30f86076432c859319a2176c52885d105262d4427282b10b7206844b480ff0212002c07d806103ca06d44ea817107060c7c6ee4109858609b43c540fd802a216c1a3886d053220d411682350f1601f40758c86809b0fec1fb8da902b221ac2cd854501fa03fc32c879f0fd21f9c15f87210f2e04242498d73018603ac07d804d0856215c196893a821321743fe846f10ce05bc29b40ff82b221743fe84e509d231bc24d849310ce03ec03e840f062210ac6c888570b760cb4217845507f20afc21240fd85620b2c12a825d0f3e1e8c0dc84e50c6203ac07d849310b20b143c540e7802a216c1a3886d053220d4432846110d61a0c6da815d10cd00560738859002a0d44435401581ce21642cd846110ca03f442b80070c3200841d082e9002a21b40b089ad146d00566ca86190d0e0054090806d15cd03f6230886501ce216407e886d02ce1a1c14d8cbf004226bc0908519106a1514339886681fb1184432859b0c5603f441a8e0100420efc10e8a3681fb0c1c2308865027e0e5452c886681db0bac46440c59262031c4988951014612246688186814b003c01e409d806222ba047c631013e0f845d581e88117213c00e890e80a3309c3d28759195d005e232809c802b1304127400d802e0032007c0c5001e022c0b2801500a2095a00ac00f0116059400a808f032603f2047c015001e022c0b2801d0326213a00ac00f0116059400a83eb011e003c045816509e6007400a80c3106a36d4433846503ba354c51d408f801e022c0b280150186076c4ff408b801e022c05280b9011e03140288278811f022c007808e814b022c3438683001e03b414c80a481db03b4424408b8116031412b82310d06003c00a80f501fe219448784fb03b615043c8895104a503fe04580c504ae08c4341846101fb005407a80c3021e21aa047c849011e03b6230884e811703f400e801501da022c07f810917da216a084c0fd002a03b4045800b0d12118436240fd801e0054076808b01fe219407e83c7099a34b2076c00f01da031407ec13f11a60a6413c40ed803a0054076846117da)) (q (ReplayFast.packedGroup 6 0x1ee20dfc325096605c2069c0d3004106e60bb8c3302e1034e007859f12721e9c3d2872112be034c38a8a8d08c217bc5ff88d881a7095c0698461171223620daca4b064504fe1fb83ff0ab2126c3ed8b34817304fc05c418b83160a020d7c18b0a2106760c58514802b067400a4101820200520d5c1ef0029069e1ae8014834b0d3c00a41a186de00520cfc369002906561b0801481df03bc00a40f581ea00520c9c6630d15061e33183c282f7198c29940018d0200020bbc677000105c633d800082df19e4000416d8cfa00020b5c3ad000105a61d5800082c30ee4000415d877600020aac52b0001050e297800082830e8c000413987520002096c675000104ae1d98000824f19bc00041258d0a0002090c6870001044e30e8000821f192400040cd85760332086cdf903e501fe196807e8217089409c41038c1e07d207ec08305b103e62fb82a6818f183c06340b7822a02da072c33109c102c608e8c4681530cbc2c4406389ea018a01cc03902cd028e23381e6814311cc1bf409f84660b2204dc105151501e62fd80788057050c01540958c3e1b9a019c0331a59023e65f802a80ef00cc469405f8126009e52080a2801b020c006850508e2132c3fc83470002059c341805f006e0a2c0c686611076005441e858f03b637043a187491262275c3cb893b0672030c01380cb09320fdc492848f0ab50036047800d050a142403b8660811f0634145801f002a0a7c1a3800103b6020c0b3868300be00dc330883b09ca2aac6e04083868e06fc0004077868e01ce341800080e307243eb406381a607540cc4047808e0124041880880c3092c143404186aa0052019c34700020f1c01982df0082225c0508d6b0d0622443e08ca712a218c42cc8252808300846d48033801e00f40818849068e000401985b90082243c6b5863d05160054030858f0cc213941a3800102b2076c01089431b6a15146ff8541081e27043c74061868e00042dc81590042250c6da85451b22103c6ff4041806616e4325810c806700cc1a380010c2a040c4248041121e18f42f0828b0cee005428c81c703b6008416589431b6a37fc04a853f081e19843c78a5d0476253402a8c450e250106019800f007a05641a380010c2a040c424882100821d740108031003e026c31882d107fe357411080f88083192c007803d0b36042c4718821115a0b3c19682c108aa08a411082b7008207dc00f863112660f8404f87e903d21c8434880ad1275010619688e3104201c2019c10b001e00f41a380010c2a040c42488e3104235ac341859b021a00cc020867500c222b419680e508aa0adc031801f03ee01c600a80fd04a5018e19682cf0c620f84111809f09aa06bc29a808f015a0aca030c3b300e20eec00f8063014e0b441f0817d02ee005469381ed00e602a40cf844308b10106424800f007a02c41a380010c2a35ac01986810a32039445680310ec605f401080150a8a103c6938ce108460fdc3da806100ee08d402040e5868e003c01e8d6b11c620841968455056e0afc087872501ca25440e881d919a2091a087c00f007a0d1c6b5832d05820884114821b059e056441087d50fa608e412f802100aa15a4087801f14ba076c08f410f8a8a18c41f0822301f2044c0d588e481630d1c0008d6b11c6208431486490ce2190c3d1801f0fba1fa416883e112921cc44a68721021e22b419687d51b4a027c058822908f9043e0108031149603ca085c00f007a05640818849068e0004410810b121e166c087810d024218a432487a3003e0f24168837d058222b41148221004203e40184121868e000430a810b121e0dec3408519024a042c48784f709d20a7447188210242007c318838114f210e42dd8020824b19643cf87e7079a0a5a090c4fb023f07dc00a40338562329c3cf86290c6213ec00f801500660702087c1031092042c2dc810d921e166c2e88bd30f8218c44a8801f03ee094a085c37b001e00f40ac83470002185431e86830bc219ec14585b90a3200540ed86271b6a37fc29f878f129a2aec0104103868e0a6400040ff82b218c41688b7281ef302432840f38bfa2b1201ac0d101b200d400a408b81162362076c897127622b2029c54507fa3382019c2f105de00cc301805308c20d7400c405380a61ed469384c7092d00ce01980ed0c4a03cc019802b068a0bc417485fd0bf219ec030816d1b6a32f2019c1f703de0d7401980f30c0603fc46c846101ee234a07fc2e905c600f401981c9146a03cc30180ff065a03dc45640ff85760b3433540f7898e276a019c16903da17e407f8001006609d4341816904e603dc2fe86010b1a042c0fb40ff8cc600aa07bc1690b9600aa067c1030029033600087cb0f921d2c3cb82f4818f103c0b5406987fa0bf4108871f0bd6257c38a402b804200041a3802b00d2031c31b801f019a00f40d8818d0b7e08946d040cd827e0d4412b40c7868e04fc063803d06c6095a063c347018e1fbc49b89d71536033457b8108819b11ec1058db5042e2352063c5bf0c12199c5ea834713b206c42cf801f0722085c05f406980560004034862b0b36049c1154069800200ac0348001068e2364477882d0056031c01e8159004215142df80f71b2a03541fe86170b6204a42c8859d019a0154030841f00321d443a981fd130a24dc4eb81eb034a2cbc24f40cd8512) (ReplayFast.packedGroup 6 0x1f40778d4a80f3180c00288d90b36151402d801700ee35cc05d809f0c6222dc17780790f71027e03a888d000a23642a2859b0c06005c03b805b1ae6030c0ad8221045202ec05985f900ca228c1678d9502b2204432880f7194e2f4c3f180e7056216ec3d0891f031e03ec46a87b9131e084c5d940879592039a040c0fb00f7153c41f406580b6005c03b8619000a23642cd854500ea22340ac88cb102201946b9846308de23542078c9719c236444d983f707f60ffc2dc85bb09360fd427287db12de30a4318851901ae22da032c01700ee365403a888d000a2364061815b044a01ec04080eb00ca03ba040c05b002e01dc30c862700ea002c3dc407b802e01dc00288d900f303ec0808065899a20fa005c619001627cc3b181c3014e057c083875f00ca0aa4043812d023e061a03ac05b0042001446c800f0b46005c03b80a10a8a01d430182e50f7204146b9407580b6005c03b8257000a236405884cd019d016e010801700ee001446c84c111aa103c02d80c100f1016e03a801700ee131c41f84c111aa052c02d8c9080f301ec00b807709822354263883f000a236460d840f013202041838b290072232c03c87510eaa1cc4531894d133a1e4c25584ad15a206cc2dc819b0bde179c23685190862035c374873b116e05fc1ce833e80f301ec00b807709822354263883f000a236460d840f119620440c480790ece0164256854d0b36058a04cc119017d01ee03d800501c2236203dc075002e01dc26088d5081e001446c84c7107e0624648815100f21e5c1d24075802e01dc26088d51836001446c84c7107e232c408809f01a6026202dc0d3002e01dc26088d501020c1c2078c1b000a236446587510eaa298c4a687c315a206cc02d85b90ad617442b8854d0b4201d202dc01700ee131c41f800511b21d543c9819b0982306c46a840f0ea225340d98a6315a21d4c4a8873101a6045408c8081060e2ca401c88cb1022038421c842100b6077c375870f0e7a29740bf839d0a32035c45b863100f60cfc16e872304d503863a9895119a1035e087812b0001026608a840f0a8a166c6708d9107f60ffc2dd80d70ea21d4c531894d13ae2b442b780991a41035e207818919222f240a385950219034e00b8077098223542078c1b000a23642e083b4813f005c03b84c111aa103c00288d9013e03062e0881f0f7e166c14940bf839e148413e409f802e01dc263883f0982235420788f11836001446c88cb102201e43ac8767195a12ac25685e7013e1eac4a689510f7e05cc5e4859b0b76174204fc01700ee130446a840f1836232c40881b307f62f2203cc811002e01dc26088d5081e306c00288d9098e20fc46580788103005c03b84c111aa103c60d800511b2131c41f88cb1022228c194811b198a099c478823f00f31ec43f387c90f4a06cc2a2859b02921b8c0ec83fb04b22f2421c8a63039e1e3c29f4005802e01dc002802116522354260809e800b005c03b8b0f005626bc31f816700420014183875f010200f403c82e10182181418285830aa60944635858516a614c40bb40058042151400b8077005620fc58789af11aa059c31f88cb1022228c19480bf04ce0dec39583c10e3200f416b8004817f05c4352816e81032c3c0b380bf0102189a05fc01700ee00ac41f815905e61514194861902a62c3c31f89af11aa103c05f8a63129a1c4c2b582390b7205dc0b78519025605840ae84ad116e0094088814500760ad469a8326817f02fc00b8077005620fc1798153161e26bc46a87170ea21e746488a55029e06c456f88b6817f005c03b802b107e0bcc0a98b0f135e2354207832f02b215144658811044a08a41108109031a22dc05b86910e0604bc3d587b1129a1d643b387bf195a32440c48ad10ab211dc0a586390b761afc02c828d0ba9020600b8077098223542078c1b005620fc2a288cb102202041128229044204240c680d1116e0b4405b82f90d221c5c381894d025d020600b8077098223542078c1b0a8a232c40880bf0212063407e80d103aa090c45b871700b60b444a6821115a615ac0d983fb0232170404040bf953600d4698409f802e01dc59488d50b8606040e2817b084e14141d3406d85b61b62027c4bb038a05ea00bc0d3111a11ec00b804f1b6a118410588d8809f013c1fe80d3111a20fc48f80d900da167c11280e1152501b6230806d11b1005e46a801711b2166c0108095881e014a00bc0d3111a20440278017107e056423d8094809f034c446815908f6228c027883f017e118446c80958416035c010840f026e2824029404f81a6223406c804f040a2352027c0d3111a036402780950ef2236204ac0d3111a0364027802112fe01b65f68108809f1864069888d08f6118446c863f0416189c0108133028612cc4f9804f064a0c8404a816f144e0ba412487b900da2cec45b803b013d013e30c847b01a6223423088d90416189c0108133096627cc0a1812b02c222dc012804f00760c6c17682b50f7104ce23d80d3111a082c31f861902e205dc0dc812b02c22cec2148433116e19840d7803b0211013e30c80d3111a11ec31f820b0c4e00846ca803b037e05740b08025026627cc0278155095e086430286610aa6042421481ae809f05dc25f8b4100da2cec04f804e826706fc0ae8161004a04cc18f84b109660ad430281b90aa2))) (q (q (ReplayFast.packedGroup 6 0x1dc0ed884f11221efc3e587c90e961e5c58e853f138e146401085c30316013448a401d8ae601dc263831503150056005800d0002059c0398357019a2242006c00d0342000c0068001007a020c00a8037107609840d385e2802b00340158003000200f451a8076801b000c000859f0576003400e8167002a009c0678041003e362442788b300b6224405881bd0f7e13041bd894d122a06d4010402780ee11840454015801a0074001800101ea005403b84611166060c5e2401d801a000c000801d004e0c1c52c8041003e3624427891503c20392013c00d003a0056067811d098e321c00a813c803b01dc00680030002010400f837d003a0aec2cf8945044e118447783fd11222be43e587c10e96275c15683d7176e11740f186b700b90036001800b800208dc01e400180060004006800b001e00f40418027006e20ea013c00f007a00ac0c28076801b000c00580010c7e009c018800d014900c603b801d001e061441c40278006002c000800f007a0cb40108089004e00ac03b4027859e0cb40ed830709ea037447083d3189a0df41c387170e3e1c7415f89490d52257c49e804708b6100421281ad0dca101431084868017042400040098b2216742aa84a1087618ec363400180060184024884f11de20b4001800f02ce00f40ac8009065a22cc01880270042131c4a7840f0086076c00580570002248c02985410e861d1425084e512621d5409f8418801700c424e841308f603ac005824c8003015c00040438a8a0c44263847b02b2059c477882d0086047c00f82d100ae014c00085910b3a1d04028810304dd015e207878f0f26298c4a6875500ad00062a28311081e014c2c8859d00a2139424d8495102a0fdc231895516d2146429a85b90b9e288400040538a8a0c442078ce11b220fdc1fd85bb09361394028c537189e2f22013c0770092213c007803d0006002419688b3006223bc010815907fa103c0288137195a088427384f10ea225340c84009801e012401e81590006213c0298021098e00240ed805f116600c420780270eb61dfc3cd87b3195a150438983f709ca08e407c8492804f1514188840f1166076c477882d0e96072c01380931846231c29f80790f1d017e0ed802102b223bc4168307011201fc3cd87b300be103c29f8925072e06cc15f8bc880bf059c6ca894f098e11ec48a805f0b8611bc0948181024e050c126815f0df20af2004c0210a8a131c0ac88ef105a010c00488b30062047c2078311003e009c3ad877f0f66015e656871307ee08e407c8496804f0b442a281590e961c8404984a705f20bdc1f9822101021c1405780ab0482358a004c4c7008600240108307004e1d6c3cd805f093a324402a805680bf131c004847b122a12f42e1846f09ca14640a18a2f00e214f2013c2cf060e0564477882d0e961c843968093004e24ec6d281f101560c4c08f806480a7000c024807700be01244598049109e00c403b800f007a23bc416802108ca0ff42078051078a255402981f100f5017e007803d11de20b40108545059e0ff41e28271045208840f886990daa01f4037874b00bd01f616781591272014c04a85b10f3a15a44a4812280df0ff43b987a7014612840f8806901be0242024c003001e00f4043804900de01f400f817d023d01f63fc884102b2166c168863112662f4c65387dd056e0f2439883e1067a15ec01085451aba03dc05a810a80df05f419680210a8a131c2cd80431ae611bc04e85450b36103c67083f700de35ea024c00302fa000c043800f007a166c1608221045211ec0ac811f003e24cc3ee894d01fe01f4025804915460082043c46100ed020625381f1055d00de089803680fb0564168863112661f743f487310e961c840d1809305f2038c05780ad091901ee28d84a080f301340104075847a127a026c11305d204ac0268323022208e4063404d822604ac1924015809a0054607406b8272044c0b740658192231a02dc05b001e016c17089c7086d0186007805b810600f201cc08f121d00260048526804b05ac0b48024802f16a427c806b07f610fa009c22501ba2844546400380060082002c5b90b7e043c095816e8007019400b80770006004c6ca8004802700e44a74005800a236402d8a5311aa325c1c4400380ea223403288a3059e001446c859b0a8a056402d801700ee232c4088003002604046b9846308de03dc46a862d0c5e103c05c8d9119c220fc56485c107f6026408d88f10871004e03a888d1146001446c859b0a8a056402d801700ee20440098d7308de235426680b9107d004e00288d9002e020403b4003800a23642cd805b002e01dc00187b900fa027c6a580eb00f5000e03a888d00ca228c1678d95000a23642cd854502b2016c00b80771022004c00180790ca2357407b87e30fca086c11284630f421d5c6a5855b0bb6041c1fb82b1032602e4249816711aa055c4c7819d02be080c227806104bd01e603280790006228c6ca800511b2166c2a28075111a056402d801700ee2044314862b02ce13ec26686590f3e20fc3f182b101721e8446a8d2108de263c10d86051a96057c10a825e800701d444688a3059e001446c859b0a8a056402d801700ee204404380f70c6222dc08f86fb00061e8448f87e30172010c32c88d509ca083a043c4631a96030c0218086813f016c00b80770f72) (ReplayFast.packedGroup 5 0x361a009c3c706f6009419f809702f2122a008c2eb003d00362308009800a003c008800d113a0014000808f109e04840ac88ef105a03140ea80d1004226bc2a28915081e04c4459813900520b4405b8013002a13ac27c80170f661eac3d8872113ae1d6456f8b2f1922062411081f10012052c24f80590c7216ec13486be802f04e420785450e2615ac11c85b901e601aa00ac2d1081e151406881d502b20054114822103e21a4435e8703025e1ecc3d587b10dea275c00487590332156c0c48044802b04d417e401395a602f417c4011800a0004005800d121e00444878bed109d004644e82eb003e0b4427a80dd11de20b41448007152a25c403487730ede015410d822904421bd449e825f0042092c49c858f0b3a164414384a900ce065a006c005042e0002005c001018a00160108013000a00440008121052a065400a800d001613340b388b317da243c09c809b0ec62fbc00c825101e22f12006c4cd11dd002e0058165135e133416b86110a8a20b448a811b081e081c00b80b7005a00bc0064017829a1eb40d940158b3e21043fc884f071e13ec3f287e70eae1e5c230801703761744149853702ca16ec5e489af1095004e0008363000b00f411281590022000400980150242059c54d879d0f4e1e844a687210fc60e3c42780d100760bfc00f83730d86001409d4015807a04842cf8a9b0f4a1e843ac87e3034a007c25c89330076213c0a780d91922243c4d78914802700f40088001078e049400d8013006e0d44068803b003d004e54d87a50eb209940ac85450f3a25343ba87a70e42298c1128013002a26bc00e883b115e00d4016840f05fa06cc0178ad105a60b5424f401d82b2151454d879d129a1dd43d38721044a0b3c4b182fd065e036c065884b081e040c38981b3005e01d200accf3109234a407640118002004400a8121032a007423081b702c900760478db502ca021448a401580220d8c0004013844a13d400985ef1855004601e800115361e943d0895f0fc600741c78011152a00e2008c001007a007454d87a10f4a1d643ce8159000e0d4400f85290076053406e80cb002a00042a2894d0eea059c00884c51bfe103c6568103040e11da00ec0010036001c01381210039009e459808f08c222b200ec1ab15361e843e187e30b3e0074047890f029224cc158801f02820f8a00ec2cf0356151454d87a10fc61e943ac859f044a30d41fe8095083e245402a84c502ea030c108401b833e000200ac08f115900060008002801b006c24f400b8a8a33fc1fe87730ede1bd449e8c270ab609fc03140018016003400080150b3e007401381170d75009e15d859f1662)) (q (ReplayFast.packedGroup 4 0x640a980091166002c00087650036148a009c021001e00f40008003000a085c00080030016005400980170eca166c4c640138002000c047800b0026282c000800b0a3e09dc08d806c801700040058002803b23bc2cd83ed07ce0fa4670401b81d22f6c3f48229051e1c840464019915a023c41d4017921e023c427401588f6001a007c005001d000e1a380028027000401180a880231374006c04f0969001e003800d0041001e0008347000e0024487884f17da00140628002801300041a380090005001e0108007001b166c22f8000800f00840008007006600fa003c54500020d1c0018007000a003c01e815907fa16fc2d88b690b3a164402583e90012009c00584f5152a1da43b6894d0f2624a45c78b130a6d002e00280c48013085c002c00500420004315859f061100160108001068e000c00480050b3e28dc00587bf08de130430b840d06961dea005c36301a9001600480050042167c4ec8000801300f40e68000800b00cc0b24001800a003c0008009099a002a000c009001613ec0028001078e00f400687f90b3619643f287e70eae1e5c5c7853705261e7c2a081a90915003600680050002004400082d1024200243188001000a0a2427d859b0cb21f9c3cb87e50eae1f74398808f1042329c14985d10b72004c1f1816d0392) (q (ReplayFast.packedGroup 1 0x74003800f0002002c30c80210b7e002400687650b362f42006c0011b2a0354260846f0022003421383a6801f001c0008003002a003c01e80210026) (ReplayFast.packedGroup 0 0x40028003042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h44 h48 h50 h56 h58 h64 h84 h92 h94 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3901,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z817 1),(R u50 Z1729 50),(R u121 Z2943 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4009,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1097 u30 30),(R (R Z2138 u44 44) u58 58),Z3263⟩,⟨⟨Z484,(R Z4123 u115 115),Z484,Z484⟩,(R u94 Z1319 94),Z2349,Z3496⟩,⟨(R Z625 u5 5),Z1556,(R u101 Z2729 101),Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z873 50),(R u37 (R Z1888 u5 5) 37),(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),Z2183,Z3328⟩,⟨Z514,(R Z1388 u92 92),(R u48 Z2389 48),Z3570⟩,⟨Z705,Z1580,(R u56 Z2767 56),Z3778⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,(R Z938 u20 20),(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨⟨Z436,Z4056,Z436,Z436⟩,(R Z1203 u20 20),(R u124 Z2252 124),Z3384⟩,⟨Z547,(R Z1471 u30 30),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3614⟩,⟨(R u71 Z746 71),Z1602,(R u56 Z2813 56),Z3827⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3969,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3205 u122 122)⟩,⟨⟨Z461,Z4084,Z461,Z461⟩,(R u121 Z1265 121),(R u101 Z2313 101),Z3437⟩,⟨Z576,(R u94 Z1538 94),(R (R u50 Z2566 50) u58 58),Z3665⟩,⟨(R u48 Z777 48),Z1641,(R u57 Z2921 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R (R Z1761 u100 100) u114 114),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z322 71),Z4017,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1122 94),(R (R Z2143 u44 44) u58 58),(R u124 Z3303 124)⟩,⟨⟨Z488,Z4131,Z488,Z488⟩,Z1346,Z2372,Z3506⟩,⟨(R Z651 u69 69),Z1560,(R u101 Z2742 101),Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3929 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 Z884 50),(R u101 Z1892 101),Z3105⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R u71 Z1172 71),(R Z2193 u44 44),Z3337⟩,⟨Z523,(R Z1392 u92 92),Z2408,Z3577⟩,⟨(R u7 Z714 7),Z1586,(R u50 Z2772 50),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z948 84),(R u101 Z1937 101),(R u121 Z3144 121)⟩,⟨⟨Z444,Z4064,Z444,Z444⟩,(R u84 Z1220 84),(R (R Z2271 u100 100) u112 112),Z3390⟩,⟨Z552,Z1499,(R u57 (R u50 Z2497 50) 57),Z3618⟩,⟨Z758,Z1611,Z2832,Z3831⟩⟩,⟨⟨⟨Z264,(R Z3975 u115 115),Z264,Z264⟩,Z1038,(R u57 Z2074 57),(R Z3234 u64 64)⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u121 Z1274 121),(R u48 Z2332 48),Z3446⟩,⟨Z585,(R u94 Z1542 94),Z2613,Z3707⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),Z1791,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z331 71),Z4021,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),Z2158,Z3319⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,Z1363,(R Z2377 u112 112),Z3528⟩,⟨Z665,Z1566,(R u56 (R u50 Z2754 50) 56),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,(R u101 Z1899 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),(R Z4045 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2200,Z3351⟩,⟨Z531,Z1400,(R Z2430 u112 112),Z3589⟩,⟨(R u7 Z722 7),Z1591,(R (R Z2800 u114 114) u120 120),Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u116 (R u84 Z1000 84) 116),Z1958,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z452,Z4069,Z452,Z452⟩,(R u57 Z1242 57),(R u37 Z2285 37),Z3424⟩,⟨Z563,(R u94 Z1530 94),(R u121 Z2532 121),Z3652⟩,⟨(R u48 Z768 48),(R Z1627 u30 30),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3837⟩⟩,⟨⟨⟨Z285,Z4000,Z285,Z285⟩,Z1060,(R u121 Z2096 121),Z3241⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,(R u121 Z1280 121),(R u48 Z2340 48),Z3454⟩,⟨(R Z596 u92 92),(R u94 Z1546 94),(R Z2619 u52 52),Z3713⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),(R (R u57 Z2929 57) u58 58),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u7 Z335 7),Z4026,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1146 7),(R Z2168 u122 122),Z3323⟩,⟨⟨Z500,(R Z4160 u115 115),Z500,Z500⟩,Z1367,Z2382,Z3564⟩,⟨(R Z678 u30 30),Z1572,Z2762,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u37 Z1912 37),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z415 65),Z4051,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,Z2219,Z3372⟩,⟨Z541,Z1461,(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3609⟩,⟨(R u71 Z736 71),Z1597,Z2806,Z3806⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3964,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z456,Z4077,Z456,Z456⟩,(R u57 Z1250 57),Z2299,Z3432⟩,⟨(R Z571 u44 44),(R u94 Z1534 94),(R u50 Z2560 50),Z3658⟩,⟨(R u48 Z773 48),(R Z1631 u64 64),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3866⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4004,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,Z2112,Z3259⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,(R (R Z1311 u30 30) u58 58),(R u48 Z2344 48),Z3469⟩,⟨Z602,(R u94 Z1552 94),(R u37 Z2710 37),Z3719⟩,⟨(R Z808 u112 112),(R u36 Z1723 36),(R u121 Z2938 121),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z821 1),Z1730,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z319 71),(R Z4012 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1104 94),(R (R Z2140 u44 44) u58 58),(R u124 Z3291 124)⟩,⟨⟨Z485,Z4128,Z485,Z485⟩,(R u94 Z1331 94),Z2354,Z3500⟩,⟨Z626,Z1557,(R u101 Z2732 101),Z3742⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3922,(R u1 Z40 1),(R u1 Z40 1)⟩,Z881,(R u101 Z1889 101),(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u71 Z362 71),Z4035,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),Z2187,Z3331⟩,⟨Z515,(R Z1389 u92 92),(R u48 Z2392 48),Z3572⟩,⟨(R u7 Z707 7),Z1583,(R u56 Z2768 56),Z3780⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,(R Z940 u20 20),(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,(R u84 Z1209 84),Z2253,Z3385⟩,⟨Z548,(R Z1472 u30 30),Z2488,Z3615⟩,⟨(R u71 Z748 71),Z1603,(R u56 Z2815 56),Z3828⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3970,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1025,Z2064,Z3211⟩,⟨⟨Z462,Z4085,Z462,Z462⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3439⟩,⟨Z577,(R u94 Z1539 94),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3666⟩,⟨(R u48 Z778 48),(R Z1657 u92 92),(R u57 Z2922 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),(R (R Z1762 u100 100) u114 114),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,Z2144,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,Z1349,Z2373,Z3519⟩,⟨Z652,Z1562,(R u101 Z2745 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3930 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z885 u20 20),(R u101 Z1895 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z389 1),Z4040,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R Z2194 u44 44),Z3338⟩,⟨Z525,Z1393,Z2420,Z3578⟩,⟨(R u7 Z716 7),Z1588,Z2773,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z969 u115 115),(R u101 Z1938 101),Z3158⟩,⟨⟨Z446,Z4065,Z446,Z446⟩,(R u84 Z1225 84),Z2276,Z3410⟩,⟨Z554,(R u94 Z1527 94),(R u57 Z2499 57),Z3619⟩,⟨Z761,Z1612,Z2847,Z3832⟩⟩,⟨⟨⟨Z267,Z3978,Z267,Z267⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R Z3235 u64 64)⟩,⟨⟨Z470,(R Z4093 u115 115),Z470,Z470⟩,(R u121 Z1276 121),(R u48 Z2333 48),Z3449⟩,⟨Z590,(R u94 Z1543 94),(R Z2615 u52 52),Z3708⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z851 65),(R Z1813 u100 100),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z332 71),Z4023,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),(R Z2164 u122 122),Z3320⟩,⟨⟨Z496,(R Z4142 u115 115),Z496,Z496⟩,Z1364,(R Z2378 u112 112),Z3545⟩,⟨(R Z675 u30 30),Z1568,(R u56 Z2755 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z901 84),(R u101 Z1901 101),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z402 1),Z4048,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1184,Z2203,Z3352⟩,⟨Z535,Z1406,(R Z2432 u112 112),Z3591⟩,⟨(R u7 Z723 7),Z1592,(R (R Z2801 u114 114) u120 120),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z453,Z4070,Z453,Z453⟩,(R u57 Z1244 57),(R u37 Z2290 37),Z3425⟩,⟨(R Z568 u44 44),(R u94 Z1531 94),(R (R Z2537 u114 114) u115 115),Z3653⟩,⟨Z770,(R (R Z1628 u30 30) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3840⟩⟩,⟨⟨⟨Z287,Z4001,Z287,Z287⟩,Z1064,(R u121 Z2100 121),Z3246⟩,⟨⟨Z477,Z4101,Z477,Z477⟩,Z1288,(R u48 Z2341 48),Z3456⟩,⟨(R Z597 u92 92),(R u94 Z1547 94),Z2620,Z3715⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),(R u121 Z2935 121),Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z864,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z337 7),(R Z4029 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1148 7),(R Z2169 u122 122),Z3324⟩,⟨⟨Z503,(R Z4161 u115 115),Z503,Z503⟩,Z1378,(R u48 Z2383 48),Z3566⟩,⟨(R u94 Z688 94),Z1577,(R u56 (R u50 Z2764 50) 56),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R u37 Z1913 37),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z421 65),Z4052,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u56 Z1197 56),Z2220,Z3373⟩,⟨Z544,(R Z1468 u30 30),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3610⟩,⟨(R u71 Z739 71),Z1598,(R u56 Z2807 56),Z3823⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3965,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 (R u71 Z1997 71) 101),(R u94 Z3188 94)⟩,⟨⟨Z457,Z4078,Z457,Z457⟩,(R u57 Z1251 57),(R u101 Z2304 101),Z3433⟩,⟨(R Z572 u44 44),(R u94 Z1535 94),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3660⟩,⟨(R u48 Z774 48),(R (R Z1632 u30 30) u64 64),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3868⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1088,Z2117,Z3260⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,(R Z1312 u58 58),(R u48 Z2345 48),Z3479⟩,⟨Z605,Z1553,(R u37 Z2716 37),Z3721⟩,⟨(R Z810 u112 112),(R u50 (R u36 Z1724 36) 50),(R u121 Z2940 121),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z830 1),(R u50 Z1732 50),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1117 94),(R (R Z2141 u44 44) u58 58),Z3294⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,(R (R Z1338 u92 92) u122 122),Z2361,Z3501⟩,⟨Z628,Z1558,(R u101 Z2738 101),Z3746⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z882 50),(R u101 Z1890 101),(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u71 Z365 71),Z4036,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),Z2189,Z3333⟩,⟨Z519,(R Z1390 u92 92),Z2395,Z3574⟩,⟨(R u7 Z710 7),Z1584,(R u50 Z2770 50),Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z944 84),(R u101 Z1934 101),(R u121 Z3142 121)⟩,⟨⟨Z441,(R Z4060 u115 115),Z441,Z441⟩,(R u84 Z1213 84),(R u124 Z2259 124),Z3386⟩,⟨Z549,(R u94 Z1474 94),(R u57 (R u50 Z2490 50) 57),Z3616⟩,⟨(R u71 Z749 71),Z1605,Z2817,Z3829⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3971,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1028,(R u57 Z2067 57),(R Z3232 u64 64)⟩,⟨⟨Z465,Z4086,Z465,Z465⟩,(R u121 Z1270 121),Z2329,Z3443⟩,⟨Z579,(R u94 Z1540 94),Z2610,Z3670⟩,⟨Z779,Z1659,(R u57 Z2923 57),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z845 65),Z1765,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z328 71),Z4019,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1132 7),Z2148,Z3317⟩,⟨⟨Z491,(R Z4135 u115 115),Z491,Z491⟩,Z1358,Z2374,Z3524⟩,⟨Z653,Z1563,Z2748,Z3757⟩⟩,⟨⟨⟨Z61,Z3935,Z61,Z61⟩,(R u84 Z891 84),(R u101 Z1896 101),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z392 1),Z4041,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),(R Z2195 u44 44),Z3339⟩,⟨Z526,Z1395,Z2424,Z3579⟩,⟨(R u7 Z719 7),Z1589,Z2788,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3955 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z997 84),(R u101 Z1939 101),Z3166⟩,⟨⟨Z450,Z4066,Z450,Z450⟩,Z1235,(R u37 Z2278 37),Z3412⟩,⟨Z558,(R u94 Z1528 94),(R u57 Z2503 57),Z3620⟩,⟨Z764,Z1614,(R (R Z2855 u115 115) u120 120),Z3833⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3979,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1054,(R u57 Z2080 57),(R Z3236 u64 64)⟩,⟨⟨Z472,(R Z4094 u115 115),Z472,Z472⟩,(R u121 Z1277 121),Z2335,Z3451⟩,⟨(R Z593 u92 92),(R u94 Z1544 94),(R Z2616 u52 52),Z3710⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),(R (R Z1814 u100 100) u115 115),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4024,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1141 7),(R Z2166 u122 122),Z3321⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,Z1365,(R Z2379 u112 112),Z3546⟩,⟨(R Z676 u30 30),Z1569,(R u56 Z2757 56),Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z405 1),Z4049,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u56 Z1186 56),Z2217,Z3353⟩,⟨Z538,(R (R Z1419 u20 20) u60 60),(R u48 Z2439 48),Z3593⟩,⟨(R u7 Z725 7),Z1594,(R (R Z2802 u114 114) u120 120),Z3803⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u116 (R u84 Z1003 84) 116),(R u37 (R u7 Z1973 7) 37),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z454,Z4071,Z454,Z454⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3427⟩,⟨(R Z569 u44 44),(R u94 Z1532 94),(R u50 Z2548 50),Z3654⟩,⟨(R u48 Z771 48),(R (R Z1629 u30 30) u64 64),(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3854⟩⟩,⟨⟨⟨Z289,Z4002,Z289,Z289⟩,(R Z1072 u69 69),(R u121 Z2102 121),Z3247⟩,⟨⟨Z478,Z4102,Z478,Z478⟩,Z1302,(R u48 Z2342 48),Z3458⟩,⟨(R Z598 u92 92),(R u94 Z1550 94),Z2700,Z3716⟩,⟨(R Z806 u112 112),(R u101 (R u65 Z1704 65) 101),(R u121 Z2936 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3919,(R u1 Z36 1),(R u1 Z36 1)⟩,Z869,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),Z2170,Z3325⟩,⟨⟨Z509,Z4167,Z509,Z509⟩,Z1381,(R u48 Z2385 48),Z3568⟩,⟨(R u94 Z694 94),Z1578,(R u56 (R u50 Z2765 50) 56),Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u37 Z1915 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z424 65),Z4054,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1198 56),Z2221,Z3375⟩,⟨Z545,(R Z1469 u30 30),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3612⟩,⟨(R u71 Z740 71),Z1600,(R u56 Z2808 56),Z3824⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3966,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u116 (R u84 Z1015 84) 116),(R u101 (R u71 Z1999 71) 101),(R u94 Z3199 94)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z3434⟩,⟨Z573,(R u94 Z1536 94),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨Z775,(R u94 Z1634 94),(R u57 Z2919 57),Z3873⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4007,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1089,Z2126,Z3261⟩,⟨⟨Z482,Z4117,Z482,Z482⟩,(R (R Z1313 u30 30) u58 58),Z2346,Z3488⟩,⟨Z609,Z1554,(R u37 Z2719 37),Z3722⟩,⟨Z811,(R u50 (R u36 Z1726 36) 50),(R u121 Z2941 121),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,Z833,(R (R Z1759 u100 100) u114 114),Z2999⟩,⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1120 94),(R Z2142 u58 58),(R u124 Z3297 124)⟩,⟨⟨Z487,Z4130,Z487,Z487⟩,Z1341,Z2362,Z3505⟩,⟨(R Z649 u69 69),Z1559,(R u101 Z2740 101),Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z883 50),(R u101 Z1891 101),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨(R u71 Z368 71),Z4037,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R Z2191 u44 44),Z3335⟩,⟨Z522,(R Z1391 u92 92),Z2401,Z3575⟩,⟨(R u7 Z713 7),Z1585,(R u50 Z2771 50),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z945 84),(R u101 Z1936 101),(R u121 Z3143 121)⟩,⟨⟨Z443,Z4063,Z443,Z443⟩,(R u84 Z1219 84),(R u124 Z2265 124),Z3388⟩,⟨Z551,(R u94 Z1477 94),(R u57 (R u50 Z2493 50) 57),Z3617⟩,⟨(R u71 Z751 71),Z1606,Z2824,Z3830⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,Z1032,(R u57 Z2070 57),(R Z3233 u64 64)⟩,⟨⟨Z467,Z4087,Z467,Z467⟩,(R u121 Z1271 121),(R u48 Z2330 48),Z3445⟩,⟨Z583,(R u94 Z1541 94),Z2611,Z3675⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z847 65),(R u36 Z1773 36),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z330 71),Z4020,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2156,Z3318⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,Z1362,(R Z2376 u112 112),Z3525⟩,⟨Z659,Z1565,Z2753,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3936,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z892 84),(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z396 1),Z4042,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1177,Z2197,Z3341⟩,⟨Z529,Z1397,Z2427,Z3583⟩,⟨(R u7 Z720 7),Z1590,Z2799,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z999 84),(R u101 Z1940 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z451,Z4068,Z451,Z451⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3413⟩,⟨Z560,(R u94 Z1529 94),(R u57 Z2506 57),Z3651⟩,⟨(R u48 Z765 48),Z1623,(R u56 Z2863 56),Z3835⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1058,(R u121 Z2093 121),Z3240⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,(R u121 Z1279 121),Z2339,Z3452⟩,⟨(R Z595 u92 92),(R u94 Z1545 94),(R Z2618 u52 52),Z3712⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3913,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z856 65),(R u36 Z1822 36),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,(R u7 Z1145 7),(R Z2167 u122 122),Z3322⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,Z1366,(R Z2381 u112 112),Z3563⟩,⟨(R Z677 u30 30),Z1571,(R u50 Z2760 50),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3941,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z904 84),Z1905,(R u57 Z3118 57)⟩,⟨⟨Z410,Z4050,Z410,Z410⟩,(R u56 Z1191 56),Z2218,Z3359⟩,⟨Z540,Z1447,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3596⟩,⟨Z728,Z1595,(R (R Z2805 u114 114) u120 120),Z3805⟩⟩,⟨⟨⟨Z152,Z3963,Z152,Z152⟩,(R u116 (R u84 Z1006 84) 116),(R u37 (R u7 Z1974 7) 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z455,(R Z4074 u115 115),Z455,Z455⟩,(R u57 Z1248 57),(R u37 Z2294 37),Z3430⟩,⟨(R Z570 u44 44),(R u94 Z1533 94),(R u50 Z2551 50),Z3656⟩,⟨Z772,(R (R Z1630 u30 30) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3861⟩⟩,⟨⟨⟨Z290,Z4003,Z290,Z290⟩,(R Z1075 u69 69),(R u121 Z2106 121),Z3258⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,(R (R Z1310 u30 30) u58 58),(R u48 Z2343 48),Z3463⟩,⟨Z599,(R u94 Z1551 94),(R u37 Z2703 37),Z3718⟩,⟨(R Z807 u112 112),Z1712,(R u121 Z2937 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z871 50),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),Z2181,Z3327⟩,⟨Z512,Z1384,(R u48 Z2388 48),Z3569⟩,⟨Z700,Z1579,(R u56 (R u50 Z2766 50) 56),Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,(R Z1931 u40 40),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z428 65),Z4055,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 Z1202 56),Z2222,Z3382⟩,⟨Z546,(R Z1470 u30 30),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3613⟩,⟨(R u71 Z742 71),Z1601,(R u56 Z2811 56),Z3826⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3967,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u94 Z3200 94)⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,(R u57 Z1254 57),(R u101 Z2310 101),Z3436⟩,⟨Z574,(R u94 Z1537 94),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨(R u48 Z776 48),(R u94 Z1635 94),(R u57 Z2920 57),Z3874⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4008,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1095,Z2135,Z3262⟩,⟨⟨Z483,(R Z4122 u115 115),Z483,Z483⟩,(R (R Z1314 u30 30) u58 58),Z2348,Z3495⟩,⟨(R Z621 u5 5),Z1555,Z2722,Z3724⟩,⟨(R u1 Z814 1),(R u50 (R u36 Z1728 36) 50),(R u121 Z2942 121),Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
