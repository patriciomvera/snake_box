import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2326814 : Store4 := (node (node (node (node (node (lf 548869) (lf 101166882275464) (lf 5839151123) (lf 141304157438144)) (node (lf 3288604689) (lf 3557187603) (lf 16980386013) (lf 10470088732)) (node (lf 7969822190145161576596) (lf 1126002723126591642) (lf 7449960491) (lf 11543273516)) (node (lf 106113677910169) (lf 13758963909) (lf 7986667575) (lf 15033983072))) (node (node (lf 13221601413) (lf 59926403964965) (lf 531472590289027094) (lf 3244303)) (node (lf 29138736029715) (lf 99517816152213) (lf 105785658223678075989245982) (lf 1105999)) (node (lf 414348759850500108) (lf 69823216672815) (lf 130307900350637) (lf 13423247412)) (node (lf 8265006124671624741008) (lf 114912455614661) (lf 8255135803) (lf 17047289982))) (node (node (lf 9731907717) (lf 4228259887) (lf 15101272217) (lf 3227941)) (node (lf 12147925125) (lf 105015642841255) (lf 123710025179297) (lf 98966247473176)) (node (lf 6375596059) (lf 140200551866551) (lf 1144045712696787118) (lf 123157516910646)) (node (lf 1315075282931302404) (lf 1053962173398220994) (lf 139105067180253) (lf 15302656096))) (node (node (lf 918828891648401540) (lf 35737416622125) (lf 1810525) (lf 3244369)) (node (lf 7896026205551489900678) (lf 12416622745) (lf 130307497435301) (lf 105563585773596)) (node (lf 53330676293663) (lf 141300197744825) (lf 2023651) (lf 139650460008506)) (node (lf 125906229436549) (lf 778319) (lf 141304358756543) (lf 125906229436549)))) (node (node (node (lf 1106053) (lf 10994736881380318601250) (lf 14564352197) (lf 3227907)) (node (lf 10805715081) (lf 12282405043) (lf 139103322218653) (lf 12080701492)) (node (lf 1269787) (lf 35738356244527) (lf 15906726059) (lf 13892943916)) (node (lf 106113677893785) (lf 13490495621) (lf 16577781975) (lf 1884355))) (node (node (lf 7231862348606289805445) (lf 486415151055323148) (lf 8191327264458147414166) (lf 3227925)) (node (lf 29139004465157) (lf 828761849185206420) (lf 140202833862815) (lf 15033171975)) (node (lf 121506572230797) (lf 96114251522628260181950494) (lf 130307497500845) (lf 15302295604)) (node (lf 6644080675) (lf 972888033719779464) (lf 16980598971) (lf 1867983))) (node (node (lf 10268844169) (lf 4228243495) (lf 1794139) (lf 3309867)) (node (lf 47830836387863) (lf 9076653869361651925142) (lf 9445746397716005191888) (lf 10201096216)) (node (lf 10805829783) (lf 140200551833759) (lf 7449747505) (lf 139650191573046)) (node (lf 99517413499043) (lf 5436448781) (lf 140754468946140) (lf 1884388))) (node (node (lf 1302673) (lf 4362477585) (lf 68725987057741) (lf 3211615)) (node (lf 17593863946260) (lf 279255615845777434) (lf 1062975421309026468) (lf 10469629980)) (node (lf 53328528777233) (lf 1153027620231119024) (lf 2056403) (lf 117660629778496)) (node (lf 15503515811) (lf 1827023) (lf 9445881521099734106302) (lf 15503515811)))) (node (node (node (lf 1597603) (lf 129205167038635) (lf 120960776290500) (lf 3293443)) (node (lf 14027071633) (lf 12282388643) (lf 139103053652125) (lf 12483354682)) (node (lf 120409073885339) (lf 35738356211743) (lf 9224444023324234498218) (lf 15436447788)) (node (lf 123708011454621) (lf 15369543813) (lf 8523849851) (lf 17047249022))) (node (node (lf 319495) (lf 130303739125925) (lf 9076798001593970114710) (lf 3277079)) (node (lf 99516339658901) (lf 34638307680279) (lf 9371954918371161129118) (lf 1884167)) (node (lf 990879889489084556) (lf 140200686117051) (lf 1135037413930401964) (lf 102266795671606)) (node (lf 11476967587) (lf 876611) (lf 16846250171) (lf 16913129596))) (node (node (lf 1155085) (lf 16040468655) (lf 8255168603) (lf 3211591)) (node (lf 84022336846697872777953286) (lf 106115288719541) (lf 9445746396616225063072) (lf 15302066200)) (node (lf 12819095707) (lf 1581121) (lf 1007735) (lf 13423296570)) (node (lf 11611185285) (lf 15906513101) (lf 69827243663423) (lf 17047535742))) (node (node (lf 1433759) (lf 12953460909) (lf 12839366271999406604316) (lf 3309923)) (node (lf 88520954929301) (lf 549471593488007194) (lf 1108016365720846502) (lf 15302098972)) (node (lf 53330676293657) (lf 1597507) (lf 1728691) (lf 138551351017536)) (node (lf 127005875298467) (lf 6510223377) (lf 9408965512754617893054) (lf 127005875298467)))) (node (node (node (lf 2483101701) (lf 1053937981860438178) (lf 120960776175764) (lf 3227913)) (node (lf 5570207763) (lf 3557179428) (lf 69825498701911) (lf 1105987)) (node (lf 1286173) (lf 34638576148527) (lf 8389501005) (lf 102266661453876)) (node (lf 123708011454609) (lf 127008023060679) (lf 8523833451) (lf 15034024032))) (node (node (lf 1368199) (lf 1062946280693907596) (lf 123709622509769) (lf 3326235)) (node (lf 12147957909) (lf 531458844581576726) (lf 53332622934096) (lf 17046683655)) (node (lf 2214846487) (lf 140200686117039) (lf 140203773485287) (lf 13423263798)) (node (lf 8338730055520019054755) (lf 1925325) (lf 8389607532) (lf 15302574166))) (node (node (lf 95118293082253) (lf 12819226791) (lf 14967070875) (lf 3244363)) (node (lf 118209782161559) (lf 106115288719513) (lf 15369789603) (lf 94568469331996)) (node (lf 14966841503) (lf 35738289045536) (lf 811091) (lf 123157785346106)) (node (lf 15369281669) (lf 15906611405) (lf 572024230268092478) (lf 15369281669))) (node (node (lf 5435957261) (lf 1466419) (lf 16980353243) (lf 3219847)) (node (lf 119307280507017) (lf 855786745484361882) (lf 9076870067985174806694) (lf 98967589650476)) (node (lf 87046201075363972919820304) (lf 1614019) (lf 974935) (lf 1597519)) (node (lf 828759099600830600) (lf 1008921229322191048) (lf 141304224555201) (lf 828759099600830600))))) (node (node (node (node (lf 286739) (lf 101166882259080) (lf 1761491) (lf 3162371)) (node (lf 5436088337) (lf 3959873587) (lf 15101304989) (lf 11543085063)) (node (lf 7969822186296669536392) (lf 9224227823600260169882) (lf 4501501009324950700074) (lf 13087637548)) (node (lf 123705863954585) (lf 125907840344261) (lf 17114783975) (lf 1867843))) (node (node (lf 11074183301) (lf 26941055082509) (lf 531476438915268630) (lf 3260687)) (node (lf 29139004465171) (lf 101716973625493) (lf 123710025195735) (lf 1695879)) (node (lf 88521223397525) (lf 69823216672799) (lf 139104127639725) (lf 13893009460)) (node (lf 1335331) (lf 119310502125765) (lf 17114833147) (lf 14362001487))) (node (node (lf 10268778629) (lf 7449485359) (lf 14564270233) (lf 3211559)) (node (lf 810733705035423876) (lf 135802505322647) (lf 141302345490593) (lf 100065759117336)) (node (lf 4228112407) (lf 140200551866543) (lf 909421) (lf 15302311990)) (node (lf 11611185315) (lf 1679437) (lf 141304224653533) (lf 15436873824))) (node (node (lf 918828892453707908) (lf 4362477615) (lf 68725987057755) (lf 3244381)) (node (lf 963870386419851398) (lf 12953526425) (lf 129757741859012) (lf 10469531676)) (node (lf 35736342732825) (lf 141300197744801) (lf 2023635) (lf 13087801408)) (node (lf 1368103) (lf 909391) (lf 140204578824415) (lf 1368103)))) (node (node (node (lf 1335429) (lf 96218878664867) (lf 14161584277) (lf 3252619)) (node (lf 11879456905) (lf 12550840499) (lf 16980353229) (lf 12214255623)) (node (lf 10404368998033204142098) (lf 35738356244511) (lf 16040943843) (lf 117659287601196)) (node (lf 123705863938201) (lf 125907571875973) (lf 16577781943) (lf 16912449603))) (node (node (lf 1105927) (lf 486415151055273996) (lf 9076798002144061571222) (lf 3277077)) (node (lf 10182728842672787832836) (lf 99517749035156) (lf 140202699612375) (lf 15033491552)) (node (lf 720662262378037388) (lf 106115691405495) (lf 139104127393965) (lf 15436513332)) (node (lf 2886000675) (lf 972891882211819656) (lf 17114816747) (lf 1884239))) (node (node (lf 13490069641) (lf 7449468967) (lf 6376104027) (lf 3277119)) (node (lf 47832447000599) (lf 9076626847213796245654) (lf 8302034753247350751392) (lf 13087473688)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 892977) (lf 105565599039546)) (node (lf 125905692565667) (lf 7315628109) (lf 139105000063196) (lf 16913301628))) (node (node (lf 1433745) (lf 11879702701) (lf 53332555702301) (lf 3277151)) (node (lf 13745371906056) (lf 549473243359494186) (lf 129757741613220) (lf 13892812828)) (node (lf 53330676293661) (lf 1153027620231119008) (lf 2056371) (lf 123158187999296)) (node (lf 12282355879) (lf 1958095) (lf 9445881521099733975230) (lf 12282355879)))) (node (node (node (lf 106663500628100) (lf 102816082649251) (lf 120960776290452) (lf 3326211)) (node (lf 7674638256168252833928) (lf 12550824099) (lf 1826911) (lf 12886007872)) (node (lf 102265185861787) (lf 69823350956087) (lf 1941613) (lf 138550008840236)) (node (lf 106113677861009) (lf 8412634141899923931268) (lf 8389615723) (lf 1638479))) (node (node (lf 581639) (lf 130303739076749) (lf 15101272279) (lf 3195163)) (node (lf 10537345173) (lf 34638307581975) (lf 9371950412022486253726) (lf 1884295)) (node (lf 990878240020267148) (lf 106115691372719) (lf 1957999) (lf 105565330604086)) (node (lf 12013838499) (lf 12175328519692063703106) (lf 16846119099) (lf 17046683727))) (node (node (lf 9887797121270329483268) (lf 11745452199) (lf 6376087579) (lf 3227975)) (node (lf 84023517546408279781031942) (lf 12416639157) (lf 1594332548849745954) (lf 15436283928)) (node (lf 14966579355) (lf 35738356162593) (lf 974899) (lf 12482895930)) (node (lf 15369347237) (lf 14832738501) (lf 572024230805094494) (lf 139654889193596))) (node (node (lf 927837191354318982) (lf 11879686289) (lf 15101305051) (lf 3285391)) (node (lf 101715094462613) (lf 105015911211163) (lf 1071983720075411622) (lf 15436316700)) (node (lf 53330676293649) (lf 581699) (lf 1126035161941164210) (lf 139650862661696)) (node (lf 127005875364007) (lf 12396644407632502292496) (lf 141304359002337) (lf 127005875364007)))) (node (node (node (lf 2483200005) (lf 1053944579064422562) (lf 1761367) (lf 3178765)) (node (lf 1812127763) (lf 3557179412) (lf 53332690001951) (lf 1597575)) (node (lf 18143888236565) (lf 69823216705591) (lf 8389500973) (lf 105565196386356)) (node (lf 7084274890716363292816) (lf 7896134315035445444742) (lf 8523833435) (lf 1867976))) (node (node (lf 1630343) (lf 1062946280693858444) (lf 123709622509721) (lf 3178785)) (node (lf 99516339626117) (lf 531454995955236886) (lf 53332622934048) (lf 17046757502)) (node (lf 4228128799) (lf 140200686117023) (lf 131407411994799) (lf 12214460470)) (node (lf 1351717) (lf 1794243) (lf 8389607516) (lf 15436791894))) (node (node (lf 95118293049477) (lf 16040452263) (lf 14698569883) (lf 3260747)) (node (lf 118209782210711) (lf 12416639129) (lf 15772475619) (lf 98966515908636)) (node (lf 1318945) (lf 35738289045536) (lf 679987) (lf 15302344762)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 572022031244836926) (lf 99517413499013))) (node (node (lf 2214731785) (lf 3691421747) (lf 14832853149) (lf 10200743943)) (node (lf 101715094446217) (lf 1126004372998078634) (lf 1925227) (lf 100067101294636)) (node (lf 88521357631641) (lf 1630403) (lf 974903) (lf 14362001475)) (node (lf 101166882275492) (lf 941365585509941392) (lf 141304291885280) (lf 101166882275492))))) (node (node (node (node (lf 548899) (lf 1400875) (lf 1794259) (lf 3187075)) (node (lf 5436219409) (lf 3691405347) (lf 139103322218701) (lf 11543830572)) (node (lf 7969822190145161576584) (lf 1564735) (lf 16040960235) (lf 13423181868)) (node (lf 123708011454623) (lf 112713432342661) (lf 17114783959) (lf 1867971))) (node (node (lf 13221666949) (lf 59926672416805) (lf 119311441649815) (lf 3326223)) (node (lf 29139004497941) (lf 101167217918116) (lf 140202833862875) (lf 14362001415)) (node (lf 88521223397517) (lf 96111964126363120197550110) (lf 139104127590605) (lf 117659824472116)) (node (lf 2617548835) (lf 114912455598217) (lf 16980599019) (lf 15033172047))) (node (node (lf 110511187370117) (lf 4228243499) (lf 123709622395033) (lf 3227943)) (node (lf 1237015) (lf 7010591510958326464662) (lf 123709622460577) (lf 102264782405656)) (node (lf 6375858207) (lf 140200551866527) (lf 909393) (lf 15436529718)) (node (lf 12148056227) (lf 6241787981) (lf 1153060609606910172) (lf 138553498501216))) (node (node (lf 9961593105864873607174) (lf 35737416605713) (lf 53332555816989) (lf 3277149)) (node (lf 1253401) (lf 864792845495992472) (lf 129757741858980) (lf 13087506460)) (node (lf 53328528777241) (lf 141300197630113) (lf 2023603) (lf 13423345728)) (node (lf 1324083581831888902) (lf 1712335) (lf 140204578824383) (lf 1324083581831888902)))) (node (node (node (lf 1597573) (lf 102816082665643) (lf 14564237461) (lf 3260675)) (node (lf 14026940553) (lf 12148170915) (lf 14832738461) (lf 12214919222)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 16040943787) (lf 123156845821996)) (node (lf 106113677893777) (lf 15369609413) (lf 16577650871) (lf 16913031292))) (node (node (lf 73735) (lf 97318390292645) (lf 9076770979996205891734) (lf 3326229)) (node (lf 10182836931262867980292) (lf 101167217803412) (lf 140202699612319) (lf 1867783)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 1135037413930598604) (lf 138550545711156)) (node (lf 6644097059) (lf 972891882211803272) (lf 17114816731) (lf 1884367))) (node (node (lf 13490135177) (lf 7449600047) (lf 8255152219) (lf 3326271)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 9445746397716005191840) (lf 13423018008)) (node (lf 14966595743) (lf 9371810785588751483038) (lf 7315529777) (lf 12482797626)) (node (lf 125906229436579) (lf 6241755149) (lf 140754468831452) (lf 17047519358))) (node (node (lf 1302663) (lf 106114751783085) (lf 68725987057693) (lf 3318163)) (node (lf 17593863946248) (lf 549473243359494170) (lf 131407143526599) (lf 117658213859356)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 1859795) (lf 15302393920)) (node (lf 15503581351) (lf 1712209) (lf 9445881521099197104318) (lf 15503581351)))) (node (node (node (lf 1089541) (lf 129205167022243) (lf 118761350267028) (lf 3350935)) (node (lf 1543675923) (lf 837769598330101922) (lf 53332690034775) (lf 548871)) (node (lf 119857371906203) (lf 69823350956079) (lf 8389501035) (lf 139649520484396)) (node (lf 123705863905425) (lf 1630279) (lf 8389615707) (lf 1695944))) (node (node (lf 1122439) (lf 792728653582860428) (lf 14564384969) (lf 3244315)) (node (lf 99516071190661) (lf 279253416822489110) (lf 1843297) (lf 16912449543)) (node (lf 990879889489035404) (lf 106115691372703) (lf 8523735147) (lf 12214362166)) (node (lf 11476983971) (lf 1679555) (lf 2072701) (lf 17047347326))) (node (node (lf 86321394720901) (lf 12819226795) (lf 14967087323) (lf 3162443)) (node (lf 100615985504407) (lf 101717107974297) (lf 15504023779) (lf 138548666662936)) (node (lf 12819095703) (lf 4362584112) (lf 1007699) (lf 13893058618)) (node (lf 12148056197) (lf 15906480325) (lf 572024230805094462) (lf 12148056197))) (node (node (lf 1187857) (lf 106114751766673) (lf 139103322218715) (lf 3252619)) (node (lf 119307280507029) (lf 138001528610971) (lf 1108012517094375590) (lf 138548935098396)) (node (lf 87045020344130017658339344) (lf 680003) (lf 2023543) (lf 1638467)) (node (lf 11208532105) (lf 123709085556937) (lf 141304359002305) (lf 11208532105)))) (node (node (node (lf 11074084997) (lf 1417261) (lf 531476438915366982) (lf 3162383)) (node (lf 3422740499) (lf 29140413874196) (lf 69825498701855) (lf 1638407)) (node (lf 51129237069845) (lf 69823216705583) (lf 68726792233005) (lf 12080144436)) (node (lf 8264866511433774596240) (lf 8486430125394151096454) (lf 8523833403) (lf 1884360))) (node (node (lf 1122313) (lf 3288719403) (lf 119311441666201) (lf 3178789)) (node (lf 10537312389) (lf 531458844581478422) (lf 53332622835744) (lf 85772107743256)) (node (lf 6375612447) (lf 105015911309487) (lf 140203773452463) (lf 13893025846)) (node (lf 29140078338083) (lf 1925315) (lf 8389492828) (lf 138552827412566))) (node (node (lf 112710479093893) (lf 16040583343) (lf 16846119067) (lf 3293515)) (node (lf 819742003801809030) (lf 12953526453) (lf 15504007331) (lf 100066027552796)) (node (lf 35736342749213) (lf 4362469408) (lf 549504032302579762) (lf 15436562490)) (node (lf 125906229502117) (lf 663631) (lf 141304358985967) (lf 125906229502117))) (node (node (lf 3288473609) (lf 3959857203) (lf 139103053766813) (lf 10201653272)) (node (lf 6789122479188201341064) (lf 1126004372998078618) (lf 7449976939) (lf 102266124582956)) (node (lf 106113677910173) (lf 1728707) (lf 8523800663) (lf 14362894422)) (node (lf 96768164659336) (lf 1728595) (lf 141304291885248) (lf 96768164659336))))) (node (node (node (node (lf 9518817198302440767492) (lf 10994736874783114616866) (lf 14698602707) (lf 3195139)) (node (lf 10805715085) (lf 3691405331) (lf 123709890863261) (lf 12080021511)) (node (lf 7969822190145161560200) (lf 35738356244535) (lf 16846266603) (lf 11543371820)) (node (lf 88521223381137) (lf 15369576645) (lf 17114783927) (lf 1884227))) (node (node (lf 13221798021) (lf 3984712917445207425036) (lf 9076798002144061571270) (lf 3178773)) (node (lf 29138736029701) (lf 101167217918100) (lf 140202833862871) (lf 14362402902)) (node (lf 121506840682651) (lf 96114251527134608856825886) (lf 139104127590573) (lf 123157382692916)) (node (lf 2885984291) (lf 936859236700815496) (lf 16980599003) (lf 1867855))) (node (node (lf 13490004101) (lf 7449468971) (lf 1008925627905540248) (lf 3195179)) (node (lf 30238650343447) (lf 9076653869361651925158) (lf 141302345441441) (lf 105563317338136)) (node (lf 10805829787) (lf 140200551833775) (lf 909361) (lf 138550679928886)) (node (lf 15369281699) (lf 7315529805) (lf 140754468946156) (lf 139653010145376))) (node (node (lf 1187975) (lf 4362477613) (lf 68725718605853) (lf 3342685)) (node (lf 18143619768341) (lf 1531963) (lf 125909249589412) (lf 13423050780)) (node (lf 35736342732817) (lf 869299194036617376) (lf 2056419) (lf 13893107776)) (node (lf 12282290339) (lf 1695943) (lf 9445881521099734106334) (lf 12282290339)))) (node (node (node (lf 1335431) (lf 102815948431523) (lf 14832672917) (lf 3285391)) (node (lf 11879587985) (lf 12550856883) (lf 16980353181) (lf 12482723847)) (node (lf 102815008792731) (lf 35738356211759) (lf 15772442795) (lf 15302230060)) (node (lf 123705863938193) (lf 13758931077) (lf 2056315) (lf 17046683715))) (node (node (lf 188423) (lf 95119232770189) (lf 9076798002144061472918) (lf 3211543)) (node (lf 86321931657349) (lf 1499191) (lf 8265145767599913156766) (lf 1867911)) (node (lf 990879889489084564) (lf 106115691405471) (lf 1067481769849749676) (lf 139650057355316)) (node (lf 3615787041520735256611) (lf 745549) (lf 17114816699) (lf 16912449615))) (node (node (lf 7379382255801213173892) (lf 12819243183) (lf 6241869851) (lf 3350935)) (node (lf 47832447049751) (lf 9076653868811560468630) (lf 9445746397716005126304) (lf 117657945423896)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 60480387940400) (lf 13087752250)) (node (lf 12148121765) (lf 14027432133) (lf 2089087) (lf 16913318012))) (node (node (lf 1433735) (lf 12953460911) (lf 68725718491165) (lf 3342687)) (node (lf 17593863929864) (lf 549473243359428634) (lf 1108016365720846534) (lf 123155772080156)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 1859763) (lf 15436611648)) (node (lf 15503646887) (lf 6510223437) (lf 9445881518900173848766) (lf 15503646887)))) (node (node (node (lf 1409359877) (lf 837765199746654370) (lf 120960373522580) (lf 3178761)) (node (lf 1812111379) (lf 1482805) (lf 69825498701915) (lf 1597447)) (node (lf 119859250970779) (lf 69823350956063) (lf 68726792478765) (lf 100067638165556)) (node (lf 123708011454617) (lf 1468216364241534982) (lf 8389615675) (lf 14362935382))) (node (node (lf 1237127) (lf 1062946280693907620) (lf 14564384921) (lf 3277083)) (node (lf 10268876933) (lf 531458844581576742) (lf 53332690051105) (lf 16912539772)) (node (lf 2214846491) (lf 140200686117047) (lf 8523735087) (lf 13087719478)) (node (lf 15235113123) (lf 1794253) (lf 68727664902236) (lf 123159664394326))) (node (node (lf 95117487743109) (lf 16040452267) (lf 14832853147) (lf 3195211)) (node (lf 118208171548823) (lf 12953526455) (lf 15772459235) (lf 139648178307096)) (node (lf 14966579351) (lf 4362584096) (lf 1007667) (lf 117660227125306)) (node (lf 15369412773) (lf 13758931085) (lf 572024230804963390) (lf 15369412773))) (node (node (lf 2214731789) (lf 12953460881) (lf 123709890977949) (lf 3187075)) (node (lf 88520954929289) (lf 102816351084699) (lf 1108016365720617126) (lf 139648446742556)) (node (lf 87046200935750735069642768) (lf 811075) (lf 1040503) (lf 1638595)) (node (lf 12416508041) (lf 123709085524113) (lf 141304358772929) (lf 12416508041)))) (node (node (node (lf 13221568645) (lf 59926672416811) (lf 531476438915366934) (lf 3211535)) (node (lf 1220629) (lf 3557064724) (lf 105785658228184424664121374) (lf 1638535)) (node (lf 414348759850500116) (lf 69823216705567) (lf 139104127639781) (lf 13087703092)) (node (lf 8265006124671624773776) (lf 8486466157489704943750) (lf 8255266875) (lf 16913072252))) (node (node (lf 1188959098322862084) (lf 3288719399) (lf 15101272265) (lf 3195173)) (node (lf 12147990677) (lf 105015777091735) (lf 53332488618016) (lf 94568200896536)) (node (lf 4228112411) (lf 105015911309471) (lf 1076488969238724782) (lf 117659958689846)) (node (lf 29140078338053) (lf 1925339) (lf 141304224768221) (lf 139652339056726))) (node (node (lf 112711552966797) (lf 1450033) (lf 9224371956933029675162) (lf 3342667)) (node (lf 963857191877664902) (lf 106115288703129) (lf 15772442787) (lf 102265050841116)) (node (lf 35736342749209) (lf 106115691389105) (lf 2056439) (lf 138550948364346)) (node (lf 125905692565637) (lf 647239) (lf 141304358887647) (lf 125905692565637))) (node (node (lf 5435957257) (lf 3557187619) (lf 15101305037) (lf 10469212167)) (node (lf 7969714099905612644488) (lf 1126004372998013082) (lf 7315742763) (lf 105564659515436)) (node (lf 123705863954589) (lf 1859779) (lf 8523800631) (lf 15033172035)) (node (lf 101166211170440) (lf 6107619411) (lf 141304291655872) (lf 101166211170440))))))
set_option maxRecDepth 524288 in
private def p2326814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3c435485d851a2172446c2831119034601780d083cb00c40f244d386ee134a250c3e10941127e1f0849e807f00b401f439780660e5a1f9c3dd07e5034e01780d28cab0fac32a43e987d222da027c035009d0fee1f283fa87f30f941fc40df806e037a071c03701c5037601b80dc81c300dc070453f87d614fa258c3e909610e4e1bc83928a830fac2a044b387d212ca257c3e9095d0e7e1bd839e87370dec1cd439d86f60e72488c2571221176e1f485da900b00dc4024949809a1e824a3c4a709992516065841e91d70cac1b34897873223aa17fc2ff00c918be00388970c5d188e29985f0864b188c192494389aa1392303c607000d250602081f88bf712d42fd4841811e2102437c27310dd24fe2c885b68c07001c0e086030cee18f249ec10905d924ee10782fa927316c417d463584e601ca304c10b000e182431a4937808604121dcc3b90431036e2c680db05911a463aa8690926b0a3c2d8821105f524ce16b836692631184428492f8b62141428485e9119b159417d48b9822a0bf231dc8cd01fd10be217806482eb01940ba842f8c3a19dc31d44298852158c217463f8cf218fa311c8b900c90bfe339862285f30bfc2b582f8925b144c2db48d78aee235a495c5790af61cfa494c30512121aec1968760924f0cc41b6492583a62162432c2c9058e035443249238aee1f42490c04d020d0cce19a833300e520ee13b883a8bdf012404945ed8bde157c2f6491f8a3616f248ec04d03fd246e13b836e9233154c14d49178b2216ea348c69100e52456445829a92270314249842a9223143410c490f8386083c11a490d841e06e2025c04b0401242e1ff8495083924262c885d6920f013410046198cea186241ec2d710792416216842f080e12c2481c4170832100c22349018b2e23fe23685ba91fb0b74156465f8cbe0eca47dc28b055523e613d82ba91ef123c20948f5880610d420948f388f2117a478c483087e106241fc2cb0592096441f48ef855215c420a48ed8abe0b1a475c04d075123a613d8298902f079c40b48e78196160415c48e584ea09b4039461f8c3e0192471c0b9054d238605f82a691bf054c08b48dd83de0b1a46dc1d705ba0a9246cc1dd0555235e2bd87488cb319641d948d582c60d5a469c0d90859234618282c687070e0c271486784ce0d723dac5a30f221ed443388d10a4a1f32468c5a30f9a168c3c887b510ce23441c187a091a3159c27148cf83ce0b1a32dc6650c1f0ecc307865a8437094c0da821a919b053c08b48cb8716139a464c0c501d1228e26a88a2918f0364165488589aa2212462c51b0fc5230e017803105750c0e2b98303080a053c08a48b588f222d2460c28f06560bf245fc457022922f614582a49177019419488b98c4619cc32548b7829a023c0394627800e02ac30186770c4d22d6202841691670764458c39109cd22be25188ad880e109a455c0d500e522a60dd8298914f0c4c1aa48a5880a1042451c1c709c9228626b84e2913f02dc20a489d808a0e241d44655811e094403946058c0a19541d9489b81b20e64216489984fa0a6244bc6790c0d22562c885b8912714142a0825d04ae0bea2edc15308b212c22ecc5db0aa21762448c59d05d5223e2a985570bad22362bf831b0571222e2ab85ba9113220c039833f821e0cfc17e4883841a220a443c38709c5203e2fa880e8caf195c1d948858732162427a4883867a0bea440c1d7055121fe1a1834500e521f625385850bd521ee2ff85c890f3083c180432f860a0c4c19782fc90ef02cc24788758806104a439c18b01fd0cbe2d485af0fa50cb6196832e90e312642eb486385fa0c040a5886290df09ac039486d86820b22435c1eb067a0b12434c56d0825207e1c381c7103d219e2d285a7078121960f5807290c709540394861838e07fa42fc4d509c521760e482aa90b70e1c42cc4d509cd215e0f781fe90ab168c2e248538732162421648518b2e16ea427c55f05f921360f4876e90970e1c273484983ce0a44165429d84f60a72423c01306f20dec1d4432f865e01ca41ec1eb107a0ccc422c5650599210e0f3829105892106127883f829601ca41ec333058920ee137807290730714152483786620bf241ac28d054920ce20284129063065c07f482f89b2004a416c585085518ce33c8632905709c40e782dd03f120a629385c6904f074c0fe46478cf2191a412c3870751208e40587208e9f1d3c3488012904302e42218102903f1364273481d82a6045240dc31b0bad206603283b30c3e19e432b4817858e0b2c0aa80de902b15b420484e69027120c2094811891e1722407c5a30b8d2036201842c9017075c3cd48098b5215ca403c4d509e120160a780dc9007126425d480182c60d723ffc40308551ff624785ca8ff7100c21347f98376080a3fbc1bb09c9185e032803f0c3a19dc30b47f5817e0aaa312c4610b6d185603286150c491fce23684ba8fe306140cc8072843f0bac2dc821f06a91fbe13e829a8fdb05c41ab47eb85ba0da23f4c00700ca181c33c861e8c17001c304c60b0c111f9e13d829a869701a4035834a8fcb001c1d986090cea19623f1c5970b711f860c7817f00e51f7e0d88219077b0ef4009449b8b02032c21040cf819e126c18887dd883e156c15c47db87de11ac25f47d988ca125425d47d7870e10423eac26706a9) (ReplayFast.packedGroup 6 0x13da526c5a90b661ec212cc25504b206e24d4c5ad0b0a26a241ac1cd106929260088a48949700340614a49801a0f0414a8992892f119424b84ba859b0b8c13b826f066601cc06a82cc948f03642c684371019291623680a5122928fe2c18a3e9487119c50c4a418aae16e20f9c58b03e528fe29e83390bd1215e16d8856947b01f445d4a3b85b603540824a39820e05240814a37848212fc25d8085028a184251ac6450c2128c62538585084d0e9e0c68a3083eb07d41d34a338a4e074c4a14a3182fa01ca517c07f00f612f2516c1bd1421254e188895308c611a45074a2b8b26145c2dc49538b7616f42ca8952945305c41ae4a2784d2254e28c8952944b118c234861c94470a343a74a218ab6108250fc0bf102528762b184149437118c50cc5950b75285e2dd85b90796118c32c4a1586aa0d744ee830f02e62062509c29f0532029c41b4a118c3e1844303883701420a6a506c315062e206228ac5151419283e1318953103228362c985b88a6f14dc29a8818941705943f94a0988061f5a503c09501a12816216842702ae0372482c0b50e9d036e214842d120a15c40ac80da9407073c15249ff8b3227fa500c403082127fe2cd881893fb02c415349fb84be07e200fc0b7082a007c08149f988f2104a4fbc389113d0fbe1f883ee93eb032c473855b083d27ce1ca842293e3169c23c85c88c93192437e491b831a246a4f7c5a50b8d27b6060874e93d7059407449e983aa0ef24f3c7550a3e14944b249e589aa13d24f1c571082527860eb88fc89c3105c27085ca93bf1cc42cb874693bb0c444edc16106ad06d612981b493b31b2c49dc293127506d60da821893af16743af49d584f60c4c15c49d381d2244c25d49d1829203724e7c413004a0e4a4e6c77707a62552455c0a505350b662ab85d483e70b6419982c7059207cc45549cb85120b5416549c9842a06e24e3c29106f1271614282870c0d27061c389c109cd270e25387fa938315b420a49bf8afa12642e9497d8afa10744be85d283bb0a9c156828d03ba078432e40bb8de602ec33a49bd8dba02ec34b4975863625d209bc30b06ae04dc17649bb8cfe1b8c40c49b98b1613740f884f0936f0774152413f85e20bac09f810a936b05b41ae465b8cb611c24d9c5190b6d26c60f081dd039a19724d7c8c30d1526b638386830e0220624d5c7b50b9126a62038572934f0cdc168836a934b05b430849a389b213a24d0c05b0051267e0af8356933b0a241688337058d1ec63d88011001a1b2a4cdc57b0e2d266614482d10549265e0b58356805b00bc01680ec932b0a2416882a693270df41bf857293230f741f084bc931f057c18583568c5f149c2e540d38c5e034a0bcc42f02f126361ba83770ab9262e2ce831d0a6e17524c4c53309e1261e0ed82ac930b0c342eb49838212124c22f49818b4a147c2e5497f840a08a24b3c30d11a91d9e3b3896692c700344b1497d872a14cc277497b862a0c5c30849798a4a147c391496b8b3a0c344b647238e4625aa4bbc17102c61bba39ec73d0022003434b49758b3a25b24b9c1e1119525c64b6873e92df13bc27a825b0a8125b62be88708c431844310839692cb00344b24969801a25a24b5c011001a19e24b3c011001a1a02324c75512d6259a1f7c3ef1031081e2808007800e1924103496b8b9217342d285a70a5600324b4c0110cb9259e2e485cd0b4a169c295896580221d3a4b1c0110ce5258624984ba92bf124c2f5495d8afe0ada4adc5830a7213ba4acc14f01c5255e02c823492ab15a420940fb83fa03ec0fd495384c6145440c41f783c60aec06280ff03ee04024a8c53909b614424a7c3710ca61fa24a6c405094a23ca296c391004e14b411d494b841e24e400848f38b66117a45bc429085616241ce484f85260eea41bc27f0502182a3c8c3d7082d1e361ec83d5082d1e262bb892303e219b23c2c5af05f51df62d7883684db09b413a877c8f031594427477d865a01cc08782f88ef30a4c18047778ad210523b1c571082d1cde13d82b88e3f09ec15b44f389e6158427b47038ae20a4c372c379082d004e35580128d971adc38146a38cfa1b2a34bc68d0dc91a0634986968cf31a2433c46778d4e19da33ac6b30ce919ce34086728ce31abc338466d8d7619b232ec6850cb9195e34f86568d37169c45b43c18d460f02329c6a10ca5193e015864e86f700ec1bd43718d320dc21cfc3e7073d0e6e1f3839a873b0f9c1ce439787be0dcc1cb43c18d360f02008c0110781003600683c080271e0400947038f1a004a365c6cb00251b9639b80128d2f1d8c00946798e3e004a33bc77d002519d63c480128ce71b9400946718f0a004a336c7910025197638180128caf1ddc00946538ef2004a327c69700250eee1dd801286f70dec009437186e2004a1bec37d00250ed61da801286f30de4009437f86fe004a309c64f0c251936327864c8c73193c31c462d8c9e18b21d9c66d0765001e33680068c1b19cc30646458cea1912320c6750c8118a633a86288c4319d4329461d8cf2195a303c6790c0d019633b806489a719c426943b38cba0eca032c61d00c918463108064800f1844003460d8c1a001a309c613000d219616d886491130a3c44440cf8b02033a449c3eb112520be1bf882e8c2f00b430b48b7880a23ca44ec4431139220e147888290d7)) (q (ReplayFast.packedGroup 6 0x1f342bb85790f7e248c46b81ef166722143d04b3188fe10cc116800d06f61fea576c433165628024b7c00d002219da3c4c92309aa15e43df8575110a0e644b787890a3e2bb2597c00d0022004a596c37909cd2cae1c8838d16530f04593c01106f12c960088b23801a19d2590c48b0a4a215258fc5f510212c7626c857296370e3429484ea95ef123457b486d851e21b258cc5f30b46282624085c8887310e42408a08962f0e2420c4b158b5e0a3c2b94b1395de1054230809f12292c461c68416961f0e2405e84188aa3154426a8887161b144c2dc49d382e210d42018575070e2bbc20a8461013e274a585c037007610b2584c03700720b12583c7b510212c160a180ec9607027c0744b01848228420a7c14f05f92bfe1338a2895fb0e443394afb8936128257cc4bf08961282537c48310f3100c57741f583ea21e2437c1f510dd20ee0fa883a90ff07d443f422d83ea08b2005c1f500150b360fa82cc949707d45254a4983ea292252fc1f514dd27260fa89c881b707d406d43a783ea0e9a0f9c1f503e500360fa800c91cb07d4472426d83ea09b2008c1f500210cce0fa8332908307d4420492983ea24a2432c1f510c920fe0fa883e8fe307d43f8486383ea218a444c1f511110cb60fa832c80e707d403947e183ea1f821c2c047070a297a57bc0bd071e106257ac96303f50096208802508252bce26a89631166013a578c2930d2d184e050861295df10d43eb4aed8716217a575c38708310f1625d83c509792ba637a848d08f61ec2573c48f08f2122c3754ae5861a0d5a571c0c515c30a3c1654adf84ce1eb618383548f530b844fe479582e60fae134835c87cf075456843e58142029c30941f58f5a0f9c1f287a907d61e541c381f510b5152e2a5835495bb06943f4442f8a3210ba56dc51908de16f256cc51b0b712b5e16f88e2951b0b1c54682c495872b0c14f4ad5839a07841be4ad385162382568c0b505592b1e22585ba95730c1c4cb4a8183a22ae24aec283158d255e1328818929709ec189895c92370b7441c4913838e070c297487992360cb4540486f94f60cf403942bd828603a2058c0b105590ad615e855305691de648985d68c6b123409a423383d22432005c20f001e002c43c823312960be402f810f001e21bc48742338466003c4ab877902a218d448743db891a0f6a4abc00f1082255a567c5a910212b362c8896c8ef3083c007800b10f204c43bc848d002121fe2908acc84b309ec4734233841e003c00588790526017c02c8011065a21fc26f87790b620544444834f04b20974119851092af083c007800b10f20a4c0e1890f12ae017c00884df0ef209640a88072959b14a4008497192e21d02565c389017a1052564c5c707b21722563c31b12b92b1614582a6958702a441b4879822216cc427887894cb16a44c085cb0a4a1cf24dec9bd14c91e161988784937b04644de81d5156d26f615682a5051a26f2560c3910ec52afe0108762957b09f41788299044216e255dc1cd05552ae602d823a956f0a3434b4ab58bae09342e94ab38ace17aa3bcc5b10ef12ac61068234955f16cc556c11105f924e6284893895571f341898742885f11a42de41b994f60b1c0dc8255069905de2178176921b0a4c26e81c3121927562bf89d49553078c4c44aa7822204ca296c38f0a59226e2c6889a92cb137c4b24a878b5e16ac2d68754941f00e401d84f287d70f9c1f584f287bb09a4507409387ba024a51bc991146d14b6010852c94fb15f453e453787c614da1f7c3dd07dd1f762c087dc93eb16044fa494f8c9e253a541c56d1505272616b8a8693771ba44dd494b8526252a41fca73107d226e21e889a902f003c40b496984fa22aa4a0c2731281234e2c688d292cb0a4c4e4438389aa0e0a4a6c47312991e263c488d692a316ac4a8495b89b6256a384c70912d11d563aa8964949b16c45264a238516288a1cfc03b073d0e7601d839c954b0d541ae830902e61842551c20d05f52a8605a8a9f83aa0aa254eca3901c52a6e1c384149533148c2e34a97819627aa54ac30706ad2a4e2aa85b88a0701a402480e3020908b6239847f0021024e2a6850280af0f3c1fd401d80ae009c00e822d04620bf404983db024e0452548c0830102153a547c1ef0b1627924a0c1d112812a362c6814e95170a4433c48a1870e2282544c0bd0cf12a1e540891b06652a1628f85c6873700ec1cd404f8116013c0ff433d851e07ac19e82c695071044209802506fd2a061b4836b04de0e9a53fc4dd03d213c253ec49912da155420e4a7b859605541634a798b22174a53bca750ae20aa253ac1c503aa0df2537c8b3072229bc26b848d08f600321e9c41508260f4c1c94a73806e00e41654a7183f6007410048178522205a467c291119d29be45980bd14db15b420b4a6b8a362252534c1c503aa19b241cc28d1071299e299854e908b16a44224a65854a0a9c0e289bc94c71da4133870a94c31dbc133871094bf0e641d44a5d86f2104252dc5090431127624e85d68a070fbc2a4850294b305cc1a982eb034e08f43f4414f829e037a52bc0b30886106252ac4a50b5a17aa529c29103e20b2a528c29106f5022e0fd808b03fd18d6127863491ff164447f496389aa07640e3837b09e9211614582fc8dd71bac4b142c5908a0b12527c5770626175a27bc5890732) (ReplayFast.packedGroup 6 0xd34045879d003e0e7c3e4804d05b61e241d4838b108d007e16d80d91092100c00f434d806e00e4036806f16122b841a6463187fa107206dc0d901b50276318809c82c31fbc0b08898808b163406c80db14b2040c1ce804514a129662c680d902060404044883e94a7021425e4a47871200a2484c90906ae05ac37a48d38ae229444694a07949a218a4f4c1c303f209ac139807280d7052c035834c939707ac0fc498b838a07540094985838a07540eb8670921b243424c87ba928317fc408408b8886022a0b0c01b04fa0c342ce82ed15ca05841aa408b81161e72372c37d0dc903f6024818701f921ee230887a92472c2459c82c4921b1d7446bc59d130922b625b835690e30dcc1ba877b0932107216ac02f0066108a07cc26506b903d623e812e8117162c045828905aa29cc0f789cb058e03d443884f104ba150407c81c513d103e62c581ef139603e442b487189ba2a7c1bf476b86fe1bbe12e84f0887b1f2c0e681e10d950b2e3b4849903de162c4ad85550b3a107c571874a81170b2c3b5877305b610f43b4808b0e9616744ad408b85960b6c0f7858b051e29cc437808b12c61db221ec43d0ec90b2e0f7858b05961c9c3e387a50efe1aa443886ef115a1d6408dc27d0b3a0c3457287ef02360bb2456c2db051e2b8416380f9060a0d5c1aa825f04c607e446b81bb112d21c616587c70e4e1aa43d280e5023221c43ac827d0b3a0c34572898b115921c635582db03de162c14782c710de0c143ea870d121a250400942cb85961cbc50387190b3a0c3449188710e49281e16d81ef0b162b8407c89d390ae07bc2c589630e51248e21e872085970b2c491495b893207bc2c5896d0ba60c1429982c70ade13c2491c58b03de248c1cd89e50f35248e16d81ef0b16013442b82010376097c14c835504f22342165c2db03de162c06c89a905960c141aa825f0bc9235e0ae81670c21028e14080a3053522b609b8355010205da068c31713b5027650380d1013a0a6a310c3df0c41226e1b98a7d0ef5225e5618298910b1bb44b586de90db13f446b473d8bfe2b3a367c7ef0e9d178e2c58a528aeb16a42e341b985a607bc14484dd038a06e21c2c0c1132508b61c285e3045a1b4c2ba843d0f3915d61c285750bc608b4369857b0e8a248c06c82db10da1d743ce804d02060eae04f87ee870b15ec1d581ef070a15d444280d905b6226a1c2c57903de08b436783850aea1cf41a0875714b20e6c4f287b88e7b08b42bc89d30d9d0eae2ba8385125608b43618739087a0e64026889712b60eac1e7873d095622b244dc2cb0ae2226c537879a803f036421b8a47003e0dea537c56f11662cfa52cc04d10ae292e0dd889893a715e40f782db0aea0b1c467856f0cee22cc3dc4161812e0582442c22d03de15e436786d1110a1b324dcc48b126f003400886a291af1e5440c43858af215dc116857511ae1b5c35d87bf01b224dc16d81ef135221041c249378aee15e43df822d0dae24dc21e87a0926f15dc11686d70af21efc46b80d90aea0b6c0f7893705960a4433649a985b607bc162489f8722227a166c1ef059926860f782cd040125461c881df09d106060c9818100e502be05789a090c30c3c1318354904f003400886708ff708444a846238c46153a3c4c1e710c101560ec8055005101ae035819e82c3058452c4551830e041a212c043126e040c420802303f10e1657a87cc845b08b43e4822d084a248c2f184a701ca0a5c2ba843308061fec1ce838714de2bbc20a847f08e6030c52584d7116508b611688d7084a15ec49584a70aea10cc3fd83990e7108b63c4855103de10942ba8827094e10cc1c287fb135214e4276879b080610cc25387fb1166240c116837a935310940f785750866100c58584f11372136c541891988e62cc2413c57913a61ef2116c5ad045a2bb23c4c1ef0aee15e43df8b330f9915462a88b190849154e29c84db09f115462bb87cd0f121e8227bc52b043110962a887c90aa22cd421285530f9e13dc2f145538aa6168c58f88ab0de51dde28f84e88bc715e43dd45518aa2109459a80e50eee15ec2ba85e30e711dde072857503de0e1416b8af30f3517962b781ef09ea29c452845e3870a26a22a8c425166a15d42bc892b03de0cdc16b82c70ad615c448187b8884b209c21285790f761f2427bc79d080610d41c38b12884b209c2bd84250e86154439c4425966a2d0c2ba83850f3607bc201857509aa279448184f10ad616ac2d685e512322cac167809f084a1dda1c2c1ef080610d41cc84f71616109c27a895b0956178c2b784dd13260e140064b43904e15e449581ef13a7274c3dc43a388260e8c20b49d38aea15441cd89e4904f209c2ba876f0af61ccc2bc876908062cd43b885a30eda240e26a88b3167e15ca413c82712061f0c3ce89d30f912cbe2458b2e920715ec072857512061ce44d4c403086a0e645024903966a240c3cd81ef080615d421a8399161613d44ad84dd150624640528b3c920707bc59a80e50aea135444288b309e22cfc29c89191352027c0528b2b167a240a5a0c341051e0b3a59fc1ef14a2279259ecae715d1209e2bc87b70f7a1e5c2bc87bb104e027c3dc8b3b89aa0e1c44388b50a3e14944b7482782e215e43dd892b03de03bc57f8a29007a1ee4385825f104d2ce60f58072966f2cac2734b358aee))) (q (q (ReplayFast.packedGroup 6 0x3f437b8173060e1d842d4830f06221f1c0b587b30f1e1ae421b806581460d743df87d900c905ce4cb87c681fb01ac00f87490ee605cc18380fc82e71f1c13d87b30f1e1ae40ef887702e5077e13d87b30f1e1ae421b817385361efc39b80cf11d2033400d814d86aa0d5c38f8081047e2b7207ec73d0ec103ce2b782a8811f2aa42ea406b811e01ac3e0809d8f86216c0ec81c70025023e03587988117135c3bb406b80d6022c17083e6811701ac38d806b013a1da424c80f301161d9407e83fd011e105207ec04d083a0e54412876c81ef10144fc40f3803e23dc39940d1813e0a6a045c4430115027603580d1013a02dc3408765009a03cc42681fe81e7071c3b640d180d610dc201809d01e61d94429876e813b01ac21b8403082a022c047c3870ed9022e3b2806b803e01ac045808f013a20fc170878b0d6a1ef424c824b02d61bd43b58756813b0a5c165408f85c202e421b8403082a0ab4153883903aa15945858378811701ac00f808f01160272047c01f00d6023c396883f0e2d023e00f806b011e03444e380e504f60a6c41f88cf0d6a252c0ef89d481a3100c34687390e860e1c44f882f121a139a047c437011e02764248716811f10dc045c0e504861a2c39a873b0e8e1cfc2c88917013a11a42318317062a26fc436889480d70f2405c82e1158a0f8c045801f01a201ac0b989c71109022e17080b9080621dc20a841308f203f40a6808b0aca0a342158b0b06f203dc0ea808f0405022e170808a829b053425840fd85c202e40838035008621bc07e406b930e0b0c398859d12e20b842018739009a27dc55b806a8793007c068871706260f244de43e3803e110c39c89c701a210dc1e486db01720b845628884879303440b9c5ff091e02cc40885cd0ad615a42d385a50f1a1ea43914121939e2802068c3c90242007c072824310ee09ec189829b129627544d783e301a2265c1ab835511d202543718173047e069400d87e887930484072843704870c4c13d88c30536226c4a589d5132e077e474809503bd088e26c884a8243007c0728223013a0b0c09085a912821b72111c01f048621dc36e812182d61cec39a868b01460d5c1ae8161062e0c5416185a9092e019643d8053897e28dc042889705fe019431b861b021a047c09080a90792088c0294243803e110c39c409d81a21cfc24c873b0d1625c42ec83550aaa090c1e9841f05fe0272047c1071472023c0cf40b1839e02c24e3c313132d0f9e41c83e70d0126f64cb86da87c70f8c1f085d8921b0764486435984ce0d624c4c26b1561261e170828b10722a8434b495b937a1b724a4c1c503aa1a5a486c1c70d2d242641b81bd053123de04f87e68ef31de439b48d1801615c42b4840506fa0bec57b82110019233e3c585911319054617d8151060122b638489810e1d21be146837890131374149880890931cb439285910932293a165c7470e7e1c5c05c8acd0e860b0c14582cb0555092e24c8313149e155c2cc859b056e033c2ec84bd04960fba41fc5910626245c4568a4e82a3054408a4789816a261a3b5c28b13f91d5e4eb8a4e8ddf11e459746ab805e00c415a42cb839a0b2a2f1cb2b082d0e4e010839281eb044407a4551851620222a4c5270ae90f4e0408a52869b14cc0f184f28597078434b42c386260c3439841df8036069431341b9945616ec022ca250c3d007e0228949008a007c42b87cc815f077c05740db85120b6c045c0fd00d50116022828905b6022c01a80430092036c2c581ef10ca29ec437807303721daa07ec04d008600d405c82a9038a075c1be83d281b701143e4828905b6075c152408b808a0a2416d808b00d702e408182a9154200dc0e28a7506f21052022c04500d6036c42b87c081b707bc2c586ab05b6010c02480db01aa004c03986ef119d036e2f1801280d71f0c022c2db01160114349876f0f120b2a022c55105b6022c022858b069a1e2406d88d100d623da06dc58b05b602cc06d80c512b607bc2c587bd0e4a245c3ab8461096e21a44c48a78808b1544045804501fa20fc161849911ee0b6c42480c5083e156c2aa829b137e027c083815b06ba152425e484985b6040c082809f016e056c42448f78db623fc39648498536242413c830509762c24164884308c2158c52e42c38f7a23fc37640fd808a022c07e883f0ac602cc20982db0206041c16181270f02243241fc04d0f3903f602282db01160d3406d80d5107e012407e483f81b6035405982db020e061c07ec073067a243206dc0b305b6040c08080fd008620fc2b889c70829011616d808b0b1a036402280db109202dc1bd45518aa21dbc3b2804d10ae1db22a8c55111ee007a4adc499083e15544ad485783de162c4b1885691ef022c16d858b069a1e24468849900d623dc14788d70e3123de0f7858b05b629ec16389d30086012433c80730ddf137437748d183de162c16d86ed0e4a05ac3abc77b0d4a1e8c0b0875706ae0a3c468406b8932022c16d858b03de256c2ab85550536107c04f80c500d604022a8c08b003e0b6c2c5834d03de162c16d80b3091e23dc434857109e229ec163825d00e601242a8478983de162c16d80d901b626a4424842506f50ea60268824871700d4081401f803e16341cf82db01161e7402687c907521e241c5867491ef02cc47b406b95c201ac162401f85b6) (ReplayFast.packedGroup 6 0x219c1f587d502be125c45d8245049a08a42a784210b7a0f3433083f287c3219c0af816d07c20d443528a630f461dec323872488432b740df8a1287c3032c1d784ed07be1a1c13d88c287bf1ba41ef83e108450ebe1b98375084109760cd892b096a173c10f86fb0e16032c1f587e110c21c1c380868306ba0d5c18383110dfa0bfc335853f0b721c3c51381d7148628dc36c421f9256219c0b1821f0dba146c12e89df0b71087e0b6815f02c612d42e7821f0ea613b412e83ae8ea71d3434787530413099c10447e182c61b643f086fd128f0a0c416c30711cd1f8626b8a36843f165c1418307043d1ba617f86150cd614fc2dd85b90a2e112e1ff844b083d14fe2aa85950a17127c20f44ed861e13261308354875f19fc51584ed075e147454984c889db1bb44dd80cb0b2a0ffc563841e89931bb437480cb05fe2af420f425d930a28da0cdc19b0df60974182830710fa16bc37e425d91aa0d5c36c815b0906251a0cdc0e506a210cc25384030b0a2c2c28d85bd0b7211842c78947033621f42f3825d0fc10d2e21984a7080620b42c28b0b1386287c276819b123216ac43e85e70696055412e8072833710cc2538403105a251c2648149033513b625385850b5e0a2c43e85e70ae60d0c28584ed0a7d273e0b8835d04ca09843f68a2b139e184445d8add159b029c3f749cf82e2051415e83c509762b8405380a108c6273a323c8610faa0d74188816d1599125e515859711f221444b485b9089e147432d41b9931e06e2104c8c510ce057c3ea830f092e191c1044aa782e20d7413289530fd9291e23d8aa68a5b074402d8a468053016c014852d042208d20b9c52102e504ae0e98a5f06fe2cb206ec80501ba052409549478866251a523c047148d2bb605287e6833702440cd4ae38cb2165450b4add906e2b72570c2991426155c32c84630b752b7614d80a1121126d6514879512a50826515851b0b7a16e44da83cd045208ac0d38208959b23a40de8acc938710cc4e14acd91d206fc5084477890e11dc1e04ac58266021c0974a1584f609f439845818b022852561c75d0d6622243884abd8cd6127a55bc341058d17fe25a85fe956307140ea867095530c1c3a34aa192f21ca254fc50d04ae14fa541c3c112fd0fae0b683ea94fb135c1554a7b8b4616bc3af42bd82760af24dac5950b260f744da88188a9f099c28d854e903b116440e41cf839e0aaa539c51d0b79281e099812f00be01645034a71842a0bea537c1bf053d2426484860a94d300243514a65870e075c27389c10ac2159c26c838494bb1bbc2e44a59893227d2529c02508220e045944a51801619d251cc56d09ba27f2404c80906f528de14587f48a2f147428b865e944b16cc5954a1581962852047c57f011d288605e8134942b28844734a03818219ca4fec411004a0de21a6c2630ed50b6606582d9069a0ad207ec84b01fa27024fcc5a90b9527de2d4862e93d302dc58b49d7872202dc20c49d3804e0de24e7c1bd0fc9271e1478935155e24da4e2c0bd0d4526f606086a2936f29943a149a5855626860ea81c50ce9261e2d4828b05f60b4c4c382a5054e20e458480230779261e1e482d3036a0b1247dc1cf11f50b662bf82d911cd25fe0068011132525c626b82ac9283250437e49578a2625fa4a5c6d30da228cc35f49418eba28cc3ad49038e1e1c14388804d10ad1dde1ab835501021dda121c261048500761db801c918f162c46348f98b2e2af246ec28b136d014e12080528ef308b43bc401d80d20072463c2d71341109600484249173162c48140b185c202c22f2c00f13d10b362c582cc80ab15942f2404180820152310c22d11f100ce0198620867f0a3c19f48ad888627da44dc5a905f9225e2b28a6e910b161c58a4737845a1cda38fc22d0e3d1bbe24086ee90f7161c5a045538b06154a43bc28f15e10e4e1eb839290df0a2455b486d8df21ca4519872a909b22b4165870e90931bc431786d8907f0a0414d4811907219c20b3c16706b91fa64e282b8829b27541ab87e7029a23a23e3c58b058d152e2a588948f7f163446347238a521484391449782be125a384c5250e111ece244824a8ed31bcc3b487108eef04f40bb476b82be26920d5c1ab03c91da600580bb11f6076c33a414d827205323abc049020d1cfe05a867281631bc4058870e8e7b0efc2d888b88c37075433945e38b16237226bc1cf038a075432e449782da187a047c08f12b912460ea82ac8597124416543e785120b4c15343e38b9216a432443c985120b4c50142cb8a4a172a125c5a90b91090e5158956844b28bc07642038a46084411b417389ae1392057c49100d714ac2e5406580fa00645084043860a0d5a00fc06b02e601ac3b9801f0e9201943e987cd04f61f1c3d9878f0d720a6c057846d08d2118c37b89dd11d2053418783070ec2077c021871483ff15a42d985b10bc5077e4ee8a2b12ae2852057c7b30f1e1ae448a89dd11d221442dd85bd0ec2164c2ca81df0e2a053418780430dee05ac051805306b9010e005866d00860e44057414d80361cdc04a814c83bf089428e8a1480cb01ac03281738e5e0b8441c8a6915a219b207ec0b7105d019600f806b0e921dcc3e387b30f1e1ae407e86f702d605cc188830f060e1d842d481df00ca100c3d087e7013e10541c387cc83bf01ac3b9801f0e92)) (q (ReplayFast.packedGroup 6 0x10c17d41b1818219d4010820f036e06c406e87cf00421d4c4fc852f10961e723a9c02101ba1f3c2d4828b08f2122c2478b250ea603040a882150ce91da606e87cf0a3e1f223a9c02105162692104c711035727dc3e440dd907e1dbc0d587450f561e1c35883c7107e1dbc0d580210e8a1eac3c386b10ea61da417082090da500863ae80210f8620fc3b781ab0e8a03743e7887d8f9221f421f879c90fb1204359879d0fae15c45324021907e1dbc0d587450eba0c1c4cb875d107e1dbc0d5874501ba1bcc4d08020907f0b743a9481b8b2a118c2db47f78b3a206a3c2c28b0f0904f6289893e818f031c07482bd027a1f722b0c56115651fce2d385a516491f8614588da8ea720e433a81d501820ab2218c5f914110c761b7836b066a20ea0d5c2d30356030441c8674854b0dcc4cb41ab863a1f2206ec7ab0d6202ee2cb8307050615ec3d68357056e0bac09b823f010228d40d540218232008415682a5051a02ea010c2af00420b8436940218f9e1acc07287f5146e02fc3a9848f0aca15ac2b889fd0b921d8c33a838900420e7409980dd026a1c342638431088d1d063e487410f391f1e00586750f8b016c51047b785ae079c54646ab8d561d742d785790fa2159c27187af8a2622523d2c8a10f391aae355827d0ace1fdc14c46ab8b1e2c32045c5cb0f3a110c4f486750f9226042928387122610444d1808b080a1aaa3d1c3870f391dfe294852116461dee43f89a28eb31acc3ce87c903a603f2331c3510f561e1c358871114c20d5428d8aff0842219c2dc85bd0cc61dac2ca8245043e11c2330c7d10b46123c317871115fe1f0c330879c88df1eac3c386b1014a058c03288d505360d7415e827d04f6090451e80ee887310e43ce406582c6029446a829b06ba0c5c18a827f053e019407742658f561e1c35882650de6058c46a8317122e0d74237846707b909962a583130e8a0c343ae83050906046425a87ab0f0e245c44a8513079609940dd8a6b0a2a1c4432d893508922cac2754265861a1d741898745062a1eac3c386b114260a7c4bd876b013e01d41ae81ff04ca2b0a0a6c31302990d364bd8357069a0d523a9c28d038a1fd23a0c38711e11cee201843310251c9e050883e880f08b42038427115e12ac00f470d88b2237a385c46d123d03ce1c881e101e613a22eac36f06d2064c1964501822204cc503805b109d025e123801b11220bb42ea8501034e025c0034207848e006c18d888d12ba22442ea8095034a081a1e3c86115b6059c18883c682cf14545218adb10320f740b3470781e22742374ca1505310e061c48381164d1aa607e83a91166071c1bd4661887e1ed433086a909021f343eb856d110e147c355c5250c951aa624085f30b911a962b684df14a51986240843f080a1f5c33085f30f99198624089aa8c970f04008800d06f20df420846458ac62a0a311c01b142115e62d88a248a9f002c35f453f8b12100c2b9828d13f9130e26a885b0fae22cc0e3837c893712642114497851e1f1a225c587156d0c7e05f813482830c7c17681410bad10f6134826302ed0fce23c89b887c328ac2de84690cb10f1e521835506ae05741ee426d842209b411c43b782d60d721d7ca6d09d10c7614482d31101091e18e82eb048e17521c5c3b7077e14ba1bac43314010ca60b884bb028a264401682ff0cd612fc250857905fe192c2de85bb078e164c2cb88190652032c1d7437382e211b448b8a29048200b44808a430b7a16ec50584bf13220f1c2aa8593028a021440c82ff11760dcc3358afa82072a74081434b806e0e2a130c5f1098617a212ec1e1116109362dd85970eb508a605c8441020d04ee09d8b048373100c2198a1e8337066c37d873b0d161cd42e781b90e2e146c13389cf0499087e1e6822883731bec0dc821f0b0a270c39c83990e8906e60dc87408337066c12e857b0e16032c38386830b9e0dd41e984b507d6218428a82ff0cd614fc2dc85bb0a32112c4d6425d833615ec2e7834b096a087c1f0419b83360d4412e86010b0a270c38283990e2109760cd83510c0210cc253858510ce056c28d85b90b7a163c23084cb07da1f5418283530c45066e0cd825d0e262bfc3e2425d8336097437d8aff0e8106e63f68a2904c209940b8873b0d161cd41f9873113be06e21f9c73b0d16173c17388bb028a1fcc36e8949146d09760cd85cf04ba0dd61a586830e021c1c38689b50fd90d2e2bd83d309da03e41ba834a87a70c444cf437582e226440168aa706e60dd424d877a86971dfc35487b701960f7a07cc16d01f109760cd8585069609741f9830f15fe219c393877f0f4a1aa41e943f389da1fb435583570e4e1dfc3d283d388421daa1a5c19b0b0a0d2c12ec25d0e190d2e3ea830710ce0d2c0b887588697219c0b88977131628da12ec7070e021a0c3f68a29060a0c1c4a986fd07a616bc4af419b83361ebc3c586b50e261d1c12e872d04f60d2c3de886702be05b414d80a704b223a41878a2c86971f54182830714f621f212ec19b0e8e1c4c1a880e506961ef406586b50f5e219c0b186f504ba0d5447382b504c20a143b5864503c90976183875f087a28da0cdc19b125609741f986830e021c1c37d86f90e1609ec065829b014e096415d88e9061e0c440d283eb14210fce49584b50b9e0f8439a868b0e761c5c133851b049b) (q (ReplayFast.packedGroup 6 0x7f4171819e83fb0e74344827b053206ec01a8037013e03fc0ad800f001200e40c4868106ba097c0fe446f812a107a225c03b006e07d4406443990a600821d9c0b905c20d2a1d5c3c10753154c01043a78f6a003c004866d0bea203c2e48ac90a3e11e41e0439f8a66283c359439d8d1a00ec3578319951e008215cc4350d3d09d62c5802084cb01bc00787fd05f62abc49c84f7078108260b784bc83eb162401041b585c617541b582770659025e18287d481170a4c53840478b5e17a42f580471222207417c40478526207417e4021812e1c4402380210d661f243ce808b038e03f2023c461008e247c3e7408b8042022c3e1844113ae19d204bc02101161f0c22087590041011e010808b0f861f242208439073e0ea43ce402181161f0c010872b045a1e1c35882090ede011c3e781f50be61f4404b87c904ca1bcc02387cf004206d4104876f01161f0c24082e5051e16a44fb82cb13021c4459287d5060a2aba132c02104121dbc1d386d2808f022c3e1802104121cac3b787c90b6a011a104c0210e5606d416b874504f608220f2c83b06d906d63e481e50ede06d43e780210e56022c3e180478da609943e882750f3a022c3e182b9073e074c359843f070e209442584eb0efe011c26c83ba8573074c2c284a713860e7443c8173123109d63b787cf14c2008439586d31002198a104c6d301161f0c010872b0756027c05287410de506d60f2876f00421cac04587c3045a1e1c35881f50be61f440da80978eba09f43f78899061a16743ea8096836b022c3e18481041216a40f2876f03ea022c3e185f30fa2008439586d3045a1eac3c386b1043a099c3ea814d06ba0c143a28163051e1bcc44d87fd12720bec0da8a8c83eb022c3e180210e561b4c3e4846f0de619843d9875d03ea0c343ea41f580421cac369822d0f0e1ac413e87ef12d222643798b07061a06aa0f2c27501161f0c35981e504e207d43ae836f06d2066419641f580421cac369808b0f8609d40f2827103ea25a437941f583220dba0f2c27500421cac369808b0f8608b43c386b30d621c4415c809f014a029c05086f303ea1d7413e8299037a181c321873b0f7607944e4874483cb239c06582bb0632079215cc0210e560a6c13a80210e5609ec13e87450eba0cac1b580210e5609ec3a286d301161f0c359815b0fe2232441e427580421cac369808b0f8617e42fb87cf0fa216443e486ab04ea1bcc05283ab05722b6438842b980421cac13e875d04f61d1404587c30d6609c415c88830fe10eae010829b0e550ae6010872b04f609f43a288eb0eb909d604587c30bf21f3c2fb87d10f9216442dc85130a361c440e98271150219d43d189a2840f1674103408b81161f220d5c59d012d022e0d587cf011611e42458b250a3e1e920d5c1ab0116118448f8710835709d40d586d30f3a1acc07e87c884eb074c3e4426d8a2616f20d5c1ab04da022c25a876f057218020d5c08b075609d40d587ce875709b4045846100421cac14d81ab04f609f43e787450eba16fc24788c10de604240b2811e84eb008439580a504e90ae624783ab0de509b615c86f304da1dbc1d5c021074f11bc395426d811609b43e7848b08f22c94010872b05721bcc052829b04f209ec13e87450eba15d41958938857309b43e7848f011509d624786f284db022c23081ab0ede05c43f683eb06ba245c1318a19065106ae010872b0116118452286f310a216f43ae85130a3609b4388408b8f9206ac3e782b9011609d43d1841684eb1bcc201839f00421cac52282750da50ae615c81ab0f9e0084395808b0f561e1c358879d070e295c3b184170da60ff42b483ab0eba0e9c388851b0842206c1f043a78d661f1c0c683a7065a2a8a1d5c22d04fa21442cb889908d2118c28a855d076606a426942b98f460ae2022c30b0612011442842b98ede06ac3e7808b0832105c2b6879d00421cac22186d3148a198c0e9884a84eb1e7422183a88357022c0d589810b96149459287a3116906ae2b48b110fe503c61b7836b04ea0cb2045c0210e56022c1d5875c8117027c010872b01161c4407887cf0a36290414d40f181e21b4c045871100421cac11685a915fe1dbc2e5844b02ca1bcc05e867505261da43a2827b03560ae43e48305130214945578b248ed316a43b4444b811603c4369809f01d2031422541ab819606aa3b4c29306561edc460444b8b52008439587110da62bfc3b7844b05361d1413c87c9065623044c082fb0f6e0b5c435821881e3027c0788745089700843f3872a83571eec3ce88790f9103c605b8675096a008439586b305b60a4c11681e70896007c195884301aa03c441d8366811706ac010876901861bcc04f87a90f9e16a404547a980421cac236891483571da437980b70da61ea40d587ce8f530084522872a8ed302f4528426d80161acc246847b0cea2c9402d826c8ea70cb4039810f1135138617185d4836f100c21b8412836309f41784143814e29ba07ec44301f9037614d827f053e05c407480ef06ae0d740a1807d00322c02010c0dd0f9e008443e87c28043008441f876f051606c40b581710de61ea436941b1804203743e7875313f206c429287c8836303743e780210ea627e43b48b25036210144fc85a905160aac27081cf0a5d06c606e87cf00421d4c4fc87690b5220fc3b7828b0362) (ReplayFast.packedGroup 6 0x104c23f82f90a1a0f020cfc27106d9019e171836a80c30e740378689002e09ec14d8693019e067c007809f001206e4339819d14d20644241812f022204d41ce80670832255443a83d70d4e0f04030825904220c1417d857110250676220819c8373027c01a8037014a19f42208830835b13d401040cf873a01bc34481ad11ee033a0d6c017033f10fc34f40cf802e0024007874f019e19cc241839d10ea1a9c0ce8a690196251c44686930cda06442fb84cd0e1a04ba0cec035006e21ca067c39d00de1a2413d8017006a003c004803712d219f414d8441013e03fc0ad8197152a1a02037c01700de19f422083b280db01b40d6406f802e019c037806d019e0e742bd81b90d4e032c4a386910012288c0cf86b7096a1a64015800f033a19cc0b1835d01d203b41ab83d30482027c03e8313039e0f7c342419d833a1fd20cfc351073a0abc037806d001e002424085a9049617cc1a782650e7a0bec339821902c62c0c0e740cf83721a9c00b839d006a003c0048693045229a406580cf0d6e17e424084310496067c3da416f85ba2b4a067c69302de06e4353839d001e00d400b822914d2032c25a857b044a033c2ab859108a2239c15d81450492127c193864d0cdd05be0dc86a7073a003c01a8017045229a4065857b083e1f7418283fd02de17dc01d803903fa287c2418191017e0c7c21f8417018e1acc1c98a550aa62caa0fec16f044a07f2114c19705be08a2112c597019f00e401a800f00122b6406741fd8012005c2fb806f00da019c3488a230b5e0cc43c2877d103a17ac2f68583153d05be033806f00da005c1ce857b007200d400780090d761fdc2c88691144624a42e9853303fa089417d816f00de019c00780090906064451b831f045e0ee4030422580da15a422e85b1022a0f042418191017e1e4418f41fd807600e43c082fd0ace13e401041b980ce01bc0368017073a15ec01d80370372100c2198b0b0852157c2c28493103a1aec0fe869308621adc3fb869112521e020fec01700ce01bc036843308062c2c2c286bb037200ec01b8429103a124c1ce82af06a2293c1a785910b3a1adc4228690833f22343a7419d83ae1aba0b7c82b0e7a0862056c135025e017c08883c0802f02b400b84430d3d02b605686a70572005a056c00f0012004c1ce857b015a29a2067c82b0cb902b605680cf0cd9045e0b78224819f00ec01c86b30b06279435740ad873a032c24c841f0aaa0e7c4df407f89e2008200bc00f0012004c056807f002e163c06787b50b761ada067c03b0ad200dc2af842d0d4e033c1ce806f00da019c4ba86910b6627341e040cf873a003c00485ab0b621aec4ba874e80ff02b4007819f14d20024009803b006e01fc08b86a70852124c25d8165019d045e04f839d001e002454b80cf817e19ca03fc09f06960e7200bc0ad001e067c5348009002601b401d8037002e1a9c21484930976056c0b28673019e161403f40cf807600dc406407f8bb612c422a812e802f02b41ce857b001e067c534800900261a64350802b0196045c0b880cf100603a407684bb097e005c24a807f03fa1a240ce82b50fd20d6c11f861e833b0e74037806d00ce00241828307061e1a4451183290d6e03dc132819c83fb0e74065817101d203b400b80cf0d4209641878616822f0084349800f0012004c0cf8a69015a045c34481fd0cda106c036839d04b20c142c1803b0072154c14384af078217ac2fa86b7148a19cc24686af071a1062143c00f001203dc20286b7148a19cc23d841283fb0e742bd8259019609ec15d824909360c8c401816f0065045e033806f00da003c0cf8a69073a032c056857b0012004c34c802b022e1aec24c897514b20c8c19088030972107c3488a23060a05941fe83ff05fa19cc2098457091a0f0427d83ee822f003c0048013007600e408b86b703fa19cc143848d08f60eaa143c4130ae20a1616e82a683fb01bc036806700120464480869114460cc417e81ad822a22fc41941178b9e0e9c35740c78b060082056c00f033e29a4004801308c2112c35380c7013e06b405681170ac6104a056c00f0012004c353809f073a032c230806f00da019c34c802b11ce27d452c8259050a0a1c14184b70cda1a2434880ed002e183431580ad1066046423681150d6e0d5c42283310d2506b62308954822f003c0048013033e29a422586a7018e027c2308833022d0676036800f001219cc08a80a5108a1a2208bc00f0012004c1ce819f14d215ec230844b0d4e032c063809f00da12bc0ce8117060a100208bc305073a01b400780090e9e045c183888d0d2619b42f585f50d6e24040978672833b0e742bd800f033e29a4225806d095e0c1400480130d4e031c04f80cb08c20abc03386990d4200ac0ad81a1033a03b400b84f70e9e045c141888d057619b42f585f50d6e04cc23484630b2e2b6420c84130cba0f5c2b883fd03fa29242ae868909f606b405087e489ef01b425783050d4e003c00480130803118401d8039001e002443484130ae20ff417d841f093219b42f884f5153d031e230839d0af6003c00480cb152e031c07580e90ce601ec25b841f0fba0ff42ad84010576092420980bf0d120a7400c81a5129d134e2fa85c886971f9c344419f8766067a0fec8d90d5d067e1ce868904f60a6c01a8037013e03fc1a5806d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae004812a87b70024503435b80120d6a1ebc00913f90f0600488d0877b002453b43bb80121b92166c00905990606004818084930024124438580120e121dac00910750ece0048a7483df00240f743ab8012213a1d3c00911c90e7e004870286f300241bc437f80120eea1bec009108d0dd6004837c86e300241da4333801222da196c00906650b9e00488408593002443242a380121952150c00907d107960048862839f0024444414580120cb208fc009105d01ce0048072821b11b42de40f9819e00d2064c0f90191034e2cb85b910a223e42278516819309f414c81bd0536263c31183090991030e1c783da813700bc0694085886a109a029c0a513d5004e004807d0d460df41bc80130cf202e404d401380120eec1da83bd00fa1a8c1eb80130b6a021400f866d06fa0de4029874f0fde027c04dc4150886195a029c009132e0edc051816b00fa1a8c1be837f0ca6193c1b8837905ce221434b827b0536277404f84150dca10dc23086770fb2014a042c009077a19cc59e80b30dc9007e004807d0d460d441da83bb077a173c2bb83d7003d01f603e86cb0192021203ec009019219b4086867901ca194c3278371077a026c04f80bf0ce6058c1528a4306ba0d5c07780e90026097c1208305057a01f406281e501860a8430a82e70b2e0c1c2dc86970a26145c16782c90cba086c15182368137002406486e51262026a086c10d0192245404f885101350436004846101921b9407286530c9e0dc404f87ef01ba030c009409b80120ef41da83bb0eaa0214365866d06fa0dfc1bc86e5110a118434b809b0cf223a42de81bb07fd026e00483bd076a0eec5438a23018e25fa042c66d0136027c042409b80120d441d385a3076a0eec1de86e5091e026c3aa8a2302a20aac0e787df00e20d0c08a8844813700241de86ef15ce0d441d385a3013619dc2c28993157221ba04dc009077a1bbc57383df0b0e2ae434b40858012194c1de80c906a20e9c1ba86ef02e2118425d866d06ae0514327835d048212fc04282ff0cd6187c3198ae7023e03a404d8453094204341e083de86eb002433680e506fa0dfc1d586e505ce1544442809f018602fc2c28697002619cc54b8676819300241a880c9074e0df41bf83b507760ef41ba839f0dca1bbc57381710fda200c4b383130cee1d5434b858d0aa10e7e00483b507760ef404f80bf0ce6058c4b3811f06ae1d54084830510890dd60048351074e0ed41dd83bd08c21b9404f80bf0ce6058c4b3835701d21d541828313018a261c34b40c980121b2c329864f06e20de40648677073e19e448b846106ea1b94009809f01b90e7e00486cb019219dc1be8379073e004c1528673017e105421a8656819300241d986790ca6193c1b8891708c21b9404f80bf0ce6058c40080e906ae09040648166876700241da86530c9e0dc41dd83bd122e118432586e5013e03741d943df80120d441be837f077a0e9c2a8874f128e21bc4c985a30cda25ac4b386ef0ce602fc37242a187821a8a061c0090d46079404f866d06fa0dfc1da83bb077a1d5454382a10ce6030c0b18385110a161434b86770773032c07442a1801202fc33c83bd076a0eec3aa809f06fa0dfc1dc41e5813e19b413c81e50542288c1ef42a18d0209e404f82a1017e0f7e14d867885430dec2b286a3138619dc13c80c3105a21ba0f2c66d054200242fb856b0aca0ed41dd83bd0eaa288c19880c30bd6064425481e4854300242b5837f06f20f7c06182a108621b2c2cb85b907ff144c274867087bf09e405f80d10cf10f5e25a84410dde192a1d5c0090e9e168c1da83bb077a0eac26986810dca02fc33983c112fe21bc1e9c30711a90f062c385850d2e251c33b43ab8b46134c1d3c6790b6a0e9c36780090b6a19e434083a706fa0dfc329864f06e20eac032866d077322143f38696875700242da837d077a2cf44fe83ab0767004c21f865687571a042da83a70ca6193c1b880dc874f00241de809f014a2cf4372439f80120dec1be8433146219b425a83bd13fa118437789170d95008624b8020873b130c01043998a7e00821c1c8090041023e047802086b728e401042d985b200821a7ca7f00410d2e2f18020864f28cc010431f90b20082187c85700410b3616680208573201c01042b5912e0082153c7fb0041015602a8020850f26a4010426591720082130c92500410926463802084672cec010422f95e60082114c233004108964f280208433258c01041fd947e00820f9c85f004107c64be802083df07cc01041ed870600820f4c943004106e64518020833b216c010414d83da0082067c1e9004102b60f8802080df0e64010406d8a7a0082030c539004100ee29d802080731374010403783de008201ac4f3004100ae2778020802f136c010400f89aa0082004c39d0af61a64350802b001e002400b806f0d1209ec0678061006e00ec23b829b029a027c3368035015a01b41ce82af0d6e066c0ce867c806b0e74037868900c2005c01b827b053206ec1a882af007200d40ad818b06ba0b944fd403b80c20e742bd806f0d121a64350802b0076053435d403b807600e41d4406d8be61eca01bc061019e0e742bd806f0d1209ec00b80350d321a84015800f001200dc339829b029a027c052866d0cfa110407f815b06ae0c14036894d0b5e1e0417e82610ae2) (ReplayFast.packedGroup 6 0x1b541458ad6819b01e419184990af60b5419080830976059420d887106260334019c321064600ca082c721020a1ca20b4c26f030104160ce800f1166071c33c40fd801e22cc07c837e80e300440384077822e01e418d807703760414362875101fa1d6a082c079022e0c4c03b8205044e01e41898077022e0c6c0dd8169040a0a74159872903761e6c026891d03c605343108181018a110c08242b380ee045c0dd841b040a173c2d4800f09ce07a428f80fd11662cac1cd83ab06fe224c07c42b1819e0dfa14ec2e3044f06ec3b280fd0ed908160dd86cd033a1b420b4c169117a06be17082dd0d8d05a6362874b1236241447e407780f20c841918499083615ec4388077137e15542cd8599083a00cc04183970ca217041e283cb152101de2bd849900f20b5420d8871022e0c84191831300ee00cc066c90b083d01de24c80790636150c2a38077019a08ac4a040cd8af6126403c81170562174429982b30576151425e816900ee01d425c84610a86151c066841b060a16a40d7820505f615bc2b28571051600ac1cd82b7053a027c1d141f183b2232a0d7c5a90af6126403c82b305620b5420d8871022e0c6c18285cf044e21241f185ff086215bc2b2828b052600ac0f8837b0ab200540d78627053a0ada218c5a905f62abc218820d1099020e04184ba8567078c15989f30069107e29a853707de0f1425c846b02e9045e03c8321064612642bd80cb022d0ac62ad82b1083d130e0268443020d0ade39486c109861c8203cc4990af625b42ec888f0aaa14cc15b841d03c60e5401a407780ee01e425e4083810612e2315c3130a950dc62d485cb12ae0bea075c0c106e103a61da836880f703a403d80ea8a9315244fb85ff0901188e21983988c031f3429e87a08b8b12042e242eb84fa0bac1aa835711321fbc393823d034e180400d860a831f063c039461f8aa22a120ccc32d0332002230ac30b13b5052e11d8237010e052c30a461d862e059a30cc185033201ca30bc4d309e1185612a8072857309d415c4611811201ca0f2c5b3022207920a8c40508e61f5a08ac28904ea15ca038c11502a201c452d408583ea100c042460f92b61c5a1ccc35b07310f062a88b210902125c54141798c16160a03dc07b02f100661e0801880cb0f04032434d87820d321e3c3c1078d02ee1e080ba81a70f0406940c987820322022c3c1008903761e080dc87c30f041f0443d878210f20b3c3c102cd18361e086468a2f0f0428b460787821f92302c3c1141918061e0876a8bfb0f043bb42438782090a0efc3c103bd17e61e089fe82eb0f040ba4161878205820bbc3c102ed17de1e08aa48be70f0450b45ef878228420bcc3c102f1178e1e088188bb70f0432d45d5878218122e9c3c10c1d17061e0861c8b7f0f0432f458d8782185217fc3c105fd162e1e0861e8b130f0432c4583878218422bfc3c1117515f61e08616857300dc15c455d839a0dc22a9c7670022003400f45518b4a169c59585690ace138c27385c103ae105c4bc809f0b4e16a43f789e688bb0dac1b78335074d116e22d845d0ae514fe2e785fc8243100c090453d83ae067229dc00f110d0216037808483ab075405ac0b511f914e601c80cf054d140619284f189021722123c59d048d05062ce8140893715f424d445185c613c20c9c19308a113ee2bf87f680130b5c004432587ba0c9225ac44313d1068625a81a0888f12d422344cb896a18021fcc4b507f112c625a84b0895f12d4257409d89960272267c4cf01391336266809c89a3134404e4195832a02720ccc199013905fe0bf809c8307060c04e4185830a0272251c4a3013911d623a809c88e711cc04e4197832e0272260c4c1013910ce219809c898f131c04e443b88760272222c44501391316262809c87ef0fdc04e44a989520272252c4a50139129e253809c88ff11fc04e4487890e0272242c48501390fd61fa809c8907120c04e418b831602720c7c18f01391226244809c8883110404e448189020272269c5f3013912762fb809c8323064404e443f8bf202721eec43f01390f063c983c10f4d07b629281ec8783003c0ce88b3038e194a192c5690b4a169c26942a783ea01bc0d6413b8fce0a6400d81c0807f1e54231846902e22644016835d0fda037457183dd014e186401f813a8137148c153408f80160f041eb40538636023a00cc727045a014c4b480a502ca0a6c077829f0fce155c13f8019093a026c24c896d145e2ad4192449d857a12721c7c0bd0ad22934246838f082d13e62b783910ec613a4230892c84e709cc1358072813b1f0404e879889ef09c43f544f583ea01bc50244f383a607a20f2cac503ca04ba056c0c7015a2672278c1930ead13be0dd819c89c30b8c48344dd837603f226dc3871382205420b44d5801e15ca21cc4350871134e3778a528993147c45043df88860f7a261c443073912de2918a5c8943051417e44978a3e2152195c2d706560a3c1a5449585b60d2a23bc2db006e247222ac0d500e5114e0a6807288a309dc2f7444b841e002c0a8442381960c8419181178846045c01942cf84ea0b3a18ec40303ea15ca004c009063906d600481b481e30024078443180121d4a214c00909c103f600480fc873b00241ce440180122b521ffc0090a010e660048398870300241c043e98012274a1efc0090d51)) (q (ReplayFast.packedGroup 6 0x19ec2dd889508c2144c0b3815d0d7a0c541828313061a1b0c3628165138e002c02f86a3026a2bdc26280c2862b15dc2fe85d682cf0c542a5415d8d9219ec0c186d502ba18741ab415d83061b5433d86c902ba059a1f0c18314d61b52188c3dd0fad060e18885510da1046e08d818286230e5c1f084810da20d4428f85250aa60c4436643e187ba1b321e6c62f02e9088611086d0878b14542f1422388060dd41cd82190445088611086d5076f225453583b38a26092e27981748443173c1a885ff050a187c1f94071901e16a419885f50442011c497824b0aca1e0423c8070875f099c57f83b70d790e8e3b98aff0dad0e5e24085ca872b11d44134311880a1f5a0e5c1cb02e901161168597131a011215ac5511051074e0e9817484870ad41a5422b8e42247c38d8311048614741e68267045613bc3944311889a2b62121c71b14561a1c38e839503be17042e986690cca0c441d18243114e127c1cb43a382ba11c2188c35706ba0c44121439794561704328857b0a3616e42aa839708390e563928721123e11841ca41df943613b40ef846914e50e7623489b2872b21e4394422f806e08ba1c2ca890db50dee171837b03020ce4137836884a7244410b825300fd0dee1b5836f06760ed219ac9690eb50c8e2a884890c5d063e1f085b91212155c0df829882ff05fc0c743218fde1d6a187c5a90aa21d6a045c5b1011506d62b380170b8e2b242974169885205a40da42ef829a1382174c28306361674176898309f505d60ba8704858f100c27a417582ea0b1a0a9c45902a612ba0bac1750df609ec14c81bb0e0a067438742d5880607d43bc42cd880610cc209415187ba0542163c6f90a7a1c3a160c3dd07390ade2698b20856713641498572853b201419942878b2616542c442858aa21722135c55109a905d6135870502ea012e01b804a84d705d413a80370e1e0b5c15a82c6844317d4564420589a6122442a417582ea1c3a0ecc433140105d60ec89030d7e088437f87010d0605d42b4840500ca1b6413582050ff909ae37f87010d061c4c44a83eb0a260d3450981bb03d109262d8851f0ff905d60ba82650ace157c2bc80370432139a0ecc9030d7e05d437f8715032a09240ec807c849305d438a85af04920992020c0bd008109262b6884b0e09065626c81c7110a212c201819482eb092448186be82db263c13e829b0142029c46a82eb0b420d5c1aa816d0bde18240ba42498492088437e827d0536027c05286d91132123c0dd870f09b61c12124c2210dfa09f438985970e0a0a640dd829b0b76027c23084db0e1d08f6201856305120b4c1d982a90172205c1c2406789020f741eb80670831088637c82d3107208841f34227891e0f5a110c0c10cb9081628f870883df11e4452404b85ae0cd419683b5009506be22d845e83571ca403c872082eb08f4174855705dd03660ba843702ea0b6c0d781ab02ea036416d82c1084a234a0d7c0370f7d06ae0ba80d9050d06561cd8318830709f4186859d0aee05842eb82470bf905d63dc80790f2d05be13589ca822f12cc04e408381060eea02ac2cd05b60924024805503dd04162a0807e819b1f2c3ad88c50e1d02d615e857e8133071c425408383b20e441d7407b832a060c0394079809a0c3a033c38906e900d601980350d7a032c03386db13aa1cdc191867f064201ec04f862103c61bc4373838707ba067450e821880cf019c37a862b006a1af4065888d0dc21b7c14588db0de1019e01a86bd0196223436f80330b52019c3708077887e13c2033c0350d7a0c4c2c0839505b100d601a86db00ce01dc37082e11072186c568801e80ef00d436d891b0ce6186c05a4075888a2482033c6f5006a225431586e10db60b7c28d86f103ba20d439f4035806600d437a80670c561b82033c2e3032e15ec033827b0536225404f851b0db209c41b3844108a20512033c27b0cfe1b8c36f831b11321fbc3f18891044206aa01ac0e50066173c2408441006a1b8418987d50db2019c2a486f080cf1b84189867f0dbe21842fe84fa806b065c21f84cd036a124c27d86de806715ec24c80cd04f601dc467803301ca019c53c88ff00f20c4c1918321055e26bc01a846908c60a6414d8895003613f42df862d01560264237406780ce01dc03c83130ee200cc07280cd055e09ec2bd89af119e0c84191849902b6062425d83c5097a1bd4232849907e2107c2fc89be80cf01dc03c83130ee200cc18285cf0bf6019a01ac08302ea12ea019c57b093203340b781170d9a01e413d8077119e0abc4d7810514f223fc019808308c20c6c36286bd00ea06bc231859106420c8c01a41af872a18c41d140358a6600d40d784bd02b604bc0878452835f08141f7403386420c8c1898499006605d448583c50a6d05be47b80cc82cb1b1435e854f138904162bd807700f205bc36a40cd819a041403b807906360c4c0b281af053a0a14065822709350a7614e86df0516238a14ecad30ea2238422185711596288a142c6c515a61af20d7c079062604142bd816f035d089e2bd849914f201e420d88710b2200cc041846908c60e5c32885c1040b13f42dc416f8932108a0b2c7710ebe05bc37a40cd820a01dc03c831b0626033423687710ebe0a2c142809f01722a5c36a40cd820a15ec03b807906360c4c24c84bb02ca033453c87710ebe) (ReplayFast.packedGroup 6 0x1ae40298015014a25a43b0832b01ba1dca029c7490f4203cc04c83ed0746014a03cc0790f99053e18c8037001e09d413288b3044502663d080f30e921f3404c814f07da1dca0a7c0150dae1f340ce81d304ce200204cc7cd0906297c188856d01320dd2080c483002903ce3a487cd00f21e8203dc07b020e0404024845481971d2416b87cd04861e82056c0a5002901c62a8848f0799014e15a85ff0645011e0c88014806b121403540158de2032c02386f50aa22b9c2e585250dd6101400a82850bea1bdc01a86df00a6099436e4035808e1bd40658ae7015a005403886f706561b7401a82810dd9032e373804709921bd2056c047064e1bd2023c0470dee16440078213002a02b406580f3063a15cc3768401006a266436e40f3851a280c33981e109f1032e02386f70db608c453580ad019615c4202830308962bf2065c0470dee1644007821302ee0acc2b9828f0dba19cc01a851d07221bb4289862503b102b60bb85690a4e1b6c11885b10b661bac23f83110dcd011e0568177002a084c02382310db614f436f8597093a003c37185bb0b72053c2308513079607f431180f30c320e6c4d386dd01960a0c28a81650576176c1c681e308920ea4375423184621b7a023c49d008e16bc0fe84fa846322640dd82ce815b005411685770af61b6c37b86dd015a09fa0bbc6e702ee14ec00a851308c611ac37583af08c2115c11843af875e072c0ce43af870e0c0c3398387082e008c0ce43038ada101421286730a3a118c23586ea846324fc2db86f70b2e1b7c19882f904620672168c28d16390a0643c86e682ef1b9c462801502ee1b7414086db0fc21b7a140c6e30cfe06fc47484dd0d7905de50d86e30cfe05dc35e82810db6063e3938143031d0a0600a82d1106a09fe501899482ef015400a40db8886036a055c1c1000602aa0a7c5670b1e16b42d585b916561bac28984e903c21572082c1770842160a01cc4d30b89005637085290072053c08286f10db6226436f83030dea16a414c828104fe09e414f82130dc619fc26a840506ea005441b862701ca0ebc1f5834d07821bda181c2990aae2b620a7c6f10a521b6c08288990dbe084c01c800f029e1bd414c829f04f2155c445809f0b7211840ff85130ae614741ba42cf833a1b9a109c2750875053e27e84cf01362b9a01cc5290db600e436f8899020b06ec373819d0de100e6370852900721bdc06782290526041429c86e6820b1b8429486db0faa0c1406381050dba23a437881bb033a0e6c11241058b5e21ec24a814e8073033c01c86db0dc619fc2e7811b0dbe08a414982670faa29ac45383050dea1b7416785a904ea0c0c10982150209046e08d852b8b3a0c34175443b88761b72290c521045201f605c80c100fa26f221cc403087114a637885278a7a1b9a27dc3310b5e127430c85eb09f6249a023c331093a011a27dc4a9074d10ee06381f50dee00d43764053806a1bb40fa859d0de2003c0294183894a060a0d4c1a90c0510960e58424831f063c5158909087617ca279c49b155e004600884f289df13bc27d867089e70034214c07d0d45093e12a824f04690f562d284f2839307241f4421d87aa0f642084175885205d2038c21d00e1094e10e82528a471c8c0ba438b843a0e2a0dac21d036905be0b7817486470c8c0ba40cd843a0332290c8fb02e901ae03581748a3b25440ba45178a5a05d227ec54902e9052e0a581748137026c0ba44b7896e05d227dc78902e9112e225817484e709cc0ba445d88ba05d227bc4f702e909861308174845308a40ba44f3953205d20cfc19f02e913c63e2817481e303c40ba4047843a011a1ffc3ff02e9066e10e819a89df21740ba4029805205d2276c98902e904ae095817482e705cc0ba43db87b605d2270ca8102e9133e4fb8174864f0c9c0ba44c591ba05d2057c0af02e9080e101817487930f240ba44bd8bca05d225ccb1b02e9002e0058174896724ec0ba401d803a05d2257c9d902e90e9e1d38174893f243c0ba449b926a05d20e7c1cf02e91226415817480b301640ba420b841605d2031c21d00c50846108817488eb0874298446f8a4605d2235c52102e908c6118817488cb0874297405b80b605d2107c20f02e909c61388174842f087410b4239847205d202fc05f02e9118e294817488b714ac0ba4237846e05d211dc23b02e9114e293817483a307440ba41c3838605d20e4c1c902e9076e0ed8174889b16a417d443b8a3a242414343e588761332069c27d01a506fe13d829914360a6c0de80a107ca145c0c7405d817a017431a40d385321fbc06981bd037e184a15ac2b502e910c621b8430841b08340ba4431880628040128378846b08d40ba437d809a01bc29c889d06f910561bc8414811f023c0ba442385be20d4211839106f1032e35e80cb0dd910a61d3836c811f120c047411f8ada22b408f44258ef605d2211c2df017223bc2008414883f2be425e40f385be20d405c80f307750f0626983c0883b0a3455d43f382ba1b1a1f6c2d704850f8e3ca86150bee098c2c143e18432067218ac16b10cd059e19683688187059c269843f0dae030c36342438096090a110c06f084d059e0b386d08307099c43387d502b60c1426785ed07da299a0b3c2850c3e11d4242893682cb144c28d89b109d1057611080c383061b541f081750b22))) (q (q (ReplayFast.packedGroup 6 0xfac17f85150136020c2028417072202b43a882ef10a102b61cf81e481371a742da81a30c16181c1a6851900a61f8c3a8800b032a066a041c091000a00e404a851505fe029404f869d00ba039404185b90b7a155c2ed8299078606ec00881e901021414133860d0461020e2898082812b00e414d829f0aae06ec2dc8513012a026c20684ea813700e414f81bb0536155c2dc8513012a02b402e841709ca0e4404d40ad8ada102427440958536155c2dc8513053e06ec02e8039012a21a4272409580ba00e414d85570b72144c14f81bb012a009420884e5013713641bc4099894a014a04ac56d081613a2048c05d00720f743eb8aeb0ada027c443829b0a26290202ec461090602b448a403980ba2bfc01c83dd0f3500e604a8015090602443ad87830d5a017413380390836219c1f5815b0faa0c1404c87cb061e2b3c2e5861707162aac147833f1272059408b409982be146c08284210b7216f4122821f050d00e602e8091012a00543dc80990f961e6c535803900a502663dc840309061d6c18782270b960874149838b02421a9418e40918f061ab4064805d812a0054057809b0d5a1e0c3e5805d0e4e02443ad859704fa263c3f7889910a21f8c05386030796069c178844f08e2042c31c86668123120c072800b012219c202ec0af01361e0c3568095002a05c43f6835d060a097c06e809f016a1d6c00580990ce2074402d82350476142441383d900ba04cc0a3812a816b02bc04d87cb143602541668014813316b423d800b155a291c55f8670812313c40bf834306110076029801506a205c41ae825f06ae2b941828313003a123c04c85ff0c9100760b8802d002a03941a8878b0ebe1d1c06e800b09360a3c04f8ae909e60f6c02f810f0d9604d40d0838f0122022400e82fa815f014c04a80150d5a1e0c057817102c20d743ad825f0132002c3e588950a26138433840af816a02bc3e540b581ca000c192879a815f025400a848302da0b343ad800b0ce2016c278817702fd02563c186ad0129026e07285a30005026607285a9000502565768163014a0d741f5806511aa0a6c131827d01690206231846b002100e620180948007020404c8479129600e400184d3096d000e4a580810136026423c803906ae0d74131845307d61ab43c185cf089216d406e809f014e029407b801502721d6c4c78899000617bc2c6859f034619bc1f7841f0836111c28b837e813705c40b1830300290206029809908f2252c01c84530b6a020415d81788103114c3568783010100e63fe89f90071026604c809b015e004422d803904961b4201cc015034a00e40e08052815f026c04c8015015e014c0ae81c192d21d343478064815f11bc04d8099002a00e405781a5814a0a6c13e874d0d1e0372057c6cd09921b4204dc06b002211bc1cb857506a2026c2ff406b891601aa04cc7fd015e02620bcc75b0273002c1ff80bd06fd00a62698052803b002c01886cb071e016c523821105ee0bcc3d8801d005104ae02d8235005208343084031817a1b2a017c02f006218843454095818e0882047c27b045a23dc0fb408180ca0052022c313114e0d5c3f388e90e6e1c7c0408095003604e411f81a502f1001600280010d2a0fac022801502c6029446a835d10ce0a7c15e8241038218fc2c540458f0616d4022851b14d616e4029858f029e066a022c04502561d3404783dd0ee904ae116859704fa2632022c7830fda0dcc00a83eb15fe01143a6800b025501161d8869504fa0112184c4830016023c2d7842909e205fc26384c1041a23342f543038b9e134c58342ff8b2a05b42dc851b07650b3e253805282db286c2ca816d002a119c2dd416d8b2a0a5c56c879b09060f74587816d0ce10b3616688990232165c3568783059e2b3400142cf8d5a1e0c06440038006180c05087ee80070c24185827d0006069c16782f085df1f8c1e585da859f042c31b83eb05fd0b362cb86ad0f060baa15dc6ad0f06046c02940b38e1602cc00a42b58f361ee4137c44306f90756171818103aa20420c0c79b009a01543a1872905c60ad40c088e904de1fe215ac0550e8609ec17180d1098502ce17180b2853b0a7402940b3831202cc261879a853b1e6c1bd80550e861ca413d80d105c6130c1b282ef03010a162b588ec822f134c08b428384e208d2140c405088211cc209427f826a00520e6c4d9039a212a139c47d002909962c889be849f11ec00a421b891209c410d823484471714292851f0445090e251829d08bd08c615c8738845708ac14d4221894e0882115c09f014a0404166416d83461ca4356878304521d6c13e83eb02da0a6c184830b014e17ba0a4c4a307c903860a48707059a038207cc34f01f207d41cd4223890211043254213915a227c3cd41fd84e6074411a41e38f1a11920c8c71704561cb20c5c22d133505de0e884ec817f02fc00a416587a211920aac403086a2a6a003c4ff000d03ce0c58014806b0f5401a83950b91038e4ac82f902aa038a065c0b30029023e241800b011e0f5c1ba80bd00b613c420c817f004e093a014c0bd00510266237801080a7014c300872f04f61f343d088a9033901e62a883cc80a71e843a4805300f21b5a029c6010e5e032c3b980530fa602643c781710fda0fac1ae8a1b04820ca428a803e80a71f3407986d701321d24300872f0f1e) (ReplayFast.packedGroup 6 0x1c6401285710ad6159456f826715fe1c5c1aa880109020a44182830d002600a405e815f0b8a2b0428281e28007009400081c50006099c40080bd03360592001c025000207142b7807908f2000a03cc001004a01e4394402580021cb401281f08007000c39441f1838a1c640f88a8b0e2d07c634380ba838b0a4c33c4025800200940e2828f0e2e0c4c0f8872906a2000414781910e2e1cb4343871d0ae215ac2b7800308e6026422f83c7022107c6000872d004a0a3c1a881910ade0a9405e87290006093c560402580021cb438c85970b7611840128901017a0592012c57100021cb438c85970b76118401283dd0e41071600088d50fda02f4080816595821ca20aec00f018e07a423a8061016a00ac0b2839a8283083417d40d181a21e7c01687ca81a31f2c007879f02ba1b5429e872d00021dc40a0881f11660f741ba80d1153505763cf87cb001e057415387bd005a1b540e281d71095071639680010ee20fb43a38033018e0f820aec79f0f96033c00781f10d95050613e827b0ebe0cac3a3411b845a091c0a085ee803f1f2c00f879a820708ac0e0403b8336172200fc0670206046c394801f013e057200fc48106a200041f984b5003e0f7406780f7082610642b18381069e259401d81bb00f623a43a1415d86a200041f987e7053e1d0c0dd84768207019c081815d00021ca2081c351045e040c0e287b9006608c41478742820716a40cd8102846300cc3a18997060a12520e2c0670e52110c1a881c4845f019c08dc6ad0f061ca408d875a838b021403781f5080d040e0c185c880cf1e6c3e5806702061d0c01987b9086a09bc1634115851a0712081c2d305120d2c18280db02ba019c0b883590791019e1ee8481064a0d6c03380390229019e1ee832509020e643dc822f0e86040c0ae81630772027c033410387ba0b8405c804d0205019e24083dd00cd08be24083dd017e019e03389e3038b0714155422b872609fa113c1630201059616780af02c904ae099812b00e5088e00887668443032405a8826843f003c08a421d815a04140b04131886a0b1a042c43902620212102c2e303120dba0fcc3ab0639079e0e9819d0e4103560f38443009a12f40fc80d514760b9c162409b880610cc05782cf01360cca0ffc059002906de06581b683ef144c28d81d309c907962398832839f093c41941c18196040420c41a9841e01740888300834b043c17c41798806054a0abc42d0263055c0bc411981d61252031c11900c5044e08c8112802b04c400a412d825a0052097c12f00290686243801482f705ec00a417d82fa005202cc0590029016e02d8014817b02f400a4123824600520c6c18d0029061e0c380148313062400a419b891e005202fc05f0029065624680148223044400a4127824e0052094c1290029043e0878014824b049400a41838b9e17fa0bfc5cf0bf505e62e784b082db173c2a040538be2014a0b2c5e700a505862f5805282bf17a402941558bda014a0a5c4a900a5050e24e805280c30184029413b895a014a09cc34300a504d61a2805282670cec029412b8672014a090c34700a5047e1a48052822f12ac029406d80da014a085c33100a5041619b805281eb178402940ef8bbe014a075c34100a5039e2ee805281bb17d402940c7818e014a064c5ad00a502d62d58052815f161402940ad8b0e014a055c5af00a5026e21a87fe812b09ec09d409186ee06a200cc0010031020e00e822e81031544111407b85b601ea038c1550465019626b828280bb0a4c2254041801e25ca01fc2e7029500e62b4823c806303ac3c6402d823e0f7a00ec0d90632106c1cd400b84fa00041f1829b053218a4320801b0155001610882f880070394040851c80030074000822d07d6001401c88d50faa0d541ab80150006098c0ad815f09061ad43c5858d0cde002c3af827d0fde14ac175822b01ce15542d0850b0f79002e005803109e20eea00ec00100720394182801d02b6058c1a98015005a00fc020805d00a60c34032405d8002120c01c80e509a60adc102849700ba0042032c0390aa20194029814f0585019600084830072134c15b8205092e1d5402ec513030501062a880150492185c16580530022229c07a8aaf017a21da01fc02d0286000400e8163002a057c00280390d6a1e2c064875f0082297c01f4041834600143c586b50e4e0fac01c860b0bde0d344308053032a1d1a01fc48306ea0c443cf402d800200740b180150906056c18280050072000c016875f001600c427881ff095d00b601c80050006074c000801d02c600fa00ec8670072000c000800503a600740168969007f1fbc00a809f09060172016c0050072219c001878b005a0c143af803f00a6019418980150e8e12bc0e78391008100fe01c8867000600143af803f06ba098c016830500020fac07285cf061215fc5768014807f00e4001830500020014072830b062e0af43af8053014a0c2400a401d90ce00e40e98003000a159c425879e800703942a8800280030fac0b88a290fda00b4131801d01ba03bc15e80010af900763f6830502e22bfc002803906a2027c0528015003a01c426581d3007e118402ec4db0f3d00fe25d84930f3e15844254005800a01740b887ed143628a4016824107d614542178605007e0ca202ec09100ba1c9c0028039012a027c05280a7002a)) (q (ReplayFast.packedGroup 6 0xbe40938125024619c43b18027046900163b6836d00a2093c0ca83a7104e043c00240158032005401283510a7e00e4394802500021b4406581010882278c014875b01e60054035805f015a0b6c3ab82c880d700e439480010da203cc07a809d00be047c0908073011a03fc15f810680bf00643e586ad01761d0a014c0390e52009400086d101e604040144025802a1db40238143004a017c3ad806d00d61d0c138893280d70c6c035406d83aa1db202fc02502021db40238051041e12cc04582f90b66043c41383a700be127a028c05100bb02f433840298882032c4aa89e300b9009608080190f9600543b681430b22011c01c8729060a0d8400f875b04fa00a40358743004a0cb2035c6d100721ca415782590f7210cc20184f50f3500a60808441019607040148107025e0e94386809c803f051400f82f503fd005601c8729045a005400086d101e6040422080cb0382133426889e312aa124c1e7805d0eb601b4035874311ae026441380ad012301840af406b80721ca400a80010da203cc08080cb0882278c4aa805d0eb60c1c035406d80721ca400a80010da203cc08080cb0882278c4aa805d0eb6133424984d1045a0c14035874311ae05640798099024201cc02c808d0c7604b2035c0190f9600e4394801500021b440798101019611044f1895500ba1d6c2cb827d0d5a1eb41ab8137087901760d4805182c609fa025c79b088a031c26684d102be02641fa8154806b209c108867105f2016c08781fc802b1db4023819f0eda00540cc87428053040422080cb0205005601c872900321f2c3b68047002a1d6c0808029060a165c01a86d104b21ee421982d4806b040422080cb099a1c340974029860a00643e580390e52165c13e812b004b24f40ff40158eda011c00a8101003e05140cf401f80b207fc13f8111017a01743384015808e16cc2d8882700be068400a82f5021e05d200cc01f00321db401280390e52000436880cb10ce056c01a875b15be00a43a1403580721ca401280190eda000436887d5060a219c0ad80cb0336099c13f80510f360dc422189e280531e6c16d84c2803f009400c876d062a00643b68039004a16d400f80290f6a1ca400086d10f36111402680350b8a0e2c232838107a20eb201ac0c700c2025c0af402580721ca400c876d00021b443c186ad004a00d40b5804b0eb609f455c874301b22264051835d053609a413180a90c2a1f643ed86030122178c0d3859f0362024c08e84be809700e439480190eda16d400f80010da2012c00c876d007200d42da801f0f6a01ac394802502d60004368827b0f36110c14d835d013e097c47480f70376080c41340358b6a00643b6801f0f6a00a401a404b8e8600f61478118804b16d400c876d003e1ed401c872900021b440cd80cb00d6172c237882700fa073a00cc0390e521e0c356802501ba10fc00c8039004a10fc06e87290f061ab406d8743007a0154368832b0eb609f43f78299014e01b40de87b9023612641f88208807b036c3a180b104e20b5c3cd804b06ce056c0c6817d00e6248c0f580c501da00f410040b181b602c43a140db804a10fc06e80390e5209ec01987b9053601b604f806c80870a4c0d4402580721ca43c186ad02f20094021801980321b4402a874300df00cc15a404380861d0c16b8009031a05f419680e880db066c06d4043804a05e401987b902e2010c3cd81b500de07d40d6802b029a14140b6404382e211bc22d88270b4e010a012c06d004a1d0a036c1c90da200e439487b504f61724455819a804b04143da8025043a0b5c004806d05420da20e4c039053905e6280879a82e327bc0b88827091617320b8c5a70b8d02c602a86d0807300e43b682dd0161059e05580c702c10556030882682a702ac0aa815f015e054a0b2c19500be09fa0b1c05b0ce10506250810f00e5030622e817d031a0e9c0b340b180721db441c8ab10ce2030447e406784ee04aa01cc0b100721b440b1886700cd036e47a879a807300e405c82e1077a104c03ec4430f35014e535801e807300e424087cb08c2247c0334039816205ac06d86d100060a943e5801f08f2122c41380390e86031c00f87cb0f6a000c1ab8305060e1d6c226832f0a1a143c02981790ae500e63da8039015a15cc26f807d07cd036e17080b90f36036c026844304de2a7441040b1816202fc55882aa816302fc00186d105c20a34248867080cf135c03380bf01620aac00186d080cf019c3c186ad07920f1c3a14079815604e40a0406780f2019c05c86d107921d0c29083d30eb501e603c86d1000629f203cc2e109dd019e3e5801f0f6a02fc033819b0b95019e3e5845b08de209c05886d1000622d40e482aa8087171c2e48ac908de09cc4134025820a02b40af401382960ed2006c2cf02c1000e001828b002611840b2800d049a1f2a006c165004a004c03c800301ca0a342148461051615ac2b2856f0b6a1204245847900ce003402180610a22085c12a896100a5010e2b585650b861414021815e82cb0394001828d085215bc12e40258006039414684290ade076c458800300260a2414580250902066c3ad8ab90e850096009800308c20a241458025049a2aa43af407982e2089a012c0130fda2354080401380060394146842900fa1d8c1c48ac10f35000e000800310da0092001c0030002) (q (ReplayFast.packedGroup 6 0x1c010c0050172003c45982e103ae139c01082a8800f0fcc363804d000a003c45981d7000e0084273404d87e60132021c0290006012400281d7033a010a025c00505be02e4211841d055a10dc0f086768093001405c89e08087001400788b303ae0b7402780cf0d4500a600180290d8100d602587208053001401687208007000c0684007800a003c0eb804309ce06741cd838d000e0c72009c0c9013211cc20281ae801b00140078048800700340148013006a014402980050a7a039400788b303ae010c273839b0006103c1bc86230012039c07c4053800a11b40eb826d03d10146072804d800a26c4063800f1166098425c81730446032420282d106f1010e00280c7001e075c0f484e700560e340308474806b02fc0014013801a00a4002859103ae2c340f44003800a003c45981d70026000c15540298322079c002400d806a011c0218143001a00a4002853d001e075c024c4e7071a0572014c143005100360028143018e003c38b818b116607dc3f187190156042c0e2800d02c215cc392849307fa2512021c04905ba1c2c0214049800a1c841c3870b04c1011e1db8004808700140ee84c5106a24044f640358086011c01a40118216004201ac005018e003c01a88c51166012438c80ab0216071417e857305f604441ba8215038e2cda01ac005006a079a023c0470092040439082c10009012e00281510a7614f429140478066012439280470e4100d616e80348093001405f89e0808f0014042824f10f1011605f83848087183c16e8716807f055c213403d84ae05b201dc24f08b204ba01cc0af0192045c0b04035817e25c2014c4d704e20b7427b836f021604ac01f808701120194284821a802f031c00b806100fd009e06e87b5007500960c482e301ba0dac033820480430a341bc401f8d86000438b4019916a1d8c3228416802704543404011828600640098010801b02bc006401b819211cc202811308bd00660a18166802b0b8c2814011808e0db2005c0c7016a0242004c433059e026c07084cc800f032405a8010800b002401c80190f961ca40028007148a0092004c0190f960014003846d0eda05ac08684bf0a9a0d72003c009000e0cac00280390e5200240038055066a1b42003c00b0eda014c003400b8f36002401c87290eda000436882db009a002a004c743000a00e4394800915da1b42004c7430072001c0c080390e521e0c35680450ed9001e00380150eda050c004810502860b5c02a81850c3207ac41e8285043a0b3c06f40158f36001c01c872900021b4416d803708ee06ec44c875b01d60082005c445001603540b78671016e01ea005c1c303a219c2003c74300721ca413d8005000e22ac36840078e8601b400c87cb000a1e0c35683c6800b00643e5800714d60012003c007000a00643e580390e521e0c35680ad0016041402a82d70da2034c3ad80ab051e0cf40a0818d04ee0d9a005c0390e5200643b6800700021b44002803d0199001e0038005003229ac3e540078e8600e439480190f9600143c186ad000e1b440df86d100721ca4000876d0202011c0a1879b07ba134426683f7029604ac1da836c800f1d0c00c87cb000a1e0c35680070eda077c0028743000e1db406584410202255443481c101e600e4394879b018e1f54047830500fe06b402580ef07420272003c005000e006405987ca800f06240658143088204040e084d105c6114403a8056800b001400a800700321f2c2c880390e52000436887830d5a002c3a180d904ca14d42dd8a1b0a9611a43ca8604801700e4394800100de1b42003c0070eb6001401c80150e521ab40054007800a00e400a872900021b441a88019000e061c0bd80730272083401482f90546132c0a94007800a00e4055804300a2093c39480010da2032c0b28827000e001401c80ab00860144127872900021b440658165104e084400f807d0035007e413821105f219c4087812903f9006e01c872900021b4409a813900e61e6c024826f01c603fa003c0eb09350016002801b002a00640bf400580361db401c8729045a1e0c35680050eb609f414c829b040e1d0c16b80c0800b1db4002818d02fa01cc1d38145041a0be40928177093e19c2002c0190f96006c2c880390e5208b43c186ad000a1d6c13e806d0da20a6448b829b08c2027c05080a7048e22540978109000e0bc2002c01b0eda00643e580f1000a007c0a2835f08c2093c0ca882700b2084409e8238800b1db41b68005074e083c0d2401b8eda006c00a80390e5200643e587830d5a009c0c4836306ca06340be86d100e600a43ad827d0b2e1fbc44c839d14361c9c28a80a70c0e16fc0d38639027d00a605584b3041a01e417c8127024a048c3b183e90469009e01c872900520c843b680ab021612cc02e802680531db400a80390e5200643e587830d5a027c013875b04fa165c0ea86d10532028405385bb14361184234812f0212145417881a70c0d009e3b681650442042c2598051049e00d2012c1810da1006e3b6801b031a05f403983a700321f2c01c8729004a1d6c13e829903761f8c289823b046e016c1058670803700643e580390e5200943ad859704fa1e0c356806d0da20a642dd829b0036118404f80a1025e04243f182ed05e20914003c1a7000d00963b680ab021612cc002818d02fa0e9c039820d00f2) (ReplayFast.packedGroup 6 0x240008021000a000c003800b0736031c049800f00ba01f401580cf00c20dd404f800d00da021c02880111491003600280c7001e0174005800707360ac403e400b800a031c0018093000210dc2018213001602e4058841480170004001800f000a031c0058007086e100c1098093063a003400880130916292402d80610a22003c04282528027010c50040118526195a005c403086e11e408b8013036e005434d4005800a000c005804f00360e6c0008481088201c400780190022005a00cc00108820efc0f2837f011a033c02a80188037000400184410902024c00781f508060c740db843105260e5c00884a308be005621580d702250046028805b0aa5002e00180050126060c56489f1012e154a002c0030002001406e800b0882065c008808080170014005800301ba031c00680930002003c024802d00ba05a4012839b159206b4031802b07f2096c0c98061025601cc524813b02c1002e0028001086e100c10980030836012c06e80c7001a024c0168169004a2b241fc8063032604ac01c800b149100160018001000a1204220804f087e065c04084d1029207bc00a8056800b00140018001005a006c028805b003e00040248093001e10dc0fa831d14920a5407b80550039007e39c80330f2d00761a780cf003305b412880fa800b000c0498077000a0034000800f005a01740b4839b0036014402d85c307f200640318193028a00744db803312dd0076007805d0006024c1d5808d007a0bea00cc0930196062400c803b00d9006e007801780ba02141bc8044800b000421b81f50806004c1098004801b02b40014005800210dc0fa8383007d000e004804700060014000802d0e72003c02e80c711d206ec0268059069e0de2002c0d1008e00140064013880a00c4109837e801b0004220800f005a02bc00980a900a6028c20280c9013211cc00d845f00d2051c1fd809c800b000c0068013001e001401787e30e961cc43a680b68027003c02e80a704520de2008c09908e61332006c001001e0b8c02e80af04e2014c15881fa8013000400e8007805a0006004800d0006000400980070012024405980ab009a292c36240018006001c00480010026004404880b301560134525874a802700440038009001e00dc05980af002e032402040078012001c006c0930165001e004800d00060024000800704ea00dc0338074800f001c3b84011800e0022006c00707e50026006800900221b34007805d01421a8a008c011018e004c00f87e70e71007e00080a5004e1d92009c00f00ba01ec05081bb06ea0a6413c809e8023031c0088093001e01744c2807f00f2016c036840500510046063872100f6261403d809b006a2a8420288b5013e008c0d981c50529002600480d0801b011c008804f003e202c0238011009e1ce40238011003e013c00980c3009e003c03c805d001a0e6c3cb876506260b6200fc04f003e030a027c4810136023c1ee808900b6192a009c48101260764009804380ca01b200fc0930e42000403b87648027101421982428023011c00880130e7206ec4748822802704c44c2806f006601ac47b87248023011c03c800f0086016c036807b00ba1ce423c84050126003c01982e90f2e07e43a8400d92360de2004c0090e6a003404180110e39003600680088023022c3ba400d80f61dd2004c5b500060a5c023805f0012020c00f86c30e6606ec14f86e9014a0042004c003052e0024172807b001e0174027809500b10026004805f008e050c03d800c8013017c0018047052e002417280b4801300240a180c7001e017402980c9080a004c23980990756058422f8133022500260a1807b018e003c08080090736017405381ad012b033c1bc405f8006025434586c30176017c0e181d10d2d02ee50d818e816f21844ee8795143610bc1e240b580f6003c02e804f0562014a04ac0030106000c007807b005e02540df805d0d46013407c40959436145421785d50c7a003c02e80a7012a068c1bc40a3801e032c1408052810706ec47440758f5e01fa023c04701a10136007807f00b21414026847480bf01ec39c405380b201d4036403b880a044401d88f2806316cc051402981620de2001c003005200c413a82d301050106036822300a6017a018c09b00f602d402084d706ea02dc018850708e900160fb8004816f087c00240818102001200ec01d000902d60e680048167053c002402d805a0012058c2d1000902be0e98004815b0c9c00240a989720012053c2610009020e04180048083010400240a385660012050c81f0009027e1358004813714ec00240978c3e0012049c5510009024615c8004811f0544002408d81fa0012045c53d000902260f68004801f003c002408783e60012042c1b9000901fe0f4800480fb0894002407b833a001203cc31f000901d60b9800480e3275c002406f921a0012036cb2b000901ae038800480cf086400240659302001202fc4e900090176459800480b7147c002405989ce001202ac1c70009014e231800480a31494002404d871a0012022c4e30009010e2728004806b0e1c002402980061cb402181ab000a00a428d85b90b1e053a014c0350e361b0415280290e41010e0038002805300141c3853b033a148c0e58405049e011420b4007800a09d41f682d70105000e00180290086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2326814 : (runProg 6 (evenMask 217) (s2326814,get4 s2326814 0) p2326814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h73 h84 h94 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2326814 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u84 Z1021 84) u116 116),(R u57 Z2080 57),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z342 7),(R u57 Z1245 57),(R u106 Z2367 106),Z3898⟩,⟨Z595,(R Z1498 u94 94),(R u37 Z2716 37),Z4003⟩,⟨Z790,(R u106 Z1749 106),(R u57 Z3015 57),Z4090⟩⟩,⟨⟨(R u65 Z68 65),Z1083,(R (R Z2194 u44 44) u171 171),Z3385⟩,⟨Z443,Z1322,Z2408,Z3919⟩,⟨(R (R Z676 u30 30) u142 142),Z1571,Z2786,(R Z4022 u36 36)⟩,⟨Z809,Z1845,(R u57 Z3124 57),(R Z4113 u36 36)⟩⟩,⟨⟨(R u84 Z179 84),(R u7 Z1137 7),(R u106 Z2262 106),Z3491⟩,⟨(R u106 Z486 106),Z1378,Z2468,Z3942⟩,⟨(R u7 Z720 7),Z1592,(R Z2856 u120 120),Z4043⟩,⟨(R (R Z887 u20 20) u50 50),(R u101 (R Z1904 u69 69) 101),Z3192,(R Z4147 u50 50)⟩⟩,⟨⟨(R Z296 u69 69),Z1184,Z2329,Z3691⟩,⟨Z544,(R u84 Z1434 84),Z2586,Z3965⟩,⟨Z768,Z1639,(R u121 Z2936 121),Z4064⟩,⟨Z910,(R u37 (R u7 Z1973 7) 37),Z3247,Z910⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1049 u5 5),(R u106 Z2145 106),Z3321⟩,⟨(R u71 Z365 71),(R u121 Z1265 121),Z2371,Z3904⟩,⟨Z599,Z1555,(R u101 Z2736 101),Z4007⟩,⟨Z796,(R u106 Z1753 106),(R u121 Z3039 121),(R Z4094 u51 51)⟩⟩,⟨⟨Z87,(R (R Z1100 u30 30) u150 150),Z2218,Z3415⟩,⟨Z457,(R Z1338 u122 122),Z2418,Z3925⟩,⟨Z687,Z1579,Z2798,(R Z4028 u50 50)⟩,⟨(R u1 Z821 1),(R Z1868 u116 116),(R u121 Z3138 121),(R Z4121 u50 50)⟩⟩,⟨⟨(R u84 Z184 84),(R u7 Z1146 7),Z2276,Z3524⟩,⟨Z500,Z1390,Z2482,Z3946⟩,⟨(R u71 Z736 71),Z1598,(R u56 Z2869 56),Z4049⟩,⟨Z895,(R u37 Z1909 37),(R (R Z3207 u94 94) u122 122),(R (R Z4153 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1202 56),Z2343,Z3752⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1468 u30 30) u157 157),(R Z2592 u122 122),Z3969⟩,⟨Z773,(R Z1654 u94 94),(R u121 Z2940 121),Z4071⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1999 71) 101),Z3259,(R u84 Z947 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1058,(R (R u106 Z2164 106) u122 122),Z3325⟩,⟨(R u71 Z369 71),(R u121 Z1276 121),Z2375,Z3908⟩,⟨Z635,Z1559,Z2748,(R Z4012 u51 51)⟩,⟨Z800,(R u106 Z1758 106),(R u57 Z3106 57),Z4102⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1109,Z2222,Z3427⟩,⟨Z478,Z1353,Z2432,(R Z3929 u51 51)⟩,⟨(R Z702 u94 94),Z1583,(R Z2803 u120 120),Z4034⟩,⟨(R u65 Z843 65),(R u37 Z1883 37),(R u121 Z3149 121),Z4129⟩⟩,⟨⟨Z247,(R u71 Z1165 71),(R u37 Z2290 37),Z3644⟩,⟨Z514,Z1421,Z2487,(R Z3954 u50 50)⟩,⟨(R u71 Z745 71),Z1606,(R u57 Z2919 57),(R Z4053 u36 36)⟩,⟨(R u84 Z902 84),(R u101 Z1934 101),Z3226,(R Z4161 u51 51)⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1219 84),(R Z2351 u42 42),Z3773⟩,⟨Z573,(R (R Z1472 u30 30) u157 157),(R Z2642 u116 116),(R Z3974 u50 50)⟩,⟨Z777,Z1659,(R u121 Z2944 121),Z4077⟩,⟨Z958,(R u56 Z2031 56),Z3263,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1072 u69 69),(R (R u106 Z2169 106) u122 122),Z3353⟩,⟨(R u1 Z396 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2388,Z3913⟩,⟨Z652,Z1564,(R u56 Z2767 56),Z4018⟩,⟨Z804,Z1799,(R u57 Z3116 57),(R Z4107 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1126 u94 94),Z2254,Z3449⟩,⟨(R u106 Z482 106),(R (R Z1364 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3937⟩,⟨(R u7 Z710 7),Z1588,Z2843,(R Z4038 u36 36)⟩,⟨Z859,(R u101 Z1892 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z4141 u50 50)⟩⟩,⟨⟨Z287,(R u71 Z1172 71),(R u101 Z2317 101),Z3665⟩,⟨Z529,Z1426,(R u121 Z2523 121),Z3961⟩,⟨(R u71 Z751 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2926 57),Z4058⟩,⟨(R u84 Z906 84),(R u101 Z1939 101),(R (R Z3235 u64 64) u191 191),(R u84 Z906 84)⟩⟩,⟨⟨(R u7 Z338 7),Z1235,(R u106 Z2361 106),Z3868⟩,⟨Z581,(R Z1494 u94 94),Z2646,Z3999⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z3002 57) 60),Z4083⟩,⟨(R u84 Z1017 84),(R Z2058 u120 120),Z3306,(R u84 Z1017 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u84 Z1022 84) u116 116),(R u121 (R u106 Z2093 106) 121),Z3317⟩,⟨(R u7 Z343 7),(R u57 Z1248 57),(R u106 Z2368 106),Z3901⟩,⟨Z596,Z1499,(R Z2722 u181 181),Z4004⟩,⟨Z791,Z1750,(R u121 Z3036 121),(R Z4091 u50 50)⟩⟩,⟨⟨(R u65 Z69 65),Z1088,(R (R Z2195 u44 44) u171 171),Z3386⟩,⟨Z446,Z1328,Z2409,Z3920⟩,⟨Z679,Z1572,Z2788,Z4024⟩,⟨Z811,Z1846,(R u121 Z3132 121),Z4116⟩⟩,⟨⟨(R u84 Z181 84),(R u7 Z1139 7),(R u106 Z2264 106),Z3500⟩,⟨(R Z487 u73 73),Z1386,Z2471,Z3943⟩,⟨(R u7 Z722 7),Z1594,(R u56 (R u52 Z2860 52) 56),(R Z4044 u50 50)⟩,⟨(R u84 Z891 84),Z1905,Z3198,(R Z4148 u51 51)⟩⟩,⟨⟨(R Z298 u69 69),(R u56 Z1191 56),Z2332,Z3745⟩,⟨(R Z545 u73 73),(R u84 Z1437 84),(R (R Z2588 u116 116) u122 122),Z3966⟩,⟨Z770,Z1642,(R u121 Z2937 121),Z4066⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),Z3251,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1050,(R u106 Z2152 106),Z3322⟩,⟨(R u71 Z366 71),(R u121 Z1268 121),(R u106 Z2372 106),Z3905⟩,⟨(R Z621 u5 5),Z1556,(R u101 Z2738 101),Z4009⟩,⟨Z797,Z1754,(R u121 Z3040 121),Z4099⟩⟩,⟨⟨Z88,(R (R Z1102 u30 30) u150 150),Z2219,Z3417⟩,⟨(R Z462 u42 42),(R (R Z1339 u94 94) u122 122),Z2420,Z3926⟩,⟨(R Z699 u94 94),Z1580,Z2799,(R Z4029 u51 51)⟩,⟨(R u1 Z823 1),(R Z1869 u116 116),(R u121 Z3142 121),(R Z4122 u51 51)⟩⟩,⟨⟨(R u84 Z186 84),(R u7 Z1148 7),(R u37 Z2278 37),Z3610⟩,⟨Z503,Z1391,Z2483,Z3947⟩,⟨(R u71 Z739 71),Z1600,(R u56 (R u52 Z2872 52) 56),Z4050⟩,⟨Z897,(R u37 Z1913 37),(R (R Z3209 u94 94) u122 122),(R Z4156 u50 50)⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1209 84),Z2344,Z3754⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1469 u30 30) u157 157),(R (R Z2593 u116 116) u122 122),Z3970⟩,⟨Z774,(R Z1655 u94 94),(R u121 Z2941 121),Z4072⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z2000 71) 101),Z3260,(R u84 Z948 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z1060,(R (R u106 Z2166 106) u122 122),Z3327⟩,⟨Z386,(R u121 Z1279 121),Z2382,Z3910⟩,⟨(R (R Z646 u69 69) u73 73),Z1560,Z2753,Z4015⟩,⟨Z801,Z1761,(R u57 Z3110 57),(R Z4103 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1121,(R u106 Z2250 106),Z3443⟩,⟨(R u106 Z479 106),Z1358,Z2434,(R Z3930 u51 51)⟩,⟨(R Z703 u94 94),Z1584,Z2806,Z4035⟩,⟨(R u65 Z845 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4130⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1167 71),(R u37 Z2291 37),Z3645⟩,⟨Z519,(R u84 Z1422 84),(R (R Z2511 u50 50) u51 51),(R Z3955 u51 51)⟩,⟨(R u71 Z746 71),Z1614,(R u57 Z2922 57),Z4054⟩,⟨(R u84 Z903 84),(R u101 Z1936 101),(R (R Z3232 u64 64) u191 191),Z4167⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1220 84),(R u106 Z2356 106),Z3823⟩,⟨Z575,Z1487,(R Z2643 u116 116),(R Z3975 u51 51)⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z4078⟩,⟨Z961,(R Z2033 u36 36),Z3293,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1075 u69 69),Z2170,Z3372⟩,⟨(R u1 Z398 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2389,Z3914⟩,⟨Z653,Z1566,(R u56 Z2768 56),Z4019⟩,⟨Z805,Z1813,(R u57 Z3117 57),(R (R Z4108 u36 36) u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1128 u94 94),Z2256,Z3469⟩,⟨Z483,(R (R Z1365 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3938⟩,⟨(R u7 Z713 7),Z1589,Z2845,Z4039⟩,⟨Z864,(R u101 Z1898 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z4142 u51 51)⟩⟩,⟨⟨Z290,(R u71 Z1174 71),(R u101 Z2320 101),Z3666⟩,⟨Z538,(R u84 Z1428 84),(R u121 Z2525 121),Z3962⟩,⟨Z758,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2928 57),(R Z4059 u50 50)⟩,⟨Z907,Z1957,(R (R Z3236 u64 64) u191 191),Z907⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1239 57),(R u106 Z2362 106),Z3895⟩,⟨Z586,(R Z1495 u94 94),Z2700,Z4000⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z3003 57) 60),Z4087⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2060 u120 120),(R (R Z3311 u120 120) u124 124),(R (R u84 Z1018 84) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1023,(R u121 (R u106 Z2096 106) 121),Z3318⟩,⟨(R u7 Z344 7),(R u57 Z1250 57),Z2369,Z3902⟩,⟨Z597,Z1553,(R u101 Z2729 101),(R Z4005 u36 36)⟩,⟨Z794,Z1751,(R u121 Z3037 121),(R Z4092 u50 50)⟩⟩,⟨⟨(R u65 Z70 65),Z1089,Z2205,Z3390⟩,⟨Z452,(R (R Z1336 u94 94) u122 122),Z2411,Z3923⟩,⟨Z680,Z1574,Z2796,Z4026⟩,⟨(R u1 Z814 1),Z1857,(R u121 Z3136 121),Z4118⟩⟩,⟨⟨Z182,(R u7 Z1143 7),Z2267,Z3501⟩,⟨Z493,Z1388,Z2479,Z3944⟩,⟨(R u7 Z725 7),Z1595,(R u56 (R u52 Z2865 52) 56),(R Z4045 u51 51)⟩,⟨(R u84 Z892 84),(R u37 Z1907 37),(R Z3205 u122 122),Z4151⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1196,Z2333,Z3746⟩,⟨Z546,(R Z1443 u124 124),(R (R Z2589 u116 116) u122 122),Z3967⟩,⟨Z771,Z1652,(R u121 Z2938 121),(R Z4067 u36 36)⟩,⟨(R (R Z940 u20 20) u51 51),(R u101 (R u71 Z1988 71) 101),Z3252,(R (R Z940 u20 20) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1051,(R u106 Z2158 106),Z3323⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),(R u106 Z2373 106),Z3906⟩,⟨(R Z625 u5 5),Z1557,(R u101 Z2742 101),Z4010⟩,⟨Z798,(R u106 Z1755 106),(R u121 Z3041 121),Z4100⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1103,Z2220,Z3420⟩,⟨(R Z465 u42 42),(R (R Z1340 u94 94) u122 122),Z2424,(R Z3927 u50 50)⟩,⟨Z700,Z1581,(R Z2800 u120 120),Z4032⟩,⟨(R u1 Z827 1),(R Z1870 u116 116),(R u121 Z3143 121),(R Z4123 u51 51)⟩⟩,⟨⟨(R u84 Z187 84),(R u7 Z1149 7),(R u37 Z2284 37),Z3612⟩,⟨Z509,Z1392,Z2484,(R Z3948 u36 36)⟩,⟨(R u71 Z740 71),Z1603,(R u56 Z2875 56),Z4051⟩,⟨Z899,(R u37 Z1914 37),(R (R Z3210 u94 94) u122 122),(R Z4157 u50 50)⟩⟩,⟨⟨(R u71 Z327 71),Z1210,Z2345,Z3756⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),Z2632,Z3972⟩,⟨Z775,(R Z1656 u94 94),(R u121 Z2942 121),(R Z4073 u50 50)⟩,⟨(R u84 Z950 84),Z2011,Z3261,(R u84 Z950 84)⟩⟩⟩,⟨⟨⟨Z35,Z1067,(R (R u106 Z2167 106) u122 122),Z3328⟩,⟨(R u1 Z389 1),(R Z1282 u73 73),Z2383,Z3911⟩,⟨(R (R Z647 u69 69) u73 73),Z1562,(R u56 Z2755 56),Z4016⟩,⟨Z802,Z1765,(R u57 Z3111 57),(R Z4104 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1123 u94 94),(R u106 Z2251 106),Z3445⟩,⟨Z480,(R (R Z1362 u28 28) u155 155),Z2435,Z3935⟩,⟨(R Z704 u94 94),Z1585,(R u56 Z2808 56),Z4036⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),Z3158,Z4131⟩⟩,⟨⟨Z284,(R u71 Z1169 71),(R u101 Z2304 101),Z3661⟩,⟨Z525,Z1423,(R u121 Z2516 121),Z3958⟩,⟨(R u71 Z748 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2924 57),Z4055⟩,⟨(R u84 Z904 84),(R u101 Z1937 101),(R (R Z3233 u64 64) u191 191),(R u84 Z904 84)⟩⟩,⟨⟨Z334,Z1222,Z2358,Z3854⟩,⟨Z576,Z1489,(R Z2644 u116 116),Z3978⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),Z2999,(R Z4079 u36 36)⟩,⟨(R u84 Z999 84),Z2048,Z3294,(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1076,(R (R Z2191 u44 44) u171 171),Z3382⟩,⟨(R u1 Z401 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2392,(R Z3915 u36 36)⟩,⟨Z659,Z1568,Z2773,Z4020⟩,⟨Z806,Z1814,(R u57 Z3118 57),(R (R Z4109 u36 36) u51 51)⟩⟩,⟨⟨Z141,(R u7 Z1132 7),Z2258,Z3488⟩,⟨(R u106 Z484 106),(R (R Z1366 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3939⟩,⟨(R u7 Z714 7),Z1590,Z2850,Z4040⟩,⟨Z869,(R u101 Z1899 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨Z291,(R u71 Z1175 71),(R u101 Z2322 101),Z3668⟩,⟨(R Z540 u73 73),(R u84 Z1431 84),(R u121 Z2529 121),Z3963⟩,⟨Z761,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4060 u51 51)⟩,⟨Z908,(R u37 (R u7 Z1962 7) 37),Z3239,Z908⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1242 57),Z2365,Z3896⟩,⟨Z593,(R Z1496 u94 94),(R u37 Z2703 37),Z4001⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R u57 Z3011 57),Z4088⟩,⟨(R (R u84 Z1019 84) u116 116),Z2064,(R (R Z3312 u120 120) u124 124),(R (R u84 Z1019 84) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1046 u5 5),(R u121 Z2102 121),Z3319⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),Z2370,Z3903⟩,⟨Z598,Z1554,(R u101 Z2734 101),Z4006⟩,⟨Z795,(R u106 Z1752 106),(R u121 Z3038 121),(R Z4093 u51 51)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1099 u150 150),Z2217,Z3412⟩,⟨Z454,(R (R Z1337 u94 94) u122 122),Z2414,Z3924⟩,⟨Z682,Z1577,Z2797,Z4027⟩,⟨(R u1 Z817 1),(R Z1867 u116 116),(R u121 Z3137 121),(R Z4120 u50 50)⟩⟩,⟨⟨(R u84 Z183 84),(R u7 Z1145 7),(R Z2274 u124 124),Z3519⟩,⟨Z499,Z1389,Z2480,Z3945⟩,⟨(R u71 Z733 71),Z1597,(R u56 (R u52 Z2866 52) 56),Z4048⟩,⟨(R u84 Z894 84),(R u37 Z1908 37),(R (R Z3206 u94 94) u122 122),Z4152⟩⟩,⟨⟨(R u71 Z319 71),(R u56 Z1197 56),Z2339,Z3749⟩,⟨Z547,Z1447,(R (R Z2591 u116 116) u122 122),(R Z3968 u36 36)⟩,⟨Z772,(R Z1653 u94 94),(R u121 Z2939 121),Z4069⟩,⟨(R u84 Z945 84),(R u101 (R u71 Z1997 71) 101),Z3258,(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1054,(R u106 Z2161 106),Z3324⟩,⟨(R u71 Z368 71),(R u121 Z1274 121),(R u106 Z2374 106),Z3907⟩,⟨Z628,Z1558,(R u101 Z2745 101),(R Z4011 u50 50)⟩,⟨Z799,(R u106 Z1756 106),Z3105,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1108,Z2221,Z3424⟩,⟨Z477,Z1341,Z2430,(R Z3928 u50 50)⟩,⟨(R Z701 u94 94),Z1582,(R Z2802 u120 120),Z4033⟩,⟨(R Z833 u145 145),(R u37 Z1875 37),(R u121 Z3144 121),Z4128⟩⟩,⟨⟨Z189,(R u71 Z1163 71),(R u37 Z2285 37),Z3613⟩,⟨Z512,Z1393,Z2485,Z3952⟩,⟨(R u71 Z742 71),Z1604,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4052⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),Z3211,(R Z4160 u51 51)⟩⟩,⟨⟨(R u71 Z328 71),(R u84 Z1213 84),Z2349,Z3757⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1471 u30 30) u157 157),(R Z2641 u116 116),Z3973⟩,⟨Z776,(R Z1658 u94 94),(R u121 Z2943 121),(R Z4074 u51 51)⟩,⟨(R u84 Z952 84),(R u56 Z2025 56),Z3262,(R u84 Z952 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1070 u69 69),(R (R u106 Z2168 106) u122 122),Z3351⟩,⟨(R u1 Z392 1),Z1288,Z2385,Z3912⟩,⟨(R (R Z651 u69 69) u73 73),Z1563,Z2762,Z4017⟩,⟨Z803,(R (R Z1788 u36 36) u51 51),(R u57 Z3112 57),(R Z4106 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1124 u94 94),(R u106 Z2253 106),Z3446⟩,⟨(R u106 Z481 106),(R (R Z1363 u28 28) u155 155),Z2439,Z3936⟩,⟨(R u7 Z707 7),Z1586,(R u56 Z2815 56),Z4037⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4140⟩⟩,⟨⟨Z285,(R u71 Z1171 71),(R u101 Z2311 101),Z3663⟩,⟨Z526,(R u84 Z1425 84),(R u121 Z2519 121),Z3959⟩,⟨(R u71 Z749 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2925 57),Z4057⟩,⟨(R u84 Z905 84),(R u101 Z1938 101),(R (R Z3234 u64 64) u191 191),(R u84 Z905 84)⟩⟩,⟨⟨(R u7 Z336 7),(R u84 Z1225 84),Z2359,Z3866⟩,⟨Z577,Z1490,(R Z2645 u116 116),Z3979⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R u60 (R u57 Z3000 57) 60),(R Z4080 u36 36)⟩,⟨(R u84 Z1004 84),Z2055,Z3300,(R u84 Z1004 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1080,(R (R Z2193 u44 44) u171 171),Z3384⟩,⟨Z440,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2406,(R Z3916 u36 36)⟩,⟨(R (R Z675 u30 30) u142 142),Z1569,Z2784,Z4021⟩,⟨Z808,Z1817,(R u57 Z3123 57),(R Z4112 u36 36)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u7 Z1135 7),(R u106 Z2260 106),Z3489⟩,⟨(R u106 Z485 106),Z1373,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3941⟩,⟨(R u7 Z719 7),Z1591,(R Z2855 u120 120),Z4042⟩,⟨Z881,(R u101 Z1901 101),Z3187,Z4146⟩⟩,⟨⟨Z293,Z1182,Z2325,Z3670⟩,⟨(R Z541 u73 73),Z1432,(R u121 Z2532 121),Z3964⟩,⟨Z764,Z1637,(R u121 Z2935 121),Z4063⟩,⟨Z909,(R u37 (R u7 Z1971 7) 37),Z3245,Z909⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1244 57),(R u106 Z2366 106),Z3897⟩,⟨Z594,(R Z1497 u94 94),(R u37 Z2710 37),Z4002⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R u57 Z3012 57),Z4089⟩,⟨(R (R u84 Z1020 84) u116 116),(R u57 Z2076 57),(R (R Z3315 u120 120) u124 124),(R (R u84 Z1020 84) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2326814 ok2326814)
