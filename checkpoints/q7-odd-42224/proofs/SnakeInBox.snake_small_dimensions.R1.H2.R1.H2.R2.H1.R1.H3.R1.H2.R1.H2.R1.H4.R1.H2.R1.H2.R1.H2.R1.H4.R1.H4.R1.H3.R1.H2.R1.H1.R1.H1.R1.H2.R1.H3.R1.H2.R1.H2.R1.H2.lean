import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2479497 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178789) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 253969) (lf 14362402902) (lf 253969) (lf 253969)) (lf 1417261) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 10256632915856673923090) (lf 126455380754476) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 417811) (lf 794713) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 16107044943) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 8265145767599913156766) (lf 17249050861))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 8560262142083443769540) (lf 62129454227529)) (node (node (lf 3288473609) (lf 117657945423896) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 13745439023113) (lf 139650191573046) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680279) (lf 6376104027) (lf 2056437)) (node (node (lf 87046200935750735069642768) (lf 139653010145376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 17114325167) (lf 123709890961617) (lf 9445881521099734106334))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 1794255) (lf 132506789388457)) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 50583441129492) (lf 132507192058031)) (node (node (lf 7969822190145161576584) (lf 1695811) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076626847213796245654) (lf 6510321693) (lf 16913440996)) (node (lf 2617548835) (lf 581699) (lf 15772459235) (lf 1157564759124345056))) (node (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (lf 128105521160359) (lf 14832738501) (lf 16040943787)) (node (node (lf 204821) (lf 123156577386536) (lf 204821) (lf 204821)) (lf 132504104607919) (lf 9076798002144061571270) (lf 132507192107241)) (node (node (lf 8117288054694580748428) (lf 13422420040) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581229) (lf 69825498701911) (lf 16577781943)) (node (lf 55528357404707) (lf 125907840344261) (lf 9003074085041039229092) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (lf 774711505958748292) (lf 44535120437257) (lf 1908841)) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (lf 11611185293) (lf 62128917192721) (lf 132507057823949)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 729113) (lf 1007735)) (node (node (lf 35736342749209) (lf 17046683727) (lf 35736342749209) (lf 35736342749209)) (lf 12953575607) (lf 53332690051105) (lf 69827243663455))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (lf 96218610196643) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 5436219409) (lf 131951596797976) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 712787) (lf 62129856897071)) (node (node (lf 396334361072533512) (lf 12885549120) (lf 396334361072533512) (lf 396334361072533512)) (lf 531458844581576742) (lf 16846135515) (lf 2056439)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 8302034753247350751392) (lf 9445881518900173848766))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 216195324652584968) (lf 1925339) (lf 1080992019110461608)) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 1761367) (lf 140203773452463)) (node (node (lf 14698127515) (lf 15033172035) (lf 14698127515) (lf 14698127515)) (lf 106115288719513) (lf 139103322218715) (lf 974935)) (node (lf 11208532131) (lf 1630403) (lf 1876069) (lf 3195139))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 62129722712165)) (node (node (lf 172037) (lf 16912810024) (lf 172037) (lf 172037)) (lf 132504104607917) (lf 9076798002144061472918) (lf 141303419363561)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 2072749) (lf 69825364418591) (lf 8523833435)) (node (lf 55528357437477) (lf 918844288368394372) (lf 9003074085041038983332) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 3837319124235667931144) (lf 57731273498665)) (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 123709085556937) (lf 132507057627309)) (node (node (lf 118209782161559) (lf 12214460470) (lf 118209782161559) (lf 118209782161559)) (lf 3422855189) (lf 123709622509769) (lf 1007715)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372719) (lf 436900846807679008) (lf 572024230805094462))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 745551) (lf 7047028777)) (node (node (lf 14026940553) (lf 94568469331996) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 5839151123) (lf 69826438291503)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 105015642841255) (lf 14967070875) (lf 2056419)) (node (node (lf 123705863938201) (lf 16913399920) (lf 123705863938201) (lf 123705863938201)) (lf 35738289045536) (lf 9445746396616225063072) (lf 141304359002305))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277356552) (lf 7315529805) (lf 7449976939)) (node (node (lf 1677893651) (lf 100066832859176) (lf 1677893651) (lf 1677893651)) (lf 62126769446929) (lf 4353854988144777773078) (lf 9372022478413690945710)) (node (node (lf 51129505521685) (lf 15435874371) (lf 51129505521685) (lf 51129505521685)) (lf 105565532897432) (lf 123709890863261) (lf 8523800631)) (node (lf 11476983971) (lf 5167980613) (lf 486445941139456068) (lf 3260675))) (node (node (node (lf 9887797112474236461060) (lf 11275395112) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034107016) (lf 778319) (lf 62129722662957)) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 729175) (lf 141303419363505)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 16980123805) (lf 123710025195735) (lf 17114816747)) (node (lf 3020201989) (lf 12027664488512367419458) (lf 4353927054535982596134) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 128106595147973) (lf 7047274569)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 132506252353737) (lf 139104127393965)) (node (node (lf 7895918115861830975622) (lf 125356540198966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3355738132) (lf 123159866687688) (lf 811059)) (node (node (lf 35736342700049) (lf 125359358771296) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117023) (lf 123710025212065) (lf 141304358887647))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 12175328519692063703106) (lf 132506789404873)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 981902380672499858) (lf 132507192090855)) (node (node (lf 6789122479188201341064) (lf 139650862661696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135801968320663) (lf 6510321755) (lf 1859763)) (node (lf 123705863905425) (lf 141300197744817) (lf 6778806307) (lf 141304224686305))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222823) (lf 7315496973) (lf 15906726115)) (node (node (lf 15944596496389) (lf 109962437656616) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783085) (lf 122610110881943) (lf 508967238281003056)) (node (node (lf 10805813389) (lf 2064451) (lf 10805813389) (lf 10805813389)) (lf 1564843) (lf 1826911) (lf 17114783975)) (node (lf 24741763391523) (lf 55530236715013) (lf 125909316706469) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 1597575) (lf 112710479126669) (lf 112710479126669)) (lf 15772000427) (lf 1827023) (lf 13429720636300764741676)) (node (node (lf 47832447000599) (lf 13892943916) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320592) (lf 53332287348761) (lf 141303419314385)) (node (node (lf 12819095707) (lf 15301640271) (lf 12819095707) (lf 12819095707)) (lf 35738356211743) (lf 123710025162911) (lf 2056411)) (node (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 131407277777063) (lf 3178785))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3211559) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 125905692598437) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 385041) (lf 15033491552) (lf 385041) (lf 385041)) (lf 216197523944275980) (lf 53331750395921) (lf 130307900350637)) (node (node (lf 10256777031044749778962) (lf 131952938975276) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405347) (lf 6510288921) (lf 9445818464107209818288)) (node (node (lf 8191210140627843104918) (lf 16107823216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 9371954918371161129118) (lf 16980549869))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (lf 10846928735012546469922) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 396334361072549908) (lf 12885450816) (lf 396334361072549908) (lf 396334361072549908)) (lf 30239992635415) (lf 8255152219) (lf 2007267)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 17114325151) (lf 123709890961569) (lf 9445881521099734106302))) (node (node (node (lf 1630343) (lf 3178845) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 1925327) (lf 128108474212521)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 26941055115281) (lf 48384015106068) (lf 140203907735727)) (node (node (lf 7969822190145161560200) (lf 1597519) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651826838) (lf 53332555702301) (lf 2023543)) (node (lf 3422855203) (lf 680003) (lf 15369789603) (lf 1157563658807279808))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402121) (lf 15906480325) (lf 15772442795)) (node (node (lf 1946329093) (lf 125355600674856) (lf 1946329093) (lf 1946329093)) (lf 97318390276241) (lf 8191327264458147414166) (lf 141303419363565)) (node (node (lf 2214846487) (lf 13893173320) (lf 2214846487) (lf 2214846487)) (lf 1581213) (lf 53332690001951) (lf 16577650871)) (node (lf 6778298403) (lf 112713432342661) (lf 8707908163813707907236) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (lf 1026915284316102818) (lf 48933703852041) (lf 62129454243941)) (node (node (lf 647215) (lf 2064519) (lf 647215) (lf 647215)) (lf 8707655931444491223180) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 6510288969) (lf 974947)) (node (node (lf 53330676293663) (lf 17047347326) (lf 53330676293663) (lf 53330676293663)) (lf 12953575599) (lf 53332689952801) (lf 69827243532351))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (lf 100616656707747) (lf 8560262142083443753096) (lf 7584161865)) (node (node (lf 11879456909) (lf 16912678936) (lf 11879456909) (lf 11879456909)) (lf 16040452267) (lf 745555) (lf 69826572574767)) (node (node (lf 84122774184073) (lf 13893107776) (lf 84122774184073) (lf 84122774184073)) (lf 531458844581576726) (lf 14832853147) (lf 2023651)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 35738356162593) (lf 9445746397716005191840) (lf 9408965512754617893054))) (node (node (node (lf 40134925950981) (lf 3162463) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372964) (lf 1053962173398220994) (lf 1049465172316979368)) (node (node (lf 7748434236364146507923) (lf 16912711708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 52232775721031) (lf 9372026984762366017742)) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (lf 101717107875993) (lf 123709890977949) (lf 974903)) (node (lf 11476967587) (lf 1728707) (lf 59930162520101) (lf 3219847))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 1695823) (lf 62129722712109)) (node (node (lf 86321931657363) (lf 139649252048936) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 9076798001593970114710) (lf 132507192074449)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 2072733) (lf 105784551419033653416149022) (lf 17114833147)) (node (lf 2751766533) (lf 1026932878448541828) (lf 1892455) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (lf 30239321546787) (lf 3837319128084159971336) (lf 7584161895)) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 132505178579145) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 13893025846) (lf 118209782145171) (lf 118209782145171)) (lf 409636) (lf 123709622509721) (lf 1007699)) (node (node (lf 35736342732817) (lf 131955757547606) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372703) (lf 436899747296051232) (lf 572024230804963390))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 876623) (lf 132506789404901)) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 14698602707) (lf 110620845065368920025317422)) (node (node (lf 119307817394325) (lf 126456722931776) (lf 119307817394325) (lf 119307817394325)) (lf 100617327796375) (lf 14698569883) (lf 2056403)) (node (node (lf 123705863938193) (lf 139654083887216) (lf 123705863938193) (lf 123705863938193)) (lf 4362469408) (lf 1859683) (lf 141304358904033))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318121824421) (lf 6241755205) (lf 8255283307)) (node (node (lf 1946329107) (lf 105564391079976) (lf 1946329107) (lf 1946329107)) (lf 91882494582086001678942224) (lf 4353827965996922093590) (lf 1974385)) (node (node (lf 144131132739452940) (lf 15436636262) (lf 144131132739452940) (lf 144131132739452940)) (lf 101717040758936) (lf 139103322218653) (lf 7986798679)) (node (lf 15235080355) (lf 55530505183301) (lf 486445941139456036) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 11543830572) (lf 86321394720901) (lf 86321394720901)) (lf 1342130966160039970) (lf 909391) (lf 62129722466349)) (node (node (lf 30238247673875) (lf 13087637548) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607889) (lf 5973401625) (lf 132507191877809)) (node (node (lf 12819112095) (lf 14362001487) (lf 12819112095) (lf 12819112095)) (lf 16979959965) (lf 140202833862875) (lf 17114816731)) (node (lf 6778363941) (lf 12027736546106405347394) (lf 4353900032388126785574) (lf 3277079)))) (node (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 128106595147913) (lf 7047274537)) (node (node (lf 2214731789) (lf 13087473688) (lf 2214731789) (lf 2214731789)) (lf 7449468967) (lf 123709085524113) (lf 9298240007368016167084)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 294932) (lf 119311374549144) (lf 679987)) (node (node (lf 53328528744465) (lf 126458870415456) (lf 53328528744465) (lf 53328528744465)) (lf 12819292335) (lf 123710025179345) (lf 141304358756543))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 1695949) (lf 132506789404841)) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 5570600981) (lf 140203907735787)) (node (node (lf 7969714099905612644488) (lf 13422362691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7010591510958326464662) (lf 53332555816989) (lf 1728691)) (node (lf 123708011454617) (lf 17248559281) (lf 7181492323) (lf 141304224686273))) (node (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (lf 97318121824393) (lf 14027432133) (lf 16846266603)) (node (node (lf 1946361877) (lf 11274936360) (lf 1946361877) (lf 1946361877)) (lf 132503030849709) (lf 122609976631495) (lf 508967238280806448)) (node (node (lf 14832378013) (lf 2064579) (lf 14832378013) (lf 14832378013)) (lf 1466539) (lf 53332690034775) (lf 17114783959)) (node (lf 2751766563) (lf 6778626117) (lf 130307497435301) (lf 3178761))) (node (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (lf 11745452195) (lf 1958095) (lf 132507057873125)) (node (node (lf 30238650327059) (lf 117659287601196) (lf 30238650327059) (lf 30238650327059)) (lf 1466419) (lf 5973401673) (lf 141303419314353)) (node (node (lf 14966579355) (lf 15302516836) (lf 14966579355) (lf 14966579355)) (lf 69823350956087) (lf 140202833862815) (lf 17249050875)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 131407143297191) (lf 3211553))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 44535120453641) (lf 9076870068535266164902)) (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (lf 486415151055323172) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 10256777044239291965458) (lf 16912842796) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405331) (lf 729161) (lf 9445818464106941382832)) (node (node (lf 1318945) (lf 2064463) (lf 1318945) (lf 1318945)) (lf 11732417495893667069982) (lf 9371950412022486253726) (lf 9445872513900345131228))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (lf 10847144907794660253730) (lf 8560226109437932765320) (lf 7047258185)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 8855446076609906966672) (lf 69826572574827)) (node (node (lf 396330512580509704) (lf 13087801408) (lf 396330512580509704) (lf 396330512580509704)) (lf 34638307581975) (lf 14967087323) (lf 2007251)) (node (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 123709622460577) (lf 9445881521099733975230))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 1794243) (lf 132506789159081)) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 50583038361620) (lf 140203773485287)) (node (node (lf 1270064574955216914) (lf 14362001475) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 9076653868811560468630) (lf 6241755165) (lf 1040503)) (node (lf 2886000675) (lf 811075) (lf 15772475619) (lf 3162371))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (lf 97318121808009) (lf 15906611405) (lf 9224444023324234498218)) (node (node (lf 1946329093) (lf 126455112319016) (lf 1946329093) (lf 1946329093)) (lf 132503030833321) (lf 9076798002144061571222) (lf 132507192107217)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 2072769) (lf 69825498701855) (lf 2056315)) (node (lf 3020234789) (lf 125907571875973) (lf 9003056068993060733092) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (lf 1026915284114751620) (lf 3837319128084159971396) (lf 7047274597)) (node (node (lf 1216014783430770704) (lf 17046757502) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1433647) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 100615985504407) (lf 13087719478) (lf 100615985504407) (lf 100615985504407)) (lf 1466531) (lf 6510288921) (lf 974931)) (node (node (lf 18143888220177) (lf 123159664394326) (lf 18143888220177) (lf 18143888220177)) (lf 12953575583) (lf 436900847076180048) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 647245) (lf 7584161833)) (node (node (lf 10805715081) (lf 139648178307096) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 679955) (lf 69826438324327)) (node (node (lf 88520954929289) (lf 117660629778496) (lf 88520954929289) (lf 88520954929289)) (lf 531454995955236886) (lf 14967070931) (lf 2023635)) (node (node (lf 88521223381137) (lf 16913317990) (lf 88521223381137) (lf 88521223381137)) (lf 4362584112) (lf 9445746397716005126304) (lf 141304359002353))) (node (node (node (lf 22541666230281) (lf 3211615) (lf 22541666230281) (lf 22541666230281)) (lf 468396903785332744) (lf 5436448837) (lf 1080992019110232232)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 52232641372183) (lf 8855513644349823500462)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 139103053766813) (lf 8523800679)) (node (lf 12013838499) (lf 1859779) (lf 57731139018789) (lf 3227907))) (node (node (node (lf 7379454313395251101828) (lf 10201653272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 663631) (lf 59930565189677)) (node (node (lf 86321931657349) (lf 100067101294636) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 1777753) (lf 132507192074417)) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (lf 12953428125) (lf 105785658228184424664121374) (lf 16980599003)) (node (lf 6778331173) (lf 1630279) (lf 61029808136231) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (lf 56627600613411) (lf 3837319128084159954952) (lf 62129454243913)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 114912724066449) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 409620) (lf 119311441666201) (lf 1007667)) (node (node (lf 53328528777233) (lf 16913186902) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117047) (lf 123710025212121) (lf 572024230268092478))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (lf 100617059360931) (lf 876611) (lf 128108608659657)) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 14430134419) (lf 110621361578709332567638062)) (node (node (lf 101715094446217) (lf 131954281152576) (lf 101715094446217) (lf 101715094446217)) (lf 105015642742935) (lf 9224371956933029675162) (lf 2056371)) (node (node (lf 123708011454621) (lf 17047715966) (lf 123708011454621) (lf 123708011454621)) (lf 12953575601) (lf 6913040483) (lf 141304358904001))) (node (node (node (lf 9740205143287027277828) (lf 3178861) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 92919941079177) (lf 7315497029) (lf 7449960547)) (node (node (lf 1946329107) (lf 11274838056) (lf 1946329107) (lf 1946329107)) (lf 91882494649641645491191824) (lf 4353854988144777674774) (lf 62129856946257)) (node (node (lf 414348759850450956) (lf 16107044931) (lf 414348759850450956) (lf 414348759850450956)) (lf 105565532782744) (lf 139103053652125) (lf 7986798647)) (node (lf 8338730055520019054755) (lf 6778593349) (lf 468429893160960036) (lf 3293443))) (node (node (node (lf 95117487743109) (lf 12214919222) (lf 95117487743109) (lf 95117487743109)) (lf 129204361732267) (lf 1712335) (lf 59930162339885)) (node (node (lf 47830433718291) (lf 109962706092076) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 53332287348809) (lf 141303419347121)) (node (node (lf 14966595743) (lf 15033172047) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 123710025195679) (lf 2089211)) (node (lf 55528357404677) (lf 12027736550504854511682) (lf 4353927054535982366758) (lf 3326231)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (lf 30239724199971) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 3288473613) (lf 109961363914776) (lf 3288473613) (lf 3288473613)) (lf 7449600047) (lf 132505178546321) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 123159866572952) (lf 549504032302579762)) (node (node (lf 53330676293657) (lf 131956428636256) (lf 53330676293657) (lf 53330676293657)) (lf 12819292319) (lf 141302345490649) (lf 140204578693311))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 1794253) (lf 128108608430249)) (node (node (lf 1543675923) (lf 10469629980) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 6241689621) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 13423370312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651925158) (lf 6241869853) (lf 9224480056518695862450)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 6913024035) (lf 141304224555201))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289447) (lf 14832771277) (lf 16040943843)) (node (node (lf 1946361877) (lf 13892911144) (lf 1946361877) (lf 1946361877)) (lf 106114751783081) (lf 135804653068487) (lf 508967238012370992)) (node (node (lf 10537312397) (lf 17046683715) (lf 10537312397) (lf 10537312397)) (lf 1466523) (lf 69825498701915) (lf 17114783927)) (node (lf 55528088969251) (lf 6778560517) (lf 134705543946405) (lf 3211529))) (node (node (node (lf 112710479093893) (lf 1105999) (lf 112710479093893) (lf 112710479093893)) (lf 15772016811) (lf 1712209) (lf 139104396091627)) (node (node (lf 47832446984211) (lf 123156845821996) (lf 47832446984211) (lf 47832446984211)) (lf 450611) (lf 5973401625) (lf 9445818464107210014928)) (node (node (lf 12819095703) (lf 15435874383) (lf 12819095703) (lf 12819095703)) (lf 69823350956079) (lf 140202699612375) (lf 16980599005)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3244321))))) (node (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 57729796874309) (lf 9076870067985174806694)) (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (lf 11879686309) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 87421443301523) (lf 139649520484396) (lf 87421443301523) (lf 87421443301523)) (lf 1499315) (lf 5973286937) (lf 9445818463007429755056)) (node (node (lf 35736342749213) (lf 2064591) (lf 35736342749213) (lf 35736342749213)) (lf 11732696719070564040734) (lf 1843297) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (lf 10847144912193109418018) (lf 8560262138234951729288) (lf 7047258153)) (node (node (lf 5436088337) (lf 126454038577176) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 1728595) (lf 69826572574823)) (node (node (lf 396334361072549896) (lf 109964048269376) (lf 396334361072549896) (lf 396334361072549896)) (lf 279253416822489110) (lf 14832853203) (lf 2007219)) (node (node (lf 106113677910169) (lf 16913301604) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 9445746397716005191888) (lf 9445881521099197104318))) (node (node (node (lf 22541666164741) (lf 3244381) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 1925315) (lf 1080992019110461640)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 50583441014804) (lf 140203773485231)) (node (node (lf 10671595675) (lf 14362894422) (lf 10671595675) (lf 10671595675)) (lf 106115288719529) (lf 12839366271999406604316) (lf 974951)) (node (lf 6644097059) (lf 1614019) (lf 15504007331) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 6789194545579406164104) (lf 14832738445) (lf 1941613)) (node (node (lf 237589) (lf 131952670539816) (lf 237589) (lf 237589)) (lf 106114751766673) (lf 9076770979996205891734) (lf 132507192107185)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 1417373) (lf 69825364451415) (lf 8523833451)) (node (lf 24741763391493) (lf 125907840311429) (lf 9003074083391570215076) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (lf 1026915284316102788) (lf 3837283095438648967176) (lf 57731273498697)) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 101553901350691461298487312) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 109963377180726) (lf 118208171548823) (lf 118208171548823)) (lf 1466515) (lf 5973286937) (lf 974899)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (lf 17114341567) (lf 436900847076180000) (lf 572024230805094494))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 630851) (lf 62129453998121)) (node (node (lf 11879456905) (lf 92369446043676) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 6107619411) (lf 69826438324271)) (node (node (lf 119307817394327) (lf 123158187999296) (lf 119307817394327) (lf 119307817394327)) (lf 531458844581478422) (lf 16846151899) (lf 2023603)) (node (node (lf 106113677893785) (lf 139653412798566) (lf 106113677893785) (lf 106113677893785)) (lf 4362584096) (lf 9445746397715736690848) (lf 141304359002337))) (node (node (node (lf 40134926016521) (lf 3244383) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277372936) (lf 6241787981) (lf 1080992018976014504)) (node (node (lf 1677893651) (lf 94569274638376) (lf 1677893651) (lf 1677893651)) (lf 62125695639569) (lf 4353854988144777773126) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 105565532897448) (lf 139103322218701) (lf 8523800663)) (node (lf 15235063971) (lf 1613893) (lf 59930162274341) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 10470088732) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034123400) (lf 647239) (lf 62129722662989)) (node (node (lf 85771907383428) (lf 105564659515436) (lf 85771907383428) (lf 85771907383428)) (lf 132504104607913) (lf 5973401673) (lf 141303419363537)) (node (node (lf 10805829787) (lf 16913072200) (lf 10805829787) (lf 10805829787)) (lf 16980123821) (lf 105785658223678075989245982) (lf 2072827)) (node (lf 55528088969221) (lf 56630687899719) (lf 4353927054535982596166) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3211583) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 114912455614661) (lf 62129454243881)) (node (node (lf 927837191354318982) (lf 105563317338136) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 132506252353741) (lf 130307497500845)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3355738132) (lf 123709622395033) (lf 811091)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117039) (lf 123710025212113) (lf 572022031244836926))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 876635) (lf 128108608659625)) (node (node (lf 14027202705) (lf 10469531676) (lf 14027202705) (lf 14027202705)) (lf 26941189365801) (lf 14698569875) (lf 110621361574202983892762670)) (node (node (lf 119309428072601) (lf 16913006656) (lf 119309428072601) (lf 119309428072601)) (lf 135802505322647) (lf 1810525) (lf 1859795)) (node (lf 106113677861009) (lf 17248559295) (lf 7181475939) (lf 141304358772929))) (node (node (node (lf 9740205152083120300036) (lf 3195245) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 128104447402149) (lf 7315628109) (lf 16040960235)) (node (node (lf 172051) (lf 13087604776) (lf 172051) (lf 172051)) (lf 97318524526761) (lf 122610110881991) (lf 508967238281003088)) (node (node (lf 10805813397) (lf 16107724912) (lf 10805813397) (lf 10805813397)) (lf 1564851) (lf 1135028616763637916) (lf 7986667575)) (node (lf 1351717) (lf 4899512325) (lf 486445941139210276) (lf 3326211))) (node (node (node (lf 95118293082253) (lf 12886007872) (lf 95118293082253) (lf 95118293082253)) (lf 11611234467) (lf 1695943) (lf 13429734148749316948012)) (node (node (lf 30238650343447) (lf 11543371820) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 6510288983) (lf 132507057660081)) (node (node (lf 10671579287) (lf 15034081376) (lf 10671579287) (lf 10671579287)) (lf 35738356211759) (lf 140202833862871) (lf 2056427)) (node (lf 6778298373) (lf 127008023060679) (lf 4353927053985891008550) (lf 3244315)))) (node (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 128107668971721) (lf 7584161893)) (node (node (lf 2214731785) (lf 10201194520) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 132506252353681) (lf 9298240007367613317292)) (node (node (lf 18143619768341) (lf 16912924726) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680295) (lf 1794139) (lf 2023669)) (node (node (lf 53330676293649) (lf 16913268832) (lf 53330676293649) (lf 53330676293649)) (lf 17114325175) (lf 141302345490641) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 1925325) (lf 132506789388489)) (node (node (lf 3422740499) (lf 13892812828) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 50583441129540) (lf 140203907735783)) (node (node (lf 7969822186296669536392) (lf 647235) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651925142) (lf 6510321741) (lf 16980549861)) (node (lf 1335331) (lf 565315) (lf 15504023779) (lf 141303419248833))) (node (node (node (lf 110511187370117) (lf 3244399) (lf 110511187370117) (lf 110511187370117)) (lf 101716168335497) (lf 15906513101) (lf 16846282987)) (node (node (lf 1677893637) (lf 117659019165736) (lf 1677893637) (lf 1677893637)) (lf 132503030849705) (lf 122609976533143) (lf 508966138500743216)) (node (node (lf 14832345229) (lf 17047249022) (lf 14832345229) (lf 14832345229)) (lf 1126004372394033306) (lf 53332690034719) (lf 16577781975)) (node (lf 3020202019) (lf 97926681079912863791333380) (lf 9003074085041039229124) (lf 3326217))) (node (node (node (lf 918828892453707908) (lf 1695879) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 53331750395977) (lf 132507057873069)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (lf 417827) (lf 6510288969) (lf 9445818464107210014896)) (node (node (lf 14966579351) (lf 15436734566) (lf 14966579351) (lf 14966579351)) (lf 69823350956063) (lf 140202699579551) (lf 17249050869)) (node (lf 125905692565667) (lf 1646665) (lf 9076870068535266394278) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d060f6862304a12cfe1088344967b0bf41964b3b890e104a51fc341067e0ab451f4b3981b604a259bc0e102512cd6394833c966712a427783d509852cc60348426965f16ec2de89e2965b1c4c2604b2b85fa0c4a594c0f701e627ca593c1ed13d12c0e1ea8b02964b121420a4b23862e2c8638d84c0963f03e43ab832a85cf0fbc2f942d985ce0b6404b4b1d8322164a58dc2c907651f963f2808c963316d42f74b1785820eca58ac1f314492c4e119833c9623065c1d94b0f89521302586c6330bc12bb606e8aec961712142c94b0982260d02583c74b124120d641a8438960b063c1d74b038b6a1742580c7330e522bfe08884e695fb0f5431085d695f708441254af98a0606740914af781ce15045794af58baa1c5c2614af389fe0f542634af182220cfa577c37506792bb60c88ae895d70f3c2634ae980a204a2573c747135d2b96088834b067d2b8e31b85e095c303842614adf81c20c5a56ec18507652b6e096826695b319143834a7d8a2e29f256bc22b067920de0f382508fa710e43e9883693c31cfc39885c113c21e1256ac3e50bc92b4e102826d0bc21794231802d07d128260d48a0895a304441a04acf8b7e1d7c1fb86350c0527e63aa89f8959b086c30e824c841f038418d420b841600241074acb836e0bb41a683bc959302341c3881b8fd2218440d4ac7840a09b20bac1750166025a562c10f09c92b0e35d8ac18cfa1bf255fc571157b12cc2704abb830a0eba55cc2fd06552ade17e89fe956b0dec3c94ab385be025a558c0cd13d92abe1198602955b1afc11985fe95571cc43d14aa9879e288a52cc76b14b12a9e17982e1012d20c624e80968f8f1f1c4188438954b04441fb84e695471a9c2b08708954316d42e94a9f90d61f2232ac3fd0c7a0fe2328c6510caa174254ec17b0a62160a54dc4a909a11e5e20880a308191e5618a871b09851c263cb87090f292a6638787150f252a5e36182df0e092a56356878e95270bf44684a91906610e2547c75d067d2a360a3818293df0e844f74a8b8f5e2a262bb875b0f492a1e39984e4871b1dbc3ba89b487170e2c1c64a858ac21e4a541c5b30ba92a061cf833e94ff08bc1cd833a94fb12442d84a7b8aa606c453cc4990a2e16c253bc3970732025a53ac26f039209c2539c389067d29c6117809694df145c0d8814094db07f41364a6b8d2a1782534c6870bc1299e33385370f092996172868f0e0d298e3ae83a7067d298623184610f09297e119826c94bb006c18d4a5b8ed61e1252cc6bf0f4528d627685170a2a28d252bc76b0e7e1e1252ac7f3105721844154a538eea0d7a528c3f70ebe139a527c5fb0f55293611583090681292e1ca875d0f45292600b83c70792109a51aca351319291e17e8328871b0e3404b4a3d845e28f41c88a458e5e0d0a521c22b06120cea520c2a3147f05cc04b4a3d87220cea51dc2dd045e09ba51cc2dd012d28de138826f0392083251ac4a9098528ce34582e9146312643df8706945f1d6c2724a2d87ee180a515c2030c8609aa514c5410a02131a406c86b1019289e24c8428944b16d430685d4944712a427884c294431ebc4974a1f91b225a4320896c943b0bbc382480790c2201a50dc17b0299286604684390fca21ac4194a1786f60eb250ac541032e163a509c5bf0c6e17fa508c18f0765283e10d85f0941b13f44b24a0b83ca23d2504c1b9012d281e30d896a8dcf0ad437686e70496075c2f04a058eaa17c438c832c8fdb20bc3ecc08d0fb21fb2501c1d7062528060f2831293ff07cc18946538ca625ba4fec1d1047d27ee0d581bd012d27e610d832893d70f3c26149cb8eaa272a4e8c2f100c609ba4e4c1ed06251f3e0ce83ae8f97127c2d6465393921c7c3d287cf13921c7c3d2873f12d2274435f896b0e8e0dd4392887b12c624f41fd86c30da60bf4329896513d613aa329c2fd0c1a1d1c2da8375127613c4254832b06521c7407e80ff0442087c3e58653062607cc0fb85cf000612fc3e284570f8e215433b47cb90f6258c4b0893b0ba607dc00187c90f961f94046809913df0e8c04b49c993a21aec4f7875d139127de2da89f583d2174a4f9c003011a1f2443587e493df27bc3d249f185fa1f3e1cf890e8f9b000c3e787cc93df274435d839f1393243c17e89c90f0a27bc18949c992c624f44e489d7117527be347868711ea07cc4b449ed85fa0c524f5c0f1065527a617e831693c315242a7844a93a324f43d0871f0e561d644b5896f13a21824306861b12d2236434385e10bbe1bf4102845b07d127464b787a713c227444b3892706ea0ebc0cb89d386d622ea4e8c7a112de274c47a875912d62744333868712d216d44f3c1f30ba527961ed89e3800610e43e68867106927463d0871f12de1e9c4b1893d0f0a15242a7844b06b227424f0c38f0f4d277e03189dd8272033418a49db856a0eb24ecc49f05e21c123ebc0030fb21f5a4ebc0e70629275604682d30fc621a440749d386d225ba4e8c6bb0cca1cac3d049cf8366069404b49cd8c7608cc1374447888e005a4e5c21b0be21c6419449c98a9a155422549c784421aa42f849c581fe158c1bc89c389a21c6c19545438902150c2c949c18a76156c2c749bd937a26fe27b850b12c926f64c684fb12cd26ee4dd89a30c2626924ddc61f0c1a26aa4dcc9190c3e24724dbc2c90759) (q (ReplayFast.packedGroup 6 0x27ca4a9c49f0f6616c24a7c49f0f661c1a4a5c211065a03c409d825f0279251e36285c50cc909de183827703f608ac0ea872b06820cf4086839b012e018c17182668ef31de429a49439286283444e494389f6143c450493d860e0e7c5294925861e0c34222490d80ca127405c48f385fe0c043e648d780b202e245cc8af03da2312300c6010e56181244dc50b161522263ab8c04802f222400b4885910624f243fc88b124921f6436889a90f721d4486487390ee23ca438c88111ad21be44388b890d721bc4354869910a21a2433c88d10cd2186438886090af21cc42b485390f6214a32ac4770ca9112e43f844a903b21f440e43c980860f2243cc04113f90ff623b83fc87f311dc1fc43fb88ee0fea1fac46f07e90fce23783f287e311bc1f843f587820fd21f9c3c107e50fc61e083f0889721e42254015802a112a005c00b0895004e009844a802f255c00b493d9296005a492c95b002d226e44d8016921b243400b48f3924a005a46bc947002d22e64a9801690d722e400b4869929e005a433c95f002d218646b801690af23cc00b4853927a005a40ec943002d1116222801687930f2400b43cb8796005a1e3c3c7002d0f361e680169017207440547f5903a1fd23efc81d0fbd0236429808c8007214c001482d90a620b23e8c8610fa1201643388048fe3219c3f8482990ce20a2425c86b15211f2643587c8908b21ac42b482190d621123f5c86b10411f8e43487e28fcf21a4425408d8fd602323f1c7e301191f563f3808c80071f5400147d18fa2000a538c34b14e12b4e0058ad2938b1d5c4e24b9f8f7e2e7a21cc47308712cbe1e28b2e95db13fc5764c1589e22c3a4fbc61113ed30162798c0497c70e9c5f14b378a122cda4f0c3cd13c1271e3aa89c696b319145ac4b678eb22d9a2f1c6370bc52b0e3d68ac29543183455046558792195253fc30714fd28ee1a38a3a946718fc51946b588e61ad2246c46d09190f7e1df83de8d6711cc35946b788e61ada2b7c4710add15ae238856a8adb11c42b6448b88da122a247c46d091d300e1cf8c0282eb11e40ba43e9878e0fa2036c03d00d901ae01e806a894711d425144a188ea1282252c4750949046601f8118823700fc08d4117807e045a4fec2a713f908f6020823c8d9b11ec366423b808208ea11fc041047d160e23c858289730f2c25c46cb88f61b2a367c47b0d9d161623c85848b0311e42c043fd87920ff21fcc3c907f11b4623d86d087f70f241fd4a9d88f22a72609c49b012d30461ca87b50779303e3538c0d8b6a17c2605c3950f6e0ef2604c2fd17a1301e3af83f70bf9301625480f909a12cc61fb8b308fd31fa40464a9f80062a7c3f74c038eba1dd43d5481b86020bfc0f587cc870b206c1c24c0181c22d925ffc72b0e3e179a3e4c7c900052ff602c826697f71a9c3c84bf9843609325fbc6270c5a26925fac6a10be12fce1ea840c97e30f542eb4a41816629025f7c35506792fb639885fe97d71c642e94be982260cfa3e2c00303f21f144348800949f293c1a2485d8ba61c6418b48338aee126428885a685d70bac16d8096902715643c9443988721acc419886b10b91ffe40988610ffd2f9e278850911412f963b18115067d2f8e3ae857b14c61cd43d24be1807e0104446875d0689197e32f87a5045e1cd419e4bdf80321f325eec11109c52f6e183803f00820cea5ecc06902852f5e39b87330cc92f5635d87a297a722440f688a497a3038418a4bcf83da26925e6c68b0bd12f2e255871c97931eac35086d6978b2f140464bc78a0a14044b34bc58fc621a43fc4bc38d16080c2f44bc18d421b725dfc10f0af2138a274c47908ea16ba271c4e30e5a13a25dec21106512eee3af83f709d12ee6078813c976f03842604bb5808a04ea40dc81b01191fa643087e8976713342f94aab8d7e2aac5a54b078e8a2c1a5d8c5010a12228a5d7c1ed11fd2eb617e89f897571404278898c97531d243a58914974f038444743eb878e0faa5d2c6390d7e1c125d1c4f11685155e0a785569743039c4f64b9f8b3206f44fd8a770d861e9a5cec2fd13912e6e0708b0e950f1d6c2bb8511150e1e925ccc1d716552e5e1fb84e0972b12a427884be89771c5c25d85d48bc7080c2df85e294e30cfc19e810d14e12e4e088813c972308bc19e4b8f806a03ba5c6c233159e2292573c74515cd2e2e07884d09713118422e8420970f1cec2724b8587260e4404b4b83879e10825c0c1f303ca238a5bfc2fd16fd2a4e073831b062a07945494b7f86c622ca503ca070c6218644724a07940e23625bec8710c6221ea5bdc1e516552de60738b0e94730bb451c465f8eba1e9c3d2847b0e6a197c19e82330d992dde1d283a7012d2dd624d85ae96e704440a04b71956204e23d4c06301711e9e3d487290f4d2dbe4eb88b496db11ec23a87048bd317a439185e296d712a42694b69890a1b7a5b3c2310d9217fa563c061158d2d96387831496c71c6c18a4b618b7e2d2a5afc53716412d760708b2096b71cfc10285e096b30bc45abc06704dd2d5619a826e955f1c7c3918aae8ab712bc2ad84ce96a721a43e280029047219c4114b51851e0ca25a7c06904dd2d361e784be96971d6435f85fc969318541f7840c968f1ca438f868d0f0928f61a38a3c968b139c27484b30b052d0e0738b2196420c5241cc8390871) (ReplayFast.packedGroup 6 0x3636119876106960cf26c5c3410e7628ba207c415081e13ec1fa4a598f5a1d6452c4d898e322722532c7b914c936060f181f711e636026c3c0d30629361618987190ba9360e0f187cc9b030c5406987c89aff18cc6bd4d7d81ce2cca6bdc5bf1af31cfc2ef4d7787da34b2083c107027120c65d28d7310612d863198b609aeb15dc3d987a09ae71afc3ac87a103021e8a6b8c0a3013e16426b7ccdb099d32c617e8cb09adb1c642f84be3821a2f8a6b5c2e50dfd35a60e083129acf0bf458f4d65909a15b26b1c217042627ca66ac57709c2138c39984b5022e05f43d2479987ee1e62093ccd5024d358610d8d5f86f61d445234d5d8596356e0cf83b282ff05fc08d4d59830a04e2678c55919e1355e06d831a9aab1f943ea87c911e6033c18a4d5397d60c4a6a8c2110bed353e3f281eb03b60c043e44d4d8c2e350a6a5c31b10360c526a4c029006a09b26a3c4851a7d351610885f49a871aa436e4d41817a040269fc61507de104a3cdc11115fe138c39d879b067d303e3058c0e9a7b15842b18ac89a771cdc3958afe9a730c243b08237068934de24285909a6b11841f54d3397f61c442f74d3189c6139c5a2873b03022f92697c3ef0be9348669085de9a4f1d9c6934d2d8952133a695ca990651317e1be82bf076119a63348c5e9a5302fc0804d278ed22862682c5d5008a341260dc7170bdd12262448c1a9a4b03e427c8b1f1a471c6c2684c4583da3112690c03907d1347e1f785ee8c5f121431786dc9a3b19c436c4c2b858a30aa68dc2cd185533c667887a09a3316fc3014d178ede32ba534c64114d134561bc8d1383160eba688c32d06521f440b487f30205343e15682af0f45343638684a9095a17cc684c7c9104e0fc2234c49308d10a9e1538d089a1707dc18b4d078ea2341a684c1d104fd2ace1788ab29a0f0bf41bd832a9a0b0f3c2114a73860e29ca681c829106934060f685d499ff12642154c138b5616c42bd8c1281b3011c06c812899fb1c543c84ce38cda338a67dc30906160f1a67cc303060a1f2267bc0f9065d2f563bb87b3073e1d745ea4cf58d8e1e8a679c21b049d33c635085ee99df1d3c2b0878e84770abc11d4ced8ba21c5c25f4ceb822612d45284ce989e62c3a673c7250bbd339625684c299c716dc4fa4ce182c605ac2c74cdf85360a4c1254cdd8b6e174266dc7170be5336635d87710f41335e45b8a1899ab0c941274cd385760df41d64cd187ba07bc57a4ccf83b61f2216ac81505a9333605281288d5f1abc3c84ccb859606641d94a8f872a2a3a664c0510825331e23684710b1933161e183bf097d330e23684730dad32762dc8c9c998316fc31a85e0997f31dc50c4cbd819a27aa65dc979129a286241bc047106d32e60cc87d4996f0fc42f944598c7e0fa2038c28308b201c265ac2510382093a631c1910245315e113824e8cdf315c631866f109532ce4c380150016004c43f4cb181b60c52657c73f0d0e1e12612cca9184932b6610868d12690636026818d025132ae3478699194d32a63438693194f260c00a800b0026005a612c9a512f61a3400a800b1849320e3478c82994b1d2454d4ca392061a1c47f4ca191921a1c4624c9f858a0b34477438387060e043f24c9d83ba174a64dc1690245325e17f830103d6325a64cc1ed06352cfe1ba8b3e992f1f346234c95833a324e16683b299230b341d64c8f98da13043e9c8490fa50076125801d049d32363d887bd134128865108938991732244d987b9134132263d787ad1339321e23684730db93216227844d098d320e34a89a499030f2c1e6873c98ff11b4238859098fb0f7c5114c7b93121ec44944481890214fc2c648498982114c26147d38fa621242a3484398da1f8c3f4884310a215ac2548a230982114c2a34c79804a1f244014c7787860efc26146cf8ebe18d43674c75856a092a639c9750f722602638cc7112721eb449a4c718f621eec4d94c6f831205ac0914c6d895614842604c6b8ac20412634ca9f0209319e0b281670f25319623984710f1d318e62b85d707b6212a62ec8dd18b93186333878498bf19bc41a4c5d80160054009886098b71a9c3a6878e98b311f42c84c578cd216dc2e94c55895614e42604c5387c218d42ef4c518422313e0788344984324ac6104a9180162a425d7c1e5175d313624b87069897079418d4c498aca0412623c37d06fe1f52622c5b50c22174a621c48d0f8e20ea620c0f1024930fe32b86cc987b06740c788c290f7244c00a800b002621ea61dc98f03d223ea367c3f70b7e2b3c2fe82af0d9e08ec32b81c90bc130e615286cc986f0f542ea4c358a7214fc41c4c338b7e1b7c36e86670d42177c2fe83cf07da1032542c74f15092fee3a68bfa98631f5441483f2985f1d5410d8611185b16d42f9419b809a066c0944c2b80a218bc1284c298a82163a613c8f912061a3460bc00b182d30960098868984712b42604c21802a004c0058872983b19c457e479989c6139c3cc8c1c983f023443186b2983b1cdc2fe4c1b8902286260cc4e309ca010c25984b5002a0f2a60bc013002a215a602c73709c12c2e16083ac95230054009886a94a715643d241d98426076412647ed88de1fb41fa4a0d8bca178423183e893fb024417b495f83d209424adc7590d8a17f246ac8db11aa27ca09ac26b026a09a24abc94912ea))) (q (q (ReplayFast.packedGroup 6 0x301660286068df711d423c82b50df60ecc0c285ac9cab067c3ec4e5384360c9a728c1e50495392e4958dc986ca261a66ac3490ec6044453944778882395423b4b6d8e861d146e4898a88ef260c23b8b6d0cce11042218987184e25ec0f4860919aa18e45f8896299ab07a4729497f8eb6335223bcb6d1306395c7288e4b12f6199c23a847b0e0a0ad417488f903d211dc72c897e88ef25ec47c81e90c4e11da72ccaa112f539465b68e5713061104728892b12f6189c33388f903d20b04550897f08ef2bec23b4e5788823956646898696db260c5b684411ca3328c3484e4f817a0cb25b6c8dd130e1e045b64e4b8f76261a5b6c8f9130611d423d8b6d12560bbc725870512f618ec7274b6d93063944220844316da25ec6128e2096db23e433384430876172434e8b6d131637243ac8e4f9c9e25fa5b6c1f3154225fc31d823316da244c15a8a169ca323e44c389831ca225fc22084431c9e30926e4c76b0f5a3722729caa112fd394631d84769c9f199c726c1f315410a1616081e50509392e32082ef16d903ce18280f30659392629b85a69c8f37f470180969c7b0ad471e432f86ea3242193c32f0e1e0c9a722c57707f1390e25480f909a5390638c870b065138fe66280d70f912a7e07480d7153e350271ec37507592f3e5e788e69677013c59d4e3b8c3a086c1f7875709f627e42f985f50e2e1e342674e3987660ebc18d83130596311c668c0e311e5037e06f8cd081a303446114e379006089a71ac4a70981373639a8dcc9c671c1422f86fe9c630fec2754e2f83e223ca6d4c3d50a0a36a2716c1f3063538ae046886288b3179c2f0846108b138a633d85e09c4f19f443d4e2593520dec48c4e2383d6076c3e64e218d1219ec6594e1f8fbe20ba70ec349067d386e2bb85130b552f165e281a09c032a644fc495f8c52257a6ffc2fd0eaa086c1964d0f8d861bfa3bccd0f06891a46348867f196509e613c867f0d7219920a4c1490ef1339e39b8ce69bdb187c36e4d4d869a018c09c4c8f98ee323a686c3c31a1909de0078276954b1d8c552469f8082010c300447788ee11ec300469b8d3610fc34f484388e2210a647c471191d343638b8d0c87a70efc1e94d3d8e9e37fa692c4711a791226236848893871d5c4e14cf78eae3492240c4ff0901335e3ab8cf6982713a46094c1b8ea6306a516c34714591e663ac879895a722f466b4277869609da51fcdef147d2b1e5638ad2954b14545524a918c6e2a42035c34700d52c0e15e8d4c95571d645554a3b85c628ea307c60f1605378e3218de29bbf190c6ef4dcd8f6a37326bfc75d1bd935d63ad8d7495ff1d8c57f4b0d8b7e2c32534c73f14d1314e2df8c52994b13c46524c279946309a584c763161132ae3b18e0099531a1c6bf4ca38d0a32aa646c681195128866468a209907320c65149478ee2251a4adc5c512b5305e47c8c168cab010c32a43fd80860ff21fdc04307f538464c5800b1c21386628b8cfe83a3074411e46178c2e0b341254c378b6a183c61b4e178e3e1cac5064c6381ce0c6227cc0f909f2318a70ac4850c2a1032709c11b02810f661ec81f70ba938464c580150026219a707c1810a5a160a706c61507de306a705c0a7014a1b6a60dcc1b09a53826395871f0bc1381e11987611a31373e1c48bfd860e0cf251dc20117f928b631e876104660fdc516860305da0b7451d4a2d846618f46e78a2c958f190c5634dcf8e721cac119863d1b9d346631b8d1893d716cc38b89eb0bc928ee39c8be480d728ec11782dd00d600ac13443f980860fe2035c09300d628ea5f2cb8517ca025a702cdb500d609b2701c307045e0e6c19e4dcb8ce2372a6d9c6150d4e36ca616c60f1859380625a811309d5121e243859085cf183c2da82e687a70f4c1ec89e29bff15845428713099d37f61a0817d067937ee0c084ea9b8f1c1c6e387049bf303c45b54df78eea0e7c3d14df586e623ba6f9c4b90e7937c633881f31b9537be01f8041068137b611783a5067937ae134802b04dd37a632e873c9bcf0b8c02c8de5840209c256bc30915ad336e66d84d29bc701841f2842482ef077c3e640c7818e05da6e7cdcf067a09bc0338b849bc31d341be86b10f21377e0308ddd840a09c26edc45f0949376635086da9baf20ec2464dd5925a0b2447d4dd392660b244804dd187ee109a6e7c03d008209ba6e6c3970acb1b0c3d143838ea20e0c3f285650f25372e2da860b0ba5303e3a68c0e9b9311ec23c87a09b8f195c3684dc580d209c26e1c06704e105de0bb81189b8315cc6dfc7730f4936f62e286b90c0d36ee1848237068100a609e8029028136e6004823c805b00b41f54db786120f226dac269015e09b2584c30b16112a462df820503fa0f2430146218c421b72522c8bf15210cee522833a9b670fbc3a785610bde1c443c74ab58e8a2ad2302c75f0c7a0fdc3024db185520ab40ea4daf8896004c00a83cb079221c42bb875b09d6138428981169b5b23b40f288d09b5707cc30f8d529b53130c38b85d08a7714ec2ae858e9b4f1d9c38e4da58d4e17c21a1c34d05da0b745c28097021a0d0a6d1c7590d920e5c3d14da181ce2d926cfc5011b3b15045a14a5f8696297a6cdc0a1159136661a5810d028105c60a18171027d365e40287d49b2b039c6c9c3d50a0a1e526c8c8f31b0d363e149828f0be1) (ReplayFast.packedGroup 6 0x3a6c5404b0798021d2c44a81ff0e860b343168b11111e0e7c183833d0422092c0f28367112507fe3a28c01115a1d244cb8b0702221d0c0ff834914e507fe3a28749132e30044568b070e863b644d98edf03fe23aa76fc111111a0d2c119863b1d6e3b920ffc74503fe391c4d441ff8e8a3b644d98c01115a1d244cb8b07022222343a186331d2207fc4754e91869608cc75b8ee283ff1d143a48997160e1c3c3a18ee10d0e1cfc7488b0d03fe3b7a748c5bf111a1a1c654873f0ede2c3401c886719f63a4276cc74512723b641ba89b71dc21d1448383731b422332772cb0906820c244334ee39a3236dc1a04ed98e8a30044568749132e2c1c0888edd1db223aa770c74513693b7e50089069dbb0d2c119833a9db31d144da87450e1e3b6276dc7ed08253b6618a8a0101ce241c1b988cc974b12745d2434384660d0a1f0c63507ee0f842134ead8ee63ab26b5c3bd0f4a02bc603c57f012d069e0db81a7012d18a60f6862894d718ec6b54a618ee615f43d044a18b7e18cc6548c070dfa1bfc53080b70941244e39f820314d51e6631b851507ee01a45678799084e08b408589129daf004c43e4ed5927625844b48d830fa93b4e1bb82bf07593b4625a83ca9d9f06b404b48698016004c00a8868973f002c5cf479d8e6a1ccc19f879d09c9273655989cc9d9b08cc1a58ec1012e1ce4765c6c91d4d3b264f98b749d8f1dac35f86330d0e39a4762c6fd016e1bfa20bcb610d0e32a41fc84171ce93b0e11b86029d8337bc5578a7094db08ac5364ebf91421d4c4534ccf8e1e0c54189802101ae333a75ec065012d3aee75788e89d730b343174eb780ba0d2c119833b068220c46a48a4102713ad631b8ac69d670174014813f148200d41334b3f875a2cfc12446298e1618a2758c0eb10e53abe38589a712de07b4314c3d50c521752756c57d0f493aae1a38233161228b431b8777152201ac6da8727170925fe288897e9d531dac3d787a097db1afc31d8bec9d4f181c32a85fe9d4b18ac2064ea38c761afc3004bed97da35d2750ca0304cd3a7e34085e69d3b1d1c3a4899090631ce411986031bd636da34fc63b0d7e1a7c3a48ba9132a08cc3b587ad14b218046b983a507f22acc4184e9b89be300a74bce97134a18944b64e99873e0c1c1a24e978c56187c4b44e95846636dc68c4e93845e025a748c4b50e793a3e70283449b6f0c2c6db4e8d959e126c11c80969d1714442d7497f87ee25fa73fc73f0a9e39fa744c00b002600544384e878026002c00a8884985707946154e858e921c3c4e44e838f6a1afc5254e818e1e0c4a437c013002a002c4374e7f8d26296a73ec6bf1ae92a061838a80972f14445cb4e7b87f226445b089929cf31ebc3d989b09cef093c14c881a9ceb1afc31c86fc9ce718e45a54e6f8eea39ba738c01510a532b649a867d195939be183873c9cdb18c4316896c9cd71eb465749c99392263a734caaf0f4a1e8c2bf8e678d86025a723c70f139138564d08553119938161ba83ae9ba308446e4c375067536be1e784149a631afc2ff45078a0e11aa641c771196530665c08baf119d2f962c985210add070e0e18e46945b070c5164a39838628e21a1c1c306852e7e0e18dae970b070c5f24831838620c25bbc1c31a612ace0e18ab28017070c00540138386004a16cc1c305b109de0e18276968b070c60c40158386005257cc1c3170929060e18a40955f070c5bb49ef838627ba53bc1c314ed2a9e0e18b9e94e3070c53842eb83860baa51fc1c3147d28260e18b4493f7070c55349e1838627824f9c1c31411273e0e189fa8717070c1c540978386025a4c5c1c3139d0f8e03083e31ba1261e54e84e4892b016c1f18495085525060708af8925718f41fb8aae8eef18dc2df8a91158e3812058c0b1016e09ba297c52f0e7909e62e2877704f1174e31185d292270f941e348f99906241434589b0917f263c34a88fa889f163c22785908e0303c423cc307068111ae1ea8ae088770fbc70a41c39b9224ac21d8987038626dc38041c3930e0dd40e1898b08f2244c4f680e706d622fa0e1c98708762504235837d06fe0da41b588f9117e0b2407383b3062a0c6c0c981c3060207c44f94e65879e1092572c763060e2b92731c2d10761398605186dc9cbf067c72ec2d10765396e10880f10675395e3eb882e9c970fbc2674d97838227ca5b1c0e116c62b82668c53717452db629b8b4295e3039c26049838ac22a6a4bdc1910b1d25de668831a9037365c113447b81ae0c5223cc47908f61dac3ae87aa8e030da447c46fb8e26316a274c0f109a911de40d820e887710ec4c3447582120d0221dc4e90875110e38885f088830864127443b930611ec23a84770dfa1eec3dc870112ee24ac15a8441088610ec1b58b11148915763b18af089d3392c4c3855d08ea11dc23d89830f721c0c15a8441088610ec1b58a450df614dc1d98185168613b427446fb88ea11dc23d89830f721bec381455d930e0da42ae48dd815228622aece4b1306261c5b688f912ee18244a0846b08f211ec72b891311ba25ec0f9831306361c5438c8beb0baa19d43368c030046262c47988350aba1e4c6adcc4712c70b1c6ad48dd8c12250423586410c7e23744b181e514020b0458b83ad049609440cf818b0532396602588f30fa9395e17e8b2b140207cc4bd864111b9)) (q (ReplayFast.packedGroup 6 0x24622fcc8750ed61afc31d87ad1ae62acc7198a611c4e1bfa197c6250e16142c1ec8c010e921d1c242832e87c31dac2df8637122623b44db891d0d7e1eb425042f78e961d0c0ff8ba91802225402d88d10686243c28587490e8e1c2c52c82f7123a24644dc87ec868714541fb80690c7a2cc44ad842908b621ec2be8abc85ef296448e85bf0c6e1cfc48988ed05920bdc487850b0c56121461942f78c6e21d428a83f700d21e641f0895b1d5a21ea030c1ff0ed6016c3a4874300c218143d883951d06292c1a48da30d422f6c1b781a7077a0ad41a182f7015e237c47088e70222387469c833b028204e439c8727061621842fc8515006e00d446c85e5090a1884471469f873e07fa314c7270e7208cc75a8e948c0b07fc1cf80610c0a044402d81ff0e921d1c600870b1dba296446988e711c218a4471861f0d3e236428587ed890a0f64197ce5f07aa0cba34fc1111a723b7402d81ff0e8a1d0c28a8aa519d62eec39d88610ab215fc5f083450a02017c11c80971d362854457462980b607fc52c81111dba239c3b587490e8e300438787430b7e1cfc280823711b218ac242831501d2397c189832f03ae0f3c25e85e70b1a199c2ac8bc8846f145411b460580c2016c0ff874911be1a7c4c9839f0bf71d2402d88df04660d2c0ff870b0e863b745ed833d15ae042408687390e4e21c47668eb51476263c47d861f081f19c44f3406183fe1dac02d874918021d0c450889100c2225c1ca8e83068e22a45ed836f1d5628b444988a5113a19c40f98afc80c307fc1cf8c0100b6224411988a30e92228444c81ff0e8e1d14387874314b222a45d885fb114a187c18a80e901ae397c18981d703e6078c44987d716a620bc3ed805300c222741ea8485081d018611983f70c0a18f436486030e72171c5f083450226045443e809700c20b8c13545fb8b7e18dc39f8acf12262274449862b090a0b24619432f881a10541fa8e1f00a5016e197805b0e1e0c540738a01120a0db446544a18e7e128228ec0370bc90cbe197851d0bf6016c120874b0e1e0c4c1b78dac8bf707fc02d87b10ed6368c3878743072a04441a48bdb034e35ac4ee451d80b63004387836f1402224a26bc00b002a3b5a197c05b0e921c3c1b78a0111f5016e0ff8c0100b618a426b8513112e22ac3b587af1cfa2a2419788a889af135c49b8df509af18a402d82410fda135c2fd85151d75135e3f6874b123e1fb44cf805b0fda1474314851503fe1fec4d886bf16c2135c60147fb8e961d14166862d1926062c0cf8c91190e25bc75c829d159114762df862900b609040ff8c0106aa228c28e8b0707ee39cc45447ed8fda22e22fdc241180217ea3f6ced90e7e16fc2e481ff0c52016c276870f0e8622fc28a8b7d062a0c4c50081d70fda23e4586890301ce0dcc46447ed8e1e0c4c0ed81eb03ae280418a873f0e921d1c6008c931922059407380d70fda252447e8967199e1a5441387fb0bce0fd40d083cf0f2d1fb61668c870e7e397c49d84851d723b7c3f6493b92762d4c3e487db0fca015414c824e8fdb179c14e83cf0fda103245fc73f00b6300438783131402075c449869519821472314c05b09da07fc3a4874718021c3c49688a1128a22fc2c3851712ca18c4314898f1d1a39ea45fc7490e1e22fc4e44b458aee3aa43628b4480b71d2c02d8bcf175e247c3a181ff1b4215dc0888a4f945e138c39d8733073e293a6d0c74913292f3e5d7805b03fe1d2c3a1876b0f5e2f3c2bb87a10d8a1b245a2803f022227cc70d85490a9e21ea5a2c5770f5e28bc27184b3008627cc70d854f00162d125e7c7491d02079447d83731b4223025d7ce37175e391c4984baf8e962ebc48f8baf1d0a38dc02d899f02221d2c3a3870f1cee2f3c7574baf9c6e22e6120870f062a0c4c5d780e706e622e25e7c24103fe1c3c1fb8d3b062639cc5e74e9b81da3a6a742ce851c6f38dc49b8e371beb1c3c18a80e7116a28046fa4edf8cce1a5464f86de9c6f1d2c71b891f1db309043a5870f062a039c459831306e636b25a6c537169938de45f805b1c6e1c3c18a80e714023b1e482849586ce232a11bc11107ee2a946758635159e2eec4ad84b3008208e411b857f0796025c24a800a9c6f04440ff876b0e7e3b1c4a48e37133a322435f84a09c6f1d2c3a3870f059a18b46498315030a033409d80451922333c65a824f053238da763c73f022217243a587470e1e39dc18a80e7062628040eb88f9161a23241b9890296fb09047368b7d0f5a3b1a73bc2cd0c5a324c18a81850316067c066813b008a32446438cb51ced3a6e0d6813a917f1d24496898d132a07fc3a488bf1326105e3d68416917f1cfc3a489730b921d2c3a2870f1926062c0cf8c910626280456481d7117e0a746608eb912c9128634384a080b70904600805b0bf72f4c740405b98021d2c44a8749114209041aa889703fe1d0c2df8e9b0aee016c45486bf0c661ecc6ba85ff0f4e0cd43ce405b9d36161c600874b112a1d2445088990e8e1c3c31685fb00b622742828e8d862a324c6488ccf01ce059441387fb07ea0684053804f0825016e08a8113007e0fdc31a8acf1d1a08e411b8429012e016c43e45fb98021d2445081ff1d3615dc3a588950e8628bc271873b068217ec75488aa9d3730043a588950e9222840ff874311462c1c45486bf16c2) (ReplayFast.packedGroup 6 0x2f6c749833a91730c1c31087fb069622e4066851902221d8c276833f06ea0fec40984c1062a0ebc2c48a989027129c389881309d522e618387fb069614640888763067e0d0411583750c420fec08988b917da017455dcabb027137d66cf88c69173146408883fb069622e407580ed060e1d8c6f7833f068208ac1e5844509d60e742c148b98a320fec18382ac87c3001402e8139030a06b40d18097045e381419d42ad82221d8c1a58def067e0d041f0811304560ab409c805d00c60f2c6fd80968ff722e449b88b90ff6267a525cd5b14951fee45c87fb130d36b63f880be8ff722e431087fb1b5936ee1e083c3128a15842674dad936a13b418e811d135a26544c288610ac2310c6c5c36712091fee45c89b51172145408887630ff522e645c836b1b1536863f981009b3b15045d14d8b916a24bc2768d9c917322e44d08d8792ea2524470836b118635ae5628ae716c3334c5b04d5b8582356658581e5162e334c1bf8d1384a2239604f8bc49173239445c88e511d618844d7831d1312293c30d82c11616079458b824b0316067c10c8ac891cb0dac4728621023a344a69ec8c71a730fbc45d4d1389da333e18e8c3386d2344a551c46f078212a42b08aa3150a1c243b387690d62333c6194d139a0615844ee8ca508de367c4638c431161340e6cf88c0986711bc1d8844f18660aec1f78438999f062c0cf8c759a4e1fa442487f31a81310e4f380bf0fe61fc46ad8c4298c70b1c1d94c4393ce1c241d786b1033e1fa2619c3b1089e16441658c42986300f475e4c1d998e0dfc2b08c15194a163c6a0819f0fe2311a603c6870c7e1782472c30711c930066cf8bfd86d622ba472c5150ec60dac4724bed9b3e21aa5e4c2b11d4d260e2b08ca490c3260c4ca469f8e1215844ca462189da21841a58621127224bc34f88b517922f3a5bcc54116f12f3e496856104661d84380cb650e261c042684bc9869608cc3b081110a2a0d04493862915e715040738af312611a7e310892f1272218434f892d0ac20d2c119876108f22ebe0788ca48d3f0d2c1198761022214545848edd06821fb449388730c520014076805d1d6e24c409c863b148224d413381d704023074477462190c20d2c11987610d3e25d44a48883175e230c5778bc907f218844ce834b060e11e419e813106ea0ebc1d682b5057e099c57e81d712752f260888478975f1a7c4308aef0a320d2c119811116123b743f68375110a0ebc076805d1ab12df60cb83af06ea2ff234fc86115de1464088869f1dba062c7024b658ac208cc3b08a850f1e0dd4350833d0e723a9a577c34b04661d84034863d14be09bc0eb82b506260eb417d8aee8d3f13b41a582330ec217ac26481110a2a2c2476e83410fda0dd417d83ad075e0c5415a8185033e033441881390c76011402e80170d3e214a430c4ed10c224bc5b284879b3a22d20cac195090d2d964308abd86d624da430c86115792d8657e83b3075e2c1e1658c4695fb061c0c987d495cf388c49d4ac58602361a55ec8e1154b295446180e70636267c0f28a6186d223f252ac36b133d292e1b388fc905b20b4404486190c214541ff85eb09da0c7408e8a551172279c6cf8a4b1181295627688610a2a0ffc2f5831d023a0dac4da89e714962652527c367120d292e2b089dd194a0fcc52a80be93cf0dfc68940bf9a82040405f831493bb158469649c988de30c24dcc3c11a7a25124bbc561150a34f45ca858d0ece1da41f9844d1a0521864308977130f367c465497790c21d8418388e586d2239249dc977062523966cf85191176233445788b7117a22c408882c103ca280458b83ad167e0bfc180819f188e012c3e648bf88c21d0a45ccd9f119921863b0851902220dac4da87fb91d225bc669898512b20c1c1b389050582079458b8a01167e062c0cf8e588fdb1d846dd4799842231d23a1cca90d0e0fa401c8b0c8d3f18ac24282bf1db518861a582330ec218ec3018739068237f409889cc87c304bc1f0460581d603b443f45fb81d603b443845f987ce00ea207c39b06890f860d68a3e822712d408980cb153a32aa1a1c30b096a044c4c380ca85ef171c76141ff8aee044428984e50e66138c02187af1d522a241588ec9155d016e02d8e9d0e8e1d2c48d8c01114e0444573874303fe0d2c54041ff80b61d1c47289ad00b61d1c3878b6501ce231c50083731201018628985770d7e18ec3d98e7d17da27643d38733055a2b1404b405b8e96016c3a181ff1752300444a80610aee21d4387891f0f5e3aa418a86c901ce27cc45985531c35016e03081ff0e86016c11982f70aee0d0c088834b0a26362a1a1cc011156018417b81ff0ed61ebc1cf8a8880b7018402d81ff0e9230043a1889111be04442bb8513149d01863a5834300c2247a1a1c34305ee0f84088869f1db90f860308c0111550d0e030805b11d10cbe208879700a50bde0ff839f18021d24450805b11be0d2c0ff87430bf63b745ed8993021a3b3403189cc80c31d2c030874303fe2ea4600889500b623441a1890f0bf2247431588750ed61c2c17b89090f62368c197839914ee28e4031836f06e223b445983e1081e24621f0c74b00b623446008895069a1c3c31b827103ae318a197cacb180e1e9217bc0610e961d0c0ff8ba900b623442fc891d180222541a1890f122e0bdc197837507c2)))) (q (q (ReplayFast.packedGroup 6 0x230a51acac515cd255e3b1811116ee237409f895707f528262a089c1957a22d24abc05f1b6d23763b18111027e04f40568a3e90b3065c2b084f70766279c1d78591089e270454a48238152164220dc197075e0ecc165898512b238e462381eb1b222b9a20cc2c103ca2c5c59f8185176901b6036840f9b3e2ff4474406d80da03346cf840f11960da462588b0881f01b41b58343819a0d9c625890480db01b42808abd090d01b6280806c8417065c702406d80da047410584c90bd6333c4c3420b80da27742378561194a0c7408e8c43068627742378561194a13246dd84a915460dfc1be8c1d041614fc29c840f1ae231d446e8a18881f14e429f861b07de11bc2b08251049e07b40f585ed0f1e1d9c61a88350fea208c6a08c7c8687233c1b988e884170dfc1658dad188d01b60368d0303a30dac4ca406d82221d8c2f5806d1b3e106410588cb115e0c1c1ce8095068a074410883ed0be61c641b48a011161082e0888763013a0d0c6cf88cb115e103c09d81850415103e2f581110ec60274504840f07f510666cf861b115d07460888763013a2bfc58084e30e760742105cb1702b30da4458406d813a106420d8159041601b242ac73b1b6e2bfa105c7630222011410547378b6a185e30685f2846b1cfc2f2420b860e0e741a2821106ce0dac48288e905820794124406d813a17ac03681590ec60d0c2074159841602742f5806d0ec60d0c088813b030a068c0d68a090086025c0ac8a491b6e08d41a28db10e6e170c27285590b0610f41f58c59085505663b18649060e0d14108818502b20d9c00c8c190c2e0dac47446178c362c5c30b885511fd05661f281588c930614702420b813a17ac036876306860444105803d00be103c3248db7079207241ce83448c9304443b18aff09c61cec1e58e0f03920d12207c05f02221d8c04e8a09186236dc1e48235081d082e2f5806d0ec60d0c088813b030a068c0d68a090086025c3b186490ec600e4215847d0b22156427287370e4a12cc42c8367041521662ef845f1bb619ec005441b8bd604443b183ed10b1106604e85eb00da1d8c08884190836216657f8b011412138c39d809503a32a74707834503a20d7a20cc09d0bd601b43b18343022204ec0c281a3035a28240218097083219266db83c9046a3a3a20cc763141210641f681850c1217ac4ab85c90c9221640acc1590075216636985c90032075c105828110ab16d455085ef144a31fc35683bf07b619dc42c885511e61f1c3b48bca92af1d8c504841907da255c01d807b146a238c58b88fe946b182431f8a350d4e1d8c2f785f50e2208445fd878f06ea15645c3834492af255c1058373134d255e0eb86090c7e081c4ab8a3591ce2c5c48149578d4e17bc38c831280db04443b183fb15fe2824271873b012a02440d18e0f02760d146dc806c8ff712c405e84d2813b027434fc9a11b3e1886466836b136909de0fd826705ae0b8c04b4113845e099a04ec69f125e25244ba862113361fec1a5811301e204440868131131a09dc65285670ad2295446180e7158a0c5418d8a350e2a0bfc0128de10f9a255c3fb8afd028a0ecc04e8152965f0ebc1d680a505722f1213bc98d09da220c4b3861907de134c60d871b0e2e1a9c2f9899d04222acc750411389da25244ba899b04820c74089898d165e033428c83ff146a12a4260884904ee2bc44618ac50a7a0c5418d87150e320bfc0128de10f9a1f5c3e48835104a200c35683df044618342f84af181da2bc213bc34b14fe220c1158a4304ee0dd41ce88fd012e26dc5ac899c965f26342768883129225d41a5851900d204e4254818514fe2cbc46180e716860ebc1d98a35062a0c6c424853d06ea0ad4012871911e6075c19d8271106a084430486ad0be12cbe45c8bde855b1f244018222822713b4441897513360d2c3b18515149a0fec4b38619022603341838a7f15ca0e7404b83750132204c26084c310920f5c15688c3158a14f41d783ad062a2cbc0c38d8f05fe255a156c2ad15e303ac442411386961d8c5268113110a017409c897d830a38ca34fc7fb06961884276869f10ee25f42ac8561125a1d8c0888515149a0fec2758cab0e76129c1e582ad15e125f634f897d01e20444652892c92fb1a7c6fd88b512fa2de26e8c4cf0e261c5c3c98dd10be52de649684ed16f137ee34f8abc92fb1fec6fd897c99df017407688b902722f7e0d1809692fb188428a83fb0ec61fec276881312fa2bc645a854115e125f61a58763060e37bc53f8ae5073a025c52688b9055a3ac246ec6ad19dd20564a2893b03ae099c108822b0be221c42de8bde832b23744a8897d12d626444638197158a0ecc26889e7075e065469b871b06fa311c046831506262054071817705a523766dd853b09a2135438984af08de34f43c9878f1bc2065c1bf86ad0766164422788dc8a7725944608197032a279c1d7837d0a752a561be80a91a4e2a5450c4e3795320c5229dc44f18fe230469387d90a761e3c35688389c670ebc6fdc37515c922e603181ad02711a7e6fd8621135a37ec45c8515130e26542b08baf0ff614544458069069629fc34f86050272389e0d18ece8d3f29fc1158a4306ea0e7404b8b590d3e1a9c4d842ad81da0ab2089c30b0225387e4c189909c37380c04b4dfb9172145431084ed063a04741b58c3297db) (q (ReplayFast.packedGroup 6 0x1f546c0893a815302a401e89370a02247c4c3836706f625644c289e7120902a6054840e87070dac45a421d8c1a2c62054ca5f023a02a429c853f0a820dec1d7818b033e162455a8d5f0e121d9c14d836b15a502a6054821d077e2e52054c2fd062a03a4054421d86f61584695837b0a022bc42b084890a7627144ee8709033e0fbc14d8481090d02a61bd850115e2357c6838cc51372338408183830fe608743f4819f076202a42c94b6f81d2342a29dc37b0ac214ec4ee8709153217b41944b6581ae33921c1c7d70fa21f243f98103010e020467083830ece30d2578c47308e21c2252fc03d1b3e1b3a4b1c7c912c61f924f3c9e7075a0ebc15c82c70faa1f9452f853f0b12349c3c94a5f964203a471f88f30683077c189430386f6186c1a0830289eb13d430e83ef1add122627b856106f62ad438a87130ece1da419489c5099e1c242c8829b0bda120e24486b30872219424187d8949f0dac5b749bd87ca17a204ec6a70139120638487930d56120469349b981ae308a4bec10f09c525de33e8c2692af086c606447b87da17ca0f7c1ef08f5221600e805490ef0fdc5dd80f110ed08ee39f823a90ef1d7c193832b04221c5454c87910ab21a8460246cf86d622ca11dc3f70ebe18d42df86cf0476301a430c2cb03260ec2411c18b1ca9205672b83f28477180c2fe81c904751ac60538bc48683086c30d8e011ca639045d9430386f6086c4fc8e011ca6272c181830502d61ac408187ef0fe60d043e44737814a208a37dc329065603f46b1469f8d420844300453b899226e44ee8a8508de0fcc3b3876912ee209c29f884a890f2ad4384876708e6307a23dc3dd0ba90d063f482cb0039082e0f98d8482af30dc4d4403d807a1a7a09fca4f11990316180847a813b17c43888c5a80db0d2c55982f1021a28fc6cc403d80da027401e813f1106082c1a0898d04661d8449780c511862bbc4b383f91a3235f44cc40c584661d84441834b018a055c0868af1139a2b5c13b899d06ea26dc47e434184661d84441834b00ba018c1a08109021a221404b881515ad0d063b087ed06820c2c442415791060d2c0b88486827f00f4497806d013a04fc461815706962eac5e3811100d225f40a04157933624bc4a4897500da090418e8156832b1bec2684157958a039c5a183150636151429e87150e321c6c17f8de1098600945a987d7000623cc400883910122bf4356822307660ebc2f88c470c1a0b1c0fc413f807a2952062c883069604fc0a08af1035a068c521839b012d00f6062806d0696027401e876116ee082c1a58bab132a055c07889bc82af08cc3b0834b1dba1fb41a08eb3061621fa01ec0c5130e03140ca8bab018a0654036834b013a055c01e806300d214ec0788a7f012e068c1ce813d148618120abc0c5032a055c07888608a7726542b08e1f160225ba0abc06d0696027409f81570281121e0a181ad1c350656036809d0ec614ec4c340c580da0d2c04e819510ee0314105892d09ee2f3a062c06d018a24b455e8d9d11690316499834b013a1d8c0888957090e14ec1fd88b500d205040c280c50e4a13942ac8501185103161a587630222027423c8211090e0fb406286498e6e24c20cac36b0c9206524dec56109a21c4c5b2470184661d8431b8a9114bd192604e806d06961d845bb820b0c921c0240ac5c71791192627b86488e0308cc3b0834b16fa2302324c561013a01b41a5876116ee082c1198700841708cc3b0834b0222121c5848edd149a3acc1e44195832a1cfc38f872700da0d2c120809d06d620544de820b00d219224dec111090e0d041f68211137914ee1a5895701d62de20cac36b032a1d8c18e811d175630ca0cac09d00da0d2c0ca806906d614ec3244af58c8a14ca324cd030ac2329418380f10282192419f453b80da0d2c1b58111013a11e4108853b090e0fb44dec7371be90656036834b16ee02741fd848706d6065242cc3d503e62bd229dc06d06962ddc04e836b0a7626f41fe8aa3134625e44a688c510b2263a551c0690696190c5368429084e0f945248cfb0212050405a8a3e937b0d2c04e8957018a20566cf88c4818b0d2c5bb8643069601a40888141060e1dbc5728a3f148202d46ef8271085603bc2ec80c50e7914ee036834b16ee02741fd8487032b14ec1a58241060e15844de81948a770d2c4b2899112e6251446089bd0c322c440cb8ac5056a0ebc29d830706ea1e34538833f0132018c0848815188d082e68183070ac226fc0cac19501e20cfc1058aa296f30d2c0888957090e293407683c896ef00fc0208478967f0424075813e960318641f784e895cf002c1f44aa39a7a2772274c4e91ba12a5646388c91b6622ea299c49d0851121e0888b7680db01b44cf806d1b0e24ba20dc36b118510660b484d080db01b449b806d081f14041b58486868714cc25c406d80da23a4600806d80da103c20d83431195103e03680cd0a0231dc1b58d9f117a334c6ae831513ce353c18d406d881e367c183806d013a2a542b084f71546231c3b0841915392a8e54a806d013a0dac4d68761060e2a8c1408d8a954713dc2b089050833106450080f11a452a56183806d013a2a5446388c10ec2044420c8a9d91620da44654a9586d62654183809d0ec6044420c8d8a949736242ea406d80da24bc470861b129225d408e8d6b1496) (ReplayFast.packedGroup 6 0x144c5a246b188da1ac204ec74d013902a63a680a89a5700147594d298eba39a2030c75b00c1348e31b8e90838737bc0e14cef8ea638323cdc7630f35255e0028cee8c2318444ab4277801e09da3a1c73f0e85342e1a58ec083ff1d740ff48318e5e20c23cec75d0f392cc628a8b309a0f16fc75a43e38c7a0f8a59ec05b16792dd60dc8b74890f16fc2434b7d8ea62df257ac06715e9301e39f8c0685cf1d4c17346298e5e18a2681c75d1cdd33960db8d4c9573016c55c4bbf8a262efa29dc73f0a7531e63d78e7e98871d7474c4a818eba2a0217bc76105ed23e62e488f88d231a3c3484bfd8d0e388246ac5bf12251a9663580bf0d4a0ea457883ad075e0b2416882bf030e039c18a871517f61e44350836911a92e36031826691ab23c46e9840f04661d8450988fe8d4b31ac1b489b7119e23dc4788d6a817f31ac1bd80bf0d9e1a9405f837518d60c1c46a861312820d2c5898b4186d6231a46ac375060e0dfc1be8ab50b0e25041a58b1306d20dac45e88b1118e0b243538c428d4b2ad463580bf11aa0dfc1be837b018a1a9246ac62d17f91a962c38bfd059a321c1d98d5b0d62239436e86df196a2d0412782510d4e1a9411381eb10061f24422842f0cf120161808314817f31ac05f8cb901ce0c541bd890b1222311c49d88f303e20da447640bf817e0dd418388d515ca32e41ba80bf06962c4c07383150e2a319417f824106fa0dec623880504462e343098c791322325c5114b8d81ce0c5438c8b8d192e288c6d28990971b0f042f98c7891ab039c63583150e2a319465c84c48fe318b412744c581ce0c5418082ff06360dfc1be84c511aa07c41b488ce898b35ac0f2836911e102fe65c8899113e35ac44880e706fe0df41bd8ab50b0e311c3f884c50c26187c31588a7171a2724452889d046602fc18a8acf0e36134c45044c5913e1fa44288805112222640738315192e103c38d82ff1446131426182230a7a2e342b5809c999f1b6436e8451091530a62a78c28822b00fc08a809699730b440c983b2992f24ec600831498d72ad42c38959130a26c4265850901c231ac0cc8b050d571f4c3c98c6f0d5531ae4c2895906fa0dfc619c0e10a120c54107871b1866009426147ed831e037409144cb936231ac265898512b21fb448f8bcf9a0e0ebc4f68bcf16551fb64c284cb091226b44558959156a161c1a58233075a0ebc57782d1057e06144b785050fda26541fc8e07134e26e45e2816702c62a6a3f6c51302222c243f6802910fd122655a85870d4e1e4438483ad075e1c540b382d1057e122418a44cb915626144ac824106ea0dec48f830715ca0d2c4ca8b1309e226b430984cb0d4e0dd4388878b0be2396c0ca44cb8c261a9c254837f06fa0dec55a85870f1e132c07480d701ce310c1688c4711e61f342de871c9887310c1d94b23856a075c1a5827096332c8c72d8b1898fb0dd41bd8ae5123931e644c8d8d12a130ce17f8c32899712a418a831b0e320bfc18085ef0be2132c1118c79098506660cc8e6298eb1d8419e4b8d8a0a229c5f38b8d113931ae63589b08fa71d9c3b487d28d571e443c986ab108531ae474862d156a316464847d38e261f4a62cc98512b235ac5ef8c57919626142c38d5b1b1531261b3890298871ac436e4ad18ec62b4261ac6670c1d30ce4798d55183e39724dcc3ad075e0b4415f89b8985b004c0058e709853152426b4c2382ce2f1260fc1891971307665a8c56878b0efc1e285d0980b0144127447788ee2f42600c02511e52f7e6658bd1192e083a5e7c163051d2f2e1bf8bc4979319145598dc3012d2f1e1fe8a2694d31ee45344bbb80c6050a403c2c91a391e260a0822f13e515a62da83ef09520c7438e8569185a378417f87f3100e088a274c7110f1213a25dac73f0f72190434389e10bbd15a6254831d09d21c745b585691a51029e05381a096eb145c5ba4bb38cce2a825d8c72b0cc91e263c485ee944f19145134ba787f62f744b24b878a262f725c1c3c1078a17ba5bec4a916f313bc7254a698d0e27845344b5b9cca1742591cb010c320fbc3c68c1a96332c0430c83ef0f1a17d2589c76116252b4e14989d4956b1e1c1d483dc94131a2c38347d38fa62cb24eecb83097d22fe14c85f08a07150459143dd87ba24bc504803d112e24bc2818b5c90831f7c420453f995e22fc654446b97a238bc10743dd93ba00f44cf88ab01c2140c4ac83dd0a7e2c8202bc71b05fe0c0423587c90fba015a4eec03d13ba228c4ba894901c22ec418a831b0e362b8401288f306d630f41d783b30252028462349dd807a2ec452f8ab5007a367c29f83dd12830dac44743dd833a2cdc3e78bd1041e25041d9837b048e0f744ee4ab5807a2ec41b58d9f174e2c824eec71b05fe0c04570801f0f922d4c3f7881f07be1024201859113ba31221eec71b05fe0c042358ae107ba1f243ee87ef00ae02046358d7094bf0f0c1df8ae111310a3e0108ab9017a0a3a01ec03d14be26d254ac04f1ac5297e01e89a1148f367c4f3c36b1199258e0ef8962851f0eb41d78a47014a0a3c6cb49c5904e0fca29cc37b05fa14e24dcc187081d02a63538d32807b00f4054891705fa24bc1bd8975023a14e655c85391abd261e5ad83e88a77170474f4539875a0ebc18a828f014a058c244c0e71789121e31b823489032a54460440f8fca))) (q (q (ReplayFast.packedGroup 6 0x10dc2db856b03de13a20a8c15115190c0e3a28303078230ba0a8c74515e2256448f8303135a218426581530b0e334c1d78151030a061c4b7808d0fca145c24c88630a7215643c987090ece1aca29cc95915e221dc2d489950a6e305407284e999f21bea0a8c745075a2bc44ac891f060605420b3cd5b112a227c3a285870a7101de3a28153052a356c2c3807714ca13a44a68979134a29bc471834b13aa23140d88a7b06e625a447f8505165e0ebc0b3816318ce32943e98b93131d27563a2807709d2054c14a8a6f12f22534073848f062a0eb41d787150326061c3c8829315fa38bc4ea4a6f94de23141b98b0b11fd29be4bc894d1ad513a65328077052a356c2748a6f16aa021c0a98b61101e2bba5b0c3ad15e2161c0f982b90626308c54c408782a6189428283d516ca161c5b08373116e021a5b0cd8503e623c40434b5582a61d14073848f062a0eb41d780c51b2607dc0f987150326061c407879105263b52537c1ed091e29ba577c8bb06e623d2537cb0b0c4e054c4078d8a9497189c4bbc3d51495123e073831a87eb0eb4160880e82a30aec1ea850510c2189c0a983af16c2061c414815107ea1034208848f048e11445f8415187aa2ccc0a88b94901f126428b87b9075a0ebc15a818514f216bc2a485590e121a844bb87028ea32fd437f44e9852a356c0a98a6515e2161c4aa8b5511ce1d4427489ab018a2bbc74b8b3907aa021e1d683af1b0a02940f181f703e62d4c3fc880f0342021c16944e99ab6054c46481b111ce0d2c4aa8af10b0e1d14274851700d229bc0a180f1022203344c984a909e232943e98d4d191d13a630685eb02a6239c1a58d5b16720fec28284e913261d8c289811115fe2ddc52680291da11d460a988e715e2039c1d683af1b0e0c6c18a8193030e2bbc0f987150ea226aa5aac9551ad62c2c583cc49119129966b78076901b227c44c8d6b1616223c1b98892873719143824077934e299445582951ab62a3446588e9075a0ad403b860d0c4a26b4577896e80ef23a41a581b111161d14265880d07360e7404b849f00c61ea403b8073120a28dc3228d4e901b23a41a583070e8a132c572880d162626544b789ad09e213a23ffc2d30ffe0682546cb0b1d8d29964558d5b134e1d14265830701ce364c4b7888b130a256428b8d6b11d220343228b54852b31641bd8d5b0f0e0a5471286cf13a7054c48e80e71b26243c24c890b122235ac18d88d103e6191453288ec852b356c1ba8c591b02054c18389d3129a25e44d2836b118a0a544b4880d1ad6238a14ac7450a0a25e44a6830706ea039c6b5831511c61c641a58ae51626263c14a89a293a70c1c6ad837518b236044e98d8d1b22203460c8a7b115e189c5464a7b8f7229ea546c7450b0e0c6c1898d8501d21c541df8c6506d622bc54688f3160d36460a98d8f86d623226c6c30702a60dd40738d89101a0c6c60cc3691831362618d81f31aa30da448149d386ea36246a889d303e605624e9c9d31b09362e52589d387aa274a6c4c0e71b260c6c0f9836911e9361e6ca8b389b0331646b7cd5b114a0dac44780e702a622a46c9889d0932227c44c8d6b063622440f9864514ca224a62ccc591ab71d1455a4c59934e356c455837b123e1d142658375060e2034474862718b1358e183880c9ab7269c1bd891f1ab6358c4554a4b83da292a6b1c3751aa225bc62c890511d20d9c57288cb1afa26526adc37b06ea22ac6a78625121e3546183848c9a9f25bc1ea820a891b1834313862512d6363446c421f86520cac110821f1651113e2c8844f091933de2b08cf69a9b1ab43c84d41889e375c2c84d3d8592239a59cc15312d920ee61e8b3911851d465fd8de113a9123e3f1883b091d1a7e2dd85ee87bb016c1ee432781f21d4434f83269a2717047144cfd8352366262fc7b9195d2d561a5839d07362acc4f9809700c62d540a046158d4e18542f74b0d8b7e18cc58685df05ee2f1e01c83c6951b0df41bf8d6b1a260eca406c517069601a45728b13178d1e3631f805f07ca38622b4c10d15190a561ba83ef16d62df4078878d1aa20cea139c7d11b41071602d8295038a089c401880d0f9209cc1808da689d30fbc02d84e90ad12a560258a94963f144c46e47f78c3218344b44199901621920aac995022222aa0a9c0bf02a60554070819882ab0dfc1be81548d571d84119834482ab02fc3a28509023a297c5e881451865054e05f8b05017e0374284874518ee063c62f837f18660c540a2c71518c901be1bf80c501ba063c23587f7188e01bc0a981550a7a05120ccc0bf0a1231dc05f87450a1206645788ab50b0e1aaa3a8c75119fa2c7a1a1c51107f5032606483429a67002c00a8c8098d71d1463540bf8e8a02fa244cc31084507060e089e8817f1b4c63580bf0912348a352c16318ce1c5419544898da602fc4db8c910da602fc57880e70d4a1b4c05f8c6b091227b4476890b11a2246c4dc891911ab18dc46a4b93819a144c5c946a58da631ac35280bf1a4726dc0ac44898da602fc578848882b30dac0ac46a58da61a92611c3af075a0294611496383e2258a5a2c75f16892fc63128bf09a171d8469141c3860e070a308c7550c21325e3ae8d0a966318f459846fb8eae1bea43bc75110ed293e1df8c96890711cc241481386ca293a27ac75309e91c363868812968b) (ReplayFast.packedGroup 6 0x15dc3948733150e38c2141c46f049334b44b942298eba1e942ac857b194a025c078877884471ecc3d287a30af6399a04dcab30135085e3a48d2c83df14c450d41d58d42300a0e3c9451431071633082a68143020c14e86db0db2101c245406f8e16071c19640178e8a14240378985156a161c0a981c5075a0ebc052818f0312256405080e105760ae43e98016838b0dfc1be80a18a1201bc4c2895901c2083c5e8879505fe00940a28d55183e0ecc0508b36828b3004107406f8e8a142455a8587023a01bc0a28af1075a0ebc052818902b20ae40708a5f03a905160378369038a1d1455a814502b2083c0eb81f314d20dac462414586fa054c4aa8981120611ac6238c1f18c501be0e2824103de1d1428480dd18ee063c1d78bd1028a01ba0f7c50902a6063c06e83af076604a41be80a105a60a5440841d58e8a1f4c4218792838b1d1455a81530ede0da40e281d503de22bc1498553041e317c5c041ef86d2332c66981ef15e20eb41d782c1031223c423b87d483df07141b588bd116e2f7a0eac90311ce07260f2820e838b14240c780dd075e0ecc09480a1038a236c26241c58a1203740c781290766091c10740178e8a1e4400b87928137019c05c40438452075200bcc6f15a5000e0a980170006010c4aa89811ad5021e626808e8087356c03b809b0086000c00b876f06d2317c29b8086811f34842f040879686123c2828a0a8087054c1d487871ab601dc01c809b00060904021898112aa35ac00b40438a2e1cfc34387b90392126431f878d13c21c1c37e8c070bbe0a1c15282f5011e02440dc806516ea29e421485850efa136c26f84dd02821cf467d834e8007005c03b809b010e010c59c87450a0a054c473898112aa039c5a18ac51742123c14a8795062a151429e81d7106a0f3c1eb87150e320bfc24380031356202430c8de10d5a088c2f84043810e005c04d80771ab61dbc62f85370a9e010c46c81678a0a2d0a021c6870f72278402140878072054c6ad80770136005c0b388e700d2190c28b81c51aa2054c00b8039130225543a28bcf010e247459183ac838b01a40a9837506f631f448e899306960c1c58983fd01ce2aa421341678e7e1a1c3dc863f13c217840eb848e802f026c0ac8167002e356c2c382c1038a22f445d86311ab107161b5809a82cf026c0a98d8f002e090404d803902a601dc6ad858707521a1c3dc849914f618fc4f086fd0e0e22f46038287054a22c417a8b1701320fd46698bca802f026c0a980771ab6005c0b381c51aa1059e00b809b0072054c03b8d5b02ce203c6a840178136054c03b8d5b002e363c0e2c7b90d0e27843b7836b195e22bc2a78043976a19044c34017813600e40a980771ab6161c28b8167075a07bc15a81c500862324473864300d20d2c5368b3f1bbe005a0b3c37b02ce071648e8a7b1165059e6c7804394f6010c457409b82ce26144ac88e91ad63b1c0b388e912b226146b5816711d20b044ac89851ab6161c1d98cd3075a0dec1bf88e5178a026c0f28a0118ae0924141831b0e321c6c30d80e90389059e3a284cb007201dc6ad8167120a085c4b785050c82080c5e683cf0f2a039c24a421785ca01a40218a2b123e08446af4167842e247c3a28959130a059c5e74217930a059c3a284cb007201dc6ad83070696010c4b78505075a0ebc16382b9042e2bf414ac0e7149e1e5210bc745075e25644c28587178a308c0b18c67194a1f4c4ca80cd163d010e1a586410a2e1e340348a2719fa29b40218ab3149209bc084878882cf356c01c874509960dec1ba8745123e0c1c1a58ae51ac62c4c4ca896f135a13c458c4039915600e40b3880d112107263b6854918bd059e455807702a622a46ad8a6903ae05462478940807322ac03b81531152356c3dc868713c21cfc43683a906ea0dec44a876f060e0dac62f888f0a6e30a45a18be70a0a1d8c44e873d0c7e301c25a8ce70072111c0fe81c917dd03ee07481f10635021e1d683af12760ae457e4077852a356c2c38077010e246407d88c5134e0dcc0f788fe81f7021c03b8ba11231021e0b38087052a01dc07d8d5b0b0e085c3a2815315e20eb41d780a502a21a9438a8b5117890a4e4678373115d085e0b38087052a356c2c381ef95e21d141d786a5165d059e5d0808682a302943c88c6705261ffa043c29500ee03ec0b381531ab624740a888b3123e29ec043890e82a3274c48f40fb82ce1d146ad85870c4e2bc40a880fb077e0ec421782170f221c5438887670ed20ca40f7821303da2c9c2ea80d713c9085e3a28d5b02a6189c0b3815101f6161c1df83b1085e2bc418183c50e2a1c443b387690652085c21c83db1a0110be45b837311e10f163a2862715e2356c0b3815101f60efc181815305fa07b46af8b2716de337c10980d70976000c38e88630b6e1aca1d8caf10c4e1d140f482c104960ec412882170d4a23921dfc153123a22cc53d8a4b121d03ee6ad816702a21d143138af102a6161c585886113a60c0c07d87910e121c5438887670ed20cac19481ef02d6085c3f4808d10a2216c2b586fb085e19dc1e240fb8e8a161c07d84350f2503ee3a2862710c22bc40a987150e221d9c195832903de085c10986b310ca218c3ec818701f60ec40018243077e175221ac62710c22bc40a98cd3075e061c3f4808d0fca214443186b3086a)) (q (ReplayFast.packedGroup 6 0x309c33e890280770164100803a802f005c02b89b501422c144f34057833a04540928223073e051404d822300b6015c08a83550f5e1cfc21c85090e421c7c393801717c21e943d185590452026406480e10a1202841d6825f1b26085c15f8189139103262ac87af09520ea408e8b8b0191051604d822300b6015c08a83550f5e1cfc21c84a90a1218342da839f02890456111839f013604542e487410f5a015c24a8222822b067404d811513321cfc4cf4115844604541cf82230f66125402b411584460e7c04d87210446222c2db849f0e821ecc02b84a900b6142438f8727075204746e087a517fa15645c5844a80af04540508973128a015c130899280af045404d89950e7e263c0ce898d11021c8411185b701321ecc4a280e10a12005c1d4811d17a2083c64c81f700ae0e7c620817a8447045405083031ace242c488822304c213a2111c2230142026c1818d6710ea19dc1d4811d06a203845e8820f19322ccc4f881d711a20e841d18bc8844704545d4819d01360d0c05083031ace197443a891f0cee0ea408e835101c21c8438f87a314b2088c350891b166618342da890f0be232641088b5911a10c0e08a83028687067405084f2828b1c8438f87a50f461564350871f0e4e134462885f0822b05140ce8115024b18844ce4115828a026c28483550e7e10e407087250e421c7c2bb87af15163aa435082b1068614443308a2f024a045424d8e4916410d0e5e8871b0a0e27c2092c0a1068603c401f817d1572025c48d8099024910e6050894d12f209844d24355814226144ac84c4828b06740a2809b133e1cfc4cc87ad1106252407085090e4210e4694809919322f4410781f703e6015c47e837310750516264809b0e421c7c2bb87b31cfa35d43d2834302fa03c401f839f02890496070805b0a1218345c18c9917a2083c09281f700ad051636180970f6614240a287ed06a919de48f873f12310d0e392871f06851986392871f172d13ce27989168cbb247c3d789168b6f1d74557822286870d0c275409b8136063c12f45398cfa251a1a1c34309c9026e050809b0a721ebc2db87cf0c4302844a4897504c117364f689168b6f1f3c6444539813614e40508d228a7314e4070809b0a122c8429b820f14b605640f98ca08a730dac04d44f39ace2632274c91d1ace264a265cc8d184a19f44d2409b8142232c04d87cf133d026e21b8959130a028404d84c5936209861d682bf075e0624619409b823a026c5e8406780ce109204dc7b30da60bec3ba839f013609844ca448b8f6620ca23bc7b3093215dc74544478ab22df21aacc0911650c0e604891485a705ac2b642a7986a263a14ac39f06790a4e344863f0df909863ad8a891b820a4c641425f81420eba0cec0a10f9d05164c587cb0a960a5435d8b9e8143028400b8509028a0c744c4819d031e0a9a0cec017014218820a2c0170142302449040a1802e02843b780e100b60dd41d4811d088e132425484f305a6097c0c7819d04c20c743ae831505f61c64590820f14be1e5442481d7079e051440c8847070e151c146829d0532148465280f1067e0d141aa8233060511ae30985f08607063c1d4811d06061ebc23543038eba1e8c0bd86cd0a7626ec1b585f1118d098612f818f01c2028418a82fd0d9d097e2458446819315ec3ae8dc109920c1c1818a81188609841fe89ab06aa097c108822f0d9a10fc32e8661127a0dac064814d1a06001c39f83eb134a11dc173896c892b12a402d84f3002e1dbc3ae87a50ab2134407884c9075204740bd425985f60c520bdc75d0f461e941838c4317c205ec29884ca82f72a041aa8c4304b21d7418382610f461e9424a84c50b0205ec265c93d06d20712262c94f0445125618386bb0eba1a343c181d28917302427982a708de11c410b4261867e0d14130835488ef10942cd8426888f02843b783750a12111c0c7847715160dac460447781421424223846b86d630f2223c44712e630241534447888e302463f82a6888f111c18e837501421dbc5458975054d112e19f834506aa098412c8706854f038400b82a6888f0dd4050876f151610e6604891681431dd421b831d088e232c050850900b612a4169818f130a005c50882910871111e21b814f01420384284805b09520b4c18e895906ea005c1d4811d062a2c8438c82ff0602083c3ca8849004a05145a98819108e207c1c3829d05320a441d9819d0a8e148465280f1060626b42f88b7d0b9a0f7a050c31d0a12261407080170142267c0ce82a787660a4415384399b362cda050c9950eba0c742848959130a03841ba8587151215dc73c87ab062a1a8438d82ff06022b84424820f054e05140128c33107e1f245a9829101421fbc40f85cf020a0f7c092862b08121b7221bcc09123d10d606e8541182910be1aa8407975e0cfa1fac68d0aaa296a1edc66105561b320e9c44b07b5026e4d8875d111613241118e79012602440d9849f0f4a1e8c6e085590d761afc659855100f2254c28d809b194a03c41a2823d03a600446f943db802634ca1e2c623077f07a412543b1919615444cf407580ea0a2a1bfc19d18fd0df6238828286070c1c355835515010b4e0b68418854f059464d406f80de1c720e3c973038d0a4e3d985770f4e0a9c35f803f05250a9e24b85510f4e16b4361898a852b262c2a887ca8527) (ReplayFast.packedGroup 6 0xb6600282d8878f00141e343cd800a0f32222c005088926760028a48879700141e5499b800a2be24c8c005148126360028aae931700144f74987800a29da4bfc00514e10bae00282ea92d700144fd4175800a05d24adc00513e5254e00289ce871700141c54097800a025a4a8c0dd19d11276002857715162dd453b40678c8a1274033494f87de18643538cef01e2372405446618d860e5c3d345eb8bd630e232ec5eb0cc10f6e2f583da83ff19740ff469f8d3e07fa225c44b03fd0f0e1e181fe89cf139c0ff4439887207fa2bec57d03fd125624a81fe8a0f141c0ff49478bd630fa0cec19d03fd14e629c81fe82f705ec0ff4327864e07fa49dcb0d03fd24ce58981fe9257381c0ff48d591aa07fa48dc5eb174d121e24381fe8a7f14fc0ff44818bd61202380c70103fd08ee11d81fe8e871d0c0ff4237846e07fa487c5eb1d39242e50981fe8c5318a40ff44a1894207fa480c97f03fd239e2f58ebe906320c40ff48e5968a07fa463cba503fd229e53581fe911b27340ff488b9dba07fa443ce7503fd220e73981fe882f105c0ff406180c207fa17bc2f703fd220659881fe90f3342c0ff48779a0e07fa1f1c3e303fd21d649581fe8eef1ddc0ff486f945a07fa13cc27903fd21b668c81fe90cb36f40ff4863952207fa430cda303fd217655581fe90b735ec0ff485994b207fa423cca903fd210e6b981fe907733ac0ff483798a607fa419ccc103fd20b64ad81fe903317ac503481596ce07fa2f1c5e303fd201e5a581fe8f9f2b3c0ff479194a207fa11cc23903fd08c611881fe845b08b40ff43f787ee07fa360c6c103fd1b2636481fe8d8b1b140ff46b98d7207fa2e3c5c703fd08ce11981fe8eb31d640ff475f8ebe07fa31dc63b03fd18de31b81fe8c7b18f40ff464b8bd6192a3b0c76103fd18d631a81fe8c7318e40ff46d18bd621e211ec5eb04791b362f586cc847f17ac11f46078c0e07fa300c60103fd17fe2ff81fe8c07180c0ff45fd8bfa07fa365c5eb0d951afe2f589ba8c9b1afc0ff45c58b8a07fa2dfc5bf03fd0ff62f583fc8c8f17ac36846338bd6191a1fdc5eb07f500fe31981fe801f17ac326400d8cf61bf2002c00506d6222a002c03f001e00140068ba110d5058e0b183ae8edb01445fc474f80461042377c3f3105a089235bc7a50dde1eaa020c577170d00fe43a803f0082310c35b8389111a003c006800510e6000e00b80028d6f21d435b836511151ade35b800f001a001400b88728d6f2f6c01f8041188622340078005001a21b41a4800310e507fe0ff893306ca26b20ccc1990d6d16de27a83b289d31b6436f8165053a1ac2246c6df06f21ac20ffc9ad100e1d3c4cd8791023a000c4d787af0ede254424689ab0b6e2c6c27482fd05fe0c0448d89b70fda07fc3ae839f02ca1f444c887a50fe615640808ca48b6f1d3c4cd87af0ede1e44443850509e225ac4c88a8b0aee2dd44f744e9862a039c5a0448d8f22047400189af0ede1db41b588c7091a1f3a08ac375022912363a7899b0f5e0dac46380e70ede1e4444385b7060e0e7c5ea81b909d221bc2a78c7914fa268c4b5848d10b1204616d8d0e8edb1e443a7899b110e1db427889f313221b0c6ba47918f2226b2407c1e51aad021e39f868713c228c40434791914e005c3c847ff8ce21ffa406c06902221f2c51e81a6900f0da4480480593fe07cc3388bea8fff07cc42e412f834e04bc51e47ed81d21e54012831a8fcf01a41a682708f9f2e8448d47cb8a2a2dca3c8c36512651e361c483bc8f130d1c17787b518221d7456581a71b9a325a3c1c05d1bb9049611581248efb14045a146af8f5a296a2c7c2c5106d122e23b8aa70915113604880af1c25007e2a085090e960374094812314523154596858f0efa102405180f7003e11341ef881f0fce1f8c3e3856f07021aba3bec541163907fe08885130aee138c0ff83fa8ef30d2c184822b171a325a3b6c01709e21414001899112d611dc4d7474f9b3e231c1b589ac8e5319ec344800a89eb0eb4125825102ca0a6447240f589a2133c07a8814809718c43a4821b07de13d4130855b0bea158c38c85bd0b763904196829d01fa012a385c3cf16c51bee0ed82ff0625033e06788048db713c410b457d80d218f413644e78b7e2b8a259c05b0966138455f857d007911fe32189bc821712d408584e680972cec50c87e508fe1f24025841282070cb4194816902051b3e4e78c128d6b1dc46f487a28d5b1dc467a41958e9e0652355c31b01b60e0a352c2cf049d1a8e3d182a90cc91a7e35f8df68cef18746024661815e024c24e8dc687bb0f7449c465d860e31d214ac75d0529193e0b288e48c431b6436f86a90d611766351869e8a671d7419e8b59155d13e606e84f88a0f1d6469844f389a2133c07f89c8878b0b141e244e98ae615243e54277845609da262c641141112563ae863b1559112e31d8b4a88731d6430186070d7e193a1e1c2311d950f061608d3c87471dcc29a43558bb21cf21a1c16b15710c0e31f853284ff06e40d3803c84c31d241f786190be5097e2398e2b0d6908a61e083c309a5088e344870683ef09fc49e419d84662c4c39c860283130c2c5f44075840201d20bdc2331d45051639c85c103a504960fe8268822b03c455c40c98ed639aa050c807134d026e0fb8d8280b31aec33240579946))))) (q (q (q (ReplayFast.packedGroup 6 0x11b42064147882e261208ac62b19850326285846f08da032406bc9790c4a2fca064c04111b600f431b89850b7e11cc23688471af22604333862b0dad010601e846f08da016c3188041113e141420683cf07aa0df44bc80c9014e035c4c2863108e211cc236873f108e1dbc4c08eb90dae163463d8a6681af18c402d846d08de010444f8505082610341e7837d07aa25e406480a7007a11c42398985108e31942c689810e2a12f43178247062d032601e8985108e2604064815306ca24a2064c03d0ebe26243b7857715163aa41ba82b111ca03c40888ab912210106318850e807b11c4236803d0b6a25e40a389890082029c08a89610a1626142c685370192035c4c04115930a00f42da897901ae260438c85b31406301a06bc041014e14040a38989007a16d44bc847308da184c66386dd0dae14dc2a08667117a261439f837314b623dc1648c7a808300f42da8979028e2624020898101ae045447b871917a2227c23b8a0111b504564088a330306227a06bc03d0b7a1c6449f808508e611bc236805b12c2186428283130bea0c545e880c5082600843e482450fba014a020c03d0b6a25e42de871908e611b430981151252010436e82c9127e0c4c18a802103f2200406b8b52822b045444f803d0e322f4208ac61308e611bc02d837f122204541a682d8822b0dfc48881bb028e26243db86d3007a16d44bc8719022a02542bd83990f4e0ef42f589470ee21e9454489730916280c2368bff1c120f3c321896109f62d22245c61308e611bc02d82d991b6086c2fa4115807a1c6408a83bd13760b6424588da822b04540a38989007a1c642bf8375130e27e44ef88da8aff0ef44dd82d911b62dec47b437f8376051c4c487b70da600f438c834918160dfc46d8be305b2122e50088f686ff0e543ae87b70cbe15ec4dd414780b600f43888c64807b016c01e89790c1a286201ec05b007a26043098a18807b289c46d864108e611bc02d8a190bee18641088961028e1e1c4c2837f08ee176c01e437f913e0d940c1c0171251051e02d8989028e11dc44f80170a120df42458928828f26240538147113e14340c18929113e029c238846d0b2206441b188bc830714341bf41478c82016c2ed8929145a0ad416f89ab162222f44e783ad06ea14041be81470afe043c0c14a2d80d209ac13781d706962cac48845db85de266223bc6410a2e01a424c8cff08520ff423b8989000624a41778a310bb61f9a23bc4990f662a5c4ad847694570dec5784a2780b6186c50c40418c36016c50c80411437005c44f450f8a1e3322020ca1b13021c6450088f70c3611bc02d84730bea086c488871108e21e3c4c48717144e029c40883fb12c22de4020897290231ecc34584990a2e18fc383881105d6256c2bd85ae944f140466385370192261250dc61b08e611b416686dc943311bc23985ee87bb016c01e83dd1432356c4564a19802e0f72201cacd080630ba509c5091641284617182d7012d282e0d3822f15b628f2504c34b140d058e17e805b16560c540b1832a940f042454049fb8c8a371223ac30b08e927ce3218ad493df06dc5dd417b869605ec446806907f1279e1a58a8093430444540499f860e0a522e1c5c3079926661a68b4e92cf16fc39e494987ee042a20bc76b0f5a105a497c64d0f41245e31d860091fb018c0a048e1834e0502463c5c70ec20c2439e48c38eba37da451c6d319121dac3ac89e68b9b19c46d540a780b6267c0538949125e1dbc00b8ab51146268455288e11186245c46383150b9a0bec1a5875d052a380c6fb89470465231e333805b156a2684347868711fa26640f98d5317e218344b388591086262c4d588c6922f245c39f8999063607cc530491780b624bc55a89a1002e228c52d8b5f17560c5417e891713d70e7c57249e78c9a18ec25048c381ce295446144a18f463b144c544178c9a128420b49e193360ef23c4c3950f11275639f868114b520f641e8cce92930d944cf428f858a3942053c0a7051e267a1dcc34d077226ec3fcc10d06750c6638c831903ae27aa231c6a70c260fbc6a2894e88371d846e7428f86ca24ba053c05b133e005c55a88a319160a3c4f089d513320da447e80a70c5a18ac4708967136e0dd423189e50835118e17d831303ae121c273846307ca1a044928e86814f0b2400b8949136e0ecc062816513ce0bec50083150626238407480e703ae077c2738b530cce1fe405386de93cf26dc1ba801711460dac46180e71742312c48b88e113cb0d2c49944f58766079427a49d5851e267c02d8ab51916187c40288fd13aa0dcc46149e18efe267a4eac0171146039c2478ba11b26075c0f6891712ce23841a582330af90a3e147899e93a7255c4bac10d012d0a3e02d8ab5051e322a20dc9171742106a147c36911fa016c4ba8ab5083609ee02d82c9076626dc0b2861301ce2e840c9831515921c6435488be82c7058c1474043861a09ec021480d85da1ea234dc2810d350016002880c825f00140974789800a1e22245c005091509fe002827e939f001471346cf800a1b3a299c0050a6527360028bc693930014699493b800a24ea036c00500d926f60028aa2834f00140d3488d800a2232030c00500c121e6002887890df001443749bb800a28e24d7c005170926b60028c129357001455949a3800a3202492c0051249) (q (ReplayFast.packedGroup 6 0x39625f84c7095612b407284bb03c307843ea4023804a008c18d4847908e26d2425c0ed01d6219a423c1f91a2e14dc5a18e149087039c263483b9a2a357429782bb10730ddc1d6470190f2042438048378c32347a0d9c1b3012d116e2ef845b0df920d624b87e2905b2bec432429f85460a7c5d886ac90473414128445d8b2e1174053481d882e1e122d8c4fb0ac216c240dc3a70a1e1e92408c2e515b12036288859490030bac38147e9835606f404b42c383e6355a15bc4990851079e24f80a683b3086c02885ad0cee07640f382b7058614b22bac49f0aea27823e7c49f0e050186322806089c71d6c24887a487ef26ac38240898a2e04443e783f709c608e404445db837228fa298c5310b05022e24c86390a220fdc2ed808b0afe10a45c4802c8bb70c5c0de81ab0bb51f964158850801b1ae400647e38eb224ba0b1caeb1af100f601e816289eb00f427a427b807a09ea00fc03d003d16de01e85b6809700f402547d9807a206a334c03d0cd1193e01e864e8fab00f44f1421f807a087a3e9c03d13711f1e01e8a948f8700f43e9440f807a103a3e0c03d12c51efe01e8b2e8f7b00f469347b9807a208a1c2c03d07091ede01e8afc8f6700f45e243d3807a0f4a337c03d0cdd1ebe01e8cbe8edb00f43e34765807a212a3a7c03d10711b3e01e87d88cc300f43f4461d807a1f92046c03d0119185601e87e28bef00f441a452f807a1f52296c03d165111ce01e8ac888df122c2bf446d800e00441044433925608cc58483f8886318ac46c442d812a27f211dc719064617ca11bc01b0e9d071e24d8422830714b429741479126045600b88ee81af00f4427884d1052212c1f885d8807b00f44c2408b87ee144421040898a2a154404b8c31093610a2020c597016a165201ec03d008102163ad849119b1018624c870680830184020896080c310cc218842d0116022404281471252018400b846f113e071c3af83f70a2a124c25980d70f0e01dc0a985c90e7e08ec4c084cb1275035e0a38929002e227c219808501160224216843108de071c28a875f07ee12cc4c48115197618d406b882d030504560a3892900c2236c00b889f086602140458089085a10c423781c7131204545ce8910822b14541fb847308da08dc69d8979110604544c0447189222f72237c47108de1b6a2f1c4910f41176e04b896b0d821c122e2c517037615fa00fc191003d087e3aa821e8b631d3458044638e9a118a279c75709e516be3a98b788b5b18743b645ab869a282a2d4c7531c95169e3a686148b4b19142ed45a3869a27ba249c515129106de0db880c800b0d24002429389260a4a1fac7ad07e916863da866084ff024c13f459f8c822f0a0fcc7bb03f1161e2c387c08a33161c28c459d8b0e1f0a252c5870949160e2c385828b03161c2c040a78b5e029a2cdc5a9014d16662d680a68b2f16ac05345958b4e029a2bfc5b1014d06e60dc80a6837b06f405341a5834a029a0d4c1a9014d06ae0d580a68ae315c4053454b8a96029a2a4c549014d15ee2d180a6837706ec05345138a26029a288c511014d145e28b80a68af3166c05345778b42029a2bac5a5014d127e24f80a68937126c05344998932029a2b9c599014d154e2cb80a68aa315e4053454f8b3e029a287c57b014d12762ba80a6892f15cc05344918aee029a245c497014d11de2a880a6882f153c05344138922029a1f1c7b3014d06c60d880a6836706cc05343dd8aa6029a1bfc595014d0df62ce80a6862f1efc05342f78f72029a16cc7af014d0a0e3db80a6836b06d405342498f7a029a123c6b9158107e63d687b907b904561668dec80c30d9403040d78e7e1a4c41b40619252035c03087af02290186030811580062622030c061007a04542df804112c218f463c8815002e227c4ad89ad0a6e15242a988bd168613c44b983f7046e2efc4168b9e83070054009800b10390456020896108e211bc02d84ed0a220922030c06101af029c1b289290a0231fc0cb836b1179018601e804112c218f4238846f00b6018406b8365125228ac63289110eca1c4c3b08233099e25cc18383f70a22021c43a883b157e0bdc2e2881d07c6272206bc11506ca035a08ac509113d035e49480610193047403b40878ebe0fdc3014061808225844c4876b0f5e018428484f1113e25cc24e808680c311c42378061010e085c4b94087808225844948017113e26243d7876b0aee2a2c5ba898a80c301044b089890f5e1dac01e847100b62184030828310de2402030c95313121ebc3b5834d0a2e01a424e86cf028625cc29b80cd161d010604389290082236c4c2836f11ee1414030862b007a11bc23680c90cce19c44bc8637081a0f3c42d40c9822a0182043c0610c56010446d803d1986321c33382c911ee11bc2368505081a0f3c1ea85e312f1018606480a70082236c1ff803d130218ec04389890c9a1ecc4ec80d7130e24a403083f9100e180439882311086025a030c0611435035e3d9864d10ba39143d340878a0a010446d8981019211c4237805b130a31cc0438929145624446328af10e260dd4267897315ca286a043c03d0082236c06480a7130a18ec237846d01ae0bbc04340c98b0e03243c383dd028f0d944c240c98a1611bc23680c9079e051c7528980828f26242c3803d030618940a38978830703241e7850b08de) (ReplayFast.packedGroup 6 0x18021ddc34b05ba15841dd85d704b6055420d830704c616ac09c814109da0e2430244438d4e110c5fd460584220ef419f82ef04ba1474302865112d2118c4d4465185ce2182302c96d05ce269228ec71f0e56147212dc5ab05ba05541a5806304b627822ebc0690a2e05021ddc5610b5608ac0aa82dd06960eec2eb806902720e241de82ef0902227a2ebc4c90ac20b741a585d71336018c28c81408baf15842d582dd02aa0d2c56583bd17da096c28c8d988ac316ac11781550ac116ae0aa834b0f7e26ec1da87f88ac3043419a8acb012d12061b8860487770b74131815508360d2c1dd87bf077a0844115899b066a027467243bb85ba098c20d834b13760ed40868a430676084412d8139013b184c43a856101390b7616e85aa84c705541838c97072a2b2a0aac41b060e0eec0aa822f034e175c1fe848104c619444cb45d78696044447e85d68ca30d2c3d8879b1329098e24082630ca225c43d8896e8ca30eec0aa822f07720c1c0d3848104c61944095834b021a26ec1388609012e0ce4084841b09920ff41158211137a27ec3f382830f6220223f3c4c907fa1f9c433465186962a3c328814084c7120420d87470776055411781a704220c1c1a583ff0c3213ec37c80f1151e0504014806304c6266c4bf8e1704be26a237cc4fb07de18642cdc74719b512061dd8155045e0ee4240810d034e025c20d86f90422166a3f3c03710b9166e0788747019a04742788a9b130630542ac82490a6e166c24d885e89031be43c3841b0776055411783b9034e08ac108830706960504014806900c6098c12d899b12fe120442980eb1c2e22ec4308d9d10b512060aa822f034e0d2c1dd814100c6266c03486f90f0e106c18384fb11b6120237cc7870df20eec0aa822f0772069c1158211060e106c1a58843028236640848111067226ec04b83fd12ca21c43f38af5137a00dc304885d884622f424d4843869601a403185d712c91be61dd8155045e0ee406681a7060e0d2c1ff86f9028200a403182631336175c4bf872b0e3e28346c9898e8df3106c30c83ff0e8e0eec0aa822f0772069c115821106960474084810d022204ac4dd809710e209c401b802f11ae141437c863313261a9c42f85f10efe1e042d985e68773069c1a585a312ea04f20aac41b060e0d2c56883b904d2099c0348063192e266c4bf833b023a01140aa44818b620c5c4324155875205544cb8971136a13ec1248d4718e10556078819502aa25941b887bb04921e0424086330a162ffc1e785411085065642e896f0f7609244b684f70ac2065242ec4fb11b616c418b885c91b716c4124451d8a3a385a43ac84b11c91f1e4c988db132d0eee20d830706960eec1db855d10ea01a428b87e713f6190c1338609042222f43d883630f8d22f62c38371117a265c472cd9d119922f645e899311b7303c4c748bd8ac2027444fcd9d119121d6183834b076e15741dd84ed0a320a0c437c85b049221961a5855d10ba106a430c96d12d2303c4b8485f81e21d1c0aa896f07de098438b84d290bb26c44da896f08c62652409c85b0a2e18ca404c6050f8f26546ce88ca8f7f0d2c13385ab00c627823b3c1b90352025a384c233073e07fa21ec3fd0e01015e4d8876f00ae000c21e8c8a80af000c02b843d9b3e363a02bc9b30f7e015c24b843d1b12039c6c7443d934a132c52b40578f7e26cc00b88a90f8e264c38487a50f4e1c7c3ae87590f0a247402b89471742024c21e88c88e130dd4384839f12391c2600b876717421c223e3c51309c601044c547bf9366005c454853707ba23245a184ed09e214144c9896d0922138c251898a8f7b1c7c4c587a48ed31244251898d09c5128e0dc849b014d10f62a48497087a005c45481b10b32165c28b84a285730b1c15c852e8ecf2e84583473784222cf22e3c5c7045a021a389c0f116791c2655c80ff0f7d1ace3e687b680af132c55b80568c0310f42458599030216122f6c51717b113ce07e84cf9c4614ba25ec4990df9120e1b288b4882b12c407e84d0838310540e0837b126e36741b188ca880310042c642dd85ba069a22bc365112d114e10289f286431c6c19084d0882b07041bd8561194a0c8440941c199ee158427b84c90e9636ec4e18a850e122a6407f80fd0e261da43b386a10652133c108829b07da17b430084830c1216340e08615011a13cc3de87db1012114c20a87c700a6000411241c18ac21d2c27b8a850ed213246dd87090ece270c07f8a9906520a6c38984cf0bda120c2c682110d420fb4300860901fa115c6b8841508a617dc25e83d703821f3222bc0810ac213dc2648dbb150a1c2439b87130ed21d9c267848307e6163441388290eca217c22b86df0d65216e18b81bb07791cde2b0873690a30dec01e476d859633ca352c76d0fb5106e1a3823308350fa624583e8809b013435247d5893206c428b857e8f2f0dd45d6474f86ca24e236ac1f3091d19460348970846f016c120895d063a1d843b18619132e13ec1f783130e320bfc18d88370be60a6c11b82ac8baf1d8c4cd8b91135d15d618b8574881b0a8411f425f87de16d41ea8b7d16d60b9c2f7860f0f2e10340b5829b0ca21b5412f45b98c8a126421545458f96044413f8a3e83c319d433681e081ab141431283d50ba236a42eb8cdd0e2e16e401080d5097e1f5c29e85450e9d))) (q (q (ReplayFast.packedGroup 6 0xd2c319896904e20324508810d13cd0326064896c82ab075c0af8853040a08040aa415f83ae057a0cac05d00c6214c0c1c309192d057e0fe81fb02ab25a46e588f482570014493809d167103266f888f4813b0014493811d013a1904064812b10a6060c097c3090ef20bc464b412b8192001449386d30482027450f8641023a060c1a5805d025623d417282670e8e04b409789eb12ca08442da85f10d421d744f380f1066a2a6c2ac87ab0ede25ba097c4ed09e2259448d8501092104ae3ae834b13fe0bec4f8855d067e1dd44b280f112de07e465285590ca5032604e864103ae095c064897102560bec18940c9800a0324493412b86961d7419e89f1062502760028927025a0d2c097809d019a04ac0aa89ab021a000c4b8825914c505561388a7505b904ae1a5812d000a249c097809d02560552097c74700c60bc41388a7504de075c4298211040a25a42da8aa10cce25bc0fc8750813b0014493834b023a04bc0af810d035204e402e809c82bf0014493834b023a26ac04b822f04de37ac04ec09d032904be002892706960474097815f1356025c1178deb032b214c1848c97030701dc4b8415f800a249c1a5810d02a9055e02e8de482ab2a040018970825f0014493834b0056214c3c182b513560b7c588810d12ae22ea096c0050696182430986190c1a25b44938969005602740968853040a1e0c15a82f113560b7c0868957117604bc56e8138825f147401b80030bd2367c4b887290dea12744c68dbe825b1864092c34b000a249c0018a0712e10276031805d0056214c1858c9712e20014001892680570d2c1158125135604341ce833a800b106c0aa800500d200ac0fe87f70696106c002806904b603c4088815504ca04b4031899b077a00ac0e681fd04aa16ac04b8d7f03960acc35081d7013a210c61b898e813b13c460d83ef032900ae0aa800504b6044408480f1005601a420d874710e2214c1f784fb16d500160aa841b069602742d5812f000a04443b18ad116120fec13182890676293439d84eb006a144c1ca84450b0504be04e834b0b5626ec0aa812f051203c4084818302be055c01a844510e2260c433887f0f620bb20abc15f030604bc1448109069605540a181af02ae08144388d9d10d5055e097834b028606bc0c1828901e2027420d815503ae073c2d2878902ad073e097834b028606bc0c28155051204240af89cd0306106c1fe809d0b5626ec1378633084611f4280859306ca1504465415f830604bc20d83fd013a0d2c2d589bb04de055400481cb039a07f40e7864502be0ee42d183911afe0acc365843f07d61294211415f82aa04bc0af41cf813a0d2c2d589bb04de05540fe841b0c661e240c1812f0512042407881d7039e050c0d7815782ae23041b2860082af07bc2d8815683df260c4b841cf83fa075c5c78371134e30dc4b741838696055409781bb0286057e144810906c62e3a097c09d069604bc22181ee825f04bc04e834b0b5626ec1378155083600240e681fb03fa073c0fb85a50f121464409857504ba0c5c4cd83370f52119c03f837102be1d042cc81830b0907de0aa81fd025e02741a585ab137609bc20d86330a2e0e2456b83bd0eba15820f7c12f013a0d2c2d589bb04de106c0aa81ef040a07dc4cd8813077a146432283650632161a0fbc2050c0a107c28c849f0c6507be43884ed013a0d2c2d589bb04de106c3a3815503de03c45b583ef10a6190c106836f10fd07be1a583ba813b07bc0aa822f013a106c08883fd045604244e680f104ae084421383b9006a21c437c885283df0554129834b045e069c04e8335077a106c08883fd021a025c1158109139a0ce4199848106c607bc14182490ca107be1a5815504a608ac4e6822f012e106c1fe8481034e0ef410881ef0ca21dfc3bd89a3040a1afc45e41ef82aa08bc115841b03de16040a68361127a071460141ef88921dcc22286cd0f5608040f781f68ca313b41a583bd0b0e145c43246058062235a240c85b00ce146204ec38906960c1c5478263045e069c1a5814109da18141a5855d045e069c0aa8253077a08ac108841b0ca2120446088cb013a1eec464465182aa094c1a5822f034e19441de46059c3a1cac1a5855d02aa098c11781a704a60ef40a084ed006a033412b86050ca3175c43746058a8218142c3836f0f02058c51b46058f7618066ce8994832b06544b845ab87261fe2144c34b051115861b28586888704241ddc38906750c663ae8dce85db1d741ca87890696197c1de858103750b7601a8852851328f44704263869628f40d3813884bb266c1768155147a069c1a5825b027200d418b85750f520a240ae860084b705541a5825500c6266c19d41558ca20d2c2d58211060e106c3a3870d0c0a0554002855d12da0dd4309844282ab1c3420d87470ca20eec16e85610696096c09c80cd028213b42d5821102aa098c18389930c261a9c2218375077a0cfc12e871f0f8e0c642f846058e1a106c3a3865107760d2c2b082dd04b604e42d5821104c6055418383ff0c3218144c9844306ea0ef419f87c704ba1472302c41b0e1a194416e85610696096c09c80cd028213b42d5822b04220c1c3b185130aba0dd424083ff07f618643a384430c0a2322386c3bb04c633544cb465185ba0d2c0aa82ef0f1918162a0870d0981180603f846788ce) (ReplayFast.packedGroup 6 0x5cc1178233012e0fec0dc8aff09fe150471a40b582220d2c2ae888b0e760fec57f4035813a00dc01a805d022200141a587cb0a2a02d44988ddf0c8611fc4c880b308562fb437b845f094a06a205ac34b00ba1f2c04e80371102145401a805b022216d405a855d06761cec1088aff07da185a05ac05d069634ac4c88173042208bc13880970c1202d423d8422816f00ec002805b0ec604441a5830b161212d40c48211046602dc03487cb0a2a151451f899102161e7405a83ed0c92190c138842b0bba0d5205bc0050076027407588b506962c2411982110ec612d418580cd00b6044449383fb15fe13ac27685130ab21504096893715ee24c439f876f0e7a16cc2f98401145102761a5876302222934002809d10e60c2c584818911ba08cc28a83fb00f502c643c8af2813b0c1c088834b00ba04e402d8763147e2a0413f407b869623742898111096a032c6558179150214c201dc1830696267c01d823300f60f3c0e58b15131d01ee47d8369132900ee0c1875d069602c405b89930c7619140bd88fb025e00ec12b820108ea21c201dc183025e060c3c38005125a0d2c064809d027e21c446081130bf601ec01d81ce825f07ec097417b8396263c05880b7132618ec322817192ca038e0f98c36816f072c4c780b711f619c4726818306961c2205bc1830eba0d2c05b823308ea038c39c8309078621c451d898d012e043444540e383060d2c3ae8475027e325c6fe8a3b04ee21c205bc0b70396001449686d3016218cc034865503060d2c28b84230936325c17d8315062603340eb817101c502de6cf88c106e62652058c1830f0e0014496834b0162067464b809100c602dc0bd82771bce07420bdc0b70306325c47d8063012225940e5898f069605ec4c989ab04e2075c0e5898f186e25920bdc6710c1d02de0c18c9700c602440e5898f069608cc0bd826f016e264a0cec34b06160c24438819d1bce07bc47d419d86160c2443880b107f2060c3ae8005125a0d2c4c6819d03de23ec0ab82d7039e07320f7c1cb131e0bec4ff40b18396263c0c1806903de264c0588c9706160c2443881f707fa109c28b8d9f0b9a23044ca837311f507de64b8739000a0d2c11988150afa20c410082f8816307bc4c980690396263c002892d069602c4119826f016f0b8c2e688fa8163026403483ff128a0ff42da860b084e109448784ed0a2e11f405b80b104e208440eb85f10be61aa41f88827105e19bc36787b90abe16420f7c183069607bc64b853300ce0ff411941ef80d2060c1a5873905f60c2c184849510e20ff421380670a2e0c4c6cf81d7118209c413682a1039d07460648870839f0d2c4e941cd813a23020e5c1830eba0014496834b060e0e7c5048c9713ca2b5c1fe887103a2230404e81959bbe02dc6f14183800a24b40018996813b0d2c4d0809c82ab144c238409d8f0e032403a812d0696275c0aa809d1501055609f89450eba1d1c1a582fb0e3223cc64b839f052a2b5c10888710be21dd41cf875d06961a843d588c302aa065c3db83e30d52015a0aac55907660ad40aa81b906fa153c0a1802f11ad05562858d37132a07e402b413f80ba018c0c1887081c700141a58143030a06e41d980970226375204ec241063a03c4071812b0696006404e887081c71d1c1f784fb0452134c38d84b1062a038c0e5412b8e8e0c74120895d025604fc4cb83ef09f62b140aa8867032a03c426981cb0e36038c18a4195845606fc27d8ac507de25741a5811d063a09045218a4d06ea08dc1d783ad03ae061c15a8267008a104401182730395055627d8ac507de1d1c4ae834b063a090400c805d032a072c0788139019a0c5438c82ff02a9072e3a38cdb1836134c14d81ca832b13ec56283ef0e8e257418e8241030a0ecc1d78375052206540788cdb09a6072e156871b1ad106563a3827f06962fb46cf81a8827f0d2c0888763149a039c6cf8867062a144c17d85db005104ae1a588cd0256265c0888763149a219c42583e0825723343a3831d04820fbc09f812b0e8e2574066884b062a0c6c0df8719060207c40aac83704c2052e14d82ac825713ec0aa834b0256052c02e88671bf2290c53f815f873a025a0aac34b063a06144e781b107660ebc1468a7f058e03c469284d482970d2c6fc813882570d2c6fc88b8819301d41a58241061604240a58c9702aa04ac18580c88257257405d80cd01d62334282812a82ab0c2c0a58c9700ea057c06680eb1c5a23344d4850502a9057e185814b02120d2c064ca7f0192025c065839d0e5a0cfa0a5c10900ea1d1c1a580630296281c3a3890704fe04e40a080cd01d613b471688cd1352055613d8d9f108e26ca0a5c063021202ec1a58241050228244ae827f0272050406680eb09da2334095c48f062a1fb46c982ff0f890496084830b06961d7419f8375157503260a58a7f012d01d6092834b025625c403a8853013b0c24115829480eb04ac4b88195000a249c04e896d025a0d2c064807511ea09ec0af80ed117501d604e896d02aa04ac4b881950696044c03a415f92e20474164827b136e22ec1d9896f030a05943b781390286044428c83dd05b2318431040c981921cfc4b7411385ae044a03ac09d025625c44f389eb01e204344b28ca5012e28442ac815f00ea251c601415f87b6300a064c09d12da05540958971032a)) (q (ReplayFast.packedGroup 6 0x291214ac62912650a262b18418850f12641f1859484ff1d9c05342158eea262c3d54105820a31a43f985bd042a20ac65b42718ede14fa136c43304661dda132c75307de33c45be426384361d545078a050b7a14b212ec2e90045096e1b0802284b30da4011425785461e8a12ac8290a5d091e4fb8022818712a425f402f8c7e1cfc3b782f70a2e12643c287070dfa0f742a48417054a30843b38d130d76091c2e080a7050e030c17a8097005e15441fe40c38c7e024432e85850606137426f84db02761cf40618b8e84a7000c12f42438cda19d43b242378316067c30e422b853a22fa072c6750cda18941ea8cc501c908a63ae875b122906ce3ac864d094106960d281b2844312641f4420d8ce61b5a100c7130f2107ee28b81bb028507de66b83210659008e0118904810b0f8c04241ef938e08841bb8e4083ab0de419541d1910a1fc20e7c3ab0079008e01188ed174205620e6c7d319723b4c1bc840e83971aec33283590f45070e00b807683531b143d5419d8ab216ba0cbc1f91a2d065632687aa8037006c010824c83130c14727418381f22cf20bdc7ef059e090c30e810301fe0cb20afc74b0c36283a099c4990a2e029a05ac76f0265019625485170126019405a8cbd0285008e0118365120904ae119863d0255051e18b8060822b1ed42d087e90b31008e0118903022a07e44824115822a14dc0118903028e23fc68b8904822b045444980231206051c47f88ef02be23d431f890511f21dbc39f81f91a2e000c483875d09421aec0bd8b4311620fd42a68c1682f713b428084f10ed223ea0afc505120a052e5a1815880771aec4614023807623bc64f862d004609440f58c91049e0a6465a831d1922324c0b288f1000603143e48817070d033e39f82d907ba296a011c8ef02a600ec4778c93013e32440b28c9f0c5a0c74478847305320a74125801d03b6008c0678c9500a21f2441e402391de00ec64f862d1922324c04f8165063a11cc14c824b03b60074478802300aa1f7406287c8804700ec4778c9f0c5a3244649809f02ca0c74239829904960a7436e88f1028e008c75c840b02961ff40d080e70f29052e47880c51c45008e649809f19220594316847300460a6414e824b0db21b740ed845508120f7c40f882516a61f7c0678054828f00ec0f6848f02b2241205fc211181a08ca01dc03b028d010e06782ad05fe35a201dc307119e0d2c0a588ff008608ac0af803b017e241c5038c9710ae0bc43c140bf800623ba01dc11d11de240c01d80bf120d00ee46780430456084401484c9029623fc0bc83fd06960c1c5038c971502215c07881950075057e0218211119e052c47f817900520d2c321864111ea00ec48184fb01e22a0423189068087233c0a588ff02f200a41a58307052a241c02186430c8223d448184fb129d010e0a588ff119e0d2c0bd872b0e3e2b1c0c1815f021a042404b885703fa010a0afca7f02be0cea0c1c8cf06960c1c14a8907023a23bc4e880bf120505ee1a584750386018c6da8a6d040a215a0bcc34b0ec218dc11984750386218c6da414b919e0d2c18388ef029623d40348179046618f44f28e3d04dd05e62e4811d11de05e403b890682f3233c01485b50c1a0d2c183805b052a2a0410880f1194a15640ea85f08297016c467802909f618941a58307063a23c40bd87190e360bfc18083d90f9a052c3b0823302f211e40e18dfd052a075c0788063111a241c6a984d11206159c334414b85ce052c41b417b80b6233c01484fb063a23c418a83130042075c0f181790b6a0b9c1f788370ff6052a0bcc8cf06960c1c4778761046627940e1837500c6276c13341738c7a171a09fc3e309c504ce39f8966825f0c5c3f483bc82570d1c1c9899b13762d5a065c645005d03263498681002502e624b85490b3102de283864d0c720fe430340b5812e30c40dc81c7028201ee1f68df8807700a437c8074806b212463687651ac900be0348517056d00a61a5803b02221d8c526802f006a0dd4014851500f60fec1198b0915a20f2417d805d062a033455d407b807600a405b803506160d2c584807b019a08cc0888763016a13ac2ac851506ea00bc71b80c8816f00d401d81110ec602d42758181013a0d2c52680b7088a2a042c140b78076044404e802f069602e44ab80b7032e000c54088cc817300ec3b1805d0052145401a802f0696047411783a505460ac4568826f04ce1ce430482050c0e01dc0958074816f00bc7028034816b00ec014873b096a0d2c0888ad1046614540178075025a000c540812a805300a401a818506ea0ebc0174029806a00ec088834b028200a4034806310aa2b441178233016a025a04ec03500761d8c088834b0a26027442a8ad1045e08cc0588a3f012e175c05ac18107f62f72058c0630372050204ec03b0a2600d43b18111069600a469581b9066228fa01acae5007500be01d834b0ec604445268005013a02dc43980ed116a00d449380b50a2602c40178ae481630014058402f86ea001401d809d06961d8c0888a4d016e21cc07688b5016a144c2a0813309da00d4493802f00ba033402d83fb019613ac2ac8b2d0f26163449c847d090a263449a82f10171032e0028513013a033445a854109da38d205ac00500760d2c3b18111149a02dc4398035124e027407688b500ba03340a080b51a56) (ReplayFast.packedGroup 6 0xb341628023017a0da449b40bd808a0b1412d40a5804626541b7892c811b0b3c730404f82be16f417e831313da07ac154404d893218fc38340478d061a5c653404587fa006c007821b0c361d2c0238995136234bc4b78517093218444d3863f0852013c0228937049e013416f404f862e13c42548d2f12de145c24c82c70c7e14dc4ee404d80360f8c00e837b1369011e023804b80ae0c62023c21b0e96011c6b0804b009a186c6978365124d01361b2892c8097006c30d8365043605143088930808f011c4cb801b0436186c3a58d2f12e218440a289a8808f011c025868f00461a1c333801b001e086c30d874b1a5e27dc4b484cb0a2e152424b82868097006c308804b019e006c17b8d170a6e086c30d874b1746051469c85f48097006c007821b0c361d2c2fa83ef12d20bdc02587d517422312025c53707ba2e8c46240478036011c5ce898f019e2e8446040478cce1a1c3478247131d006e10d861b140a006c27b815f0e321d2c007811d0a1617d41f8882f0fea011a00ec61b1395006e10d861b0e9628145c1815f0bea272c0b485bd00360ddc026804b01fa133400e82cd05960eac30a8d40803b007412787cd1ae214ba026c61b1396006c0af85bd0e32086c502874b0bea2e0c007811d06ee0dec0b4821b0c361d2c027804d0cc21fcc023404f8e96073c00e883b062a06243e6404d8eda028c027804d0fca0fc2026cbe50b21011e08180bd13d9006e026815f0b7616f438c85b30436186c4e586110e962e0c007811d13da062400d87c90fde040c025874b13da062418981d71402008c023808d13620dbc49a408d811a24dc1b68ba1119502361b78c07124d011e3a58047052205ea026c611134e057c38c82ec808f18bc12786d90dba028c22881d10cf221143ee400f8436186c50283050e962e0c026800f0a1a17d407980f702be16f44e581210522049c1f885ad00a2011c0468b25004a098a026c21b0c3603e450240478c36086c090829101ee01341f88827105e1f24367804700363332026c29101ee086c30d81d9011a047c02683ab15d1023605280e115d1013604682d4801f063400789590c360c1410d804d0e9609540798a050cee16b407b82bd099d003e30d830504360134369819b04821d2c39f82551706057c1ff86770b5a16cc00782bd03ae283400c826284ab186c10d804d0e9603cc5c1815f0bea28142de812107e203dc15e8254831b186c10d83050a1209043a5831d064225644d88017126e057c18b87170b7a16ec07989cb140a17d41ba80f702420ad4148818d119606d41a983bc831b03740c684c1109214f43d74321860a066c284873f06420cac17b8d170a6e057c38b8bb68657066c182821b0c3609044b68955001e16b40af81d70b6628142f081d911f10c860cd83050436186c0a2801706330d9449a41458ede1cfc17b86871a2e18fc24c86fd082e152438386e70e5605120cdc305002e18444d383651261049e413882f0f921b3c00d819a824319dc00e8d08823f048408f801b024e0a44296430591560bd617e82ed94020962154c1891a210a8e1628d1c852b187c4028258849325046cf80bf817e0b6412488ad007300e444b40bf817e225414a889717420dc44474295854622a4154873f114a22640e68ab702b102fe15188a905521cfc452861f0e421c7c3938295112e00e445682ed0f4a138c05f8559085e2282176c039073e22b205fc05b0f4a1e8c27185590d42228465280bf189d0a5615188a905521cfc452861f06e20dbc447802301ce1ffa095c12b05290aa61b282a31152225c01c88ad0ede0bb4154853707ba223c5a18be70eb612443d086c504f60962154c2ed112e00e43b788ad054622a43c289d50d0a0aa2176c89700721dbc45682a311520bb43c2866705ea135c24b825905f30b2458d89b7030a0dd42cc87a708fa376217ac2a311521a4c34c82a9914a173401142a3815622b401c845682a3190404740ab85ee1e1c3b580ab02a2105c176867d010a2b0c0d988a111ce12642a9889d19b213bc395871f011e186412f88a482a31dac17b8caf114a0544333868d0d1e19f401184d7092e39343f1415185ee1dac65788a502a2126444e82f9112a2adc01183731742223a0a8c2f70ed632bc0558a5b0e3e1c1c0a889ab0a1e1e944c8859881571dac17b8319195e02ac33e86bb14b61c8c38f866519b21e8c154850f02a2025c4d587ce81570c6436980ab0e3e1d743578305112902ae17b876b063202ac3d087a50d861bac2cc81a5073e223c5d0889481570bdc3b58319195e156424884970a1e228426b868d095202ac32686ed02a201842d7889c82a32f4c0a840ab89161e8c3818801076a264415189ab0afe0bd428d841d015611a218cc53707ba223c176808517462282182c8a90d0e22943478ab700450bb62a482ec85f30e7c455830505f20d9444b80e300461dac285875d0f4a15641b98a15111d0c163ae82f9073e1dd43d184e30d422284181c3ef04390be63ae869e85e31a2422d42ed882e135a174c3e309221f8a173c7c9046d0b8e17b8cae85bf0ad4160870705bb1a2c011421d8e8e087213fc49904fd0b5e2a5829a84e31cfc13842c78932171215bc37300450ace00a800b00260f22152c01711490a8600b88a08407080c011423f94ea08fa14dc29b082e0ec214dccb307ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1f52146c03502e61724144c1c3126d09ee00e844c84cb06c402942379742066201ac0351369089e1f28880810314543af8080806b0dac0298ba10069078e17e81e30625081e18980c503c7345476987c0838f2e84029412586c6014a01ac035136902766cf8172806b291c01a88ad136a005c3a7403592420494475809d038e26d439f81e3006a012c1b5819719a2014a0f1c34b0ec216fc119863710ee04f423a8863141900d6490812511d6027426483fd038e0d2c0028939136a00d44b8851700d2190c09e8a6d084e1cac1f2820710ce09ec59f8052806b248409288eb013a13c42548613023a26d402d895d07de16bc5b585d902d600d40738a9f00a60bfc1a082b6838f26a40e382591369019628b806900c9071e4da81b59c5a067e0738172827b0274264851700d210f44de40638ece050c09e806312e9066607b8052824b26d4092817386d6014a092c173136a04944d981970a6e066420b85491c22039c5a185050b820c6c4b881d7180d06664da81251366065c29b877c82e726a40aac1ed091d04964da874f136a18b44ae8a351922324c3db8299051e096208fc1b500a5044633881e9078a337c6718c9d0332089a080cb6909d1020631e806902e6124c4ce405380a6232a033c48b0501014e24180671166014c00188cd073e21644648081052a2312040c05300ce22cc00188cd073e21644648017111e05e4457862d059a096450083ad07660a3c27a82ff0532062c0cf87d880cf09645bd8053116e22bc24182fd00ce231439f820900060c4c06280fb119a075c0ef875909ce1f343e4866719421a4c34089b7059229147698379076614bc11b8e0b0132125c350821480cf2adc12c405382020c6445a88cb00a6019c68a88b706ee0202080c319116a014c45b803c8103031459587c104b1019e02982fd00ce23144ff8a9c80cf0c6445a88cb0006233416c876f0e7e0b2c12c8067195e27543c288c9148a199c24b82f880cf0c6445a88cb00a6000c46682d900ce2cac12c873f03ae1dbc29b854905360b5429d88c9079e26dc5ca83750609019e465805305ea22ba029c319116a000c46688b30eba232c3b78017111e22dc06281550a021fb402983ff00aa22bc01481110fa21f243f980670102026472f8101131a232465287ad14a5044603481bf05fe0c5418980cd03ae077c0f18125118a21ac08f847e80cf0c6445a8017111e22cc45b80c502aa14043f6805307fe0154457802909920ff4254806906961d1c3f78111030a062c11b8101051a32942c4858b16422e5406683cf0272043404b80671192184c15f8d4282230ecc1d782910512187202ac501002e186c6ae86fb0f9a2d4c3e4883f0fb6015408881c7046e18741d7816d089d071e15d844082230b3464987f1043208da029c319116a055428087ed018a22cc46588b7117604440fc88c91cbe121402986fb19262c0c17340539176121430c8501063222d400b888f0e8e22dc45780291a7210ec69f855b0bb20f443528052822322ec4598319116a005c44781c7118204441328029115d099630c8319116a000c46688cb04b2310c16081e515f5071e45d861902aa140418c88b500062334459875d11961dbc00b8747116e12a469c85af04ca2dac2b1832a82ab0c6445a8003119a22cc3ae88cb0ede005c4478747116e0b6419088af0c36071c45d83fb0a0a055446084a91a7216bc1328b6b02d60cae38c85bd153e0c520e3c319116a232c3b78003119a0b641958017111e145c3b488c107fa13c4254832d0662025c618849b038e2d342bf433191960b643ae83a50d5a1e9424b829b148a104c2bf432d8eba06143b38c93074a1594464432b8eba206a190c319116a000c46688b30eba005c4478747069600a427883210a2e01a4701876700cb3664032809686430c6445a8017111e22cc01484a909e2232c46682d90eba1dbc3a388b7117634e409685af04ca2dac0b585bd0b762a7c01a42c7862e0b1a18cc36511950c1627188c085db05ac2b742eb8636079412d42e58d8208c448542238916088a16fc92506bd04be1778641068e01ac09741d581fe075216dc017115509be00b889c847f08fc13742a5802a0a9216ac6411a250b3e01b8d3485971cfc349841714b50af62a48c20820b338408242a99212005c44a42a58026002c00b887c851716d41324047854a24c2011c0470045055e0ab80228227044c01142819002008a13cc811004509de140842c84eb0a04236426384f2008a12ac8a70045093e13b8022849b131401142478b3e008a0e2c2810389082646a8022840f244c01141d98d22008a0e8c2811875073e1758022833709d4011418d85b6008a03fc28100fd0626342802282f71a0c011416985021a720afc281041105161458022824f19fc01141218d1e008a08fc6950045040e103802281fb0b9401140f786ce008a079cc310849033e3ad85e28097012c4d840c185621b3205ec3651361029602b8934811b05b41a1404f8052335446f4045921200a4469402f8d4e003a00dc6871a2e0f740178537116a059c493400f801e006c264811d0436186c3a58b83009d00760a080c10285006e022861b0436006c12782c5059a029415e82cf049a00743a58b83140a05a4279401b808a006c007811d0436186c3a580bd0bea023436e840503a2210466740bd808a) (ReplayFast.packedGroup 6 0xdfc65780b90d1a04846568c25002a002c00982a5079a0f2428b8c2d0c4a024c3ac844b016e03fe62e821105820efa05cc2f70ed601241bf8caf017202ac023836b04b20b0c02940cf81c20c6c0f681f304f2234a05cc04909220bdc3b5837f195e1abc05c88a30366182438f8723016e084428785790c9a0a0438182b5019e21640f9824b073e0afa067c8e31702092a05cc51700920dfc17b876b195e12442ac82590172033c5be8968819f06d412c40b982e2263a024c2f70092127c2bb807d931601f2049c0e310d101f63b587a50f4e1c7c3728a5a809302143b582f7009204fc3d287a70e5a1d74361807d0126025c05c857b0ece05bc5a38535054902e617b80850171024e3b5804905ee1e943ae8085012602e62cc80b9082e02ce14d80ad974221ea049c76b00920bdc3d287a70d861d7438f87e30af606943b380b3015a32bc52d8053015604843708351047e203c15f407d8d861a84396871f0ed60bdc3f183fd121e021406780ff126224b42cc8b4714b616d43068c210cce1b841d1816f106e025c49380ad16b5012617b80851316024c08a80ff0b3206140dc81a500a602ac3b582f70fc6033c498860d0b6a1d1c491809906ea13b406e839f0552048c09480f900fa24b435085110be2249c1918049043d04564c582f7010a005c05f85130372166405c853705362e8c03b40ff8a92105c61040cf810a1dac17b82e305960af2050c26f124d02163b582f7010a1aec05040858ed619f435d82f7026e19945eb87230e561ce435a839f01fe19f43b586bb026e19942e080850a720ff417b80cf0e06143c14f8097015e0dfc56189ab0c96108c69a8007059e0f74029853702ea046c09d8114826f03fc1bf82f70d7619f406787030a1e1dac14f8097015e05d44d5896b010a04dc3ae834f04f61aec07f83dd00a614dc08a41378cc60bdc33e876b03950456055895100f903fe17b867d0ed603fa067c50f0cfa1dac17b8553093e1abc04b87230e3e1a8a050c67d0f421e9c39583590cc901f617b876b019e04544b280a100f9045617b876b019e126408a867d1586221c38186090c7e19141fe82b5131e237c2da81370a1e0a044b581d1125a0a8428b8822826f1dac06787a713220ed40a480a6822b126417b876b019e01dc09b8115050e05264968517054104de24c82f70ed6033c28784971d121a3402c87030a2e25ac150892c8143125c28782f70ed6033c1ff83f9014201dc7448caf0d1a122c4c786af0dfa1c0c14086250e460ad44d581f311be192c57d843881430bdc3b5867d014203fe35787230e3e072a050c5050a6e0f745a1805280fb0bdc3b580cf0fc61e8438f822900fa0f740e3407d8ed632bc15386ae80ef152420b8e8880b30bdc34684170e0611bc5a3825702e9015e001803511d2079402b848f00a5015e1f187d500621aec59588c3123d00ee001803507c62cac24780530faa0a44018803b123d009e187830d004e0dac43f402786d6009a018c14f05ad009e0138363126d009e02c80310a9611dc005830701ee0dac01387350e5e053c08e8003006a0d5c0d487a50f560f8c35080570592184c1d989b70dba059448f8ed30d6100c618380f706d61c9c39d8027026e03b43978739023a05240d1807d006200cc039800b00ee179c33d8657042a06c401a40778e7605240d1807d001601cc39a872f00ee00d41ab81a9042a1a8435d86bf0142015a02cc36b0752009c07b87350e5e000c01a83570f4a1eac2ce86e90dc61c9c17d873913fe0c4c0eb85e1134d009e18380f706d6247c0138ab7134d009e17d830701ee0dac0d68217123e04dc1ab830f0e5e009c02b8959040e03b42ac814f023a12442878497023626546528b1b01fe3b4c50083130f6623a40eb809900ba098c04b813b00160df43564027860e0dac0d683a9042e247c09b80ed061e1c9c39c80270e6a1ce41ae835b02c21494394817f07ca0f9c02c8ae682ff1c9c39c8b990bcd009e0138031006605fc2f28641069d085e0d68003006906c602b82c90752285c17a41ad86c62af20bfc143027213640bf41a386ba05820c4c7270e72177c1f3808e826f03dc1b58137134e0c1c0bdc1f31656247a09bc1af06d6061449b81ad034606c41b587390e4e06bc0bd818901da017410282630016114c4e7873b0e5e0b944d5864107f61e0c09b84b302b626fc0a4855912de26541f7821684c701f42fc41ad9636012a0c4c36b035e24dc0c2827d01ed05ee4e781af030a0b9c0c4836b02f606b449b826304fb0ecc16088e8835b1cbc39c82310c7617fa0bdc36b0312273c13e87350e720b9c332872f02f608c448582f882f706bc1b589cf04fa1cd439c82e70cca061417c817b035a24da17cc69b01ed06b61e083b28313273c13e87350e720b9c33281ad035e061439782f9006a262c35683050f5a1a040c4804b163637c44984305939e09f40d682f9006a262c0d8872f05ce1ab439a87390cca06bc33384490b3a049c3948e4d134d0be64e7827d0e6a1ce41738665089206bc08e82f9060a1ca403b8936860b0be4635893685f31a040c4867d00ee24c46f8893485cf273c0d786bd0d8e00d41b5830705ce0bd6484815312390b9e4ac8851126d0afe4688ab711c50aee1f78cda81cb25ac42d40d581ca035215bc83500690a562e6804a851b1b54146429187ba)) (q (ReplayFast.packedGroup 6 0x2c31c864518ba199c622400b802a004c00583c705661264382842104ba145c15240af82ce126409f84650cf618fc39482b3002a004c38283c7084210941bf8517015e098c11d82a4822f004c1598121038e1384275851304c605f41528215022d059e174801b0da625bc0b380d485d3199c29b801b05c90b9e0e881cb18590b964b789a70c4a14141ea8cec85c704840e38278828706d40a142b9862e15cc15c87e882cf14dc0b3827e85b325444ca42d793ee269a167c5090a0a2272165c039057f005c49b42bd91d2003c48f423b847608e404b42bb8c8a126418b8a1c830318ec0ea827904da154c0c083f6854304fc15182b703aa0a8215cc20b04c50a961528c20816302c45f6427b93360e441da849f04f61c12153c1b5042a09ba151c1d50e6207440e582a1856617f214fc21704d900b6210802d08510a5e49a801b126d0a4631c84bc851b07b4107419f851a067c49b428d863624dc0f282588183034c060427d829a0d7a0a1c1e304d902de13e80b680bf017c076814285170e3413740c184f2030413740b7816e3082143c0ed01d621ca142c9ab07350a0e105826c829f1a8418181f681df053c077407f829e01fa0a6c14f0299014e1ee805284ff152c029415b82b6014a076c0ed00a505760ae8052835f06bc02940eb81d6014a03cc07900a509f62aa805284f71e1c32340358f5600d213cc7a1006909be3d2803484db1e8c01a42638f4e00d212fc50f0069095e141803484a71b1401a424d874200d211dc399006908e61cb803484530e9401a421f874e00d210ec6c90069085e1c78034842b0e5401a420b8d8600d2103c6bb006907de326803483eb1e7c01a41e3873e00d20f0c7b5006907563ac803483a31dcc01a41cb8ee200d20e3c75b006906d63ae803483671dac01a41b18ea6094a0b0c01702c103ce3ab80f2835b1d143c741a9802e1aaa08ac3b7022906963a982ba825f001409740e381c609b20c7c18f1635068e3a3846a83371d5c0ea40638696018a0cac6230545062e28b827e811318d4044417f8e1e08ea095c347025504b6096881880571904015414785de051a0bbc757082905d628b84a2801b00fc006417181fa0932035c00500d503562e480d480470b740114149869216aa07bc20508fd03ce27e80f903ed038e014892b09920fe2069c497006902665ce88e8811b005c02a80be80e70b6401a407181f603140bb831280ab0274013c0551b3e014c00b88ab12b2023407d8003018a00d40138073123e02644748a0116162c5c16081e51aba23cc0c587e10a5e0a5c038828480e7345403940998eba0e7c1a58407005102366cf819880ab367c02983a90ab202744ac8055014a31ac2ce8035071a03dc4db80c506ea078c3d2875d123d01566cf805301ee256407d8003018a015448f808d00e72cac3e080d3107101561c68035018a03ec00b88ab0ab2367c029831d0eba0e7c60187a50d6e065435086c30dd21bc44e78569012e026407189a700aa01cc4748b0b058207940b6847305320522039c34b005628240b8405592b2005c4558d9f00a625bc02a890d11d201cc0158a0910fd038e30680e3041608744b783cf07da03ca0b8c78310fd05be368814481a705dc15c40218042077c1bb80d30d65058616084f482a30bf402d8ab1129504de166862b03ca0ecc68d84f51616092c65c8187146a04da0a4c631049504fe1f18034826f0a642974121892200d208dc7351669022e18b808a822b266c1da849f0e0d03fe2888571014d03562658bfd1361033e60a899481730dc402940b78a9a014a018c03100a502ce00d896e815b08e42ff40ab85b624da050c19b0cc9024e2b8880c80fb2fac56f40418a0a035200dc041006a0d9403e800305ee345c1ee80530a6e039c00d8a13017d02160fa81e080fb01041b28259006a0a340e1893080ef07a461b405983ca27a2023c509008d012633e843f0b821cfc0a8404781ba2c82020c3650ed60bdc024807d00ee105c165848b168e11bc0208059016605d424886a10c9a1d9c38380ab008e021400b80ce810b182402380a10b6a243c3c38085125a250c12f4085906e0a8203bc0930ed601f4024808505ee308400a800b00260a941e383c900ee1564248850f1d1202b465786af10d21c7c05c8c2d0c4a2df405b40b9893202cc24440b7810a1dac03e80930016005400980ad05ee32bc43483c9079a228c4418c5d12ee30b2056c0850ed601f404980770922143c005801500260f241e683c718420a9402482f70aa602b4059848901721d0c45181b30c9a02dc4348c5d0c121c0c1408211056a0efa05cc0850126012461082a50026005400583c7079201dc287855305ee1dac03e80ad016612246168491088e3a22059c6c304ae1c0a056c08501261d740594077810a024c020829b00ee1d74056407780821dac17b87e3010a024c03e800b002a004c1e483cd078e0f2c61082a500921e8427086c300ee09fc3b38c2d014e186414586eb1af221a2020c07d00921dac17b8040812701f4024876b05ee125c2a4804180821ef4357407d80fa04840f980930cce2a8403ec68d0d0e012404282f710d2125c2a48595008201f2049c1210d1a02143b582f70da61d643f182e9092e32b461280150016004c1e683c9100e02dc225860901fd0126042876b05ee1b4c0248491092e) (ReplayFast.packedGroup 6 0x1040ea81f7036e144c1fc824b04222a0c30341b783aa04fc00d859708de048406983f9105a32ca0d9c03b014a06962e68014807700ec0ac88e8807700540ca8627023a07b40cf80a50036292c01d896e833f0b342db419582b224da0a1c38d028506360e882b683170e34126828283070e341534119842a095c1a38005036a06ac3f4822f147a0cf408d830b054e048408c41818466078c0ff417d843a1d9a0b4c34901ca043453941678692216a0a8c18d039e050612f818a802b00544d34137836a0c1c0f18107067a03c410881a481231cd40e585eb126500860908bdc802b0d94498805506ca24c40e18073003606cc00b88a5002a238c0b98021123206d418381e302860d2c4bf89e504de041c04883db01a6042413e402182e60d94498825900362694164894d076600f44f68021165504ce00b803d07660ddc246401586ca24c412c801b134a0b240e180730366253400a8bf7026e050c1d986a102c2064c6678a35107d04a606982a6824f0784131825f01c9047e350800f03ed04461ba826e820f06d40f1833e81ff071419e40ed8a26097c4be40eb84be26ea06fc5fd05c60fe2028c05112bd029e12d8001000a23a418e81110329022e17981e10779021e0fb81e104d9020610a8257077901ee5d0891e801300246a4840d0f0501be474896f134e190c2df807b010e26543a4806f00d21c0448f84f10102145c075893702a62e840ea89ed04ca21b406683ed1bf204ea040c643014d01be2df88e912de190c04389950e9222ac27e80ab095204ac48f80f9167a22245b583ed07e6180c41781d510160c9c1c0878b044a0c7c037407b91d225bc1088233123e01ec4ca8081011608cc48f8231042201a459e80f101be1d9c0a840df80aa367449b81af069a0502045c233123e08b41188211011601a428b8055126e36741a681a7167a03c40768138811708cc48f82110103060c455407b934e020404580aa8003187c309862d0c56269c2df88e912de037c03d88ab000208441168233123e060c4ca851104021c9425a8453079501ee315896f0c3e269c31688e90c2602044ca84f100d21c0448f874b01be145c30482fd01d624dc0a981d5062a0334073826502a204ec03d886c8103089c04040eb80d21c0448f8517069a06ec0fd85d7003a03c439b857d1a9207f443f40018c26187c4d385bf0c1218ac4b78087132a18b447488ab002e24dc095891f01f213f43a485bf095203844248a231c860fb41f98603104e07543f5832707be0e0459e80010ddd037e315896f0c5a23a430f89a70c2616fc30480df010e265405388ab0e9213dc00b89370256247c0e080f903aa21b41f68b6a814f16fc043899500d21c0448f8055014e070449b81d5069a069c4cc8d9d0afa26ec43180eb020d037e315896f0c5a23a43098211046208cc48f80df00d2015449b834d034e2cf40788b7081db03b4075887e81bf22ac15f86130c5a23a4045c8ab01162f4200fc4f9003d029e2df8231010e26540e081d5043a242a045c2fd0836247a042c01b11d20104016807712dd00b600d8537005a13b428b8511024d00b600d8085087e11242ab849900821724045802d07fa049400d80a6811712642e4801b01160ff409280a7926e02ac0e18265027e0484053408b8036191447485b50c1a022c0f484990582208a045c125126d00b65c4802c810b1b540184041803617244ac8537010a07dc35c81c3126e00c4020896f01162e8c4ca4085803617244ac80130a6e037c0e18937062e0a444b782e50c4a14141ea84bf098e12ac25680850975037e00d8959002614dc09f829112de14141ea80c3132a0b8c0e881cb00820a6a067cb7b123d01f61a4814901c9004e00d86d30016004c06a828902ce126400d8465002632cc32b86d301aa269c0ec800b0e8a199c18b82bb11d207a4067811f00fa22ac28b80a70ab2037c27889951542022a06fc01b134e12644fb8639011600b46bb899480fb006c00981d90da603544d384651966195c0b382bb11d207a4313866700f9033e00d84650026155a057c19f11a5004e005801b0006004c18b89368027004c00580030a4a006c49b80af037604ca057c27f003625bc2828b6c80ff01fc1c5849f036d004e13f853700260b3c5a140138016006c16588ab093209fc33385370036037405782bb019e1c141708012819f142400d88e909320ffc30486390c7e269c0678aa101fe037c0ee8185025213041228d0c815f14dc284827f01ba1264293852b0a52149400d80af05620aac16c851101fe061409180f106be1cbc27240af8a6e006c13f80dd0932004e3f480ff019d002e00d813f02ce002c10580af0a4a062c16d813f0016082c0b380af0a4a062c00d8499126e004c07f80a709da14dc093c995173622aa057c00b0cae119400d8cb2801704fc232800b05c61ccc0e881cb022d002e005827f19a2006c4ca400b815e059c24c813f001605a4382812705e625ac11d825f04c5049e093865b0036199c0be82d702ce126409f8705056a1964093865b03aa17fc136821106ea06043138b0b12610606093801b077e269a0bec13f003605f40c088e882fb059c24c846507fa05f428b802c82fb006c05541698016049c00d80af02ce199c31c864505ae23a200acb7b1231004e3f482390571002e00d80af02ce04fc232816910d2))) (q (q (ReplayFast.packedGroup 6 0x35400541af85aa002a0d3c223001504f609e800a825f04bc00541038206002a0d2c203001504ae095800a832f0824005404d809a002a011c02300150326064800a831b065c005402b8056002a0bcc179001502d605a800a83170bc400540898112002a006c00d0015060e00a87c482c7058c00541818f06002a0bdc433001505de31b800a82eb24ac00541718b7e002a0b4c8330015056631a800a807f00fc005414f890e002a0a6cd7900150526394800a81ef03dc005414382e2002a098c293001504a6123800a811f023c0054127980e002a08bc2350015044e22c800a82232ff4005410d9bc6002a07fc863001503d633d800a81e71a0400540ed83fa002a075c2050015039631f800a81c70f9400540cf802a0f7a059c693001502c62f4800a814f1704005409b85ba002a04cc64100150246343800a810b1cfc00540658c86002a020c00b0ec204ac1a380e2802b1724005c0650016070c00a804081031c5417f830117f60a641564079816625b2033c365123d019612d8015802a17340338065002a01e416180be80cf01e400581c3052e019404080bd002a006c042806711d1022e06788e88103012c002801b00f501e66cf806480cf0b1c525896e80cb049400581c31381002e005825b00c9002e00a800b03aa019403c85cd136207840fb838d053d002e0058065002a019c45582c30249019e0328015001602e416182488017002c032801500f237c404081e9048225bc5128403123e019c4d8408191d200140bd407986ca0192005c00b00f1019e0da81e100cd002e6cf800a80cf062c1a48215036a069c0458067012d01e600a8df100ca01e405c89b080f3019403c81af03c202440da821506920202048c065002a2dfc4ff4081877a25ac170806680f3005403c8df1009501e600a806500d20d3400282ef03c219144fd823f03ae082c5d986fe80cb0054032808100f2024416188968123019404080910482002c04c8d9d0089026600a8ab700f3002c03c8d9f02b10246048806511a502460408015001607b4043c50101ce140a040c17300f324dc032c0550015018e013893680a3095c15380eb0101002e00583650016095c0288063042a0d1c08c808105de26ec12f826301220a9a031c015123e2adc03240518016095c0318079002a01940c188e904ae247c10b82630d42047c15e89b103aa018410e82c504de1fa402881d112de32cc209845d0b32144429b82d9006101e6005801500ca018c47489590ab204844ca809b1362021404c891f042a06d4069825f03d2095c1c681430316021c103814f012e0b5c5128cb312de203c03c8667079e11a204dc62709fa07a416286710b1e01442e9871701e90266313874909fa338c0f480f902ee03cc26a84d10426086c38b84af13ea175412183d31389018e0058257002a018c03280bf123e06ec10a8349077a026c4d880850131026e6f880a681330394093825f0de61662033c10d029208f41848e1c80cb096c005406381320052030c1d50396094c136402d84ae06ec1a48215077a06d40b48277071a0c1c53980ff025204240a6400b8016006c02580150b9a0964005c117002e22ac005802d002a0184264802902f5018600a802d02f60d2c4ca85cd03e6012c09f806112de01a4065803b07fa2232030c3ff186e053c1fc817480bf04fc0d2400b822e005c05f8015005a045c02f8121038e13240148959123e002c09f804b039a247c4ac8017018a2cac01e8ed301360dd41bc852f071a0b4401a83b30d421ac46f6400b8a260484031804b0016019c030820b03ee025c1fd80ec80c71324014891f12b204840e38513039a25641328597006200f40e5811080c306e40f3405f802e018409f804b017e018c01484f10e920d2c058896f00d2017c032848f03ae044a058c4f10c3e06c40c04063975225644ca891f09e212a430f82fd039a2cac0628ed30336026c29782d10266173c33485cb0262030a030c017017e06cc014806301620182032c76700520d2c03240b1805213c44ac874909520d2c0da8d7d0fa625bc1ba80b10515018e014826500be25bc0318625031a012a02fc2650696145c034805f1b320074127887e80c700a427880c50c3e25643a484a907f225bc1ea81b116662e546c280cd062214dc0eb809b00c619a42e581318a461c72031c233069606d42e885b30c0e1a8410e86d90dae018c15a847d04ce166409881f5111506ce4ca891f036e018602581b3001703f428b8499001601820dbc19912b207320d9c96f0c4a0636278814f036209540c681d8834b12640fb803b050902c601485170ab2097c26880f10bae02c4114876682eb08cc48b4117926e006c02581a50083096449b402d822e00540168040822f00b412c88e8821f1a840a140678282144c09081c705c61ccc0e884e503b2045c08780668017002c0ec80d30b2905560da827904de05d410e821f012d00b60168155002903fe0da838d0286078c07f835e80ef082c03b41418396081c17140958e660b8a01dc095028100b6016803b11a6005c448403b805a06cc01d40bf817e22aa0d9c017017e02aa07ac7490c4e2a8464e80f480ef08a4131403b805a225c1468014805b005401d802d008323a400d8294805b00ec13280150366006c49b82c1027e010428b8499005a15fa020c01b03d2189c4b7807707aa) (ReplayFast.packedGroup 6 0x225c28489350e1604a201cc005007a00e4020804b000a02940c7800500021a9c49180db062a27b438c81a318960c6c0f880808097001401c82590039010e00e88d303ca06a2020c005007205cc00e403f862a000430986a70e9a1c5438c82ff17f6068c11582ac807b001401c80e10a120074017cb5f0319007600282be8013000422480c0800b06dc0028009007e0074092400b800225bc15e88e9132a1a8410d800a801f000410d800f0d42002c0178121038e144c04a84e0805f265400d89928047012c00d88e8801b000410d800f0d42098c069812104be008c006896d0016264a006c281093e122c04b800d00163a2405381cb014100361738c2d014e0282005c0010c321d1c1f784fb0b3605fc194826106ea1c5c0ce8262801300140db8009017e00f4005800d04b60d940d988e8801b0e34006400b807a00140db800b0096006c01788e8807b06dc05f812501b627b4033402f801208540974005800206dc1d480050c3600f402086a7005e096c16281e5051e094436e82190146010c20280a90b4e0e14388816d18b5010e004836512dd010612d80bd0002006c0f2861b16f6247c1c481670f3201f201ec005001706dc05f825b101e0492002c0010e8e06dc004800b007a01043538613000a236427d83ef19de010c0544005808213c400080050c261d1c004836500021a9c4b7891f07de33bc05483250be90106000825b0e8e012c00d88e901320bbc002834d0082216c48f8b7f06ea0c4c0eb8bbd04d1010e2fa832511a20d24231403d801606dc01e804306ca23a2021c001001213244a186a7017e010c1b28001001225bc48f834708c5010e000800913da03e406d8cef017225ba005c00b024a010c5d0804f11a1010e002803f824a2e84033400b800200fc30986a70e8e06dc12d800b017e036c18a89ed0e2a1c645fd81a304562e0c18d81f10085002e00480b90002184c3538747059e2e0c45580e10f86002c5ae81ad17f614840b6856b0a8e2084426403f836e096c01f803c8083026403f403f8096006c474809901bd00f60db804b0036049447481b7013200fc0db801b007900fe18b8009025e000413d80f5022900f64558cb1123d00b6042808f08c20532005cc85041900261b2800b024a039c00482eb11d100260028008801722ac0db8125001601ac1c68ba1123e003608c834700a1002e09288ab001626c40358001024a184c353874712b2090412d80fb17422f440408d6c801722ac0db800d00160724474400b800204940db8317093222ac06d800b028e0aec0d587e9037a004c08882ab055e0ac404983fd021a27b448f834717da046c06382de803b001400e4009800206dc0dd8517024a01941a68008803b00b412d400980d217b4004801c802b036409180d10209002e24c8317028e004c088859901a6002c21b400d81ca00f2005c001068e01940a3831705de03d413d83bc800300043b78085002a1d84031817900be002c0738083015e000c039831501660bec0f180608017003404f805f002a018c0bc811d00021dbc04281b1014a002c0418053007e01cc3c28667015e0f041d98161136e040446c400d813e017c00a806302f200043b7808502e2056402080af00aa000c28b808900e602b403d81550972097c4638c31012e003424d80e30855020e031805f002a05e4041409f84b2000201fc1b1007d020e02a80ae80c7000400a8761011a092402f850901c20c1c05a84a709860f3c057820f03ae053a02fc365000101060428761061609d405a8169096e0322006c15f078e045a000c015063a0104055817900be018c07380af004e0034052895911d20004166831507661c6c0c98187192228d4239883f053a0a6436e8ccf0fe2141420484c280c7017c00a804102f202ac08e831d00c6003405280af0002256447482cd033e0ecc0f581db192203140b28e230f921ff440181a10106027c60e40ff8db60b4c5b5405f802a01040bc805f015704940208015000a23a407382ea808302ac00a88ab024a03fc020806a815b1d840b8821d015903fe095806b91d2203c12d40418ec208cc0bb8175008201ac1a383f90e4e26bc0bd80ff1b69040e07181030161037e03f812480f701cc0ea876f0a92034c2cb817d04f100560e18015026201ec06f8259152605ca06fc07302e6065c00d80a5016607543b7808501be242407382c9075a0c541ba82fb00c309bc03080d303a502ce3b7808501662072098c1c3002a01ec00d82f501bf0bf44eb8172803b0074077407b86ca005201fc0a502a602ba006c17103ee00fc09f80df093204c400682a0802b01ec00a407f869a0c5c17781a710b6060403f4015802a022c0cc40e987ae03a4511405f800602ba01ec3170932097404d8706802b070c0bb8015039a049402f811d0332256448f893712de141406f80a500020b2458d8b2b007a04cc0eb837706f2193c33386b11b5e02c206fc0df0e4205c40fb813f03160a8a06fc1d502e207dc09f80de80bf04940e740158386073409283ff0482073c02f80150149073e15482fd17a222aa0e6c125038b000c49b41c3813a07060db806283730f3c05841b79b3e04920d8c1f9036106ce615896e81330264025400b809639b421840098012002a0d8c271001501be2e1800a802b0054037401f802a007a024c049001506260c4800a81ab)) (q (ReplayFast.packedGroup 6 0xc542398719003d000601280050006001c02a816111d200140018007004a26dc16483b302a6015401184f10012247c00681b5002a000400e40098006001c0028055004a26dc16483b3004613c44ac8165003219ac339818501f6031417e8b2b13da008403881df019a005c00985f70fae0044412896f019e006c00580c3001214845d7402382ca0dd416481530046265448f8121038e00841c6803500262f02012c0050006001c02d80250332039c247831512b223a40f5871911e63244649801f0f6d009606282410332039c5d0848f062a256448f82ff0046060c0128a22800304dc0004015827a0052011c029002900860f78000803f08ac000401d800201d400a401b8a2e005200bc0170c9d006600b86210001004e00b86b0802334fc000400f8d520002006c34b0029002e0348014801304ec00a40078c260002002c005003a001c469817301ce312c12c4007800a003400e876f010a090449180030da605cc00584f11746001c29b80730f0a02cc0798ba118420024484400b800a005407382410015003604e801c801727b4022400781ce03143f68ba1007d000e00280a5001a001c0088003010a006c0488055031a002c00788d302be07940898087014e02da007c015001a004c084830b0696041c0008015000a004c014834b001a042400180a5003601540c680110b62249c0348d9d000a00540ad800e8027001400180a50036015448482fd003d002e002800300660292001c0050002005400680a5003a015400581090616004c00181b5004623a430d82c103ca092c108804280270014000801700160c7400e8055001a02ec00380a50e8e000c09f803d00320fec010895911d201e44ca850509520fbc2d786fb008e2daa005c01d00aa0034005808b000a000400180bb014a1d1c120809900260fec0158959123e01e44ca82fd0c3214141f7831303ae077c0f88b530f921f6c426802701fe0f3c28f80d50161002e0028001003a01540068007014a000c09f803d07f60064015800b123d00ae00a8513038e042a00cc1290442050a007c2870271003600280a5001a0334007801b0a0200ba007c005001a0334052801d00aa003c00c80030046312c4744023802a0004014834b002613c4096813700e900660028001001e007402a800d019a02943a38039000600f41fd802112b223a403c89950a0a12a460a83ef0b5e148407f8d4b109d003e00e8055001a03340078019123e0164474400f800a000400a801d00aa00340528023000604fc01e83fb123e003c474402381320054000809b034a03f40948135006e1b44077815d0289003600280a5001a008c00d8055031a00ec484802b11a6079404383828057001400a809100360264014834b005600c42648873005a146402e818103121cac036403b800a06345bd88d3006201245d080b68063001404880f700de21cc0768126803f0014042818d0036367c00f80b68047001400a8001001a02943a38023003a0154001813f006223a430d805707f601e4010899514020fbc38c810f0bdd00c6000801500aa000c09f874700520d2c0158013095213c403a85af07de156403b8b6b0ece03c409c805d10fd008e006801d00aa022c00cc0050002000c0528241013200640df80ed0026256448f807905fa18642828ba1165600c40f8899500e2031425483ef033616a44278b530ada1f6c28f802701aa06e2009c015027e00ec02089ab0026013200cc005000202641208003014a1d1c011807912b2247c43f86190a0a2e8417e801901d62cac0ef8071018a213c5a987db006226541f7802701fe0f3c28f8149016100c600a8265027e144c09081410062165a011c0150a2e01a4011899c80830054000813f0932145c065859502420ff2011c01500ba145c07185b8801b00140528033000a000400b80a5001a0c743a381c10082008c0df8003007a0fec010895900f2265428284a907de16bc5b580c5008f03a4023403d802a04fc04d81510099008e0028001002e0104052800d0072070418e874710fe006401e83fb00060084011895900f2265428284a907de1bec2d78b6b018a011e0b582728087078c1a24021802a144c0104041800a070414b4039802a026407e8129069600ac0ab83c6801b0014052800d0067006c280818d0a6e052a006c033038200e4020891f000a029409f809b023e003424c80e50df900e60e08003000a000400a834f11a6242401c8ba11bfe09945dc400d800a0004052813f0019010611b88d0801b1e5c006403d813603940814039802a001400085130a2e234c4848927125a0bf471d4033800a029404d809901fa04a40e080330442050c0e2813e8067005400081a500ba00cc0b7826a801f003c03c4027802e104419781f114b9005e08e8015802a005c0468027017d007e50181ae802b001400f803d002a1b4c44b803901b624dc3b78a210166021402385370f0a27b40798041121100260da8008808306d400482a4807b001400080150c261d1c44b89230072143400f819101ba10d42a185411136315409180d705da25ea00fc005138100760028936802b001414b8005112e00546cf8005008602640028509126a0074070818d012214dc05b80a702c500560028041112e248c01e88d3052e00043a380dd0a12186c0c88aed0a82007c21a8014808300140ca403d800a) (ReplayFast.packedGroup 2 0x2d8003000e00140a9800b0592000465c83ad076605940738ba100110006002800300160b2402a8153000201cc3b78085000e014c3c28667075a0ecc36c86df02ca003c009400b84b200060028003000e016c0a98025059226dc1d981650002039c5d08cb90013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479497 : (runProg 6 (evenMask 217) (s2479497,get4 s2479497 0) p2479497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h58 h60 h62 h64 h90 h93 h94 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R u1 Z6 1),(R u1 Z6 1)⟩,Z902,Z1819,Z2643⟩,⟨⟨(R u7 Z304 7),Z3924,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,Z2025,Z2784⟩,⟨⟨(R Z514 u3 3),Z4012,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 (R u26 Z1245 26) 57),(R u60 (R u42 Z2235 42) 60),Z2908⟩,⟨⟨(R u71 Z751 71),Z4124,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1571,Z2430,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,Z1865,Z2659⟩,⟨⟨(R u7 Z340 7),Z3952,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),Z2059,Z2806⟩,⟨⟨Z548,Z4049,Z548,Z548⟩,Z1353,(R u37 Z2278 37),(R u121 Z2931 121)⟩,⟨⟨Z780,Z4152,Z780,Z780⟩,(R u93 Z1594 93),Z2472,Z3258⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R u101 Z1895 101),Z2686⟩,⟨⟨(R u65 Z415 65),Z3972,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1193,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2839⟩,⟨⟨Z597,Z4082,Z597,Z597⟩,Z1391,(R u42 Z2342 42),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z183,Z3823,Z183,Z183⟩,Z1005,(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3992,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1217,Z2217,Z2886⟩,⟨⟨Z700,Z4103,Z700,Z700⟩,(R u94 (R u93 Z1528 93) 94),Z2388,(R u121 Z3040 121)⟩,⟨Z871,Z1750,Z2589,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z911 u90 90),Z1831,Z2647⟩,⟨⟨(R u7 Z315 7),Z3932,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u94 Z1119 94),Z2031,Z2791⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,(R u121 Z1276 121),(R u60 (R u42 Z2239 42) 60),(R u57 Z2919 57)⟩,⟨⟨Z764,Z4130,Z764,Z764⟩,(R u93 Z1580 93),Z2439,Z3225⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,Z1869,Z2663⟩,⟨⟨(R u7 Z344 7),Z3956,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u57 (R u42 Z2067 42) 57),Z2813⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4068,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2310 101),(R u121 Z2935 121)⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,Z1606,Z2483,Z3262⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1901 101),(R Z2695 u124 124)⟩,⟨⟨(R u65 Z431 65),Z3976,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1197,Z2170,Z2850⟩,⟨⟨(R u93 Z635 93),Z4089,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1426,Z2358,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2541,Z3319⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z1018,Z1957,Z2754⟩,⟨⟨(R u42 (R u26 Z460 26) 42),(R Z3997 u62 62),(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1223,Z2221,Z2890⟩,⟨⟨(R u7 Z722 7),Z4108,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 (R u93 Z1535 93) 94),Z2401,(R u57 Z3117 57)⟩,⟨Z877,(R Z1760 u106 106),Z2593,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R Z1842 u164 164),Z2651⟩,⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),Z2048,Z2795⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R u26 Z1296 26),Z2254,(R u57 Z2923 57)⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,Z1584,(R (R Z2460 u64 64) u176 176),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,Z950,(R u37 Z1879 37),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z367 71),Z3961,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R u57 Z2080 57),Z2824⟩,⟨⟨Z581,Z4073,Z581,Z581⟩,Z1378,(R u101 Z2317 101),(R u121 Z2939 121)⟩,⟨⟨Z797,(R Z4163 u62 62),Z797,Z797⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2487,Z3294⟩⟩,⟨⟨⟨Z161,Z3754,Z161,Z161⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1908 37),(R u37 Z2703 37)⟩,⟨⟨(R u42 Z444 42),Z3982,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1202,(R Z2193 u171 171),Z2858⟩,⟨⟨Z665,Z4093,Z665,Z665⟩,(R (R Z1443 u90 90) u124 124),Z2370,(R u57 Z3012 57)⟩,⟨(R u65 Z849 65),(R u42 Z1723 42),(R (R Z2562 u58 58) u178 178),Z3323⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3900,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1022,(R u37 (R u7 Z1973 7) 37),Z2766⟩,⟨⟨Z493,Z4003,Z493,Z493⟩,Z1227,(R u60 (R u42 Z2226 42) 60),Z2894⟩,⟨⟨(R u71 Z736 71),Z4113,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1542 94),Z2409,(R u121 Z3142 121)⟩,⟨(R u26 Z881 26),(R Z1787 u3 3),(R Z2616 u179 179),Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3609,Z35,Z35⟩,Z924,Z1847,(R u60 Z2655 60)⟩,⟨⟨Z334,Z3946,Z334,Z334⟩,(R u7 Z1146 7),Z2054,Z2799⟩,⟨⟨Z541,Z4044,Z541,Z541⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R Z2270 u106 106) u124 124),(R u57 Z2927 57)⟩,⟨⟨Z775,Z4147,Z775,Z775⟩,Z1589,Z2465,Z3245⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,(R u37 (R Z1888 u5 5) 37),Z2679⟩,⟨⟨Z386,Z3967,Z386,Z386⟩,Z1184,(R Z2112 u106 106),Z2833⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,Z1387,(R u42 Z2330 42),(R u121 Z2943 121)⟩,⟨Z802,Z1641,(R u57 Z2497 57),Z3304⟩⟩,⟨⟨⟨Z179,Z3813,Z179,Z179⟩,Z1001,(R u37 Z1915 37),(R u101 Z2732 101)⟩,⟨⟨Z451,Z3987,Z451,Z451⟩,Z1210,Z2203,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u94 Z692 94),(R Z4099 u62 62),(R u94 Z692 94),(R u94 Z692 94)⟩,(R u94 (R u93 Z1475 93) 94),Z2382,(R u121 Z3036 121)⟩,⟨Z865,Z1728,Z2577,Z3328⟩⟩,⟨⟨⟨Z288,Z3914,Z288,Z288⟩,(R u93 Z1058 93),(R u101 (R u71 Z1999 71) 101),(R Z2778 u62 62)⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,Z1232,Z2230,Z2902⟩,⟨⟨(R u71 Z745 71),Z4120,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1559,Z2415,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z887,Z1813,Z2627,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3500,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z903,Z1822,Z2644⟩,⟨⟨(R u7 Z305 7),Z3926,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1097 u30 30) u150 150),Z2026,Z2786⟩,⟨⟨(R Z515 u3 3),Z4013,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1250 57),(R u42 Z2236 42),Z2909⟩,⟨⟨Z754,Z4125,Z754,Z754⟩,Z1572,Z2432,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z938 u3 3),Z1866,Z2660⟩,⟨⟨(R u7 Z341 7),Z3953,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),Z2060,Z2807⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4065,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1355,(R u37 Z2284 37),(R u121 Z2932 121)⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,(R u93 Z1595 93),Z2474,Z3259⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z971,(R u101 Z1896 101),Z2689⟩,⟨⟨(R u65 Z421 65),Z3973,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1194,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2841⟩,⟨⟨Z598,Z4083,Z598,Z598⟩,Z1392,Z2344,Z2999⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1677 1) 37),(R u121 Z2523 121),(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,Z1006,(R u101 Z1937 101),(R u101 Z2745 101)⟩,⟨⟨(R u26 Z457 26),Z3993,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1220,Z2218,Z2887⟩,⟨⟨(R u7 Z710 7),Z4104,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 (R u93 Z1529 93) 94),Z2389,(R u121 Z3041 121)⟩,⟨(R u26 Z873 26),Z1751,Z2590,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z912 u90 90),Z1836,Z2648⟩,⟨⟨(R u7 Z316 7),(R Z3936 u62 62),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1125,Z2033,Z2792⟩,⟨⟨Z523,Z4036,Z523,Z523⟩,(R u121 Z1277 121),(R u60 Z2240 60),(R u57 Z2920 57)⟩,⟨⟨Z768,Z4131,Z768,Z768⟩,(R u93 Z1581 93),Z2444,Z3227⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,Z1870,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z363 71),(R Z3958 u62 62),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1171 71),(R u57 (R u42 Z2070 42) 57),Z2815⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2311 101),(R u121 Z2936 121)⟩,⟨⟨Z794,Z4158,Z794,Z794⟩,Z1614,Z2484,Z3263⟩⟩,⟨⟨⟨Z157,Z3750,Z157,Z157⟩,(R (R Z992 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R Z2697 u124 124)⟩,⟨⟨Z436,(R Z3978 u62 62),Z436,Z436⟩,Z1199,Z2175,Z2853⟩,⟨⟨(R u93 Z637 93),Z4090,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1428,Z2359,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2548,Z3320⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,Z1019,Z1958,Z2757⟩,⟨⟨Z467,Z3998,Z467,Z467⟩,Z1224,Z2222,Z2891⟩,⟨⟨(R u7 Z723 7),Z4109,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 (R u93 Z1536 93) 94),Z2404,(R u121 Z3132 121)⟩,⟨(R u26 Z878 26),(R Z1763 u106 106),Z2594,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,Z919,(R Z1843 u164 164),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2049,Z2796⟩,⟨⟨Z535,Z4040,Z535,Z535⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2256,(R u57 Z2924 57)⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,Z1585,(R (R Z2461 u64 64) u176 176),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,Z952,(R u37 Z1880 37),Z2674⟩,⟨⟨(R u71 Z368 71),Z3963,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,(R u121 Z2102 121),Z2829⟩,⟨⟨Z585,Z4074,Z585,Z585⟩,Z1381,(R u101 Z2320 101),(R u121 Z2940 121)⟩,⟨⟨Z799,Z4164,Z799,Z799⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2488,Z3298⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3756,(R Z162 u3 3),(R Z162 u3 3)⟩,Z997,(R u37 Z1910 37),(R u37 Z2708 37)⟩,⟨⟨(R u26 Z446 26),Z3984,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1205,(R Z2194 u171 171),Z2859⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4094,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R (R Z1444 u90 90) u124 124),Z2371,(R u57 Z3013 57)⟩,⟨(R u65 Z853 65),Z1724,(R (R Z2563 u58 58) u178 178),Z3324⟩⟩,⟨⟨⟨Z284,Z3902,Z284,Z284⟩,(R (R Z1049 u5 5) u29 29),(R u37 (R u7 Z1974 7) 37),Z2769⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,Z1228,(R u42 Z2227 42),Z2895⟩,⟨⟨(R u71 Z739 71),Z4116,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1546 94),Z2411,(R u121 Z3143 121)⟩,⟨(R u26 Z882 26),(R Z1788 u3 3),(R Z2618 u179 179),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,Z1854,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z336 7),Z3947,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1148 7),Z2055,Z2801⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2273 u106 106) u124 124),(R u57 Z2928 57)⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,(R u93 Z1590 93),Z2466,Z3247⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,Z964,(R u101 Z1889 101),Z2680⟩,⟨⟨Z387,Z3968,Z387,Z387⟩,Z1187,(R u42 Z2126 42),Z2834⟩,⟨⟨Z594,Z4079,Z594,Z594⟩,Z1388,Z2333,(R u121 Z2944 121)⟩,⟨Z803,(R u94 Z1647 94),(R u57 Z2499 57),Z3305⟩⟩,⟨⟨⟨Z180,Z3816,Z180,Z180⟩,Z1002,(R u101 Z1932 101),(R u101 Z2734 101)⟩,⟨⟨(R u26 Z452 26),Z3988,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1212,Z2207,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u94 Z694 94),(R Z4100 u62 62),(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 (R u93 Z1478 93) 94),Z2383,(R u121 Z3037 121)⟩,⟨(R u26 Z866 26),(R u42 Z1729 42),Z2586,Z3351⟩⟩,⟨⟨⟨Z290,Z3916,Z290,Z290⟩,(R u93 Z1060 93),(R u101 (R u71 Z2000 71) 101),Z2780⟩,⟨⟨Z505,Z4009,Z505,Z505⟩,Z1235,(R u60 Z2231 60),Z2903⟩,⟨⟨(R u71 Z746 71),Z4121,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1560,Z2418,(R u94 Z3188 94)⟩,⟨Z891,Z1814,Z2639,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1825,Z2645⟩,⟨⟨(R u7 Z306 7),Z3928,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1098 u30 30) u150 150),Z2028,Z2788⟩,⟨⟨(R Z519 u3 3),(R Z4015 u62 62),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1251 57),(R u60 (R u42 Z2237 42) 60),Z2910⟩,⟨⟨Z758,(R Z4128 u62 62),Z758,Z758⟩,(R Z1574 u29 29),Z2434,Z3205⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z940 u3 3),Z1867,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z342 7),Z3954,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),Z2061,Z2808⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4066,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1358,(R u101 Z2304 101),(R u121 Z2933 121)⟩,⟨⟨Z788,Z4154,Z788,Z788⟩,Z1597,Z2479,Z3260⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,Z973,(R u101 Z1898 101),Z2692⟩,⟨⟨(R u65 Z422 65),Z3974,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1195,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2843⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4087,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1393,(R u42 Z2347 42),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3317⟩⟩,⟨⟨⟨Z185,Z3825,Z185,Z185⟩,Z1008,(R u101 Z1939 101),Z2748⟩,⟨⟨(R u42 Z458 42),Z3994,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1221,Z2219,Z2888⟩,⟨⟨(R u7 Z713 7),Z4106,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 (R u93 Z1530 93) 94),Z2392,Z3105⟩,⟨(R u26 Z875 26),Z1754,Z2591,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z915 u90 90),(R Z1839 u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3938,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1129,Z2034,Z2793⟩,⟨⟨Z525,Z4037,Z525,Z525⟩,(R u121 (R u93 Z1279 93) 121),(R u60 Z2242 60),(R u57 Z2921 57)⟩,⟨⟨Z769,Z4140,Z769,Z769⟩,(R u93 Z1582 93),(R (R Z2456 u64 64) u176 176),Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,(R u37 Z1873 37),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z365 71),Z3959,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),(R u57 (R u42 Z2074 42) 57),Z2817⟩,⟨⟨Z577,Z4071,Z577,Z577⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2313 101),(R u121 Z2937 121)⟩,⟨⟨Z795,(R Z4160 u62 62),Z795,Z795⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2485,Z3292⟩⟩,⟨⟨⟨Z158,Z3752,Z158,Z158⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1906 37),(R Z2698 u124 124)⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,Z1200,Z2188,Z2855⟩,⟨⟨(R Z647 u69 69),Z4091,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1437,Z2365,(R u57 Z3010 57)⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),Z2557,Z3321⟩⟩,⟨⟨⟨Z190,Z3896,Z190,Z190⟩,Z1020,(R u37 (R u7 Z1962 7) 37),Z2760⟩,⟨⟨Z477,Z4000,Z477,Z477⟩,Z1225,Z2223,Z2892⟩,⟨⟨(R u7 Z725 7),Z4110,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1540 94),Z2406,(R u121 Z3137 121)⟩,⟨(R u26 Z879 26),Z1765,Z2613,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,Z921,(R Z1844 u164 164),Z2653⟩,⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),Z2050,Z2797⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2258,(R u57 Z2925 57)⟩,⟨⟨Z773,(R Z4145 u62 62),Z773,Z773⟩,Z1586,Z2462,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,(R u37 Z1883 37),Z2676⟩,⟨⟨(R u71 Z369 71),Z3965,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R u121 Z2106 121),Z2830⟩,⟨⟨Z586,Z4075,Z586,Z586⟩,Z1384,Z2325,(R u121 Z2941 121)⟩,⟨⟨Z800,(R Z4167 u62 62),Z800,Z800⟩,(R u94 Z1634 94),(R u57 Z2490 57),Z3299⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3810,(R Z163 u3 3),(R Z163 u3 3)⟩,Z999,(R u37 Z1911 37),(R u37 Z2712 37)⟩,⟨⟨(R u42 Z447 42),Z3985,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1206,(R Z2195 u171 171),Z2862⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4095,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R (R Z1446 u90 90) u124 124),Z2375,(R u57 Z3014 57)⟩,⟨Z859,(R u42 Z1726 42),(R (R Z2565 u58 58) u178 178),Z3325⟩⟩,⟨⟨⟨Z285,Z3906,Z285,Z285⟩,Z1053,(R u101 (R u71 Z1988 71) 101),Z2772⟩,⟨⟨Z497,Z4005,Z497,Z497⟩,Z1229,Z2228,Z2900⟩,⟨⟨(R u71 Z740 71),Z4118,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2412,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z883,(R Z1791 u3 3),(R Z2619 u179 179),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,Z928,Z1858,Z2657⟩,⟨⟨(R u7 Z337 7),Z3948,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1149 7),Z2056,Z2804⟩,⟨⟨Z546,Z4046,Z546,Z546⟩,Z1341,(R (R Z2275 u106 106) u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,(R u93 Z1591 93),Z2467,Z3253⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R u101 Z1891 101),Z2683⟩,⟨⟨(R u1 Z389 1),Z3969,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1189,(R u42 Z2135 42),Z2836⟩,⟨⟨Z595,Z4080,Z595,Z595⟩,Z1389,(R u42 Z2336 42),(R u121 Z2945 121)⟩,⟨Z804,Z1657,(R u57 Z2503 57),Z3306⟩⟩,⟨⟨⟨Z181,Z3820,Z181,Z181⟩,Z1003,(R u101 Z1933 101),(R u101 Z2738 101)⟩,⟨⟨(R u42 Z453 42),Z3989,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1213,Z2213,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u94 Z695 94),Z4101,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u94 (R u93 Z1479 93) 94),Z2385,(R u121 Z3038 121)⟩,⟨Z868,(R u42 Z1732 42),Z2587,Z3352⟩⟩,⟨⟨⟨Z291,Z3919,Z291,Z291⟩,(R u93 Z1064 93),Z2011,Z2781⟩,⟨⟨Z509,Z4010,Z509,Z509⟩,(R u57 (R u26 Z1239 26) 57),(R u60 Z2233 60),Z2906⟩,⟨⟨(R u71 Z748 71),Z4122,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1562,Z2420,(R u94 Z3194 94)⟩,⟨Z894,Z1817,Z2641,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,Z1830,Z2646⟩,⟨⟨(R u7 Z314 7),Z3930,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u94 Z1113 94),Z2029,Z2790⟩,⟨⟨Z520,Z4016,Z520,Z520⟩,(R u121 (R u93 Z1274 93) 121),(R u42 Z2238 42),Z2911⟩,⟨⟨Z761,(R Z4129 u62 62),Z761,Z761⟩,(R Z1579 u29 29),Z2435,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z943 u3 3),Z1868,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z343 7),Z3955,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),Z2064,Z2811⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4067,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2307 101),(R u121 Z2934 121)⟩,⟨⟨Z790,(R Z4156 u62 62),Z790,Z790⟩,Z1598,Z2482,Z3261⟩⟩,⟨⟨⟨Z155,Z3745,Z155,Z155⟩,Z982,(R u101 Z1899 101),(R Z2694 u124 124)⟩,⟨⟨(R u65 Z424 65),Z3975,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2847⟩,⟨⟨(R u93 Z628 93),Z4088,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1425,(R Z2353 u62 62),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3318⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,Z1017,(R u101 Z1940 101),Z2753⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3995,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1222,Z2220,Z2889⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 (R u93 Z1534 93) 94),Z2394,(R u57 Z3116 57)⟩,⟨Z876,Z1757,Z2592,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z916 u90 90),(R Z1841 u164 164),Z2650⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),Z2035,Z2794⟩,⟨⟨Z526,Z4038,Z526,Z526⟩,(R u121 (R u93 Z1280 93) 121),(R u60 Z2243 60),(R u57 Z2922 57)⟩,⟨⟨Z770,Z4141,Z770,Z770⟩,(R u93 Z1583 93),(R (R Z2458 u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,Z948,(R u37 Z1874 37),Z2666⟩,⟨⟨(R u71 Z366 71),Z3960,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R u57 Z2076 57),Z2821⟩,⟨⟨Z579,Z4072,Z579,Z579⟩,(R (R Z1366 u28 28) u155 155),(R u101 Z2316 101),(R u121 Z2938 121)⟩,⟨⟨Z796,Z4161,Z796,Z796⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2486,Z3293⟩⟩,⟨⟨⟨Z160,Z3753,Z160,Z160⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1907 37),(R Z2699 u124 124)⟩,⟨⟨(R u26 Z443 26),Z3980,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1201,(R Z2191 u171 171),Z2856⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,(R (R Z1442 u90 90) u124 124),Z2369,(R u57 Z3011 57)⟩,⟨(R u65 Z847 65),Z1712,Z2560,Z3322⟩⟩,⟨⟨⟨Z261,Z3898,Z261,Z261⟩,Z1021,(R u37 (R u7 Z1971 7) 37),Z2765⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4002,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1226,(R u42 Z2225 42),Z2893⟩,⟨⟨(R u71 Z733 71),(R Z4112 u62 62),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1541 94),Z2408,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z880,Z1773,(R Z2615 u179 179),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3608,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,Z1845,Z2654⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3945,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1143 7),Z2051,Z2798⟩,⟨⟨Z540,Z4043,Z540,Z540⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2267,(R u57 Z2926 57)⟩,⟨⟨Z774,Z4146,Z774,Z774⟩,Z1588,Z2463,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,(R u37 Z1885 37),Z2677⟩,⟨⟨(R u71 Z370 71),Z3966,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1183,(R u121 Z2109 121),Z2832⟩,⟨⟨Z591,(R Z4077 u62 62),Z591,Z591⟩,Z1386,Z2329,(R u121 Z2942 121)⟩,⟨Z801,(R u94 Z1636 94),(R u57 Z2493 57),Z3300⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3811,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1000,(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3986,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1209,Z2201,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u94 Z690 94),Z4096,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u94 (R u93 Z1474 93) 94),(R Z2380 u106 106),(R u57 Z3015 57)⟩,⟨Z864,(R u42 Z1727 42),(R (R Z2567 u58 58) u178 178),Z3327⟩⟩,⟨⟨⟨Z287,Z3910,Z287,Z287⟩,(R u93 Z1054 93),(R u101 (R u71 Z1997 71) 101),(R Z2777 u62 62)⟩,⟨⟨Z499,Z4006,Z499,Z499⟩,Z1231,(R u60 Z2229 60),Z2901⟩,⟨⟨(R u71 Z742 71),Z4119,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1558,Z2414,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u26 Z884 26),Z1799,(R Z2620 u179 179),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1861,(R u60 Z2658 60)⟩,⟨⟨(R u7 Z339 7),Z3949,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),Z2057,Z2805⟩,⟨⟨Z547,(R Z4048 u62 62),Z547,Z547⟩,Z1352,Z2276,(R u121 Z2930 121)⟩,⟨⟨Z778,(R Z4151 u62 62),Z778,Z778⟩,(R u93 Z1592 93),Z2469,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u101 Z1892 101),Z2685⟩,⟨⟨(R u1 Z401 1),Z3970,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1191,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2837⟩,⟨⟨Z596,Z4081,Z596,Z596⟩,Z1390,(R u42 Z2340 42),(R u121 Z2977 121)⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3310⟩⟩,⟨⟨⟨Z182,Z3821,Z182,Z182⟩,Z1004,(R u101 Z1934 101),(R u101 Z2740 101)⟩,⟨⟨(R u42 Z455 42),Z3991,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1215,Z2214,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u94 Z698 94),Z4102,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u93 Z1499 93),Z2386,(R u121 Z3039 121)⟩,⟨(R u26 Z869 26),Z1735,Z2588,Z3359⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3920,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),Z2022,Z2783⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,(R u57 (R u26 Z1244 26) 57),(R u42 Z2234 42),Z2907⟩,⟨⟨(R u71 Z749 71),Z4123,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1563,Z2427,(R u94 Z3197 94)⟩,⟨Z897,Z1818,Z2642,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
