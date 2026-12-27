import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2469649 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126456722931776) (lf 286739) (lf 286739)) (lf 2751766533) (lf 1044953874766020804) (lf 17248886993)) (node (lf 1302673) (lf 26941055131685) (lf 14564352197) (lf 17114816731)) (node (lf 100615985504407) (lf 1466531) (lf 140202833862875) (lf 3326231)) (node (lf 4228112407) (lf 11732417495893667069982) (lf 9076870068535266164902) (lf 94568200896536))) (node (node (node (lf 1409392645) (lf 1867983) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 1794255) (lf 679987)) (node (lf 5436088337) (lf 4228259887) (lf 4353854988144777674774) (lf 69826438225983)) (node (lf 88520954929301) (lf 135802505339063) (lf 436900847076114464) (lf 3227975)) (node (lf 35736342749209) (lf 140200551833775) (lf 7315742819) (lf 13087506460))) (node (node (node (lf 22541666164741) (lf 16913301628) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 15906480269) (lf 1728691)) (node (lf 10403094675) (lf 35737416622121) (lf 15101272279) (lf 17249067233)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 15772459235) (lf 3211615)) (node (lf 123705863954589) (lf 141300197695665) (lf 139104127639725) (lf 123156577386536))) (node (node (lf 9887797121270329483268) (lf 6789194545579406164104) (lf 14027432081) (lf 17114783959)) (node (lf 10537345173) (lf 12953460909) (lf 53332555702301) (lf 3350935)) (node (lf 414348759850450956) (lf 12684992669) (lf 61029808365639) (lf 10470088732)) (node (lf 8265006124671624741008) (lf 1876165) (lf 13503584176538449985582) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 1695939) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 1044953874766020744) (lf 1153052362330144944)) (node (lf 1433735) (lf 486415151055323172) (lf 118761350267028) (lf 2072701)) (node (lf 118209782210711) (lf 3355738132) (lf 140202699612375) (lf 3178785)) (node (lf 10805829783) (lf 12953575583) (lf 15638257893) (lf 10201194520))) (node (node (node (lf 13221568645) (lf 17046683727) (lf 13221568645) (lf 13221568645)) (lf 10847144907794660253730) (lf 1925339) (lf 2007267)) (node (lf 14026940557) (lf 7449468967) (lf 9076798002144061571222) (lf 572024230268092478)) (node (lf 101715631349911) (lf 9076653869361651925158) (lf 141302345490593) (lf 3244363)) (node (lf 53328528777241) (lf 35738356162593) (lf 16846282987) (lf 123155772080156))) (node (node (node (lf 92918464454789) (lf 139654889193596) (lf 92918464454789) (lf 92918464454789)) (lf 26940786647049) (lf 647239) (lf 2007269)) (node (lf 7748434236364146507923) (lf 11215841098488869093392) (lf 1777817) (lf 17249050817)) (node (lf 120407060603027) (lf 16845889691) (lf 15772442787) (lf 3178861)) (node (lf 88521223381137) (lf 9445602264933595545776) (lf 16980484301) (lf 139649252048936))) (node (node (lf 112710479126669) (lf 8560118009301034123400) (lf 1712273) (lf 16577650871)) (node (lf 1237015) (lf 11879653521) (lf 12839492372788972978204) (lf 3195149)) (node (lf 103914386186389) (lf 139101174472877) (lf 4353927054535982596166) (lf 12886007872)) (node (lf 11476967587) (lf 13758931077) (lf 16040911023) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 745551) (lf 1153051262549885104)) (node (lf 927837191354318982) (lf 130303739125925) (lf 134154915709076) (lf 1153060609606975724)) (node (lf 1253401) (lf 34638307680279) (lf 9371954918370892693662) (lf 3227943)) (node (lf 12819095707) (lf 140200686117047) (lf 15638257833) (lf 15302066200))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 5436448781) (lf 2023651)) (node (lf 11879587985) (lf 11745452199) (lf 1777753) (lf 9445881521099734106302)) (node (lf 88520954912905) (lf 9076653868811560468630) (lf 1153045214564909216) (lf 3178833)) (node (lf 53328528744465) (lf 4362469408) (lf 68726792478765) (lf 139648446742556))) (node (node (lf 11342520453) (lf 468400752277356552) (lf 1695943) (lf 974935)) (node (lf 1946361877) (lf 11879702701) (lf 14967070931) (lf 3162371)) (node (lf 14698111123) (lf 1126004373065187498) (lf 9003074085041039229092) (lf 3244399)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 139104127590573) (lf 11543371820))) (node (node (lf 918820095555379332) (lf 11611234467) (lf 5839151123) (lf 8389615707)) (node (lf 47832447000599) (lf 450611) (lf 69825498701911) (lf 3260687)) (node (lf 846764701413228684) (lf 1564735) (lf 4353927053985891008550) (lf 14362402902)) (node (lf 15235080355) (lf 179227241070663) (lf 9372022478413690945710) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 14362992726) (lf 1089541) (lf 1089541)) (lf 1026913085091496068) (lf 1695949) (lf 1007699)) (node (lf 2214731785) (lf 8707709976289488486564) (lf 52232641372183) (lf 1139548161054703804)) (node (lf 396334361072549908) (lf 531454995955236886) (lf 53332690051105) (lf 3244351)) (node (lf 14966841503) (lf 12819292319) (lf 15638241449) (lf 92369446043676))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 14027432133) (lf 2056403)) (node (lf 1543675923) (lf 16040452263) (lf 6510288921) (lf 9408965512754617893054)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 1859683) (lf 3178845)) (node (lf 87046200935750735069642768) (lf 106115557171361) (lf 16980484331) (lf 13087604776))) (node (node (lf 11342651529) (lf 101716168335497) (lf 53331750395921) (lf 8523800631)) (node (lf 86321931657363) (lf 106114751766697) (lf 68725987057755) (lf 3252619)) (node (lf 51129505521677) (lf 1126004372394033306) (lf 9003074085041038983332) (lf 3252619)) (node (lf 123708011454617) (lf 1859779) (lf 1957999) (lf 15302230060))) (node (node (lf 647199) (lf 15772016811) (lf 1728659) (lf 16980599019)) (node (lf 10256777031044749778962) (lf 3691405331) (lf 105784551419033653416149022) (lf 3326229)) (node (lf 2214846487) (lf 69823350956079) (lf 9076870068535266394310) (lf 16912539772)) (node (lf 2751766563) (lf 14564253893) (lf 17248936169) (lf 13893107776))))) (node (node (node (node (node (lf 141839281831940) (lf 138551351017536) (lf 141839281831940) (lf 141839281831940)) (lf 3020201989) (lf 972891882010476680) (lf 17248886961)) (node (lf 1433745) (lf 26941055082509) (lf 14564352149) (lf 2089211)) (node (lf 118209782161559) (lf 1466515) (lf 123710025195679) (lf 3195163)) (node (lf 6375596055) (lf 11732696719070564040734) (lf 9076870067985174806694) (lf 100065759117336))) (node (node (node (lf 2483200005) (lf 15435874383) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 1925327) (lf 549504032302579762)) (node (lf 5436219409) (lf 7449485359) (lf 122610110881991) (lf 572024230805094494)) (node (lf 84122774184073) (lf 135802102669463) (lf 436900846807679008) (lf 3342663)) (node (lf 53328528793625) (lf 140200551833759) (lf 16040960235) (lf 10469629980))) (node (node (node (lf 22541666230281) (lf 17047519358) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 1062963875027648652) (lf 9224480056518695862450)) (node (lf 12013707411) (lf 35737416605737) (lf 14564384921) (lf 17249067201)) (node (lf 1270064574955216914) (lf 12819341467) (lf 15369789603) (lf 3277151)) (node (lf 106113677910169) (lf 141300197695649) (lf 16980484325) (lf 15302197288))) (node (node (lf 86321394720901) (lf 8560118009301034123428) (lf 14027432081) (lf 17114783927)) (node (lf 10268876933) (lf 11879686289) (lf 68725987057693) (lf 3178761)) (node (lf 88521223397525) (lf 16980091053) (lf 61029808365607) (lf 11275395112)) (node (lf 1335331) (lf 1613957) (lf 16040943847) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 1044953874766004360) (lf 1071986469257216176)) (node (lf 1433759) (lf 486415151055323148) (lf 134154915823764) (lf 8389607532)) (node (lf 6715326495144419672198) (lf 294932) (lf 140202699579551) (lf 3178789)) (node (lf 12819112095) (lf 17114341567) (lf 15638257893) (lf 13892780056))) (node (node (node (lf 10000375941) (lf 17047347326) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 1053962173398220994) (lf 2007251)) (node (lf 10805715081) (lf 7449600047) (lf 9076770979996205891734) (lf 572022031244836926)) (node (lf 101715094462601) (lf 9076653869361651925142) (lf 141302345441441) (lf 3260747)) (node (lf 35736342732817) (lf 4362584112) (lf 16040943787) (lf 15302098972))) (node (node (lf 9731907717) (lf 216195324652584968) (lf 778319) (lf 2023543)) (node (lf 1220629) (lf 11215908654132681342992) (lf 15101272217) (lf 141304224555201)) (node (lf 14698127515) (lf 12013887643) (lf 8634112179769926238370) (lf 3244397)) (node (lf 106113677893785) (lf 9445602264933595545760) (lf 16980484269) (lf 100067101294636))) (node (node (lf 95118293049477) (lf 8560118009301034107016) (lf 15101206673) (lf 2056315)) (node (lf 30238247673875) (lf 12953460881) (lf 1826911) (lf 3162383)) (node (lf 103914654638229) (lf 139101174472861) (lf 4353927054535982596134) (lf 1597575)) (node (lf 12013838499) (lf 15369543813) (lf 17114718383) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 876623) (lf 1007735)) (node (lf 1187857) (lf 130303739125901) (lf 1761367) (lf 9445872513900345131196)) (node (lf 48930482233367) (lf 279253416822489110) (lf 9371950412022486253726) (lf 3178801)) (node (lf 14966579355) (lf 140200686117039) (lf 15638257833) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 7315628109) (lf 2023635)) (node (lf 14027071633) (lf 12819226795) (lf 6510288983) (lf 9445881521099733975230)) (node (lf 101715631349909) (lf 106115288719529) (lf 1153045214564843680) (lf 3244369)) (node (lf 53330676293657) (lf 106115691421873) (lf 68726792233005) (lf 94569274638376))) (node (node (lf 92919001391241) (lf 101716168335525) (lf 1827023) (lf 974903)) (node (lf 1677893637) (lf 106114751783081) (lf 16846151899) (lf 3187075)) (node (lf 981871590655615122) (lf 1126004373065187482) (lf 8707908163813707907236) (lf 3285391)) (node (lf 123708011454621) (lf 1614019) (lf 130307497500845) (lf 13892943916))) (node (node (lf 918828891648401540) (lf 129204227498147) (lf 1522266157846519826) (lf 8523833451)) (node (lf 47832446984211) (lf 417827) (lf 53332690001951) (lf 3326223)) (node (lf 846763051944411276) (lf 35738356211759) (lf 131407277777063) (lf 15033491552)) (node (lf 15235113123) (lf 15503909063) (lf 16040960233) (lf 139650191573046)))) (node (node (node (node (lf 872488965) (lf 15033172047) (lf 872488965) (lf 872488965)) (lf 1026915284114751620) (lf 1679555) (lf 1007667)) (node (lf 3288473609) (lf 8707709976289488486540) (lf 4353854988144777773126) (lf 1153060609204256956)) (node (lf 396330512580509704) (lf 531458844581478422) (lf 53332555800609) (lf 3277119)) (node (lf 1318945) (lf 17114325175) (lf 1908905) (lf 94568469331996))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 15906513101) (lf 2056371)) (node (lf 5570207763) (lf 16040583343) (lf 15101272279) (lf 17249067261)) (node (lf 7969822190145161576596) (lf 105565532897448) (lf 7181492323) (lf 3195229)) (node (lf 87046201075363972919820304) (lf 106115557105825) (lf 15906726061) (lf 11274936360))) (node (node (lf 6198790635083801870468) (lf 128105521160359) (lf 1513254010252525584) (lf 7986798647)) (node (lf 10268876947) (lf 97318390276241) (lf 53332555816989) (lf 3260675)) (node (lf 144131132739452940) (lf 12953559213) (lf 1892455) (lf 3187075)) (node (lf 123708011454609) (lf 1679557) (lf 69826438324327) (lf 126455380754476))) (node (node (lf 647215) (lf 15771984035) (lf 14698602707) (lf 16980599003)) (node (lf 10256777044239291965458) (lf 1499315) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 4228128799) (lf 69823350956063) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 3020202019) (lf 15637995717) (lf 17248919785) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 10773096719422698307588) (lf 1044949476048404616) (lf 15638077617)) (node (lf 1695889) (lf 59926672416805) (lf 14161584277) (lf 2056427)) (node (lf 100615985488019) (lf 409636) (lf 140202833862871) (lf 3244315)) (node (lf 6375858207) (lf 12953575607) (lf 1908841) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 16912449615) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 1794243) (lf 2023669)) (node (lf 9731940489) (lf 4228243499) (lf 9076798002144061571270) (lf 572024230805094462)) (node (lf 101715094462613) (lf 105015642742935) (lf 436899747296051232) (lf 3162443)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 16846266603) (lf 13892812828))) (node (node (node (lf 1188963496839159812) (lf 138553901154406) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 22542605918217) (lf 1695823) (lf 16980549861)) (node (lf 10403111059) (lf 35737416605713) (lf 1843417) (lf 141304358772929)) (node (lf 10671595675) (lf 12819259547) (lf 15772475619) (lf 3318163)) (node (lf 123705863954585) (lf 141300197630113) (lf 15906676941) (lf 126455112319016))) (node (node (lf 95117487743109) (lf 8560081976655523119240) (lf 1843409) (lf 16577781975)) (node (lf 10537312389) (lf 106114751733905) (lf 68725718491165) (lf 3211529)) (node (lf 88521223397517) (lf 16980091037) (lf 56631493189671) (lf 11543830572)) (node (lf 2617548835) (lf 15369543813) (lf 17114718443) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 647245) (lf 1153052362329948336)) (node (lf 1695903) (lf 97318390292621) (lf 1098997070428668052) (lf 8389607516)) (node (lf 7895918115861830975622) (lf 1499191) (lf 8265145767599913156766) (lf 3195173)) (node (lf 14966595743) (lf 106115691372719) (lf 128108608659625) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 6241787981) (lf 2007219)) (node (lf 11879456905) (lf 11879702695) (lf 9076798002144061472918) (lf 140204578824415)) (node (lf 119307280507017) (lf 9076626847213796245654) (lf 1153045214564909264) (lf 3293515)) (node (lf 53330676293661) (lf 4362584096) (lf 9224444023324234498218) (lf 126454307012636))) (node (node (lf 92919001325701) (lf 468400752277372964) (lf 909391) (lf 1040503)) (node (lf 1677893651) (lf 97318524526761) (lf 1794139) (lf 17248821441)) (node (lf 10671579283) (lf 16845725851) (lf 125909316706469) (lf 3309933)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 15906480301) (lf 105564659515436))) (node (node (lf 112710479093893) (lf 1400875) (lf 1728595) (lf 8523849851)) (node (lf 30238650343447) (lf 7084346957107568115856) (lf 53332690034775) (lf 3211535)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 4353900032388126785574) (lf 1105999)) (node (lf 15235063971) (lf 1630279) (lf 140203773485287) (lf 15302311990)))) (node (node (node (node (lf 1597603) (lf 17047249022) (lf 1597603) (lf 1597603)) (lf 774711505958748292) (lf 876635) (lf 974899)) (node (lf 2214731789) (lf 130303739076749) (lf 52232641470487) (lf 1153060609606975676)) (node (lf 18143619751945) (lf 531458844581576742) (lf 1843297) (lf 3244337)) (node (lf 12819095703) (lf 140200686117023) (lf 1908965) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360931) (lf 6241755149) (lf 2023603)) (node (lf 7674638256168252833928) (lf 16040452267) (lf 53332287348761) (lf 9445881521099197104318)) (node (lf 101715094446217) (lf 106115288719513) (lf 9445746397715736690848) (lf 3195219)) (node (lf 53330676293649) (lf 141300197744817) (lf 1639370194860736556) (lf 100066832859176))) (node (node (lf 10268844169) (lf 92919941079177) (lf 1958095) (lf 8523800679)) (node (lf 1946329093) (lf 11879702697) (lf 14967070875) (lf 3195139)) (node (lf 1286173) (lf 1126004373065121946) (lf 9003056068993060733092) (lf 3309935)) (node (lf 106113677861009) (lf 1630403) (lf 139104127393965) (lf 117659287601196))) (node (node (lf 253969) (lf 15772000427) (lf 1761491) (lf 8523833435)) (node (lf 47832447049751) (lf 417811) (lf 69825498701855) (lf 3178773)) (node (lf 846764701413179532) (lf 35738356211743) (lf 127008828350631) (lf 1867911)) (node (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 17248936173) (lf 13087801408)))) (node (node (node (node (lf 1409359877) (lf 15034081376) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102788) (lf 1794253) (lf 811091)) (node (lf 5435957257) (lf 8707709976289488437388) (lf 4353854988144777773078) (lf 2089087)) (node (lf 396334361072549896) (lf 101717107957927) (lf 436900847076180048) (lf 3350935)) (node (lf 35736342749213) (lf 17114325167) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 15906480325) (lf 1859795)) (node (lf 3422740499) (lf 1450033) (lf 1777879) (lf 141304359002337)) (node (lf 7969822186296669536392) (lf 105565532897432) (lf 6913024035) (lf 3244381)) (node (lf 88521357631641) (lf 141300197728433) (lf 139104127639781) (lf 13892911144))) (node (node (lf 1155085) (lf 101716705222821) (lf 15101206733) (lf 7986667575)) (node (lf 10537312403) (lf 11879686313) (lf 68725718605853) (lf 3285391)) (node (lf 414348759850500116) (lf 12953559197) (lf 61029942616135) (lf 3219847)) (node (lf 7084274890716363292816) (lf 15369609413) (lf 69826438291503) (lf 138550008840236))) (node (node (lf 1216014783430770704) (lf 1053937981860438178) (lf 14430134419) (lf 2072827)) (node (lf 87421443301523) (lf 12282388643) (lf 105785658223678075989245982) (lf 3227927)) (node (lf 6375612447) (lf 69823216672815) (lf 8781695141208057757862) (lf 85772107743256)) (node (lf 3020234789) (lf 14027382921) (lf 17248919761) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 1597519) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 1044953874094915720) (lf 1153052362330144976)) (node (lf 1302663) (lf 216197523944275980) (lf 134154915823812) (lf 2056411)) (node (lf 118209782145171) (lf 409620) (lf 140202833862815) (lf 3277083)) (node (lf 10805829787) (lf 12953575599) (lf 7047274537) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 16913129596) (lf 11074084997) (lf 11074084997)) (lf 10846928735012546469922) (lf 1925315) (lf 2056437)) (node (lf 10805715085) (lf 4228243495) (lf 8191327264458147414166) (lf 572024230804963390)) (node (lf 88520954929289) (lf 7010591510958326464662) (lf 123710025179297) (lf 3195211)) (node (lf 35736342732825) (lf 1581121) (lf 15906726059) (lf 117658213859356))) (node (node (node (lf 1188972292932182020) (lf 139653412798566) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 26940786663433) (lf 663631) (lf 2072821)) (node (lf 14161240211) (lf 35737416572945) (lf 15101272217) (lf 17249050849)) (node (lf 10537361555) (lf 12819194011) (lf 15504007331) (lf 3342687)) (node (lf 123708011454623) (lf 7121298999747529801888) (lf 15906676909) (lf 138549740404776))) (node (node (lf 95118293082253) (lf 8560118005452542083208) (lf 15101206673) (lf 16577781943)) (node (lf 702645114753925252) (lf 12953460905) (lf 12839366271999406604316) (lf 3178765)) (node (lf 86322065875085) (lf 106115557073053) (lf 61029808136231) (lf 12214919222)) (node (lf 11208532131) (lf 15369609413) (lf 17114718439) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 1867971) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 745549) (lf 1153052362061512880)) (node (lf 1695919) (lf 103915460059301) (lf 134154513055892) (lf 8389492828)) (node (lf 7896026205551422750854) (lf 34638307680295) (lf 9371954918371161129118) (lf 3211559)) (node (lf 10671579287) (lf 106115691372703) (lf 1908967) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 15302574166) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 7315529805) (lf 2056439)) (node (lf 14026940553) (lf 12819243183) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (lf 119309428007063) (lf 9076653869361651826838) (lf 1013431976446263456) (lf 3342667)) (node (lf 35736342700049) (lf 35738289045536) (lf 1941613) (lf 138548935098396))) (node (node (lf 10268778629) (lf 468396903785332744) (lf 1712335) (lf 974951)) (node (lf 1946329107) (lf 106114751783085) (lf 6376104027) (lf 1157564759124213952)) (node (lf 14698143899) (lf 855787295240175770) (lf 9003074085041039229124) (lf 3211631)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 139104127590605) (lf 13087637548))) (node (node (lf 112711552966797) (lf 11745468587) (lf 6107619411) (lf 8389615723)) (node (lf 47830836387863) (lf 1466419) (lf 69825498701915) (lf 3244303)) (node (lf 846764701413228692) (lf 1135012671898615964) (lf 4353927054535982366758) (lf 1695879)) (node (lf 11476983971) (lf 179226167328839) (lf 140203773452463) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284316102818) (lf 1486246157188972620) (lf 1007715)) (node (lf 3288473613) (lf 6936768500368374268044) (lf 47834326425623) (lf 1153060609606910140)) (node (lf 144128933447761928) (lf 531458844581576726) (lf 53332690051161) (lf 3309873)) (node (lf 14966579351) (lf 12819292335) (lf 15638241449) (lf 139648178307096))) (node (node (node (lf 1122439) (lf 15302656096) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 7315496973) (lf 2056419)) (node (lf 1204243) (lf 12819226791) (lf 5973401625) (lf 9445881518900173848766)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 1153045214162190496) (lf 3227987)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 15906726117) (lf 105564391079976))) (node (node (lf 11342585993) (lf 97318121824393) (lf 1712209) (lf 8523800663)) (node (lf 10182728842672787832836) (lf 12953460911) (lf 1126021967331868826) (lf 3227907)) (node (lf 51129505521685) (lf 1126003272882405530) (lf 9003074083391570215076) (lf 3342703)) (node (lf 123705863905425) (lf 1728707) (lf 9298226494919463764140) (lf 123156845821996))) (node (node (lf 647185) (lf 11745452195) (lf 1794259) (lf 17114833147)) (node (lf 10256632915856673923090) (lf 3691405347) (lf 69825364451415) (lf 3195157)) (node (lf 1302559) (lf 69823350956087) (lf 131407143297191) (lf 15436144742)) (node (lf 1351717) (lf 14027382981) (lf 16040960209) (lf 12885549120)))) (node (node (node (node (lf 2483101701) (lf 1867855) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1925325) (lf 811059)) (node (lf 3288604689) (lf 3288719399) (lf 4353827965996922093590) (lf 69827243663423)) (node (lf 396334361072533512) (lf 105015777091735) (lf 436900847076180000) (lf 3211591)) (node (lf 53328528793629) (lf 17114325151) (lf 7449976939) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 15436906598) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 13758931085) (lf 1859763)) (node (lf 10134659219) (lf 35737416622125) (lf 14564384921) (lf 141304359002305)) (node (lf 7969822190145161576584) (lf 101717040758936) (lf 15504023779) (lf 3277149)) (node (lf 106113677910173) (lf 106115288670369) (lf 130307900350637) (lf 117659019165736))) (node (node (lf 9887797112474236461060) (lf 128104447385737) (lf 1712333) (lf 17114783975)) (node (lf 86321931657349) (lf 106114751766673) (lf 68725987057741) (lf 3326211)) (node (lf 414348759850500108) (lf 16980123837) (lf 57731273252903) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 13758931077) (lf 13503516619794991923246) (lf 139649520484396))) (node (node (lf 1187975) (lf 1417261) (lf 14698569875) (lf 17114816747)) (node (lf 100615582834835) (lf 12282388627) (lf 123710025195735) (lf 3277079)) (node (lf 4228112411) (lf 69823216672799) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 24741763391493) (lf 15638143175) (lf 17248919729) (lf 15302393920))))))
set_option maxRecDepth 524288 in
private def p2469649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc384c6eb0eb61c22509c5c7041e154a29ac5d90c1112b6229844f0a69129e253863309591c363ae870c942319941f984ac941f00fc09c496f92de01f2378c7530de10d5619f83c6869f0d5431d834e931719344c54a0d85e221da505c6510ca61fa243dc46910f528260fb89e2940f17343064a0586b60f32501c35b14030e2c1e649ff8b1e179c30749fd83360f324fdc33907a127e60fb89a291f70cac194810111f527de2cb855293eb08bc19449838c9a260a4f9c38f071a02424f8c35d0f3927be0fe87c293db0e2c35a49eb83fa268a460c2e5118127a61d083a30121279e081813e8d6f014c05a46b58d6e18bc35a49e588aa113c307455985f60d741a945538ab218a42a949e3926a0c124f0c93510f9277e4d187ea93bb16542a749db8c2a0c1a4ecc66d0d19275e29f89bc93ab0b9c1e749d3926a0c1a4e8c0e9139f13ac25449cd8a7e15042f845ab8b5609f24e5c20704e20a5a4e4c27103e9271e174805704d1253e3128629129d13b623784ed0935271633686a69387019c4e149398c4e18b44998939138707240ba49c18c360c1a4dfc05904d126f632f85e70af126ee31786251373172434848c5866623124dbc4ab095a11ec28749b589c61a32397c72f082d26ce2d1860e9363087c19849af85e20c624d6c475097a122a4d5c4c50911231e196832b056e231a248c68504391226244862b092126a63178328934f016420349a58a7614f443449a385e20c124d0c0ed01d61b624cfc0f10cba0c5a4cec2df059e0242376c6ed00f9266e16183b09333219c247499788b601f4398875b0dd526561198328932706b41d84991887e155a4c7c5890aa12636083832c9317194c3f947298e52105a4c4c1a70759261e08184aa930b0dc419449838c9e211a4c0c103066e0caa4bfc58d0aa1049e093826092fb08ac194497b87ce155a395c73f0dbb105c36e872a92f301bc14e4885838a22124bbc53f0cca0fcc2c5857e90ef196c43b49758c860d6423b818f02a5087617d838506a5085e10b8009043925ce0ea82e506720f3a4b8c07d070625be37887530e3525b60c6896b8162024237ac00301ae1b443ad86f492d30f9c243496788ee123a4b2c53f07c2162c2aa49638c9208441f5855492c313fc4afc47b094925760cd83ac92b70bc418b4959843609924abc477090d25561bb86a685ab0b540484953819621aa4a8c5b70a82153a4a7c2330afd2536071848c9297013c1f1840691cf19dc473494985d60b5c048472588d20242369c6d30e4a105a4a3c10307e612aa4a2c75d0da9250e2c983f492830d4c26a86b8927f19b4345493d87e6238c31e857e8d57064c26a850e8d531aac30986a89277185430d86a6927318b4313806712651a6e2f582d50c1d1a5e34b86270d3524de2ed86a2926b186c3464933924e0244498c14507320d4a493c26f124d24be1f0854e925b037424748998d7e2262453c147114d24ae2a1855092531c9c20b4927872e0d42438c39d10e1249628286610d65248e13883569243038448fc647123b11d4245491b839a04e248cc14b0855237e17d81450732237a1c4c3870711245e27886a6922b061c47cc35306ae062c47c4913859a0242488c3650d29243e1cd832a921b08bc1cb83269217038409c49098c7a122a483c45d0a6d24161b5869489971194265853692070e4c1ca8090920309a40f3826a91ff0e1419548fd84560cb247dc22f012123e6159809091ef082413348f58a7e153a479c64f0ca21f141f987be91e3170c2a848ef887a1a42476c23304cd23ae00e830a91d319dc34848e78bce1ac2472c68306b1238e1f98665095523862bb86b891bf0cac46ec62f06a5236e32483e10aa9236611582fd0659235e115826091ab0e4433186b091a7005c1e983d5080d234632988cf85e20c521c4c3890121231611788c5071a233631a832e919708ac17e832691930abc463c18b012123161c6832691870b4c117826891830b4c04848bf84d609a40f3821a917b11dc24548bb8c8e1a5245cc1d9027122a6324863d0a8622a424648b78cc212a245ac3f30afd1c0e0a186fb0eba1c0a459c2dd05ce1f32458c4c901b604f2457c465081122b631e84869157119429b48a981b6005a453c4790191229635e87fc91471ffc0ec883691430b9c304489f85ce183a44ec19302a5226e03e84170dda1d7439344818c7a12042aa48998cee1a4a44bc3770755225623a84aa80bb017414e489389e2147a448c4750951223e111856a911b171c171829d01521842445c4750949222606d84790915221e18281f704d522160eb80908dc70b9c0e183ce808f01f402386eb0eb61b8a441c65b0ad6187c18c46f380ce0a72370c07d0dc21bca440c4e30a3d21fe0fb830490fb07f4182487b80ce02d243cc1c703b6024243bc223062921d60d983ac90e711ac2994871873e0242437c1ad075921b623f86428db3000c03e86d50eba1bb236bc0030db21b5a435c2f1060d0c26178830890d3000c20b86d70eb21ca2433c0cb060d21962d7868a90c711ac174860e8dbf000c37086de90c301f416486eb0eb61c4a42fc3630d2521761b083470535216e0e881c1012121662c8823304d1109e213801690af03d4279837510ab1274310831690a7136c276851e90a312cc25c878c909f12c4426c3e1090d212e3f484b30fd5) (q (ReplayFast.packedGroup 6 0x287634286c10736198c50e4aef8c5218f42464aed8cae13c43514aeb857208ea574c10708fa238a573c62b0a9d2b96039817495c717643514ae187e626f256fc06702e9060e0bc81830a3d2b7626789c495b70a8c3934ad985820de41d54ad78b1e2b563338547046e15ea569c59f127d2b460fc86d48e9b16d420b874c959f0b1c566c1af07612b2e41b86c110851cae39584e69593111c225851c958f1f4444d4ac5835e1b6a561c5430aad2b060358034957f06841d64abd8352046255dc06f08852ae641380150016004c3dc4ab781a20c1a55ac6450b861a4253dc5c314f52ace2e48a7894f720842e48015001629ea558c4650a652abe2e187d8955b170c3d54aab83660ec2554c9430e512a9e0c0811893630dc44d84aa58d7e1b2c41e48a5914a2012551c3d707b2190a550c4470896148a54fc6c710352a7636486bb10092a6e2e886450d3125164a280fa953305ec0be86a683771c240dd4a97889a112c3514a958f7a002c00a80130e75277622d852287bb0f744ee4a9387ba162c2a74a918cf216f434c4a798ff229e2539c00b14e52a3e0fe87d8951b07f41854a8b86f20dec36d4a8988b61b4c3984a878fce005400580130f412a1615b823c95071fa448bc657122d2a0636d872107e129fe02181b1023d29f63e985c914ef002c53b4a7b80261d4a53cc0150026002c3b04a778026005439b4a7585860eaa539c01500261d62538c4eb0d6529be32f85ed0af1043e0c780c5021d29b61b08067052d29ae3138639091529a640d86d894cf11ac36085368e8f11ac36086108de70d8437944f98cda27141d683ab0d1a05f426784f9013e1b843a34a658e3a1b62484c6291211298e23b850114a5298617d8271040e08ac0fa8631065a0ca408083970122014c16d8260859f0e141ad833514c20f1c167899d0202297a530c2d906720f1a52fc2fb064e0cac317866706a209c411e4a5d84e221ec00a4a5b85c21b341e64a1f8606287c0094a598f0e12dc3ae4a57802e12e43c34a5590a220b425b878e94a71a1c26b4a51907a12cc41a4a4f8c92150432148e585f60e6c4724a0386060c04212484d8c922132500c14b0d0e15624a1c2f305ea1b5a499c687101a0d4a494c2fb07361a0c1a8491586b60b3c16f881491bb18d446e414d8c92155a07ec30308f203f40a680c8902b0e240488145069d204e347868b09ba1394337872890230c041ab480f8c5a1904247457d8afa18c42c0480d82a21092405c62d0c820c04404c3d3091d1cd613782710e6a0242038c02d00e1086614d82970b76171c00a800b0431201e3618a008feb0d8449947cf810e245200bc773002d1ee63bc87ce8f0f1d7c3c347a18ece1ee23b0c7690f411d763b8875c8eb71ddc3ad47598ec21d623a9c7750ea51d163bd87448e771d8c39d47378eca1cda3f1c67b149d1dae228894288571dbc215471d8eda1c721eac03d07a90fd622883f48e6b1dbc39a43f188920fc21f7c44907dd10ae3b5842a802b0054215400b801610aa009c0130855005e40680168f9f204c00b47878f0e005a3dcc7e3002d1e863fa80168ebb202c00b475b9022005a3acc7a1002d1d4e40780168e8b205400b473b8f72005a39bc7cf002d1cd640480168e3b201c00b4425884a005a1eac3d5002d0f5e1eb80168837106c00b43d387a6005a1ecc3d9002d1c0638e87008df31c7437c44178e8a105a001c753000511ce3ac84728e231d6438846fd8eb21bf2390c7590e411bae3ae86ea8e5b1d7449446d58eba1b5237bc75d0e751bbe3ae86f68dd31d74374407d8eb601f2239c73708e51bae39a8472882f1cb420b407d8dd601f236dc6ef00f9000e36d800292730d8449c4a019406280247dc33711f524ce17d893290af197442b4a1585c22852393c44d0e4d25063438940922b023448a48a987b222a249ec66512791b8e19c86e294070b845014559870a15624e3c59b138d293e23b84d6929713244a5494387aa250a493c2fb124d243617d890c91870ccc46145e1889a178222dc44708b5177e22685de89fb112c27e44f9889613e227dc44b09f5273622a89cc94870e6c52149658c9225924b6c45312d9259e323896680b700dc02d410d80720432087c039021d042e01c810a847b00ec11e423b807608ea11fc03b047d143e229850e8a970f642a5451388a6144a286c4530a191446229851087eb0f541fa45f188aa17c22d5c2b50b551aae22986aa92330d9c3b7876b070a288448c4a4d88ce0242525c3910d860f3a524c5050a61291e33283f30af12916078849c934f0fcc4d346f18de201f24a2c003128a1bea501c6c31405290e3318a418d061ae251fc2f505e6080436b496f92de0e0251ec0f106311b5636a8002947724fc3f948c981622322094c32902520cc251cc6370af51c2e083832a8da3000c10286d10eb61c2a470c8e1066128de2328a35898214b2519c2e305a20242518c27106a121ee34283508e9f015443d427384e607d2393c4170bbe1c9c3ae874e945f040446f4a2d8cd204241954a2b8c760caa514c2fb007200ec1934a278c7a18e42d64a2585f6288e1b08a1e94430bec50fc68504ea0d4250ec5e50d61286e31385569433171c2a94a0186ba28545004a178c6a0d4250ac68307160d7416b86c3129205141a783530c6a0c042d586b08e131c2403e41b780fa) (ReplayFast.packedGroup 6 0x8ee32f857d0af218dc2a388d5172e08ea384c5c50b6e2ae20dcc709037127261808547040e272232dc2f10cb6088c18c4c1586c20d4a609c5cd0b762ae2608c14b02e5303e13a85bb0bc616b2529c14b14a52b9e31e8ae695df1924577854e981724bc1f084c915dd2db633e86908087010c5b64bef8c522fba530c00f14c1251e334894682a300340a84be588ea302a5c7c03b007a15f2598caa1171d2c7e32b8be490ab112c598465d8cba2152526c65d163d12b62568a4c97df18f45f7449186661242082c00d0209239e35d88e696070d845814c0d9052226a530c33714c120561ae881494bb0c0452e48c797ba231a4a3c4c3128d23362c688cc97ab19245ea4b7f8b9a2dfa499ca031265202e181880a82a31a1c0a84bcd8b322f32605c647176d2f0e3618bc297b3198c5ec4b798cc22de24c3c669130d263e29f898e91e319144784a938a7e2a4a1eec5c507b929f62e58a7c8f9f02043e74b85898e2f1a4c6c66913192a962e18b849523191454848a5954a2292557c5cb155d29be2a28a6e94ef1f4c53b40fd81b603f25d6c685175901c621f80708ed700f43b543f5807a0fd2604c36102ea05bc03581470e892ffe415800b17fd2dae0f7823c8083010c0208b6a980f09d41ab4c05803a1bd2601c0f1096a2af2600c43702bd2b46183830501aa2b425ffc82b002a004c3a24bc78c66189457c429180ca00cc148844282a305441818011000e10a44998bc706ad2ff631886250aa12fee1c28bf985f60ca25fbc66917752fd62cc854e962316345884bf393e628b40484bf185f608bc1cb832897df121c2458031017e0f625f6c36b0d2d0126024826a97d70f241e582d316f92fa62a3822d0af52f9e1b0814702e52f9627889170c32126a0cac32d032a0ca25f1c66d0d452f86341839b0d612f7e1e883c907262df25eac3eb17a92f7601c803b06592f6e5dd88e497b308bc1d0832897af098c013826892fb0bf44be4bd592c6039431e848e97a711e405f848e97a307ec36b4bbb818a2eea248c2fb070a0d741958329045e08ac5e582d905ca024440a818f092209f25e7c65506f217743524bcd80a208441354bcb86ba2df41e34bc987e6101a5e3c2b304f92f161c283c897870e4c5e0c5eb0d6113d627a86a6820b0bfc4f98091020a0caa5dfc05904d52ef602b826a9777063c08643ff8af60ffc2c14bb981c213242444bb78976122a5dac5010d021aca5d9c13b004a04fa5d8c2fd07a92ebe13180ad04cd29ce33689b4931b0bfc4c648cd8a7e084410483d50afd1e963d28a72864f233419349558c9a25524b5c18712d51606332859307e616025d6c67d0d0e2ae215bc2b3056e07d244cc5d111312eae0fe87b4975313144554245848a0c62277c9430609136e26d84ef0a3d2e9e31c848e974b06141c0432f86720b9416989f3012204041974ba381fe22c25d0c1030cd212fc44a4b9f89c62e7606889d2972f197c5cb4b5d89ba2d725cdc61b0d152e662f288d491cf19dc0cc865f11ce25241c98724967f2cfc2444b978bde0e4c35848ed866e23b25cac1850a452e4e19b8101027d2e460a0818902792e3e15085250a3e028c0c286da971b0dcc36d46918c8e1a425c5c943170d2e2635d865f11cd2e1e0678306970b162429f86450a9d2e0e2e4869896fb073c5be4b818bc615142bd4b7f85ba25e25bec1bf01211c964ff81990e492dee0e589fa93af16244eb4af787e62bda5bcc5050d821aba497c649125d2da65b98b790d1a1a3c33785b316d12de626c84df16a906662f3865f0d5e0664358409d813a02642914b7785e22ada5bac1fb168d2dc60f283048e270dcc1ba86e100fa1c4c5b884d909be1cbc1648b738cde16c43454b7180fa1c4c346868f0cde19c444d85b30591267e178899e96df137c44d41a3834604725b6c1b102390916122811a96672ccc1834b6b85ee1bb232cc3770cb2233a5abc2f116ae0eaa5b4cb5d16a92d9e0708488821f043c0b74b658b3e21a25b1c1cb01c204ea5b0c63309192d7e26c8b5d8ce21a325adc68d0d1610cc5acc4d90e512d5e18a824306092d561d583b1160e0dcc5a9c1b511352d461638b4f836a0ec25a6c0d106152d2e185830501a6250a5a4c10d06612d1e37686db0daa250c0668306968b07dc1854b4387c225942448b4183ee2cfe065830a967b0de41bd889a947f0c2c51f8306967700940178266967306a44404b3788ea213259ac0b901ed2cce065848a966313c42798970965f18f43188986965b0bf433382370661042e25584a5032e02fc0854b2b894e12ac4db8641033228b2594c07d0dce017a592c67316492c9e23a8486964b19d444d4b2381c61234014813c96430f8c4a64b1f81e212d44cf8b1d8c42127258dc1ad0a412c6633d8694962f073c17283d0962b0fac01785529627082c1098426962314fc2bf4b0f8c82122a586c67d156923c62cb88f0961713242464b0986b20d441ae8152960f0dd4582c1a50759000e18c83150006060437f80f895ff0ac457f4b0396021ee4518c30114612c06181814706a52bf632c8afc95ff07bc13e42d585d20b5257ec2f106ee0c5a47fc2fb11fd2bee26386410c5a2be6070848a949b14c429b850714992bde334810311292bd617e82ff07a50bde17b82f90da9281e1718463140d2bce32483e115de1552578c5051115))) (q (ReplayFast.packedGroup 6 0x2d3a4e4c0d3023e007c1854991882a16d24bdc1b50dc125ae1118312912f08346124497892e15b242bc6ef01ad213e0fe881901a60c2a40cc44513c221f45b984d909be2aa2396c595104107fe1c283ca812b16bc04a872d0bf620842e385c30fa6209c0ff89910ff107fe16181fe8e5b208404a82410b5e023c04285c70b861f4c413872d0ff20bb44f2896b05861114360881d0d16175c5b487e68e5b24fc396882a812b272404a472d8d8625ea2ebc45308aa19b4521882a886b02e418c4095812a1ef216dc2c50e250566162889a812b056404a428b86e22042140c371148102563e984230832175c41382db0ff20a2c2d7845308aa24fc345882b0c3619ac35c830506e2290c1d587e70502025216dc5af13a227da145c28b05b627b43fc42db851618cc31285af088a1a3c49f868b16e620ac33886c10cc2198c40e884f10321f9c42b84df16d21cb415f82c50dd90a2e2cb85af13ee27943fc82bd03ff114c22a83ab127e0dc435a882a82b310842118a7a812b02543de8597088a113c22a8159057a0afc162860f127e1a3c3458b73105619c4360881d160e2dba0acc89710560b6c222845308aa1ad43608b6910390256222845308aa1a2c161866d1056290c1d883ab05120a2c34787e7012a05ec1b981ff02b210d45944a1b858607f414449f78b2e0b9c4f249ed8b5e2746361896a9393171c410499192d625ee229845513d903ae17c80eb063125ae49f882a925b0d94496493386ba2c5c1c48bea924706545f88090825325ac1568128863728cc2e6829a86270c6c30a8312815b199c11b8b2d024a0ca202dc0ad00b5244e4e886a6852b194c5ab4135801e002409a836100de0a5452e43a5845a272216dc3710755081e138800f06c2081c1a7814514660d840078009026a081c52e806f04e20d3c0a28219001e272c16d8912840f0a5410383a50692248a103c361001e002409a8271052a2324103492d8cfa22ea491c30104e20d841a8835703220a540078009026a28cc103c2070431217610585d312f520463368916874b0d840b842b78b7e217214ac271001e002409a8361060201bc0338015071221c42a488110d0a06443fa83a5056e0aec14a85ac840f09c40078009026a0d841808207139629b403780150a92204415b81910121086614d85cd043121762e980148c072a0c3f545ff88f224b21c3c3b1075a0c2c18282c71516096606a8942826b0d840a586871406248a034c387069d00b633e869480571f9c01581cf0ece0e2401581d30fce1d9c0df8949039e2df403487cb026a23741a287f30bfe0f2436487f104b205cc49f87ed0b5e059c1f3802d00e517fe3b387e700562df409a81bf129201a41a782770b56073c60f81cb078617fc3438a8704f20cfc2cb87ec8bff1d9c3f388f916020bbc3d08307019605cc235c02d101d0d163418bc284f3183c21d8608826b04d401581630ece1fb40b383e707d60d120b3c649091e165457341358056052c3b387e716fa04d454385c50fd904d62d7868510f616e431a87f1178628ea034c26f069e052c0b28069053500ae01582e1026a0f1c3b3827900de01ac0b3816f068b202c235416780d603740b387a104e20d3a13cc17501c2039406e833f13961e8209ac02b05c21d9c3f3838900ce05c442e814b00d317342dd8a86805700ac30187f2805700ac09a817500d205bc13c87f10d92308461442798d3a00ac1a2898b04f10d1609a816f005605d403487eb00c61d9c405834508d7052c543868518390d161b8814b068e0d244998a86826b00ac17587cb0ece1f9c2ff87f1026a2f7c1e887f30d9a09663f5866d01961f9412c427985d61b3443983cd09d60dc44e241358bfe1fc406587cb0fca180c3f9866d026a1b343f58259860e0c2c5b98258826b17fc3f886030fe600ac17583cd06e209e40b880c102960d1c1a48345026a118c2358a870fd624ce33689170fd21a2c3f685af0a8216b42ec864908ea1a94325864284b32d6c1018942826b0bac05a8135004a1fb43d0833f0a86082412c81f484f3180c01582eb0fe617fc3f8808302ce02a43f682790be316bc49f42798c1a18442c485970be209e413d88108c071d9c3f388068bff1b2434b85c30fd909e613c87a101be0cfa13cc0d9067d00ae2ff82790ece1f9c1c487ed00560f34301893301ba1e8406f802f006227dc19f49338ece16dc2e28a8701ca24ca301c0090c0616dc2e28073150e20560a581708c07150c18087670fce180c0b381450296024413b83510c4e1a1454383e7088618042a746038a860c040048171069e0d4c03981e90c4e2642015c38912920b5c0a2881502e200ac039841f087e110413e83010a8607a450d83528bff09e43b387e707122e9c1e383cb02e20d3c16b85ff0c0600ac039841f087e09f40f485530fd92e9e1c4814512920f1a13cc27902ea01b421f816f0ece1f9c1c48145028e02443d0830104ee0d443138ba684f305d40398c2702de09e4614c14b150d09e63f38767012205d401683890d0a09e44078350984f05140b74c218b721a5a5efc6c317be30840df8948984b01ac14e4c238d4e0aac3514c2187a20f2c1758902983f0e2413c834e983b2c041a8827b0f4120463428810983716dc2a84c1984de0a5a60bc68702960d4a43dc5a710f5018e0e7806302e92e5e10081f90dad) (q (ReplayFast.packedGroup 6 0x20cc33b86bb171206641d082d50e4930d635d869496c72d8c1834bef8afe151c5f74c3387360bec1984c31846608ec5884c2f845e0242616cc250aa922d60b781730312029c0f043bd86ca0d4a083c9831316009c083864b04660ef2083c64d020e20f2211c4231169041e3268107108511f623e8642820f19344c1853f0c96009c4c582330b1a2c4440281b312c608ec08385a995060cc2083c64d0ca220d423a864b130614fc324898b004e08cc588858d12c608ec321857b0b52041c466855517631a1c612423b85fe2ec2013c64d04761f2401386530f6a193c3e2868311a92ff6325864917f930ae25d8c25164d30a60058013002a1d72595c0130016005400b423b96561a0c11d4c278016085211dc23b0c9e20fc11d8b2b0ca61fb446a8026847708ec328864f17922faa612c3eb07ce308621586bf802600541e9423b96561afc11d48d58d86179c46a423b8c9e08ec41f4c1f8026005460ec00b0eb508ee013823b120b194441746bf9656009c30a89050d7e2adc3d746bf804e1afc324861511d21744183887d01a21e6a5f9c3e11549241632486530ca2193c32589050fe22114419853f08ea190c17f82fd17e61ee2482c6bf12092f7e2a1864295c30f9c2e9855284771b0c1f985e70b1e08ea520c3e307a5243e17d890e804f2b845958111004d28d65bc86271481016e3248a40804f1b0423280270a0a28d2013c6510d8220bc26283e108ca16542058401004e24cc1fa402792ca27fc013805a95c32b843e186510f7e11d432987b50c9e1f14595864b0c9214fc5fb4ae197be193c41f8b2b0ca230743148ae1105d26f62c789bc95c3163c5704c1d8ca220bc23a84bd1481303e1f1848897bf194c328864f1656192c3248bdf10721fac607882c97bf192432986510c9e2cac3258bdf10021fec3f08c0f8a7e2ff623a8bf78d062df25efc1b317bd2fce1f580e5091d2f7e328864f17be2fae499883097bf162c29f892f17920ec4161845497970f8c07284889793184c2c5853f10ca24ba5b7c67716dd2ace2dc8ab2974f06cc5418b8896fb0bec3214b6f8d762ad25b4c933107d2d8e065891e969f19244214b2b9656193432884bd10692cae3268651106a11d44268842962f00e401e84aa95cb231c35986b10a162aa62f58090895b1f4c2564a9583020472541c371075929b61508b46936f07dc4db41498292135a530c5e70af529761b88924948318545994a3387a6121a50fc477152928564f78a8f0f6527ce1f5875893d30c0c00b49b78b5e1542499c4750db1006600c8932924700644914129803204a218dc0190635230600c88c0856f006415b421980320862103c019040d04d600c8134933b00645e5432f80320cba248c0190921041600c8104930300645f9472580321c924a7c0191655252600c8b7c91cf006447342d580320b52005c0190015004e00c80129273006450f491580322672481c01914c123ee00c8914802b006400a42cf80320b3a47cc01913e5232600c88c8918f00644f44871803221c2442c019120521e600c8a14900f0064403485b803223ea427c019146520ae00c88c6904f00644db4821803224e240ec0191291206600c88848ff3006443c47f5803223e23f3c0190fe90e2600c83888123006404847d38032216a1efc53f0b8e24ba028c05107be2f223dec06f052e00bc0ba404b80960f7c230840a8f1703941f484888edf164c1f9894e8063121c018848a8e6b030c18087a08e5b15143428c0e8db312f442645d781d223fa22acaaf0b8e1f72229c3e1091110b628f842d0a4511462e58698889f03a4222c2fb0659108e2a3863d097a238c01c8bee80bb01740af442186c61a6220cc66905f626021e0c05911610ef61998bfa8503033406986de84b3079436c410f86e228c204ac32917ee0c9a047c33503960f1a046c2590615006600c878b011a209c22a844f012a1cb4305808f103a0a043e9810f0ff20b9c42787bc850320743c582bd05c22aac3fc410f857a2aaa047c095089e1154396860b0c0e1b343fc82bd098a023a00cc455089e025439686070c16006436684c70ff20af4047c44f08a60ec40cd852e803302344138455089e025439686070c16207400c87e7011e0a043fc82e7077a0f141e087bd021e189431987d30842108c20c84c913c2138c39a848a821f1f4c40e84c90842108c20c844513c2138c3d280e1021e2d8a222c45108a6222a140c7d3103a0af42228b68811f1cb404a844f08aa182c303808d00321f9c15e82e10ff21b3c1d5808f134620840fb8bfc811f114c22a82808033114c22a8019077a20aa042c0ff065900663b78a41104e175c40e84210846114c20c84550d1a138c3d2801905c220aa00cc7bd011e021420c87d305da20641e2801915c92906229845505ce20ae52186ce8edf207441384210846106406589d309c61cd607087a4811b1cb404a844f08aa182c30386c90d8e20743fc82bd011a2aac3c5408d88aa113c04a86070d7620ac36487f90d8e182c520867d103a0af4210808f010a108c20c83b1033606b43d283ab06e20ddc3f382fb06a20234176827d15fe0cdc0f4805904cd023633e82fb06a22c043b7808d010a1cd414680df02e9290640e87f9057a1084211841906ca264c3d24a3b86ee21ba4fbc621060927b6323869893cb028c44d49d1858a) (ReplayFast.packedGroup 6 0x7bc5824b87902e1e9c0d6897713260eb4516c98b14592c8e185825105e60bd46024a1b8f4e20843ea406d8c8e038433e836509461a642d785cb170616e40368371077a0d440a5826d143629da036c365164613c448b8b1f0ce619d41d7819b02de01b40a58014875f11241d7406d86ca05bc0a58a7500d92da6312862f08a12d8e1b2867d077a07bc1a8814b0c4a09ec5c1801496530b141d843af875e10b429182c7151124f601b893c964729d43ea406d8e6e01b453b41ef866207bc1a84b0586620d44158823c95a30eac1d682c3035a1e6a547c7fb09e208cc333844f951e1864227849c953706b41d6837117f12a3e27882330cce245c35183710bb20ca431f857a930b0cdc119866700b2164c476826903ee0af418283ab05de2612543c97713162a0461186da950325dc30d8619060e2b4424e86fb16691bde05e86fb0dfe1bdc3788c230cda19d42744a7d8c4211c41838305040207e437a4a6f8c8e19f40b7869902962aca51aca1107620eb4516c2c7151528460ce81ab0db5262e5cb808c92ef0bd45c3495f86c62a6a07bc37b160902f659a80f7017a0c1a482c449150123f63f3800d000a1d72046c08d0609208616189928517038425182fb040e270c14588210fce18e43428687091e0f4c1f4800a851700e4002803b0ef21d74145833091c3136426f88a78b3e17ba349c67d02aa2b6416181fd10fa0ec41d5830b0c3606940da8371152e0d441368a1b050e10dc0108b288ca316e453e406d80da05d230ac67d0d2517be61187270d45160623b8a5289470bec07f88a68213151c516405b866e040c25f8ba100b222c409e80e3047623f43ad40278946194c2c0864b0212282c013878300b623843da45818c2a08cc2f781090c96160230ac5ef02120e6c02d80270c2a1dfa2f7c1090736009c328878d00b61efc19b81090c9630ec51481010bde23ce029885891c3130c1f980590b26269c537840908722a1c284895e8ed7040c25f8ba116460f5230ac1031876016c4798ba08097130c0254613801600545b4405b8c26016c470861300b6194c01386150a7e1dac30948e1897e009c3c84615897e1e0a309c05b0ca2009c264878c80b7184c4c5865312ee016c3f6864b021218542828103116e129c32086390736238230ac651106619445e4882e8c27241402d898b0ca625dc3f688370212184c30a87ab136a210230ac6150c9611d40708b17060a28d45474977920a18545b149478c8e122a482c05b1209012e08183f3128e2ba42c58977142229bc23d803b047208dc28583d70122012c0054b11839204e202dc05b16212536324894c962319445f98bc91065262e0138791004e19443c6805b88ea016a3b5cbfd02131934421864d004e1e5c32888351316040c3bd864b0b1211f408487c888fb0cdc119876b1621042632685890a7e194441a898b0c2a192c08485c30c8a11f44c7820b187904263268109109111f629f877b0b862a94322867d131e00cc3a28af508f92c46588823b065930f643e87de98770cdc1198326929b0fac4a649ff88d227fa61cc649091530de34085090d7130c63418b0097df0fac109814c97af07540e180909583037c5604b79897e24825b4c0130f0d2cee0e4809095b7002c00980150ea5216616a88588bdf08cc19b89b7012218fc2f7857a94730b8c3a7c1c90e9d28d63418361005128b611b857e93b702444638a2c936f2f74463885a91ef08ac47b49b1949e30924acc05510c524f602a809090c707240a0476b809a0cdc1198327065a17fc59d88c9026d1c960268bb3027a232401782608aef0eac4d8824a820f167c56d402993861f9a013c0270052260c08381998a0a12ec36084650a59009e0cc898b0052009c3258a0b0aee179c39245779416141432584bb111611d42bb8a348e4b1644431457b8b061dac2bd41998e4a009c11980290bce164c3258b8f0af618dc360819890c728e45bc419988ca0664431869b01211c963268651106a009c11980290c9612ec3bd859307e62fbc49e46ad8bda15142c1449190fe0982014c0290c9e20fc0148933020d0526199849100762fea083c64f0ca220c2014c9590292041c01381110c9600a42c885e71861042632486130c2a0c144db868a8053009c30a864b04660e441998327065200e408488c1060e0c1406581f704c2203c0148af48bff18fc119857f17ae08ea0a4c149094719443278b69106105263928653020e009c32589590d5a1fac5cf879d13b6032c3f686490bce164423a853f13ae2f542bd822d0f4230dc2ff848b184a128c3408148986f19fc1818a4e986311d425e83f3148e042c48446ad820e009c4ac864b0466160623a84bd0ede2ba41f985930b022c5c252857f14de1424356863f0a8e2a8c028800a92b3041c013864b141608cc4ed85910bce032c2be857b0c5218f41fcc48b07f2123a392c6530ca2193c08380270c961c9440087fb0fc2200c23a82330cee191c5d385910bce2e045c78ad512b12e9e2c6853f12c630c432147258c9e041c392884515cb1aec586883e8e4b041c32987250fd62e9c3f84725804e041c39284750b22179c5c7864b04662b545c0857b0afa18a431b853f12b220ec0d989db01960eb4245837109461ae24acc6bb15ca1abc17485090c1e182413c80af0b96002c4ac47258b22179c5c786511416)))) (q (q (ReplayFast.packedGroup 6 0xebc06580e101c6036c01a81f1021e04d425984f10222019418f410f8cfa1efc3d3875d035a2a343ea8363021e0eb20f8c67d0c8e0bec334810308ea11145ee8aa303e2257a1fdc3e10b2a10021d7c4c9006a0bec0cf83af07f61efc50dc7c70f761b62507c83314e61e9a1fdc4c905f6067c1fd88fd970e145c3d787a30db10fee26482fb033e0fea032c0e900c90fee25181550b0e132408888fd07f600e45078489040e29021d7c4c9006a0bec0cf83af0f760c8c3df85a9926e1e621d7c03505f613240cf83af0966287c50d85a9105d287e33e836517fa20ba1d7c03505f613240cf806d05f6067c5c383af035a2a8449b43af8b0e0bec0cf8b8709e219f4186811107f629f4543849d06c6249c07483af14bd1c6e027823a833f19a4081813d027602ac4154035822200d43db871b01c2038c06d879f0ec2067c48eca731005067e3fb830d123a067c3fd491d85fa19a423a895f0a861ffa1b6c64706da29ac34c471b806a287c369c80314e6200c33687f709920c34088891d0ff613c4259881115da308c62185db09be136436986dd0e621c6c1c080751532277248ec91d0c921ffa50fc0350ceb1edc3fb84c9061a0444323891d0ff60e1c29ac79f033f12cc278897713161c640c18c23122e2bb41c085db033e136c29a4183896613c430c86730cea2a0424e872909c2060a2d4c5d102490e1e33e836517fa1ffa092c595181500d617d80350f760e1c065812501c2038c06d87990e7606b449b87bf0cd211d42d4895f0f8e273e27189d292bf19f432386428b5307c42d44387806a1eec26483870f3224dc3df8103187a191c4af4937835a13c425983b101ee0eb4291842d10a624da4afc669112a11d41fc4387806a1eec26483230f8e1b641c387be8db319b427884b313b2137c26c8bcf17c603dc2ed889b036a0ec41dec0a30a450e1e23a86d90f850c8e33e83650c8e2d9c34c848b0b7210f450f4035806a032c09280e1063e2b6407b8517060e0c2c3d182f305ea080436a8b510dd90c7e2ad80e101960c34088867d063e0c1c185861b03fa2a1c1b181350f4e038c06d8917021e1d6218fc0cb0cd20c2c0fe812b035a0eb41b88c57060e1f441d882f5145904d60d683ad06160c1c30d82f5152e264c1638b97151504ae33e87ab12be1e6a01ac111026a03a408180ff020204ac18f8323077a00d428b87a709e212cc032ca7d093900d601c82fb0cfa273c2598a1b0f4e205c32383631462249c0d68387154602440fb806507c600d24e7c0e9170e13c4250849d08921864237847115da176c53e898b035a14d62168728877b0ef429a456d904e1f5229ac1550b0e04441fd8827141d0fee16181fd164621f21dec2fb099219f41b283bd06a2052c62d84b316ce191c1ed86990b4e30a209ac58705f613244e7813516d21b3c28b87a30f5e19b434589d9086613641fd87a709e230121fdc51707f615b228bc1ad075a0ec41638a73104a0e1c54582011716262a1fdc6690f5e2254336868b13b216bc28d851709120ec45f183fb057a14d22b6c6690b0e225423a83ed095213ac62e83710662087c2b7856d089a187c182820118be06b44bb84db085a269262fc9330f5531764e283ad035a1eba5b4c1350992161c4e7830d022231745438b6909661e9c40b81ad070e07dc417859515e52da61b1867d124e156c2648b87075e2da462b43af89e20dc41cc8917163e24f43398675075e066c09c4a8794361e6c56887d109e212cc0d6837b150e0b1c1d84c5d8cfa156c3348c5d06c6249c62b8371073224f44ae813898bb1e6c3e881ad0c8e11d41c3848d07c2285209ac55b026a23f617d855b099223f4045882716231894582c6330915209e1b0828a81170d8410382fb0cd2209c198808b03dd209e3348399162200f441348fd8b0e273c47e8a0e939f0b0c0fe899b139e0942507c7dd0fa21f5433689d90d1613c421984d9180923f633488fd0aef0b0c0fe899b0aee273e0cd8a0e91fb1f743e8866d13b21a2c23a843309b2273c602413589920d9462d84b3160a23f42518b6702720f8c1ed817500aa1d7409a8072960b0d9417d867d126219a44138b05007a2c4262dc4c905f624840364c59858e1b6a62bc67d06c607be17d81ee811708f431c86870116143c2544b0586ca2c12588c399072e024449e8b1091fb066c0e4899b0faa19f410388fc930f190411d8986938f2eb43fa48df81be237a486c337121a1dcc11588cb0732271c0484c5583ca29a2629c6d50e1e089a46fc0d9002d1d3e02c8769066e1aa44e285d9100624341b2859b18a6237c16a80910e9e22fc23485c30c15314e02680df189e04dc0de809091c319b44ec8be311c224fa49bc37901462c9449b889a98a302f424e480987ae2022627c053039204da59dc1bd167531365f88090985f28a46178326989714641d64c498b8e213c14e4a8585f61114542832a90bf19f442f4c4785f60d441948c4585622daa582c67d05f62c12621cc230a3e147454c80a1036d31061d583ad058e06e261fc6ab02dd30f653987c698132d6c37e80bc980b2f8c2ed874c96a72dcc5a9899a82db06f40b64bfd8c8a170c34c4bf9840e302251ac97713162b6451a4bf3858629d40fe899b15b20dec1288b63813206e2582cb6316092f262c382c314ea07f44cd824d034a06d4110897083df) (q (ReplayFast.packedGroup 6 0xc34402883d1052211c5e487df0992210c070877b0c920f840ca8035891a11e401a408b861a1f2441e8829108e2f243ef8669020611d425486ab01161ec40d683b1075a019416382c106e21b6c0bb850f0d0e0bec1ac833104de2daa045c103061a1f2441e8829108e2f243ef80e1011510061038a8d0fbd06561f28213158100d610383d6805300a401a8195130a1ff20cac03503290db61fa805906da2e4429a41958ee600a419b84c9032a040c1fa857483e30d8c34a419580b20cdc09e88b101c6243400b40df92ba04fa01ac029066e132406f80350ed2065440181f114e61e7a0f8c76900520cdc26480d907ea1fec2ba81f081b319a406c43af8bb215ea01ac0df0052132401a83af080212cc507440180b2283c2788c5d06f20dec19b840101d2040424e84a10c42112418380cb0282066c0ef8523085a024c4cb4401866e04f406580e301b60c1c62e82ef06e228a419588cb0c4a18cc51943af89922f1c200403580520cdc2648669020604d401a88d900b2062e45880e307a9037e01483370992037c3b4818b032b0ebc3fd84b3151d062e3b48029066e13240ca83f5089e18943198b210aea01643b48337027e22c43b088cb031614d2227c3370ed2113c2bac0ff020214d2227c059066e236409e88b10577038c3b041f1866e13c402c813f039206f461783710e9d065633484c903e21ffa06fc1950576037a1ccc2330cce163446688ec8577132401483370cce0e641d7844f09660aea227c2330cce0cdc54d87a6857713c42648029066e199c1cc83af0466113a0cac4c90052037c19b866707320ebc2ba83370cce0e641d782330c5218b42bd819506520aec47980908aeb08cc333833701c22be448486410af6065419482bb0122014c43143af8466199c19b8103006a263461d88d90e4a0f5206fc647075d036619b813501b2037a29ac0590b360b544a585348a2f016420343af8aea0ebc33483f50052132402c8517080f0f842cc84068aef036c3ae4575875e18cc2648af88adb00dc09e45359202234a200c02900b20cdc1cc84c901c225645c88c4c875f00a419b839909920ebc20083f5087a145e41f881f0f5624dc417443d80b20cdc2cc88f70812101c1f288d315ea03fc09f80b31055100602c833702062364081847511621daa0f8c33700b2040c09f8399080223245e688b103e1100619b8059020604fc19583270c82261c11784a912da2f321d7c029066e0e6426482fb17e219f41b28931012203844ac40df866e040c09a803511b2037c1ea4399807200ec222436d81fe036409e432388da126a01ac103129d00a601a8029107213245a18836815b0384535836517fa20da01ac035005202b43db416d81c2172c1b640ad900202b43cf891d0fee1324186811115ee1fec0b687cd0ffe060e1b1867d17f905b625984f100ca21f40c187190c4224ec61183810257060424e40ad9002199c3fb84c90222055405688030cda2bdc3fd84f10966310c26c84df104e200c33687cd16e617ba056c0e105f6199c3b486470cfa0d945b38a6f0d3224c434a848b039210f4048847714f208e42fd8b80806b04ac01487c5006a038407180db0f321cec0d682fd150602b2095c035005204ac17d851701c2038c06d87af07321d644ec80ad06e2312c62e412b864600d401484c901c20e6409584b3075e06b40b643af81b6038c07082fb0eb202b41b8828b15a104ae09587a68733208c51a87ac864700d401484c9092619a408180e101c6036c44a8475130e0f544af854702561eb201ac03500520e643df84f1064623843e34323806a0e643df84b309e21eec264830d0222191c1918799035a148c07b83ad0762028c1bc86f109161bfc2368c50873300d42648475091619243e140bd8dfe02f201ac029006a06b42648517025612cc0b6caa1146904ae0d683ad06e201b40958817146904ae33382fb02060cc444a84750aea257a036c823146900d617d802909920c34088803509e212cc03687ad0f46199c1d7812b02da1eba145c647021f0d8c33e845080db00d401484c900da044418683990cce0bec08783610cce124c145410f896613c4186811101ee043c1d7c57710fa03a458e410f896613c43ee87d10cda24fc0878be2873312cc2788823108a05b6336893f17c603dc087ca7d0b3e302424e406d89660bec249806c806b00a426480350f5a2bdc3d340358052132401a810f1062205c4198667127e276407b8ad909b210cc5a9856c821f13243348103021e0fcc44a4129828a05b2087c10310462114045893f13b203dc56c87db09b210cc5a940359242287a014c0350ffa00a43e085871036044451a87a917e6237c10387d680531f042c3881b022228d43d48bf30fae043c014883a821f0d8417d8773127e16bc4e187e70c5e1a143438b2b00de05cc0ba834d069204a414d402986c21dcc33e802880cb25dc4c5403580ca1edc08780350ff61fdc186811101c214d201ac10f00ca00d426481030cd21da42ad82fb088a2a141958011001208d41cc8091127a04fc0e4879f019607c44e78802863f10b4429889a826b19a4081894f033e1c6c09e410f80ca1b4c33a8065875e038401a84c900ca043c50788fd1435043e07082fb0cd2040c23a832b09520dc42758c5c80cb0ebc06d80e301c2032c01a81f1021e01943dd85a880cb) (ReplayFast.packedGroup 6 0x42633381088e130bec39a47078b96304a37fc5c30e111bde02982608da70bd418341ab83560ec227ccafd075a21ac36989a285470a8c27c46e78cce0ca2349c6930d4d1b660d08ac48c5318a434280128da705e4079469395b20eb40be8c408cb3166c16a8659045e098a32cc59b05aa2ef4048460387ea15d22c5c053028115d62cd88ae8ac70dbc1a8453581820d6223fc667132903260a388b517ce0324037863908fe18a2288c1e7002d11ce1098c48875f1a1c0a58a0306a50b8e153856a850719f4488415996e6056212cc09d023906564a184730c4505de0fe874c82db1f9c17186f282bb15042a8408b8136007c5a340298116201401487f3107a0574424819502da138c26f84d90f620bc44148307160e268c079837308a20d843ef416d832a20f40bb88430c920ebc0b687c882ef0bc44148307160e268c346868f01e619bc338837302ee1f7c1b08258832b2d3c421816d0f920bc441e8829075e0c1c14180cb09c6137c26c87b1160e268c079837106e611443ef8195092b18e434386850ae911465838b7302b22d521d7c77b0962294423a894d0b320f84454848d0aaa036c1048744850720a44e98b0713461a34347866b0cde19c40bb87df01e60dc41b9819504b31ec40d6897700c20ec20cac20716021d14026819481e7008c4ad80b901e505de14285b316a905b60bb816d108505de41e811109b2137c27182f1060e2d445ab8b0713460dcc0fc8201181a1bd433780bb0c461684345416d907a0bc441489d316a22d5c58389a306e61a3c0fb81f904021b6c2d786d701720c64111898f108d057e07188a882bb022c40280290fe6057c3d8816d0cfa0dcc1ba883d0c8e0bc4414830712ee03544d180f502ba1f7a0b6c86f1079057e045864701c219f41b286990b9216e45ff80bd02ee052c3f184bf037a144207ac1fb0a6903ce1d583ad119e027c14f8258815b0ec40328c588117022c056883b0ffa00a43f5816d01e603d441c82f10cda0ddc4ad89c501d20a0c41684950c4614e40af86250c662cca141c47511c503d640d866d06ee03d44ad89c5179e125427c415f86ee1964352821f075d03d617883770c4619642b186a4815b022c3fe80290fd603cc05687a905e20ddc4d1895b0cb20eac1d683070172079414f819d013e035453440f385e20ddc25f882d12b6196407980f5060e0eac1d689a300460a7c04f8c54811700a404587e112a613242c5415d86c6114205ec6471179022e05e8029011600a405e815f02ba1fc423a86f682bf12fc045c11101161f943f887e90cda276427886d909be136457688a7127d02f605e815d8222022e1bb82f1060e196457e886f134602e404540bd82da00a408884c902ba057c42580bd06f60de41b283630f3a1f2c0d682830863038c60742838ece1f941d882c50db602343f681f711e20f84454415f92421e740d684750fca191c1d683b106f60de41b187cb058a1b6c2458031011a1fb406d87a103ee1a4a0aec0290cfa2ff43f640618a4a2cc4051808d0de201f438386e7028605740af80d508620a0c03040bd81ee1fa427887e50c061aa41d586190546036424e86f101791a4e2a188f08b53113422586a882ef0d940bb42cd859a306229ac6d513a21bb2248c94303f60c120b6c16d0a690db6489895a82db05b42d4836d123a1e7a1b6c16d00521edc3f084c905e20db4349867d0c8e11dc248436d86c60db2349c953128d16a60b684c901c2162e24483e10ffd1246559869888b3081c1b086410c7211dc23c83d706a21e2c13a800a83230d440c883568043008437a444f8a8e0c044af43bd8bbe1c9c3ab84590dc105b626480290da605b41de849102221f943f886ff0fd2212c5a88a7308da13c42d4416d8da600a426486930f6a1efc1bb84f10966255430c865909361aa410f83ed0ace17643e2857d0b16113c0b6886f0f311a4e264869306ee1c6c392886f0f551c96264869306ee29d438d816d0fb11a4e32380290fca28d43ce836515f205b432086930f951c6e01484910fca28d43ce836501c215ea369c02909921b4c38d87b50f8e19b41bb89d91896255238dc47509221bfe3f886f794e61e740708c390fd91b4e01484c912421b4c3da8a3b0f311b4e01484c9124212443f28a350f391a7e1f28552832306440a94675860621b2314c303028e301c00945fb834a25ea1dec7b50f7e1f1c27883bc8b53276426f849d01ee1bda2bdc64717fa2a4431c867b0aeb309424745358ffa00a43f587c109230ddc5ab444f942a268a1dec66d12a90db643e87cc82ef052c0b7413583ce2baa06cc09f077900d6311869f0ad500a60148035066e201441e80d90f6206b409a866704660ec415e83ad06e230ec4be832901fe1d14177804d092104d60148805099200d406c87b1107a06b419b8059026a0fd41d882bd02ee032c06d80e306161d140fb88d682ef016419b81411722077c059859b081104d602c83370cd2040c5d0813511b2062a06cc029100a132401a898501c20cdc3bd80d906d9022e01181e50de900d601a802909922d0c42140358052201441e87c9105213240458a51106a05dc027844f00520c34402883d1052211c5e487df0992210c070877b0c920f8401a41778052201441e882902ee113e3d881ad07620eb40328b5105822cc439986db09c213cc4ee41778052))) (q (ReplayFast.packedGroup 6 0x1cfc072876094c309ec1a84a4d8b22282e32f8a6093cb1a8c35482a11649255607280dd0ec11f465b98b5a8e7f037406446f1836612e428f818515421494347868d085e19bc44d456d836612e42718aab05422d74347868d16721494550842f0cde06144f244e982aa06cc25c86470d1219343e8867d06ca1a6432884cd08ee052c52984eb0a3e10b4274873f0dba19cc4aa86a70f960dc417d83528a9700e42b645298d7214a4358450b89721e4a269c18902190a8e28684d30852152a0f5c66d004e1a941d588750545079e0f381eb065112b60eb8bd7005111be0bd8a9480af015c23787cb0fca1a7446b86c10fd511be02b84ad0d3a1b0423744ad88ea015c25687d10d821f5c0d984b9076221d4378871301d2036427584bd116d12b602b869d0d82293425884b90b36268c4358acb03ee032c5794057895a015c3ee87f1107606cc41282f107620c1c15f80cd14e203d44d14057895a1a7402b87e50f96235c3f54057895a1a7402b846f8222295423787d10faa1f5c07881b30de111be329811114aa29c452e850b141611ba538c375157d282e0d98aa115a111be41680f108dd142e0d78b2880af12b43308a0b096212e402b8113875a044c3a740578b3611d43308b1706e21a0c35886b30bca17ac284850b01222cac02b846307b6102a505ca4d14161f5a526ca4d14ba21d41d6881b15361b62526ca5d06ea29340d781b310361a6a526c3b1058a29345508712949b206c5514a0b8fa221d455583710e2603643418a7083e700440f9889d06b112b625688250fba1fc417881991066282c0d081af060e034c4cf89a306e62dd2524c0a70fe9282e41984b701e220941d8811d02320eb415f801d06ea2932256ca49141612b43e887cb0faa0bc407884b7060e034c4cf831913460dcc1ba81e5168e06bc37844ad874e044419e8a0b0d3a2bac3b387e50fd21fb42cb8af1034e12b43ce4a9b9536080c5a54af1896e0ec41d682bd058a0afc4b88181030a047424e803f0c42221a575ca0b0a2a1a7457581a1035e2bc407884b714ba11ba578c81714ba1a6a575ca0b0a2a1a7457580f1096e0ec416282bf075a0dd4237c46f0892112c2504aeb902e2a8e1d882c5057e0eb41ba869a8de304741d883ad01360dcc1ba886088df1bc4370874309f61a34345893d08de133c24e44fb8c3219c427d849c94bb0dcc15f83aa949329740cd8a4894bb29741d648d7897206cc1d882c5057e21d45b989710366061450f842d0a3e2a8c06980cd09b2235a4e3c6630d06271c4724a5d8d062972568c1b307620b143898874959b0834035889716fe30442dd800a81930d8418180c8958b190423b8a4082bb16fc0ae4535860614d2385c2ff0e15292625d8a48895b166c23284c509592b062cd820f07c22862498cc2512612aee1048262955303a43a74aa78e5219c45ad4a9b92862a6a551c3051696186c39484d90d192a6e18380cd13091a6e4d181fb0d352a4625d8af08d37268c1018b46895b1a6c2564a8f83ee05b2543c2b70aad029e0b980a702dd2a16148816c91631344289432b865622c41a04a81812221c45e049dd8cc6231c4ee487383a221ca53ec057080929be0fb81fd14321f6a534c7770fce1f6a52fc6db123a2182528c39b0651293e07488b0949b026c16180468e0f0d4c0a2835104de024460b8707109e118c14889788a97152c3214a418856004c4534a3b83662a82519c19309aa1432516c5e70d71287e0bd8aa69437305c0054a0f902e226a4eec6c10d661ac42838aa893a32dcc0ac8acd1135227626a889c924b1f4c002803d0eba1414492852b094d271e2d586b0938716cc34749b7952e19b441249af95161b6459449a78d8e00b24cbc09b10c126560b9816f00de019c4e3498d97ce01bc314498b840e1d6a4c3c2030615261624886d6912700340028786896b12d4449497b89e229324b6c031090e0f6c610495f8fb6081c314875a863f176c18f48fd87b6117c47e495d889e257c18183d4820f24fc4ec8433099e041a4adc553099a30924acc4d91279253e49f89d916e6251e219872a927b16cc2d8872e926f1a1452749318b8a153a491c6870c8524862cf853b0ad124765a58b97019a28fa489c0e502e9243e06e80e5002d24362458487006203741e948fd8b9a2aea47bc541183523ce1f0859902bf236c0af8af2884319f421048f18b360b544804235846a0c9a476c6c71569238e1f588e283570b1c0d548e381c61222470c03307a5235e0fd8868919f11dc612848901c60f5c3b58014817b032c05e48cb85f60d845128c170c25232606e80e50f0d22d6272868c9163199c1198330915f051c3ad48a7801600545514403927a100a07ac20301e9056615f8158834712d40d148998c92226223ec66708f921b617d886c90c7198c431484b8b26212a3b5c6490ed51d5e322875680c30a84030431f95420c7a1b6c02706d90ef622683bc834703bc0d148998cce2e9a23ec58d08f921b65ee892288e700142394863866e26da2ffc6350bfd21763248c2a9097130c4d3405b8cd2016a028c59300a1209e01389ae902b0d9440a44a381ba128a3dfc4c9164118a61b086288f1719dc61a44818c9212023b9c66317ed0f7e2c483de8ed7150c42e475786d222623a7c02712b51cd63308c368e4b198c619471b8cc6243a356c65f0d59) (q (ReplayFast.packedGroup 6 0x186c34585af12bd05a6251839b0cc607dc15181fd0f8a05a441f42a38fb60ebc5bf4169866e165c4be8bd50eb5016e3d6899310de0a840d682db0452016c3e2806505862cc43ed84e3108a191c1b1878a80b71a0c3f782fb06e2198c28a802710c6016c19b8093010220c438d897d10aa03a4440849d108a11b432386bb156a0a8c359408b85b608a43f780271046032c183830b0c4207dc28d8793011620c407087ad132606b443782bd0542038c06d875b0dee1f145a880ad10aa04aa045c8230196146c3c9839b0d06198c0458103083223940b481ee8a370c1c179830b0366046408f83ad0762060404d801f14d9022e065830705e60c2c41187ad132606b443782a10a361e4c08f8a1f0115146e23a810300b612fc06d851b116d0b6e11487ef096212e425987931062040c02d8475116e0b6c07080db0a37227447242db896620c411487ef09721e4c02d87c505b61f6c28d87ad10de0dc4341873512bd146e259883104521fbc25c879300b61f1416d87db0d3e28e45a28a6885b712cc41884b103fa266c43e830b0a3624d4065891f108908a6114802710462be2114c84704521aec16d892d0f590b6e11486bb0cee191c58382f1104621bc1b981f10fb625dc07a830484532c1c411884504521eb44c981ad10de1c444cd82da8e23208c42287ad035a1c44259883106e21a0c17887db0e6a219c42287ad0ada1e4c4afc125107d1c46271897716ba0182114cb0705e2208c114879310ea2aac182830706e60af40fb80cb019a03d43ed83af06c230445ba4229960e0bc44af8a5d13f220fc1788027104619244d181fd03f61f142cb88f717aa0c1c07a80b701721d6c18c8543045215542a88711184a16bc2668aea92bf1f6c1d7887f16fd0ebe3ed83610eee01ac033806f12be21c41d74b7f86c203843bb8c110252213c5bac29d0b9a16ec60f4b6b8d7623a24fec595125d18161e689490bd6182430686b509d6115c30289fd0a4505f623284c507f503b60768119143e05f432e4b698cda0e2c4234b638cc21ac25abc2d707912d561e883cb071e2302543c3c907960b5c3fc448588ee1214543456d8ada21ba37bc33705fa08ac37b886296a70cdc07f82ff189e218a39ac6610b76173460f85090e6a17d4359492b8b8e192447188890eb6082c495491380d6244a51bc6c7146e13fc35f89838cf216e4348450b930620e4014850a969f0d840348170968b1a0433f8c1e964720fc591830b01961252591c83f0cd61a2c2d786270c6e07dc58e8556856f0adc5614a878c9218f423c8a8707ad2b7e103836107360bec5128c31182e30724acc68d12b21a2a0bdc3ab049a09440bd82a716c5172e36385cb16d9274635e8282932f069c0688989060e0ec41bd837905e60c2c045811e82db208c0b687ad01a2069c4c4837b06f229244ec83b109ca137451a89d1132e047a0b6c16d020d292625b8bea82db0ddc3f783790a2a276449f816d12ab0ddc3f7837910462d2c1858a8b0db2032c04983b1092a0b14534416d886616bc0aa882303ee05b439e874b0db2139c1d88415050a16d20b6c777123a2a6c3e287db0b2e284c58e816c90171b1c496469f87b62ee2064cb450d3e1ffc1038955101607dc10983050ec20bc406484a30fc1202e103895506c21da456f849516460fac4058761028e29225a2c69f0ffe200c3e687fd03fa1fdc4f084df09b20c141858b730c360bcc17a80cb0d1621a42d780d3024a1e124d5c1f905e60c1234fc7ff0d3e1f340fe897f8616032c1f089aa8d3f1a7c10389548d3f1a7c3ff47d388ea2eda34fc5c70ed20d844bf869f092a07043e9884f04de0a6c035816510161fd2591c649091e18f423b8b2302991256324849495bf081c4aa897e8da70334369497f86c2081c0ba816f00d6051c3b0469f86c2081c4aa81d115bd062e29f897e827b016425f83370cd2040c5d088d9031604f22ffc5990d3d16462c885ff08fd2d0e1e883c903aa0e2207cc319062a060407c46bf87c60f6c35f4b3591e6166428b896304120f52477c3e1168a155a27cc647098a23bc483845d090e2c9c27c4b29898a19f432386c70d2226e42dc8b29166710ac00a800b00260f4c1eb84869653131433e86c708ca14b428088ed10852c8e2e985bf14f12c862f38be0869b0d840378173069a051418d4b1f81a2300a54ac7cd11662a52566c0c106a52a5610383610e7e2a545668760963b1a145d84a4f84860c62307c4690c1d22c634286428dfb081c3c041078cda19344e286a5020e0eaa27cc52d031a22c2195c32b0f06108e1bb864d0f1213e2195c32b0f1e193433386fd0b2608cc211857f0afa1e3452a863f0bb213c457686a90c320dc4527849c8dfb1dfc37e8ad994aa24cc3c846fd861a1e3c2ad864d0f1203dc5a88ad90db6241437e8a3f166a2c5c3c684bd16861e4258bc4f109410cae3c7864d074e0fb41f9878d14aa13c42508b1f01d20dc41bb87830cce0bec19545ef89b2137c33680f70c9a2dcc0ac85ef0a320ec2211c66708452be61bb84f88dcf0bec3734a518cc62942490c68b0d1a10cc490874c95ef081c037806700d60e24404880b15e3305c49c461586be1852575cb730d1e137c3944ad1871221ea55fc27511f60a6a034c361129209bc0344aa3830e05d2439c6810a0221cc4ee48e591ca31143924a95840e) (ReplayFast.packedGroup 6 0x74c3668ab083ff01b45148111068200f401b84c50ae901b6514803900761c943bd876d001e0014006875f066a0cdc3b08763146a2e143ac405b8ece28a4325803900761c9402d875f066a00a202dc7670cd21dc40078005001a005c259803900761c943bd86670032192c317862505f61db402d876100da265c3ac836513da2e0c60b887b085501b6007800d000a1d840d984f109661db43bc8be3096a148c21685db09b22a2406c8aaa80b71d9c3348771007200ec392877b09e212cc317876d001e0014006805b0ef219b459c87590ab2118c39b88fd1231016e317862506be1b2434a401980b620e400c806d1002076436684ca83330ce41af8b4307960b941c4416d866a07fa036c83f00da016c41c8019039a05b4114884701c218143ed84c714d6122457d8b85108a19b40aa802710461ddc324819907ce1f4c2458889106211dc45385b704f6289c2ec86a309ee253a114c05b10721b0400c806d039a132a036c2e904520e9c0b6836f0f5a006402d88390eee131c2e5806d108e21c402d88390032075c5334229874e05b4174836f0f5a08a43f788230b96268c4bb8b97052a06ac1ba8b8c8b971f1400c805b1072131c41f8597125508a61d3816d05d20dbc00c85cb0f8a240c11445cb8f5a016c41c85cb0d8201b442345cb82da211459187ad107e006402d88390eee192403688470cc6131c17d89dd143a2ed40eb890714810ebe34186b10d660ebc2d58351069e0c0c44e43af80220c0444e835285d320fc174801900b620e4263816d108a1ddc591864903322224180854306a20d4c0f48277113a2064298852f0c0217f42a842e98eee0dc4174884710e2016c41c801903ae131c53342e982da041c4224229907e066600c805b1072131c32488e311121d6a0b6c05b10721b1c5728847125a1eb402d88390cfa1a443238019098e208c3bb89b90b72307c51a84770f8a121c02c8a370c05006600c88791089006641f879302da1eb406881991002006419e83411382221a0b6c1991002006419e83410f26016c41c8777107e2c8c2cb816d108e1b044ee887305d21d1c50e85c5183d066602d8839075e074c3d6822900b620e41d781d30f5a00643bb87f907720ccc3e28199108a2c8c3c980d1061607f449387da875f016c41c86cd1751006600c87c500b620e40cc883f0b96200442285ef0f5a1e4c0b6884712fe1ddc0fb81fd0fb60ebc1b0869f189222be55181728bdf1e4c06881a706160ec41248a49023d172e02d883900321f143c987770d9a172c3d680d1061621ac0fe87ef0fb60e141ad8a868b97016c41c86cd0eee17ba0ccc1990f890a0e0fe8b4c8333191c02d88390d8e06642e587da83331e4c0fe830b01a20a0a00cc05b107221e4422801910021e4c41f816d108e06641fa817c910f1e4c02d88390eee2c8c2cb816d108e277417488650e8d21e602d88390cfa23b441f428385061eb2433c35f0059006643387930eee21e4068801890f30c1c43382f10fde0e144ea82f10fde1e4c02d88390eee066c3fc88c517e203a43348831096e0462433c05b0d9a20e200cc0190f591cd602c81030e6a23145eb4863870a0bec1a8485589c61a3a302c3610c09145e264851684d7016419c826a8fa319a40a447358986279a393c16300d10b7e1e883cb05be0e22388c4c911e51bde5cd83068d3f039406e898a8c0b081c0b78913115d17be1ae859d039e25241c48b568b3b0f2c1e882eb0711142e19c8b4285b713245c942a386be2f120b4c35d070a023a040c22b1575016e04087ad107e016c0b4408b88ea12fc245405b80b62004045884503961ddc16d84bf05450b6e02d88010116211407081cb0c921ddc2458475054720c41518807108d0a8e336891715da276415584df09b22b4c39341698f26016c400883f01021eb40458845104612e415184d902d216bc2e387db15362baa0b4c05b100202043d6883f011621143c9835d09720a8c26c84df1646009c41181690d86211c336893f08c60b6c3ed874d06e216742cf8be315da13ac4188475040e2c04529875b184a03940b3416980b6200441f80810f5a022c422879309720a8c26c84df104605a4423866d127e118c3a6859f15da2faa0cac0270329118e54d87d086c7034c4c342db907e20445f541698f5a016c400838b00b620043bb81688547016c400877713b21a34347884716d216bc361835d02d321e4302408b8b861b245f64081907e016c400808b010205a43c940818b2a02043e283e114de132459f415f87c213240af408180b62004040805b10020b9c2ca877705460b6c3c9805906c60bc43f788c3070a2f5c1e743638b2a016c40082e705460b6c3c98059110d0b6e02d880102d32e7c0b442a380b62004199833904531fbc5bb879282d321142e186450c29022e02d880101031b24361884514e6211a02dc3a70a2a009c411805b0d3a00a42858793132e146c3d6883f0196020442283650af5020602d8515074e1a74285802700521e4c43a883f1046265c3d682290fde1ddc4ec893f164617bc2d78955151e1f6a02dc2291046211c16d805b0f26146c06887ad0f26211c3f783a70a2a208c341808111ae0a8a040c6830eee1f6c53483af0e7e2b7c103836101020c6c2e68463150a1d6a02dc08b04521fbc02d868302d20a8e42286470d7624420b4c169060a))))) (q (q (q (ReplayFast.packedGroup 6 0x17943a240878086016c1788073000a00340078759060e032c329876d15f21d14068875f098e0c8406f8a63091230943ba407f898e038407640738ed20014006800f0086016c1788307061e1d641ae81d301960224043807f02de05d40a583bf112608a425d8771133e0dc41f38073083e10fc3ba827d101e125458443e780b6003c02182f1060e032c002800d0ed20c3c3ac83bf112608a425d8771133e0dc41ae81d314b508a600780cb000a00341878759077e224c1ae81d302de052c0ba805b010e01fc2448a6b045210fc3b8842b00e6267c13a837116120f0e3168b0e877f131c076430f819600dc01c80d10ebe131c45c417982f20eb2076c0370072246a06fc087001a03b2036c883061e1594311405d82ea05bc037814b0855010e02e84c900861dc425e805c8087016c4a9800f00b6224c4cf800f000a003400b805b0ca607fc44980f100ba0efc24e84eb01be010c3a2837100da1ddc32f8a2c80db1dd4007889300b603c401e80370c920f841e182230ec616642028167091e16dc22f806c8787209c02d43bf801e0014006846d0ea6192419dc3e1091d096624783e10ee9050e0d882588087016c07884f112f62c5c24e837d06fe188430c831915da159c2ec8777120a2e3c02185930ec5037e02d80f1007618dc317866b0d061dec57684f1162e176424e83ff0c4200642b3831880bb050c06f81ff001e01744498005001a005c01e803906761dc425384eb0a3e066c0d981a90ed21d641df866106ba30fa1dfc03d007222521dcc64706ca1e2a19dc00f00ba224c02d86530676006402d80f105e20c641118763007a00dc20387748677003c002800d002e017444980df06761d142f3865f007a00ec48485828677016c32981ff133e03c41788319054e13c458b837f096a12740d8861915da159c48240ed917a054a06fc05b0ca607fc007805d11260014006801701be1dc407680cb064229ac1dc8b0506750ee63b8899f00b50cee0078005001a005c02e889300b6194c0ff80df0ee20c8407680cb117a003c002800d002e0174449805b0ca607fc06f8771064203b4065807f07720cec1df836502ea1a64220842b0b8201ca1dfc00f000a003406887588677003c002800d002e016c02e88930ca607fc06f877101e203b406580870a1a0ee41b883210eda1de427184df09b20cec3ac876109120ddc1b9874508a21ae439b83610bca05d421f842a8773016c329800f00ba224c0ff80df010e001400680170ee20c8407680cb01e201fc0f080870a1a0dc43b8800f000a003400b833b801e0014006848b08da127427887450d861aca06fc03d0072037c312862b0955037e01e8039094e13ac04388950cc21dec28786ab08520cec4e2877901be170c3ba433b8c5e18d402d8089001e0dc41bb876911ba0d641ad827c81db016c329800f000a003407880ed0236046404c8519093a1974310847106320a9c184801f03ca2992114c03d007211d444a81df8c4a122a0a1c95300b501760078005001a005c02d8653006e00e402e877b0052050c3ac80e1039604e20a1c037007229cc3bc864706be050c065854b02720f0c016414390d6016a02ec05b05e20c1c01b8039019604e40cd854b00b607fc17882290ee2003c002800d002e021c03f876d060a07dc19d875903be25dc429833907720efc3b1887d00ca1dd439b87050eae1de444084e3102613cc0a185af00b90cee02d82f1060a07dc01b8039019604e40cd854b07ce003c002800d061a00ec0e5876106760ec41d682bd06e2099434184af0d0618cc22244af89161894222c6b30bf21ae21f3c05b05e208a4043850d08ee0c1c065848b064319243ba42e981721272114c05b007a00e444a862512a6022a0ffc7750962016c0f5c95308a5037e33e869900b61db40078005001a0d7c57c876080db11dc215405b8ece00ec01c82fb0e4a1dec02d833106e20e1403680df0ef2003c00680050ec2124c01e876d001e2e840f5889281bf01b401c803b0e4a003c006800505f60cc41c2876106e2021c03f803d01be224c44a864708ea12ec25781e10a1e10740878073102a07fa036c0390076003c006800505f60cc41c2876106e2037c449806d03ff26243ac406d801e003400282fb007200ec19883850ec2037c449837100da21d400b406d80da202c3bc40df807200ec392877b001e003400282fb06620e143b0864d088a00dc3b68029066e1d8c2638a350eb20734485406d807200ec392877b001e003400282fb06620e143b0864d06e211143b6866d00da044401483370a2a1d8c51a869280db00e401d87250ef6003c006800505f60cc41c287610ee20dc406f8759020e00e401d87250ef60bec19883710cda193435285db0d4e13dc48b876d02aa27644a3893e80b71d9c01c803b0e4a1dec0078005001a199c334877100b60dc41c283210ec207fc3bc806d1022005a036c7790032003c002800d045201b43ac40df801e037a114c1550a2a19b43b8864b0eda276435386a5127e13dc2ed894683ff003c00680050c9618940ff875906ca269c007800d000a1d8400b802910ea224a0ffc00f001a00143b0806d0052037a036c00f00da037e4c4889280db00dc01c84c701bd016e3b386330c4a0014006805b00da04440ff80e7098a122a0ffc08700b61d9c0ff8669007200ec3928a010a26) (q (ReplayFast.packedGroup 6 0xee43eb80271036165c54d87190dbe20f433689d9127e2dcc2d9872916ba133c3d489c518460dc44d787fd07020ccc173846f0e5a00fc46146df8b2e1e3c41887eb0fae0ee440d86630c920bec36f80cb107e206423b833a907f19242cb85b70a8224dc47b854f08f208243ba46df8c921b4c183830b0c360bcc0fb82030d161b7c47b85af12b624f2418c831106e1f042cb82f113460c1c0fb80cb090120ee01b85168ec70f8432480590ec6145c1048211006e199423a80db091920e63248444906327ac3eb48238a860f6240ec339137d15ce00780390ae520665958c250b8a059a240c64907c22bcc240848e902b07fc01e86b0901b00e4321428d8cbe199c14681450f251f6e3ed81c30bf1202e31e85569013170c22246b7807a1aba1dcc83b07721ada151c33305451dc619986c905470b9c15146b7865e1ff21c6c64712d90cbe364864710cd02be2648770814b0ce4115897d065e0e3432e89010e8e029405786b6900f08cc04382fd0c851fd63318be087730e9c013883b100e1ea41dc883d00521e3c40488370fea12c459b8a548feb1fd433e89ec9013170c41b4807874e009c40380290d3a2022403c807101320dc5b7883c900f1e3c40d8997100329543fcc933106d1fd640d899706ca1ea22a3c5470c551a7e3e2869f06a51fbe32381f08fcf0e241a946e98dd21d040e181988fb705b41e4838d0e8d1ba61af850a8dcb19741e7405f866a292a022c04500be1ba437243b586720ed43a087d382020c9a3e2c30113d11eb61e38353028a1d023b7c08717f511fe19b847e82f70ec40fe817a82f3040404840f382f203ca16fc2df0ede070c3334191802209c410381908ef70c2407880cb093a11b42474063901e018c3bd4005800a2d520ccc00503311cd600287348e4f001439342df800a0b7a388c0050e211676002859c8a170014285415f800a057a242c00509091e4e0028b4e895b0014256434d800a0d323c5c005157d1dee0028ad080d300140344779800a2bda35fc0050d7d1dde0028b3a8eeb00144704771800a2cd23b7c00516851c1e00287068edb00145404769800a26523b3c005114d1d96002890c8ec70014479475f800a233a3adc00511e11966002865888b3001422c443d800a10f23abc00513b51d1e0028bd68a8b00142a2447d800a11f218dc00506351d0600288c08e5b00144ce432f800a0cba382c00513011b9e00289488857001421546ad800a2bd2355c00516250b5600282d48d3f00144064693800a280a333c00512290f4e00283d287b300141ec4425800a1092332c00511a5109e002842687af00141eb465f800a23ea20dc00508350b3e00282ce8cbb001447c464b800a231a315c00510e1181600288848c0700144034601800a216a2fec005109d17e6002881c8bdf00143fa45ed800a1f9a1c4c005071117a600288a88123001404845e78b5e2152221c3e9088500ae3f0802b0f39178e0688abc8b9700142e08787074e106c21284270d3a1934014858f8c8e163a2e0c00502221094213859114ae296442e87528b27001440445918b2219243a94591800a106c38e8425084e2ccc40480cb0a36131400b458f898e2cca2c6c59b08d229f22c4c089010e08a402d45838cda118a2bfc5eb07261ad200cc6e7003115f659080188317062c00c432b865600622adc55b11c915e62c880188aeb293400c4573941600622b2c95d0031157e5f4801888ff11fc00c444f889e00622a5c55b188d0e661cc801883df156c0f7404b809600622a3c9ff0031151642c80188a7f23d400c452991320062289c9bd003113ee46a80188213042400c44cb9096006223ec47d00310146028801889771dbc00c44b58ab631121efc3df003112be3968018874b0e9400c44a7919a006224fca47003111c65968018888b263c00c44419712006221fcaa5003110ae4738018880f275c00c43ff95d200621faca9300310fce56b801887cf2b5400c43bf92ca006211cc239003108c61188018845b08b400c4237846e0062190c3f300310c3e2f4801884b315cc00c423f8bda006211ec5e3003108ce2a38018845308cc00c41ff8cbe0062076c6650031037e2c680188113164c00c40878cce006203fc58f003101ce2ad823c80db156c11f405d8afa006202dc57f0031010e2bc8018807b179c00c403b8a8a006201cc53f003100de2ad83f4801f162400c400d87161a0c5b1400580b6194c3b6800f000a003402182f100e6021c01e830715f2032c3a2803700721dd401d864513a100ee02d82f10eca21f43b1830d0ef2015c1df875e80730d8402e4037801e0014006805b0ca61db40398043010e2be43a2868305e20c140fb83a7061a022401d80370072066c0e683ad0762224c19e8371057a249413080f1149e1d8a01ec07300b6194c3b6803d15f21dea01ec043007a03b40368a910ee101b6036862b0c5a03b449b877480db00f401d86ad00321a74043807300b6194c0ff82f10086145400789d10ef20c1c18280df004611b403f8893133e03c43698a710632127c11285670abe1b54036874109f503b6312863301bf016c178830701960962043c07300b6194c1788043006e1db40078005007200343ac830715f2032c06887450ebe1a0c263813903360eb41b88321010e2c142944087800a021c02d8073001a003c329876d15f2) (ReplayFast.packedGroup 6 0x265c3d7408d802e018425c81b3154203bc0ca8849011a03bc0ca8017004e00a403084b90fba081c1b0873f0b2201ac0728c1103c218b4313822d1572059c489422d81de065403080270052078431687dd002e06cc5418a2283c3005c25c87dd06c21cfc103859101ca01ac608822d001609d4072806b06c2244c0b9814503c202c42dd829a845b0754072806b06c20fa4489880f02cf1f3c0f0846102cd07560728639175a0fa4247419580c2065400b84b903662a8428d80cb06ca15ec42141958c8e005c030812f021e005c2748060825f12e40d98aa1011b03dc43a83b1054226bc0d984b907620b14550851b01a612445a3406181de009c01487950cfa01843be836517fa1e42030c0270052005c3c48797025e03bc3ca8647065606b426d897710de264c07b8061054213840878781058a226c36d8b250bb614ec0468aed04060652097c02700522b62077c027005203bc09781d50f2e08b43c084230f221e0c49f864906c2081c39f85af1192164c24a8317042617b415e86f2845b1e2400b8027045a27641d884d909be14640da89c516e62cf2116c789002e05664ec84d909be03dc0ac41d5802e12e409781b3004e2a8436983b110ea0a8428d80d303aa19b44ec837706f6160c49f84d909be297c3a680d901361684278811d128a03ec17986fb0dd6188a0eac017097204bc0d98aa1076221d415081d5045a235c162869a845b075400b812f0366009c01484b91542146c06583b110ea0a8407787df14be024c1b082070e7e2fe42e081e100d622ba0eac017097204bc0d9802700522a8443a837101de2c1c0c287f311ae148c17d87df06c2081c39f8a2508ae305c2e08bff00d6059e2e68442825f009c01480ef100a1fdc00b87850cda118c34480c9152a1eda077c0270052005c077879f0f6224fc00b877d09721e8c2d7851b0f56032c1f0816681df2e7c5398796802f005c41b404f86b60b7a00bc0ef009e192400b85c7088a084c3e240ef809e192400b85c7001e14fc58e804f0c92005c2e384450416003c29f877508f207dc01c8643010e277a00bc1d50f82161c327881b025e1ff407780170f52019450882c1044209341d581f7055620dc2b585390271005e00b83b90d1204bc367868301de066c027820706c2243c176412f809e07543e0812f106e171c0fb83b9002e1b0c41e866d05c20e9c2c3864f04fe206c13d87a900ca204c4ec87190e9610cc2da859f0b4215ac35186a50442088c5d2412f906e013c1ad822d0f520c1418582f10196034424a87eb0f1e249c3a382ce81df1fe44168017077207543e0864f009e09fc344881b0ffa1b3c1d883ad01de1e3c1e0812f0486080441b85c707ca0c1c065812487cb161c327861b0c3e24d44a1868b0ad61d2c219859f0b6904be0ea87c10b0e093c18289a30616087c17787eb01961c94528812f09120f8441b43c18b0e193c1248247060a0c2c30d861f05e60bd449a801d0d1615ac37a84e509ba2d92077c2c1058e12dc52f80ef08de061424e824913ed0b2e04f87150db20b2a00bc8370c92013c2e3859507c227f450c89510c6e150c0fb8213002e0d141e082e106b61844234845f07121a7c59543c18f1e013c39f830b01a21ea21a2c3e1099217a218ec0110012039a14cc62516c108b60278207121e19241ad8779092a05d4116821305310c5e1d8819b12250bb6489822c856b0d6c32f829685330d6c0df86e70cce306213dc04f06b60a744bc806b0f8a013c103806b00ce005c1c48af0824f1d1c11781271189042e0768321021508e610785c70b2e0a6415a8608845b013c1b082070f8a005c0a380a7814e17bc0b740f385e2009c4d1830701e60c5a0f3c59b177d021617f808483ab20dc560804e838700e44fe419d8d860d1413d83ae8273165446d4115846608b42ba40818b2a120202ac1d50b15013e41b87d710621fac08a804f107a009c0148081066a01541c7832702721f041148735107504e608a88310fd6009c0278029066a1f5c41e808100aa0e3c19381c30b2a04e4264815f1766144202ac7d71062045402787eb107a009c01483b90cda01543eb8831022a013c3f5883d004e00a4040833502720f043e041398022001c08a8595048208540af4081877219b407f8101106e01562ca8335077201543e081fd0d1616bc18580cb181501563a08081179a005a027c11510621fac0ce8055106e03fc080803d07e6005c027807f0ae60f9411c809108d213242054055906e20c43f58683073606741dc88310fd6045423e857303ce00f4203871b063a109c34484c90472003c1f386630d7228cc1a9835906de09f43bb88df0b6e04e402a83fd05da182a213c663066a0e4451584fa83cf0c842618b2f0a25067608a88310fd61f5c0f388370986040c2ca819d0b0e1d8c3e0419d833a1c6a0f3c115099220dc01b88310fd6198c08a87d70b2a10f41fd894b02be1f0423482150b0e192c0f3819d8222206c19a83370ffa1f0416181fd02f629d4032899b03560934153819d0db50e0617d8a50822b200441887eb0fae0e0408a87c084f71b9c30141158f1e04543fe81fd077220dc43e830b05de186c06580d10d160e1424a87a90b5e1564500835d02ce051c40c835107d609ec213411583fa206c16183b114ea2a6c18586d9022a092e153824a870320dc3c788310fd6))) (q (ReplayFast.packedGroup 6 0x1a4c3f34025840e01bc0b88147028a1d1401787bd004a0a74137843b016a0242034c35b17f201a40c386e702ca052c137831b17fd15ce014892c8ad32fc4048408f870a087404780948abf166446d45598cfa00a455a45478cd219744fa87048a6f166c1dc840a88fb2c1c5a8816d05820c4e1b983aa80830c4c18c837500810e6623e80ff073114ce0e880908873153c21c86068a630cac287452f8cba076c00243a387460e34359452d8c9a2712295c1c703b60242089c377022510261dc840888cb166c23245278d0617b228dc4330b3e1122053c6870296029a11ec039047a23dc4a885b70d0a16b4257807903d21dd228ac64911ee30b2289c4771099144642480290a2224b43d8451181a200a43238a8d155e217c3ef450f83fe1ada0ddc6d702d9026604c81ba8097012c553409d809602720acc04b02b10b2e02582ca81e7012c079417b809605ea286c04b12b1142e0258a5e8a0f012c4cb45058096160a281c04b0a3514060258aea89ff012c49044fd8096279227dc04b151113e6025893c89eb012c43444e98096253a270c04b1679136e02586d881eb012c07a44cb809621820bbc04b02ed11460258450815b012c05644c7809628d2262c04b0bf51306025896e836f012c0db44bb809628420dcc04b037101060258040895b012c5ad445f80961c4a0ddc04b037511360258a8a8897012c44d444980961d32209c04b0e551046025872e881b012c370431780961bb203ec04b00f90786025872882db012c36d41398096204a09ac04b134104260258970808f012c023407b862e101a03cc0070022085203bca790026005400585ca80b70054613405188be05b2025c027103e0144412844b089a012c5f1882880970f8409c83bf001e00e408484130822103403d807900ee078425984b9141e1e2402d849f0996012c09a41e182720efc0fb83e10072192402888250212112c22481e109c624cc3d1881717721e243bd849b0fca11b43b941e19592042608481e105da20a20f0c05103c1042640f84ad0c92042c1f0859512a212ec08488ad07b912ee2688486895b042c233449987821812248c4230166105a233c3b9082d11961dc861084bb097434a44638546076420340578482015a20ec41d1261049e19c8126833b0e2c0ce446189921d8a22fc3350fb5117632b8b1688b30e6c4e3405586720152002c33300090976085825c889f1b0c2bf4447810612b2220c597142510c6264843080531b24014443d8a2a143a215c5150a19005e2978016884f14cc00b44238a62005a20bc52d002d101e29b801683af075c00b41db83b6005a0e0c1c1002d07160e28016838f071c00b43ff89fe005a0ecc1d9002d0ff6293801687d314ac00b43e58982005a1e0c467002d0ee62328016871b141c00b43878a06005a195c501002d0c862828016862f117400b42ed8d82005a0e6c1cd002d07460e8801685bf1b3400b42a3898e005a13dc6c7002d099e35e8016840b1b1400b41d383a6005a0afc6cb002d042e2628016801b180c0e986c30dce15fc3418bc30c6a0d740e787e70bd6003451940518272207c01c800f02be0142014c6bb0d8e00a2028c64700a204e401c810b077e0f84497810903ee259c2e8867b08ee032c0178215100e0c243f2415f8b7a24ba085c6450b9e0fd2084c0150026002c38e405180a2042409c80290216110435d8546821711041cf82d48213042c3c482e700a2005c25c8139004e0422085c35f0d920b9c28541098856057c4144051827202242258449004e2ca408582050fee09ec54b87e50cd6186404382290936205c17d83210982016c25d83ff12c2042401d871d00a21d9a102c6cb05461314102426585ce0f32102c2650f121f9410281d316ee1e8a102c6cb1155042e09c80890962042c10282658d9607640cc410b89621e2425b88170c8e03b4190847517ca2254018810b017e042438e42058fee2ca409c8205010e09ec3f242058a2a0974218864711121c7434e8139153e081212ec6390cf219ec1c642058112157c27c86910b46163c23b844e80b703b4190805a83c3009c4db415f936e16a455086c906e2066c1af83cc8273057c40f861f0a7221fc09c417d90d60c14011820482bf207c0f087bb089a11240138571043e057c34e89b704ba05f4014425d8b861914364861482bf05f4414801702be1e2425c825d0fee20a43c480170896111c291819b0352180c3d1425d897228ea0afc59700b20b7c3fb8265057a264c3d1815f04ce07dc104821113460c2c38e87e501962d4a0afc25d02bd099602c826504d207dc19b89a30fc90b7e173881c84f70ddc2d4417d82fa08b6499803683c3009c2c38449089a15a20cacaa11662137c5ac4167897206cc55083b110ea059c347868d0a4a2cc4338842f15361d320b3c1b30972009c550851b01a61b4c1d888750542137c26c8aa70dba105c43489a515362d2c3a187170eaa079416485e100ea026c06c8571023a126427e40ef82963052030c20708b21d92014c0ef00c2200c00b802700521fdc3c28805013a0e1c3cf409d8da612e401385e301a206a4183811f061621ac30d82f3003e02344a284f1122e0274611896e811b287c27a4061802e01840d984b9154202340b387b101a2146a0b3c01700c212e407781b3154202340b38647132e04bc087879a82cf) (q (ReplayFast.packedGroup 6 0x17642b5813f0a7211d43b9422b875a0eac48e82c10595086e3238b6a831f0f94593404980921f620bcc68302f1012610d8781009212dc49987d4809301242ac87dd0f66165c32482fb127e16bc115818f0c6e2c742a7422b8b2e18cc23b8ae7107e30920c7c2fb043601243e687810a0e1e6c2ac87dd031e24fc2d7822b04a718c44fe422b8c92190c2a1810b0ec9063e3e6804904361e042ac87dd127e2764283879b0cda192417d802709b2140c28d80cb15da1a8c3ea84eb08ea19a452989b1091d03163698c5305e62dc2024c7df0c921ecc2cb80490a8608243b984770a29012610d82fb0fbe198c3d9883f0ab21e041cd80c50c921f3402485c108f21dcc0c782530a9a2f4c392418f84361e043e687b30fbe198c1cd80c50b821a0c17d818f05da2f8422c85ab028e158a0c7c7cd0fba1ecc10d85970f0215b43cd80dd090103162cb821117aa0fac3cd8553155e11541b78b9f05da0eba024c5970d060e6c17d8a5117b21c6c57f8359027e063c062875705aa1cdc108804884371f6416b87b2810b0cdc04380df0452021443684a7175d077e27584f10216075e13d8466833f150c2af417985da205202fc335014a1d1c039805f02f217e20c4c645101900ee01d88b0827f2f6c38d413b881612f401b412d85be14ac1e74095812a2372003c333064e0f3c2698189000e004410d86588247166c091412783ae101a091c05905461022026c123097e04b4093819b06e20eb4026412d8246040c19141278832048a026c123066e19a408188d9014a013415d812301b6013619b866902062364052804d0ec20bfc261819e809b0bec0818337009a04dc013866910561c6c223412385ae20ba07fc2ed0d21029609f813b0246049c07f825f014a18cc09681de81ff049c09f83370276048c09680ff04aa1dd414c8bfa827f166c09f4179871e1f4a09fc069027a00dc09f88c30e8e0cdc264894b172619943a08900827f03fc06d8337118a1d1c09b413b824e0cdc12a80530cba0c9a093c12702760cdc0bc8311079e19741928053099204fa0bcc13b024e001419b874107660404193825705b5049e206812682770984117833b02020244264813b01fe05e4115806901c6124c01b83d30b190cee2648261045e1d1c191c33700b204fa0bcc4c904c208bc09d874704560bec19b8179027e2ecc02985470aed05e62648261045e04ec11580ff0206038c3ae413b8e8e0cdc02a81790275098617d8337076a0984029865d0c020c9c091831989922c42188c33704c2049c02986e4854f262443582bf058a287c08441bb96a2266c43e8a7503fa2a34128824d034a0bcc17a801d054e06ea187c59909010ba60eb81c501210b5e02c813d0a2e00dc1cc42ad88f20f5a14fc2c5057e05b2132c06501e60dcc1ba84bb0159098e14f84ca84631b5c25d41e7821606de1dc840681330bc404c830481770b7c132409981761df4078882703ee026411183bf0f55026602e80bb0efa03c425b874f06fe0df457e809901961e640fb810b0f561664579419982be066205dc05d092602ec01b87ab05460ee41fd40bb81761eaa0a1c377020d02ee02e82a3077e07dc18480a18196114a02ec653096613c418a837706fe0df41788035022201745f18a730142137c26c8305060e24fc011859f08221be406b80bb05d1017601a82f10aea0c541bb8803028601741ad83050fba07dc0fe88410e221f1a0a1c575062a0ddc401803505e212cc278819b0e8e148c22b830503ee0b5c0a183190f8e0ce40f3414385ae07dc18781430f8e07f442084550895050e16b8339011208c4131405d8aea0c541bb8803006a0bc41b88143060a07dc02e87c703fa210422a8838828715d418a83771006050c01a40a1814206dc28f414386e20c643e3805d8672117201ac4b30622050c4a986530cda0bc41568035092e188c3c8846d067500d632984b309e2254c0a18315061a0c445f18a73006a02841bb87850efa024c156832309b20dc4336837d06fe01fc02e432387da0c8c1fc42ad8c921e4202ec35d0bb201741de8523033605bc0a28091055a08c41aa43bd877a0fc62cf868a806b0df41bf837709e200d40db84ed085a0fc20a1c653096613c41888be302860c5224ec77d0dfa2322188c653096615d418a84f10f2a03c424e861902862bb2064c0c90f3d050e27880f10286128401ac4f106220df41bf8905092e15742b3803488bb0b9c1e3444b801e182a206c2d30e8d0fc6278807d081a112c39887230bb6116c1f8852308ba03c40db4319862a13c425986530631126e264884c8187030c56640a18142147a18cc2230b0e125c01a83118c420c4424e4035806a0c6224bc4f10c3a158424d4035892e00d22b0c6170ac22bb22bac31506ee00b632385590ffe0d7c364802c828301642648140862b13c432984b3122e1aa449d83150552186424d85670ae90286050851c8aeb13c425989170d521864339849b07e21c843a885de8a5f0b7c0ec83ce887713c406c431b86ee03ca15ac33302be001429781c702371d041e4411986660b9c08c82df0791046616f852e8133046404c811a851b0a8c5b340b585be2282034c33304521dba031c20101a60c22012c207004a107c21486290e8a09d403582b506b61e2c3ba802f00c500961ad828d00d21c9c0128bff0d0e052c3c9806700d6) (ReplayFast.packedGroup 6 0x16fc006406b80d60032138c27100190b6616c800c84fb09fc13e429b85360032037c06f001910362e9800c88171754006421784fe085a14ec29d00190ed62dd800c86df173400643678ba20032106c20d0019084e109800c851f0a3c00642dd85ba00321b0c36700190aa61b0800c852f09fc1b7428b8b6626140f0427387c224fc2d78ae7076905262a4827280bf0d7402f862f029109be178830516be0c1c0fd80cd050213e413541ed84de00320c0c2a905562342087c59908c103ae14b800c80c3018400640ad900619dc5598690800703ac0568493000502b608780370159000e08882230ca607b429e82f1060a21ac100800281730ee42ca8610815b02b44f5800c815b0a2c075822305460ee41fd8827141a07b40c083710c2e02b43ff82df081502b617880eb02220c1c1b9868d0172055c056440b851603ac3ff88a305490d16324863d0f7e0d12087c037051603ac08782a307720fec42044098c8e18521b4c32b06d10ade15b800c87f320bc4208b790f550a2e14581ed0a76185c30f85390446194c4358305042a2e5c256887d08aa27f2145c1ed0c2e03ac088810f108226d405c410f83da187c43e80f185160032075c10f01d6088c2c380f1110503ae08782230b0e194c07581ed0ade14f41f7871f00c61b52133c9331065087e133882e821f02e4087879505e207b443e806516ba185c29d8139116a112205cc2f10446161c32d8307017207b410f853d0de90fde10f82150de9043e17887910c8a21f40874003842a000a024c94100921ae216dc2db09810fb60598784873319dc1cc43d784f619dc34843d1801e171421c43cb940e00321dec07f093d02ce0598795075315643c8434d8b72172403b40b38cda0ef44da8b5f0d1a24fc3be85af02b200341e583a9075a0dc41bb8783093a0d8410382fb182e232c4c6806f08360d340ba8443016617b21d4c64d0752146435343cb89be19341d583b1036a1464270859f17c505661e4866d02b2143426283b0879319b45e78379020d0ef61d987950f2224fc2d783bd0c7a27f21dec791076b042c42643b38cfa0e661c787908307060c006438f84f62ad2087c10f0019067e23c82ad094e067a1bfc5c700190df6446800c818f031c060848e85c3039406e8752854b0b8450242898772118a105c20b0019069600a800b00260f52022c2c3076206945a883ab13d6042200dc04505862aac5a883ab13260a940fe801a808b0b0c1d881a516a207f40b688eb09dd006e1438289003610dc022420f841e0032036c90100d904ae279812a86d30ee4176841686b72d7c52e845109be270a133c647164e1984190826711160fdc20b43559432003219dc2e100190c9e1ad800c864b138c58d43238bfa086217ec39d06a10b4e19c82fd0e8e0e4c16983c886230da400642fd87960f441ca874085c706940da831685b70aac171426b8a021a2c4c2861b04060c120e0c1c10a650826104819e806b00d43c6405f8666017c1c282fb0f590976342830114c1064e26a8049832610aa020c3e1001e14fa006c0490f960bc418281f7060e032c04080490f960bc418281f7060e09743ef80410f9a2854459859b04d61e04068800d0f35097616d87dd0c8e01243e580410f9a21ac06589ad0faa01740af835f04b90be6214865085b701243e582f10fb224fc2d7830503ee0f84324880b13310b2e17681e6849f0ee41768321082d08ae35f810b090d010602087d8817b11d41f2848a8083010402487cb021607aa020c649008212c425987d507c211d4127404180921f2c05e87dd12661f5402e87df07c2194c32482cb0b2a08ac4a8878114ee015c0d980f10b8a0fd43d9896b023a088c1b98040859702f43ee80490f96194c15d82cb0b5e0b6c345868f0c32138c3cd8581045624cc2758781148a1f5216dc4770c9212c41f0824f849e1232165c0490f9616541f089f90aa50aee0858512817b00a4496879b00921f2c15d87df06ee2db432889890f0221ac26480bc8577191c5578b6a826f2aa409b42b18a860c0432142998072003c2aa42618a361a8a127c04912a61f2a0f0c66f0ce2078210fc01d0046093a10ac2f90869005e275801683db194c2c3888e836317e41e6408f85be0f2c1e481c70bf1017e43182fb078a1b9c158808e8093017c1c2804880bf017c10f87dc80bf017c3ef826103da01241d388b3066615e405287810b5e009c2cd8215173e1e6c0d887d10fa9085616f8464836312dc2d7866d15da13c42ec859f0bba182c22b851d0a4610cc26c81b115322b1a0f6c2610fb216bc324859507c227f4573855303da085458a848e84c3017c49f87de84bf0bf45ef425782be22ea02fc25700bd07ce361844f0a56109a02fc04904c229dc3ec86830b8a27f4024800d0f360bec361866317860e4440a86b3043e1f740f9825f00be2e7c3c042618d8619fc5cc425f8d8614ac0f3425784ae19243ec42578cc601241c886c30d021acc26a84770cc60e4436186b305f600343b981f308b1087e2ac87d880931f643248049043e1e02115c649043f16541f084c9109a10c44a885e908ee107453b40498fb201242ac87dc80931f343ec8649009209040888341004e08ac567891d0e6611343ef821f05da12e40d98aab16620b04285825589be116c5ca421f85f6294410f8663048215f43fa84b50b0e)))) (q (q (ReplayFast.packedGroup 6 0x672038c2df03b6023a024c009064e0124345861b060e0c1443e80cb03ee0c3c3cc4049802601243d885af0012081416583bb01710126009803b8b2a09ca00cc0270026192400480490f6219b400c89d9127e16bc193803b09d1006602487b10cda009c0098649001200644ec893f09d216bc01dc4cd099e1a8c00785d90a7e02d411e8c24803300ec00c864108ee11e4050819113e5006602487b10072006400986490562190c17d83030f3a1d6404c83eb031e1e9a01dc63b0c721a1c01d4049802600241c5817880830b6414e84410b2e01c41be855101521b0c19140138092192400483e1002602841bf8041091e032c18e8327018607dc107821306121e643ac879d0e12095406080bf11ba0d3c25a833081870f842ca85528143192431e847708f20adc3ac84c3081a10443d2401387c2132424484c901c6036c3ac820b002500ee32480190072003c01d841d0f490126024879d04de268c4f5877d03ee1c443cc404996be01243be80738da60d8c135404980120294264879903fa028418540098f56012403980cb001216bc1b386f70f5d0026004879d12a601ca004c0c30011035e49f866d0d4a14b4267851a80131ec403980cb00921e7c32480090c9e10843d7893f0cda276406b84810f31035e2198a3f0e7a1d2c2da84150b3e139c3528b510899030e03980cb00921e7c324800901ae18dc31e854301861d64071877d006212c4281810a81870e6c29a80c1018602fc147871b0e4a156c12d83e10aa5035e32484c30ee611e4242845108f2120c23380e680e71e7c06b879900920dfc0398acf031101ce024837f01ae1e640c1879f001205443ce812506e20bec3cf87990c9200243be8341123a11343d886830cc60e0425a813f06b211d4385825f113a01cc2f58a4283071e7c06b879900920eb41d582c1058e0dfc0c18189824a1df20c1c1a10a1505462c3864f10d6268c11180f30cb60dcc0fc820107ee2b3c09a40ed90d6088c1fb40d780921202000c00101ad01262ac82970f5e03b43cf893306b605643ce87b105f6198c1cd868312520d4c1d78049088617d42a189fc822b15643d740ed8012042c1dc822d07f500860dc8011953605b2004c011001203b43d5803903fa1e6406f89630eb207dc010818b155a145414b815081db1eac07687af0cfa0c14177801903120ab41f5843e81db0c2c06583050c360bbc01080190d161eac2d78039092a190c007844508f209a2008c7ab0022006400486490072060c3d7830506160bbc30d80cb0d1612542d7864309860ab2010c6490f55006604380ec802307dc08a40098032002410587aa801300640f4879f00121e6418082330022085c53a89eb0c92003c11e83710f3a1074238808700b61a1c4ba40198f3e00243cc83010466078c08a81fd151a21f41618a7513d60bd41b8879d046e07d400c826d06820a1c0888020822b1eac324808986fe1112004c79f011204543d884c50f3a0f9c2ec8009074a009c0ef866d0f5e15643d541df95da1a8c0ef84f709d21eba004c0890f3e13143ce83e70bb208cc2c48087022a1ec400480270f4e11d41d285650f5e056427489d90cda133c35144c5822a0c6c3d840ed8f3a07fc07687b101321e9a232c2dd08c90e8e33183a285130b7c144425586e20e14506879c82ef07e409a405f8d1a24d4347866f02ee0c12012c02504aa212426281b3100a017c26987c880bf210c01284c503521ec40d9880504aa21240cd848104de1fcc1ae805f0009134e5af84d289830b7c0f342b784160ada200c0cb01ca0374200874484ab00942b987b10352069c452819b03cd009626084c509b221245cf87b10da6095440289c916be009212ac4c1098a136442486d304aa1f241d888750a06210c0698481032b2dcc4c2819489b3131426085730f62034426c8503100913662b987b104aa1f24068886b0ee21fca12ac4c5098214445af84d3100a0ec443a82c1058e2474378816d0e660952269c6d3173e1ec426980d3004b0094135c26b16e6261414584ac89a70c2c0fe8024898b210c1fac10b077219242ca83e107f60aec499895117fe00dc2e283f4898312dc41a8933108510de21b82a9182e002a015c3a705e227c401541db8712076c2ce4323939a182a017c37f06aa153c577802f0bd109a63ba854e80db01b413442b3864e00aa005c0150015004e242884c8017004c00582af8b821e1a152c2b3055e03aa053c0a709810036152800c84ff0c8c006400784fe001a012c0250019130e5f7800c8983263400644af8a4e0032253c7ef0019013e027800c833b09fc0ce419183220032077c0ef001908e611c800c80b709fc02d407984fe01e2250ca2300191216242800c874b0e94006449f895e00321efc3df00191236489800c875f09fc1d741498292003202bc27f00ad121e383800c859b0b3400641f183e200320aec15d00191106220800c89032b0400644738ed20032236c8970019119e3af800c88431084006446388e60032230cae10019081e103800c84330864006445b94620032148c291001911663b5800c82a309fc0a844518d560032227cb030019112e49c800c8893199c00642cf859e0032223c9cb0019110e13f85aa887328840064437944a003221ac927001910ae13f88be80cf019c006429385260032168c2d1001909d613a800c8823) (q (ReplayFast.packedGroup 6 0xc143f682ef095e24a421b84690521035e03582a901d60a742d3836f15b5025e34082a9040e30c40778c1108d61d4a019c48d03820e7406b862d006501f601281b3075a0dc41bb80f1008f12e400487f10a060aa410382fb019611cc05387b9034206ac1a8401f804a002c004801f03660ec415e82a901e2081c42082e102d624fc05387c30b5e11b43a9401f804a002c00480f1108205ac3e182a9040e0b84053875300d6123406181c08017025c00580250a0e044c25b80f11082069c03e400b812e069c068811101e221045cf800b07622624150830b023e287c124801f0136011a04bc097022e00940ad81a701a20a9c1d8415b896212e425b821e822f069c0688116812f069c0688841173e025c25884b7105e093c0128117875a0ec418586d306f6080c0bf409790822e7c0aa83a7052e034443585070fda0094565818880fb0ec401281a7075a0dec0b582a10996025c04d80d10da6045c0b0815b01f61374381407782d60f2403e837b0995002e25b84b1001601dc0dc400b89620da40dc840d0822002a0dcc4b70962093c41741ab840e067c05387b903420d2c1a3819c830f081c0cf80a70f7201ac0b9848d030e304404881ed018609fa0d0c62703a9029e18180a6833f039406e87b8833b121c2508a1a8333035406784f48313198c1cd83ae8307192420f841c81eb2c1c4d180f5062605fe5e8829e82f7008c0fd8373019e08c20bcc2a9001105d6161817a82db2c1c07a89a282bf1a0c01240d783da0bf203ec66d0c9a035c34640218cda1a2c346843300420dec226807d00222a6c39c87490762057c0d384e6804319b4326868d075a035c4c481a1004105ae1e48acf123a136c22683ac82d30bb4012415f881e2642008c0110a1502f632482bb02160f841dc859507f625440d2841d0c7a02f2019c207055200cc3418c31055e12340e083e907fa07b450b86b282a70c84012415186ba0022070c3a7114602b40cc8840815b0544070800914e60b9c16f80ac81c305440e5866d014a1fb419c82e708ba2dec1b882df062a20bc23a84bf01c20db4312808a82a3009436182d2829f18ec4d4407181a201c20a5c4770546122a09fc175001104ee09d8404827310442614137906601743f8413394020022098cb5f0a3624fa073c00902162f2c33684a301ce2b8c1f9412988ee0bec49141258cda2bb2090c14b001103fe1998546817b19244b440778c92213449980bd0c7a11e4261875c80db1b4c18580d3130900ee1e081d1080d004e009867b00620d7c12b4031802609ec5b68aaf08ee191c07f803b07660a8c44488bd006210940f380cb026604c40e28a8d0eb621ac3da403b80da0094090827b01fe00ec496800900ee141c25b87e880770ddc01d412184f6045658687fe81ff042c07f403b875a24b401d40ff84f6004c586867b085203fc088864708ee2db445d8957117a00c455783b903ce1ab420b819b02d60e1c26a831d03ba020c13e835906e20eb43ff40ff8026075c26883b304f60ee420382e90c8e222445e8031072e04840998235084901de088801307fe19ec23d84d704f6053c1f2842309220772009c06d004a004c13d80ff00ee17245b640ff84f6260a055c5870f85004e00980aa81632eac18240138b7219e400940ad83b227ea055ca7b06be09ec34b406d822a0f5c036832b14f501b6036827b03e61264055406d8cee03fc2e485c300da045413d8adb0656105c24880ac80db0454036832b07ae172455982a3001501b613d806d078202b631580ab8cee1acc35a86250bee23a2036c1150cee09ec05686b30d6a18cc2f5812500da024405582e9030e26ec26b800a815709ec213406d84f6109c33b80ad04f61acc35a85eb0cc6189428781c105d202c40558ab511d200241cc8aaf0be60cf403682830f85049609287fe815b19dc13d8689026e04a405641378546086c33b827b022a1724005812991760d0c3f141258cee0e3a08ac5b907ad039e1e9828c81c718b431f89f90aad037e1ad884081b7268c3f840c781921eda061c20d059903061c4834e817f11d425e8c38817b0f8415d82b6817317e429740b58a620092057c1cd001102a6271848900c303840044033840e0aa40308765055a0394035848d0912070401982a480830d840044025804a010442184c903d5028606580bc8133043c01c864907c202bc06d84791615023e1b2800880a7014c09b4041804a01043e487f305ae210a040c0df045200e4043852912c6067a020c041004b00943cb4041810201043f9884300120384154820709461d14035812908c5020602080090102212443e84010c36210c34585af0249020602080718ae6002202fc33500120d740b48a2f0bf1010642187f3008215644244049801e08f2020c0250f2e0104402804909c60a22024c041100a00943cb89e30d1a07f433582cf064e10d43a3404190860104160899307e901060d5806502722d7442184bb02da0eb40bf804100be138c1fa404189ca300201dc1a7001100660e980098f56002408a401382be1a42004c6490012004c024803b05be0cec1bf8019041e08e40204019803200ec0098049001201c43cc82df0c92095400681d90a56071c19f81ed086a0d3c3438b1d018e054a01dc03b0d16186c1838305019607dc040403b802616bc024808f00761ec2047c00904a6) (ReplayFast.packedGroup 6 0xdc40008093036a0ec405180b701520c6401285d90272024407e802302f2036422d81730ea5008e43589a30046002c01384e3019e1a3429286d10c2e12cc112857101f20fba06cc179028a0d4a054c0a3036a057c27580d9064a148425884b302f202a4417845b07b60164218859b02c2112c33240b7807a042401284eb01b212c4259882f12120ef2053c86b0196268c18d802708fa0a540328b9706e205e405b821502be116c1218753076201ac0cd813e80032c1c1b983170e1a1bbc43589a30046002c22f80a71326000205ac29511a2098c1d54045820e1fb40a1810902d2057c24f819f016a05f40c28044820f002c3c881a3020e0a8c1b882fb08fe1f0c2638061015e05e4535816f027e10d40a280670121068e0af8169010e127c0d180b503b20644022cadb0796024200dca750586006c125804481f31c7c39182f70e0203e20f4c15501c6067a0f2c109007a05ac02181e282e701ac072820d05ba03ac1a5817283c700f408b819e83bf05540c483ce83bb07b41a841db814a0ccc3ca85d70bc503de0058802812b0bec117809517e102ce1b88385133e1fc203ac0751081023e323808f0d2901d60098075001602ca03ac3a7099203dc0ed882f00ba01d417d87ec81ef19f43238061117a023c1a6869880eb03dc02e87ed09e212cc32681ad098e21bc4c9842d0f860dc41bc807509fa0c7c23f41db89260fe426387c3009a0c6c3f641278a5e0e241e08126819303243db41d981c6059c0cf41cd81c607320ebc7c700061fc20b5c17502d602420eac59b07720b7c44f41a581c605540d04043821218dc07d80f5034a010a0e9c6471631074604b86e90f21073e03f860e829703bc0a980d6822b019c00440c98ffe032408583bf1682114a064c7ff03a2074c0648785173e200c14183668193074c08a88030296179c064414b839e045440181690cda21943ff8039001e09043248183088a2d040a5804914f1073e0e781d383861ffa0e8c1150191073e0e785a50b5e074453c85c50ffd074608a8803127e03ea0e7c5af022a200c3ff85c50b6e29e40e788550191073e08a8803127e02d208ac0290229022e030808a839b04740cf41cb82f209c401d812106ad069e0a2834e832f12ac0cb81a6838b05e40e241c9824205ba0e2c11d0a95070609c819e82e30ee40f3859b082e063401982d513661afa004c171001105ce0b9800882df05bc00441bd837a00220dfc1bf0011019e033800880d701ac00440e581ca00220b1c163001106e60e780088367072400441af839600220d5c36b0011037606e800880df01bc0044145828a00220b2c1650011051e0a38008834f1a7421e40258d7200920d1c6af004906863598024833f1ac4012419d8d6a00920c8c38d004906261028024830f08fc0124185873a00920bec39f004905d61ca802482d70e4c0124167874200920b0c5090049056e1c5802482ab0e4401241398bd60092097c5e5004900f601e8024823b0e6c01241178d860092089c6bb004904260ff802481f71a0401240f58cfe0092077c6610049038e331802481af12f444840c58cee0092053c2f102f9027632488ee8137002c0ba409780160272017c649005d01f632a849680ef00e41e84075896610ea02bc66d0d49011e343867480770c040c840318a8204e200fc6451011004610885fe8017002c05e8031002200ec00f800b036604bc1d8802505860b1415f86830f8e0eb436983630b2e03d43f88109010211bc0c2803f0a46115c1f0813a8063015c0aa803b0022002c22a8031036601f41d683710d06011c154844f07d6038c0ce40318016004401d80570c920aa401881d1030d015e00f800b0012034428180bc807715640054031840e0aa40cf848d014e164a008c031003e1b4c5af850301a609ac43a8371173e0024005864906fe00442c2803b03ee154c47b8551184a18dc31f80ee8077004401d85870062007c36981b316be140c069826b155621d41508b4b13460c1438a87191662186c17982c90d161b5403a809b0a361bec1c1811d024a03ea01dc00b0062007c3698b5f0a06034c13583de8023002c018801f0da62d7c28180d304d60f7c013801f0da600c40d9850301a6004418282f30daa1c3c140872316be09ac43a8aab16962cc430d868b0a36187c38c89a3054213fc2b5822702d6091c1c181a307dd0046018801f0da62d7c28180d304d6002c32481f70112004430b853d0a761b5c25640118062009c00f86d303662d7c28180d304d6002c32481f701122aac43a8011058e028c06c86d10a4a07942b5851b0d421a2c3378166802300c4013801f0da62d7c28180d304d6002c32481f701122aac43a82a1002201dc1ba846f049203140b3856b0cde0fc2019c32b004900c6005864902162134229863d019623bc010c3070b5e2e6a00fc00b097202f2005c01f0016002401081b309720ec41d686d30a06034c0ca857310810086085800b0012007c1d38031108200ec16187c30042009456586830066015a010c01f00760afc16283a700620084420403b8756007c005800915360ec40d784db089a29740128acb0fda1a0c019c3a30076198c3b6401f8016002400f809702220aa4341820705c2029c0198752812f007c0058009022206cc25c887507620dc415e850301960aa41038c31012e1d4c06b81f71346))) (q (q (ReplayFast.packedGroup 6 0x38c08180d709d61a3c032868d064a10bc0f04025835a138c42a84b316a22d7c34685250cde003621784fa800f0034012803b014a0ccc17d8385008a0b9c16f81d5025a0ae404180ff000d011619980a5070a0c9c04780950a5500ee012800d0ffe002c0858791066e016409e81230a6e00dc1f180870452151411d81010659009600987c3008a1e4414180051082004c01287c3008a1e4408583b900760b7c3368027082e13ac49f8b9d09ba0982022c7c3051200ee0128013098e1ffa006c7ed002601143f6802500a60b7c00682e706720a8c093400d80760032022cb770f2100ce19380ac801b00943f68053074e0014420866d0026009c3458b770f220b7c45189d916ba146c006837100ad00960128033008a1ffc19981890096077c3a0819102be0692025c15503120ccc05280e3038e14ac11788c50652053c17f81a502a60432022c033004a002c3c8804d066e016415184931746048c29b803707c600f41f9875280671fb401987ff004a0b9c43587ff0312009400980cb01a21e4419c88a305460f3c02a816a80672b2c0098033019e059a019c00b0f220a8c012846500b205c429b402580261f0c012803301c60554022804b05061e42025c3350172040447f4045804a062408583b9008a04e429581b6808b062419d860d076a0dbc08d841680671fb40098b770f2200941d388a300cd00963e18013000a21043ff8017004a27bc16183b1151a055c4f140259596002c3c88025008a00dc1dc82a301c6057c08e81cd034204e4097819100661afc20140458206052a012c005108200f402240178ffe1f0c00982650fd9004e0128013000a2104025801700a201ac3ff80a500bd01ae028804b002600140ac884080a3005c012805102a20462028c017004a1ffc0058791015e0cdc0308140802f012c00980051082005c028805f8a0a1e42028c05100be0092028c01700960014420801302b21ffa00bc0170032130200bc7c30096009400288410026009c3ff800b0f2202bc151809b01560ee400b80e680970094071804b00a20554199815f05f62fc40a880b503720b941e34051809600943ff800b0f220cdc03081410ffe012c012800b0f220cdc07181b3037a15a2025c06b000a210400987c313de01443c889e109be01b45b9804a80a301bc3ff8117004a0544028406f802627bc3e1801b00d70094035818902aa057c0a880f9043901ae01287ff00161e440578061054629ac565842300f600cc04f8ada804b009400288410fda004c035826f0f21009601280051082004c013806b0f22002c3ff803b003205444ec893f017610cc2d8837115ba104a035c0250fda001442080130076014c0a880ac80a70c6c3ff403b80761fb2012c7ed000a210400980250f2209bc3c882f10026014c01d40678312079a029c00b0ffe00640c4800b0ffe0c1c065815b02a205bc1e681450e8100ee4f587c2804b1fb400980250ffe00ec3f6800501bd00ee0578acb03cd00960308013035e045c4f587c306720b9c1e7837100a605aa009c01300161e4403580051082009c012831b0fda00a4417866908ea12fc08184a909d624fc5f189d916be146a014c66d024a04c434640258026002c3c88179005206cc0de8091030a0b44012402982be03840144023823a10e2009c0130ffe010401183b7078a06e40df809103da0d3c090814702ca01d410c40238ffe010419d803b01ba03943a9830104e2072c343802306de01bc14d403b8ffe010406c81c900470cec0208adb0d0a09d41da803b0536008c03380c080271ffc00981b9037e02442248041071207b41a78121028e059413f80758186111c3a940138ffe004c3ff8041079a00a42248271034d00960af845b03da00941a7830302ca058c407877501d501ae0358074811f0b6419983c680eb01d43ff8019008200a422d825d0c4e18e4343822a805300a406e80e50ea501d63ff8019002701041c4801306920452035c00b0f2202bc1518061078629ac0e5802982f205bc09f814700d5004e0338115027e04840a380e500761d4a002c029000a1ffc00981610d1201d4062800b0f2203cc3f680e3011e06b417d811d039a06844cd87c3066e10644be819308860d62047c0050ffe1a2403a80c5011d03ce0b080050ffe004c3448075018a023c0b482bf02d9033e079886b13460dd406780d502fd05b64bb816c82d3004c00287ff0d1201d40628993011d059e1d880f310d605ec4d14161805200143ff86470d1201d406281f0823700cc56d40058d920012070c30103950026090811500120e24149834e800b0584070817303a205840d581670fda0ccc00281b9037e197408d416785e205a40b3879082e705840b981690f22031417888bb156e06aa0b9c7710fd905a6374816081c30d7c0b080e1056a1e443f682f102cf01c418341618f8605840b387910cfa0a0c047416786be1f0c0b089eb00a21fb20b0c40906220be420581d315b5050e2cd87bf00b210aa083c033034903f62ec8003007903e60a28019036103be0af819d033e03bc0c940d980de04fa035c06b0ea502de0dc83c6816b1f9c0a280908153194c51e40a78372024204fc12f0399024e0b38328804b057c0c281dc804705e4090814715b61d4c13a806b05350006583800107560eb404f80b480030c6c053815f0f8621ac065800b0f22) (ReplayFast.packedGroup 6 0xe1403a848f019e18cc0038151043a2eec0f74009800e193c009830d00ea0e9c020801f0196039406e849d055a106c39d842507aa161c53f80090cda0234008875d0cd212f40294011800e193c03e82db1021002607182fb0046057c5204003800e003c00187950fe21f1c17882230152040a001c08300ea000c2588b2710a1000e0078003009a01643c14003801e020c03a80410006041c06b80090185000e041800300be0042001c0070c9e007c06580e500aa037417883090e7608040fc824510ee29fc00182ab0269007e041801180ea123c3198075091e203c31e863908ee0ab4086803106de2902007c0f9001e007c02580f900f6020c03a893f0b5e004405a80b7091e03741ec401f80ae0052009c4b9003d003e009800f0065005607c808300ea005200fc85100be02fa007c065001d0056077848f013e0ab2009c07b010601d40208119015e042c06080910c6218dc31f8a410013048400481b9037e0e24028400f806a013409b4007820201c40078109000e00e400f80150992004a00fc06b000d004e03a8477008e03fc05d8424801f00e4009808700e2003c036801580ea00e403f811d0089003e0428007801e001c1d4800b002a19f404080c8802b0cbc003c01f001e01d4003802900561e1400a877f00ce006e0fe801a802b007c00a800e8057021c0aa8117007a01fc0f18077008500a60038049001d001e00f800f0016001c064801582be0202003c015005201d40078069003e01bc0aa8189000e1afc02d80990055016e02d80fc8057003c00f806f02aa062400386bf00ea01a40438039012a024c0fb8079060a0bbc0c7830b0196123c31c81a503d2064412c8b488053005400f804d00550056007801f002a0dbc1da801f02be003c0438075158a003c043807500722df200ac039021a021c03a82fb005211dc15680b9046e041c0a480148093021c01c804906de0ed403686128093021c17d8039021a01d403f8089012a041c15680c50c850116024805b01e5007e00780f50b5e021c01c893f00da046a007c01f001d00ee08980aa805703d43ca800b1006046c07d803a803f00ac00f81f700ba07dc0224035806a1e0a00fc01f005501764d18782801f037c4fc8027001e1f8202cc9eb0efd01365af80728053057c3214013802600a43f8831b100500a60338013005601d402687e102b229cc04580290fd10136015801314e6017403a808b06361fea015c01307da002c3f08803019227e403a85f101c1004e00980df03ee036a009c013009a028406a81f7005624fc2d985b100b100ae035802b016102861d3806714e60aca026c9f901a9004e02687f105e21e540388ab70fe2028416f80130fe1028602e810280270bc443e87c705ce1e543f882f100ea0c1c05088330166004a026c0d503ee01344d18b4d0f05035603a893f0b5e035207fc68701fd0166182830b16ba0162000c823000104760c18000806300c4000411b8dfe0002044c089000102060408000805f00bc00040bf817e000208cc20f000104562898000821f0d14000410d8986000203bc0770001042e2308000820f082c000410384ce0002080c559000103fe1588000810b021400040fd8532000207cc209000103d60e1800081e7145400040ef861e0002075c49b00010126024800081cf043c000401f803e0002070c18b000100e601c800081bf0efc00040d988a6000206bc2b7000103562228000819f1254000401180220002062cb1d0001027604e800081872b0c00040c182ba000205ec481000102ee4a680008173116400040b795ce000205acbf5000102be46d8000815b2f3400040ab961a0002053c3dd000102961aa800081470534000409f8422000204dc595000102662e28000812b153c00040938aae0002048c5530001023e2a1800081070f84000407b8b32000203ac649000101c61ef800080df062407d810680db0004324812880d702640004067817a0002007c0010072003c0c1803d022e079417581ce80cb24cc000405f81ca03743c3405985e6066202bc0dd01ca1ee202ac0dd01ca1e82029c1970949014604881ed069d013e07181da807700f408481e302ea17e401d404d80560c12025c15102b6057c071833317e2087417d8145016a1d0405b403385ce045c0ad815f02a200cc1e6863511ba06e41a880ef016a09dc221404580e20c2a019c11702be056c0a88045079a06840c680a6804f002c3c14019953a03142534017973e031a009c01902a20f32003c10901ea061c0cf400581c608bc049400180260014420800714e6000400b8007000a21040098b9f0f220ce401382e7022e056c4b986e30122011431286330285009e00288410026005c0038b9f00661e42000c017048200144208013000e138c01387ff001606b43c88001009a12cc4bb868d13a614941d8886f0c3203540518195054204ac26540018ffe001c00288410026005c12087ed0002264c43782c508bd00063ff8007000a210400087ec808b057c0c281c0802f00144208013000e29cc3e180051082004c00384e313c2005c0028841000e004c5cf8791008a1fb419a8117009d011600b87c3022e001c07e89eb067600ec506837101de057c19388dd033d00ee08b807f039e09e40f24017800e004c002884114e600144208013000e1f0c3ff8025105e002c3c884e3002e)) (q (ReplayFast.packedGroup 4 0x32c05f878c800b00143ca40178002001c32780130022002c05e877f0682161c4d58017004e001c071815f0389005e07680068017002c009c067000200440098785000201344018a9d0155004e0338001017a004400980191005004e00080130f09004600083ed0022019c00083ed009a02f4005801380021a2400b4011800a002c016400581ee00061978067000e000400280e70f8e1324041807501d610c406c8115055a032c54680d6801f1324041800e80030014000810f0106138c34785af1412028a007c09b005d00160328001000a1e5441988510352034400887c7001e0a0c2f1811f064e03a401f83850026001c071815f03dd004e003808309e2148c22b809b027500460008b1f0fe2025c02740058002001404184e30026278c0fb809b0149001600380f9010601ec0008065006e004419982e70b1a02b45cf878705fe29cc07180050209004604184e3173e1e0c17883050d1e07dc2d78090801f001c3f884b90f8e075c32d81810612018c53f8176801302fc06589ce8003019c00080038992018406c400180ea003c0018009070a0544099801101ca015c06e800104ba029c55c4011810602fc00840098012023c04180650022032c010809c8013020c00480650022013402f401393c2274c347868d0efe0334069828a8023) (ReplayFast.packedGroup 3 0x67000600040068821000e00240018001001a0b0c2c381fd076221f4546824d04a20bd4110801d10ae0b8a001c101000a001c00180e70f8d000600080030202200a001c003001a002c27189e080170004003858704821a2406382c30375000e005800d000626d44c9861b060a0a1442a400380060012006c00f0009002e0008007000a039c3db4009822200160338009000a004401d40098026005c00581ad09c6002442889b516be0ec429288550cde0b14006400b802e004c008800b002a006c3bf4015801603e402f8014802f019c00b80f10009005e00b80130ada02f43bf89cf004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469649 : (runProg 6 (evenMask 217) (s2469649,get4 s2469649 0) p2469649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h50 h58 h60 h64 h90 h93 h100 h106 h110 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u190 := (R Z3876 u210 210)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469649 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z878 26),(R u100 Z1865 100),(R u120 Z2902 120)⟩,⟨(R u71 Z320 71),Z1077,(R u106 Z2145 106),(R u121 Z3143 121)⟩,⟨Z525,(R u121 (R u93 Z1279 93) 121),Z2411,Z3430⟩,⟨(R u7 Z722 7),(R Z1574 u29 29),Z2645,Z3941⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4121 u50 50),(R u1 Z40 1),(R u1 Z40 1)⟩,Z924,(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨(R u7 Z343 7),(R u7 Z1137 7),(R Z2195 u171 171),Z3231⟩,⟨Z573,Z1374,(R (R Z2459 u64 64) u176 176),Z3645⟩,⟨Z764,Z1597,(R u37 Z2706 37),Z3967⟩⟩,⟨⟨⟨Z155,(R Z4156 u50 50),Z155,Z155⟩,Z970,(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨(R u65 Z418 65),Z1187,(R u100 Z2254 100),(R u120 Z3298 120)⟩,⟨Z598,(R (R Z1446 u90 90) u124 124),(R u121 Z2519 121),Z3752⟩,⟨Z788,Z1650,Z2788,Z3992⟩⟩,⟨⟨(R Z270 u5 5),Z1017,(R u100 Z2050 100),(R u121 Z3037 121)⟩,⟨(R u106 Z479 106),(R u120 Z1223 120),Z2344,Z3328⟩,⟨(R (R Z678 u30 30) u142 142),(R u93 Z1534 93),Z2606,Z3898⟩,⟨Z809,(R u106 (R u100 Z1752 100) 106),(R Z2830 u56 56),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u100 Z1869 100),(R u120 Z2907 120)⟩,⟨(R u71 Z328 71),(R (R Z1098 u30 30) u150 150),(R (R u106 Z2165 106) u110 110),Z3158⟩,⟨Z538,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2420,Z3469⟩,⟨(R u71 Z736 71),(R u93 Z1582 93),(R u120 Z2674 120),Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z940 u3 3),(R u101 Z1901 101),(R u121 Z2932 121)⟩,⟨(R u71 Z364 71),(R u7 Z1148 7),Z2219,(R (R Z3235 u64 64) u191 191)⟩,⟨Z578,Z1389,Z2471,Z3665⟩,⟨Z771,Z1614,(R u101 Z2740 101),Z3973⟩⟩,⟨⟨⟨Z179,Z4167,Z179,Z179⟩,Z982,(R u37 (R u7 Z1971 7) 37),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z436,(R Z1205 u56 56),(R u106 (R u100 Z2264 100) 106),(R u120 Z3305 120)⟩,⟨Z632,(R u93 Z1489 93),(R u121 Z2532 121),Z3810⟩,⟨Z795,Z1654,(R u120 Z2793 120),Z3998⟩⟩,⟨⟨Z288,Z1021,(R u120 (R u100 Z2056 100) 120),(R u121 Z3041 121)⟩,⟨Z493,(R u120 Z1227 120),(R Z2354 u42 42),Z3373⟩,⟨Z684,Z1541,(R Z2615 u179 179),Z3910⟩,⟨(R u65 Z843 65),(R u106 Z1756 106),(R u120 Z2839 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R u37 Z1879 37),(R u120 Z2911 120)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1109,(R (R u106 Z2169 106) u110 110),(R Z3205 u110 110)⟩,⟨Z546,Z1353,Z2433,Z3501⟩,⟨(R u71 Z745 71),Z1586,(R u120 Z2680 120),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨(R u71 Z368 71),(R u71 Z1167 71),Z2223,Z3259⟩,⟨Z583,Z1393,(R Z2484 u110 110),Z3689⟩,⟨Z776,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2762,Z3979⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u26 Z452 26),(R u120 Z1212 120),(R u101 Z2313 101),Z3317⟩,⟨(R u93 Z644 93),(R u93 Z1495 93),Z2589,Z3821⟩,⟨Z799,Z1658,Z2797,Z4006⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1054 93),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨Z503,(R u57 (R u26 Z1239 26) 57),Z2388,Z3386⟩,⟨(R Z702 u110 110),Z1553,(R Z2620 u179 179),Z3924⟩,⟨(R u65 Z853 65),(R (R (R Z1788 u3 3) u33 33) u36 36),Z2858,Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R Z914 u90 90),(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨(R u7 Z339 7),Z1124,Z2188,(R Z3209 u110 110)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),Z2439,Z3609⟩,⟨(R u71 Z751 71),(R u93 Z1591 93),(R u100 Z2689 100),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),(R u60 Z2242 60),Z3263⟩,⟨Z594,Z1437,Z2488,Z3742⟩,⟨Z780,Z1644,(R u120 Z2781 120),Z3986⟩⟩,⟨⟨(R u100 Z187 100),Z1004,Z2026,(R u57 Z3012 57)⟩,⟨Z467,Z1219,Z2332,Z3322⟩,⟨Z667,(R u93 Z1499 93),Z2593,Z3854⟩,⟨Z803,(R u101 (R u65 Z1704 65) 101),Z2806,(R Z4011 u50 50)⟩⟩,⟨⟨(R u7 Z315 7),(R u93 Z1064 93),(R u121 (R u106 Z2100 106) 121),(R u121 Z3136 121)⟩,⟨(R Z515 u3 3),(R u57 Z1251 57),Z2404,Z3420⟩,⟨(R u7 Z710 7),Z1562,Z2641,Z3936⟩,⟨(R u26 Z866 26),(R u100 Z1846 100),(R u120 Z2890 120),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4077,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z881 26),(R u100 Z1866 100),(R u120 Z2903 120)⟩,⟨(R u71 Z321 71),Z1088,(R u106 Z2147 106),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z529,(R u121 (R u93 Z1280 93) 121),Z2412,Z3443⟩,⟨(R u7 Z723 7),(R Z1579 u29 29),Z2646,Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z344 7),(R u7 Z1139 7),Z2201,(R (R Z3232 u64 64) u191 191)⟩,⟨Z574,Z1377,(R (R Z2460 u64 64) u176 176),Z3651⟩,⟨Z765,Z1598,(R u101 Z2729 101),Z3969⟩⟩,⟨⟨⟨Z158,(R Z4157 u50 50),Z158,Z158⟩,Z971,(R Z1957 u110 110),(R u121 Z2945 121)⟩,⟨(R u65 Z421 65),Z1193,(R u100 Z2258 100),(R u120 Z3299 120)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1476 93),(R u121 Z2523 121),Z3754⟩,⟨Z790,Z1651,(R u120 Z2790 120),(R Z3993 u50 50)⟩⟩,⟨⟨Z284,Z1018,(R u120 Z2053 120),(R u121 Z3038 121)⟩,⟨(R u106 Z481 106),(R u120 Z1224 120),Z2345,Z3351⟩,⟨Z679,(R u93 Z1535 93),Z2607,Z3900⟩,⟨Z811,(R u106 (R u100 Z1753 100) 106),(R u120 Z2833 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u100 Z1870 100),(R u120 Z2908 120)⟩,⟨(R u71 Z330 71),(R (R Z1100 u30 30) u150 150),(R (R u106 Z2166 106) u110 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z540,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2427,Z3488⟩,⟨(R u71 Z739 71),(R u93 Z1583 93),(R u100 Z2676 100),Z3950⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121)⟩,⟨(R u71 Z365 71),(R u7 Z1149 7),Z2220,(R (R Z3236 u64 64) u191 191)⟩,⟨Z580,Z1390,Z2480,Z3666⟩,⟨Z772,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2742 101),(R Z3974 u50 50)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2999⟩,⟨Z440,(R Z1206 u56 56),(R u100 Z2267 100),Z3306⟩,⟨(R u93 Z635 93),(R u93 Z1490 93),Z2537,Z3813⟩,⟨Z796,Z1655,(R u120 Z2794 120),Z4000⟩⟩,⟨⟨Z290,Z1022,(R u120 Z2057 120),Z3105⟩,⟨Z496,(R u120 Z1228 120),Z2382,Z3382⟩,⟨Z690,Z1542,(R Z2616 u179 179),Z3914⟩,⟨(R u65 Z845 65),(R u106 Z1758 106),(R u120 Z2841 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u37 Z1880 37),(R u57 Z2919 57)⟩,⟨Z334,Z1112,Z2170,Z3206⟩,⟨Z553,(R (R Z1362 u28 28) u155 155),Z2434,Z3545⟩,⟨(R u71 Z746 71),Z1588,(R u100 Z2683 100),Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨(R u71 Z369 71),(R u71 Z1169 71),(R u60 Z2229 60),Z3260⟩,⟨Z584,Z1425,(R Z2485 u110 110),Z3691⟩,⟨Z777,Z1634,Z2773,Z3980⟩⟩,⟨⟨Z184,Z998,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u26 Z454 26),Z1213,(R u101 Z2316 101),Z3318⟩,⟨(R Z647 u69 69),(R u93 Z1496 93),Z2590,Z3823⟩,⟨Z800,(R u101 (R u65 Z1692 65) 101),Z2798,Z4007⟩⟩,⟨⟨(R Z296 u69 69),Z1056,(R (R Z2086 u33 33) u42 42),(R u57 Z3116 57)⟩,⟨Z509,(R u57 (R u26 Z1244 26) 57),Z2389,Z3390⟩,⟨(R Z703 u110 110),Z1558,Z2627,Z3926⟩,⟨(R u65 Z856 65),(R u100 Z1799 100),(R u120 Z2886 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4118,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z915 u90 90),(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨(R u7 Z340 7),Z1126,(R Z2191 u171 171),(R Z3210 u110 110)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1366 u28 28) u155 155),Z2448,Z3610⟩,⟨Z758,(R u93 Z1592 93),(R u120 (R u100 Z2692 100) 120),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨(R u1 Z396 1),(R u71 Z1175 71),(R u106 Z2250 106),(R u120 Z3292 120)⟩,⟨Z595,(R (R Z1442 u90 90) u124 124),(R u57 Z2499 57),Z3743⟩,⟨Z782,Z1646,(R u120 Z2783 120),Z3988⟩⟩,⟨⟨Z188,Z1005,(R (R Z2034 u36 36) u56 56),(R u57 Z3014 57)⟩,⟨(R u106 Z470 106),Z1220,Z2333,Z3323⟩,⟨(R (R Z673 u30 30) u142 142),(R u93 Z1528 93),Z2594,Z3866⟩,⟨Z804,(R u106 (R u100 Z1749 100) 106),Z2817,Z4012⟩⟩,⟨⟨(R u7 Z316 7),(R u93 Z1067 93),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R Z519 u3 3),(R u121 (R u93 Z1274 93) 121),Z2406,Z3424⟩,⟨(R u7 Z713 7),Z1563,Z2642,Z3938⟩,⟨(R u26 Z869 26),(R u100 Z1847 100),(R u120 Z2896 120),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u50 50),(R u100 Z1867 100),(R u120 Z2904 120)⟩,⟨(R u71 Z322 71),Z1089,(R u106 Z2152 106),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z531,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2414,Z3445⟩,⟨(R u7 Z725 7),(R u93 Z1580 93),Z2647,Z3945⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u101 Z1898 101),(R u121 Z2930 121)⟩,⟨(R u71 Z361 71),(R u7 Z1143 7),Z2217,(R (R Z3233 u64 64) u191 191)⟩,⟨Z575,Z1384,(R (R Z2461 u64 64) u176 176),Z3661⟩,⟨Z768,Z1604,(R u101 Z2734 101),Z3970⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4160,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z973,Z1958,(R u121 Z2977 121)⟩,⟨(R u65 Z424 65),Z1196,(R u106 (R u100 Z2260 100) 106),Z3300⟩,⟨(R u93 Z628 93),(R u93 Z1485 93),(R u121 Z2525 121),Z3756⟩,⟨Z791,Z1652,(R u120 Z2791 120),Z3994⟩⟩,⟨⟨Z285,Z1019,(R u120 (R u100 Z2054 100) 120),(R u121 Z3039 121)⟩,⟨(R u106 Z484 106),Z1225,Z2349,Z3352⟩,⟨Z680,(R u93 Z1536 93),Z2610,Z3902⟩,⟨(R u1 Z814 1),(R u100 Z1754 100),(R u120 Z2834 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z902,(R u37 Z1873 37),(R u120 Z2909 120)⟩,⟨(R u71 Z331 71),Z1105,(R u106 Z2167 106),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z541,Z1341,Z2430,Z3489⟩,⟨(R u71 Z740 71),Z1584,Z2677,Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u37 Z1907 37),(R u121 Z2934 121)⟩,⟨(R u71 Z366 71),(R u71 Z1161 71),Z2221,Z3251⟩,⟨Z581,Z1391,(R Z2482 u110 110),Z3668⟩,⟨Z774,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2748,Z3975⟩⟩,⟨⟨Z181,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u26 Z443 26),Z1209,Z2276,(R u120 Z3310 120)⟩,⟨(R u93 Z637 93),(R u93 Z1493 93),Z2577,Z3816⟩,⟨Z797,Z1656,(R u120 Z2795 120),Z4002⟩⟩,⟨⟨Z291,Z1023,Z2064,(R u57 Z3106 57)⟩,⟨Z499,Z1229,Z2383,Z3384⟩,⟨Z699,Z1546,(R Z2618 u179 179),Z3919⟩,⟨(R u65 Z847 65),Z1765,Z2843,(R Z4044 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z911 u90 90),(R u37 Z1885 37),(R u57 Z2922 57)⟩,⟨(R u7 Z336 7),Z1121,Z2183,(R Z3207 u110 110)⟩,⟨Z557,(R (R Z1363 u28 28) u155 155),Z2435,Z3547⟩,⟨(R u71 Z748 71),Z1589,(R u120 (R u100 Z2685 100) 120),Z3958⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,Z954,(R u37 Z1914 37),(R u121 Z2938 121)⟩,⟨Z386,(R u71 Z1171 71),Z2230,Z3261⟩,⟨Z586,Z1426,Z2486,Z3699⟩,⟨Z778,Z1641,(R (R Z2776 u50 50) u56 56),Z3982⟩⟩,⟨⟨(R u100 Z185 100),Z999,(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57)⟩,⟨(R u26 Z457 26),(R u120 Z1215 120),(R u101 Z2317 101),Z3319⟩,⟨Z652,(R u93 Z1497 93),Z2591,Z3824⟩,⟨Z801,(R u101 (R u65 Z1698 65) 101),Z2799,Z4009⟩⟩,⟨⟨(R u7 Z304 7),(R u93 Z1058 93),(R u121 (R u106 Z2093 106) 121),(R u57 Z3117 57)⟩,⟨Z512,(R u57 (R u26 Z1245 26) 57),Z2392,Z3412⟩,⟨(R Z704 u110 110),Z1559,Z2636,(R Z3928 u50 50)⟩,⟨Z859,Z1817,(R u120 Z2887 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z916 u90 90),(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨(R u7 Z341 7),Z1128,(R Z2193 u171 171),Z3211⟩,⟨(R (R Z571 u28 28) u140 140),Z1369,(R (R Z2456 u64 64) u176 176),Z3613⟩,⟨Z761,(R u93 Z1594 93),Z2700,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨(R u1 Z401 1),Z1182,(R u106 (R u100 Z2251 100) 106),Z3293⟩,⟨Z596,(R (R Z1443 u90 90) u124 124),(R u57 Z2503 57),Z3745⟩,⟨Z785,Z1647,Z2784,Z3989⟩⟩,⟨⟨Z247,Z1007,(R u100 Z2048 100),(R u57 Z3015 57)⟩,⟨(R u106 Z473 106),(R u120 Z1221 120),Z2339,Z3324⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1529 93),Z2600,Z3868⟩,⟨Z805,(R u100 Z1750 100),Z2824,Z4015⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1072 u69 69),(R u121 Z2106 121),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z520,(R u121 Z1276 121),Z2408,Z3425⟩,⟨(R u7 Z714 7),Z1571,Z2643,Z3939⟩,⟨(R u26 Z875 26),(R u100 Z1851 100),(R u120 Z2899 120),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R u100 Z1868 100),(R u120 Z2906 120)⟩,⟨(R u71 Z327 71),(R (R Z1097 u30 30) u150 150),(R (R u106 Z2164 106) u110 110),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z535,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2418,Z3446⟩,⟨(R u71 Z733 71),(R u93 Z1581 93),(R u60 Z2656 60),Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z938 u3 3),(R u101 Z1899 101),(R u121 Z2931 121)⟩,⟨(R u71 Z362 71),(R u7 Z1146 7),Z2218,(R (R Z3234 u64 64) u191 191)⟩,⟨Z577,Z1388,Z2468,Z3663⟩,⟨Z770,Z1606,(R u101 Z2736 101),Z3972⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4161,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z976,(R u37 (R u7 Z1962 7) 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u65 Z431 65),Z1199,(R u106 Z2262 106),(R u120 Z3304 120)⟩,⟨(R u93 Z631 93),(R u93 Z1487 93),(R u121 Z2529 121),Z3757⟩,⟨Z794,Z1653,(R u120 Z2792 120),Z3997⟩⟩,⟨⟨Z287,Z1020,(R u100 Z2055 100),(R u121 Z3040 121)⟩,⟨(R Z487 u90 90),(R u120 Z1226 120),(R Z2351 u42 42),Z3372⟩,⟨Z683,Z1540,Z2613,Z3906⟩,⟨(R u65 Z840 65),(R u106 Z1755 106),(R u120 Z2837 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4092 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,(R u37 Z1875 37),(R u120 Z2910 120)⟩,⟨(R u71 Z332 71),Z1107,(R (R u106 Z2168 106) u110 110),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z545,Z1352,Z2432,Z3500⟩,⟨(R u71 Z742 71),Z1585,(R u120 (R u100 Z2679 100) 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4141 u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨(R u71 Z367 71),(R u71 Z1163 71),Z2222,Z3258⟩,⟨Z582,Z1392,(R Z2483 u110 110),Z3670⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z3978⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u26 Z446 26),Z1210,(R u37 Z2278 37),(R Z3313 u124 124)⟩,⟨(R u93 Z641 93),(R u93 Z1494 93),Z2588,Z3820⟩,⟨Z798,Z1657,Z2796,Z4004⟩⟩,⟨⟨Z293,(R u93 Z1051 93),(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨Z500,Z1235,Z2385,Z3385⟩,⟨(R Z701 u110 110),(R Z1552 u90 90),(R Z2619 u179 179),Z3920⟩,⟨(R u65 Z849 65),(R (R (R Z1787 u3 3) u33 33) u36 36),Z2850,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z912 u90 90),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2923 57)⟩,⟨(R u7 Z337 7),Z1123,Z2185,(R Z3208 u110 110)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1364 u28 28) u155 155),Z2436,Z3550⟩,⟨(R u71 Z749 71),(R u93 Z1590 93),(R u120 Z2686 120),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u37 Z1915 37),(R u121 Z2939 121)⟩,⟨Z387,(R u71 Z1172 71),(R u60 Z2233 60),Z3262⟩,⟨Z593,Z1428,(R Z2487 u110 110),Z3701⟩,⟨Z779,Z1642,(R u120 Z2780 120),Z3984⟩⟩,⟨⟨(R u100 Z186 100),Z1002,Z2011,(R u57 Z3011 57)⟩,⟨(R Z462 u42 42),(R u120 Z1217 120),(R Z2325 u110 110),Z3321⟩,⟨Z665,(R u93 Z1498 93),Z2592,Z3825⟩,⟨Z802,(R u101 (R u65 Z1703 65) 101),Z2804,Z4010⟩⟩,⟨⟨(R u7 Z306 7),(R u93 Z1060 93),(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨(R Z514 u3 3),(R u57 Z1250 57),Z2394,Z3413⟩,⟨Z705,Z1560,Z2639,Z3930⟩,⟨Z864,(R u100 Z1845 100),(R u120 Z2888 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4120 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨(R u7 Z342 7),(R u7 Z1135 7),(R Z2194 u171 171),Z3226⟩,⟨(R (R Z572 u28 28) u140 140),Z1373,(R (R Z2458 u64 64) u176 176),Z3644⟩,⟨Z762,(R u93 Z1595 93),(R u37 Z2703 37),Z3965⟩⟩,⟨⟨⟨Z141,(R Z4153 u50 50),Z141,Z141⟩,Z969,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨(R u65 Z415 65),Z1184,(R u106 Z2253 106),Z3294⟩,⟨Z597,(R (R Z1444 u90 90) u124 124),(R u121 Z2516 121),Z3746⟩,⟨Z787,Z1649,Z2786,Z3991⟩⟩,⟨⟨(R Z269 u5 5),Z1012,(R u120 (R u100 Z2049 100) 120),(R u121 Z3036 121)⟩,⟨Z477,Z1222,Z2343,Z3327⟩,⟨(R (R Z676 u30 30) u142 142),(R u93 Z1530 93),Z2604,Z3896⟩,⟨Z808,(R u100 Z1751 100),(R Z2829 u56 56),Z4016⟩⟩,⟨⟨(R u71 Z319 71),Z1076,(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨Z522,(R u121 Z1277 121),Z2409,Z3427⟩,⟨(R u7 Z719 7),Z1572,Z2644,Z3940⟩,⟨Z876,(R u100 Z1852 100),(R u120 Z2900 120),(R Z4073 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469649 ok2469649)
