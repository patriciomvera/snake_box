import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2470728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597622) (lf 155653) (lf 155653)) (lf 55528357404677) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 59926672416805) (lf 1777813) (lf 1024108)) (node (lf 86321931657349) (lf 106114751733905) (lf 123710025162911) (lf 3244331)) (node (lf 4228112407) (lf 35738289045536) (lf 7047028777) (lf 85772107743256))) (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (lf 1324083581899038754) (lf 1053962173398220994) (lf 9372026984762366017742)) (node (node (lf 647215) (lf 138553901154406) (lf 647215) (lf 647215)) (lf 3288719399) (lf 5973401625) (lf 141304359002337)) (node (lf 7896026205551422750854) (lf 12282290327) (lf 9445746397715736690848) (lf 3162443)) (node (lf 35736342732825) (lf 9445602264933595545776) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 11074183301) (lf 15302418532) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 1695823) (lf 141303419314385)) (node (lf 5436088337) (lf 1450033) (lf 6376087579) (lf 3252619)) (node (lf 6789122479188201341064) (lf 12953559197) (lf 127558718357668) (lf 3309923)) (node (lf 106113677893785) (lf 11953940561512599404548) (lf 68726792478765) (lf 139648446742556))) (node (node (node (lf 9740061028098951421956) (lf 138551887888456) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8560118005452542083208) (lf 62128917192721) (lf 2089175)) (node (lf 10134659219) (lf 62126769446929) (lf 16980222109) (lf 3326223)) (node (lf 1286173) (lf 17114341567) (lf 57731273498665) (lf 11275395112)) (node (lf 11476983971) (lf 44535120453701) (lf 132507057873069) (lf 12215222316)))) (node (node (node (node (lf 548899) (lf 14362787926) (lf 548899) (lf 548899)) (lf 125905424130211) (lf 745551) (lf 62129856897071)) (node (node (lf 9887797121270329483268) (lf 138552827412566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390292645) (lf 1761367) (lf 16980484285)) (node (lf 702645114753925252) (lf 417827) (lf 1843297) (lf 3326257)) (node (lf 10805829783) (lf 141300197744829) (lf 132506789404873) (lf 105563317338136))) (node (node (node (lf 4630585349) (lf 131954281152576) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 5436448781) (lf 1974385)) (node (node (lf 1695889) (lf 139654889193596) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 5973286937) (lf 141304358772929)) (node (lf 396334361072549908) (lf 101717107875993) (lf 7181492323) (lf 3293515)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 8255299691) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 16107724912) (lf 1237127) (lf 1237127)) (lf 468400752277356552) (lf 909391) (lf 8892402629997261095088)) (node (lf 11879456905) (lf 35737416622121) (lf 1843419) (lf 3350935)) (node (lf 7969822190145161576584) (lf 16980091037) (lf 61029808365639) (lf 3309933)) (node (lf 106113677861009) (lf 13490495621) (lf 68727060930637) (lf 11274838056))) (node (node (node (lf 92918464454789) (lf 15033172047) (lf 92918464454789) (lf 92918464454789)) (lf 1342130966160039970) (lf 132506252353741) (lf 1761463)) (node (lf 1220629) (lf 97318524526761) (lf 69825498701915) (lf 3211543)) (node (lf 17594132414484) (lf 140200686117039) (lf 7047274569) (lf 1105987)) (node (lf 55528088969251) (lf 3837319128084159971396) (lf 139104396091621) (lf 109962706092076)))) (node (node (node (node (lf 1335429) (lf 16107618416) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 1695949) (lf 110621361578709332567638062)) (node (node (lf 112711552868493) (lf 131956428636256) (lf 112711552868493) (lf 112711552868493)) (lf 130303739076749) (lf 423386749323493398) (lf 69827243532351)) (node (lf 1252017190694215698) (lf 3355738132) (lf 53332622835744) (lf 3350935)) (node (lf 14966579355) (lf 106115557171361) (lf 132506789388457) (lf 10201194520))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 14027432133) (lf 62129722499121)) (node (lf 1695919) (lf 12819243183) (lf 119311441666201) (lf 141303419248833)) (node (lf 88520954929301) (lf 105565532782744) (lf 59930430971941) (lf 3244369)) (node (lf 53330676293649) (lf 680003) (lf 16040943787) (lf 10469629980))) (node (node (node (lf 22541129293829) (lf 17047249022) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824393) (lf 1958095) (lf 1007715)) (node (lf 14027202705) (lf 26941055115281) (lf 1843405) (lf 3293449)) (node (lf 10671595675) (lf 1564735) (lf 468430992672604198) (lf 3285391)) (node (lf 8264866511433774596240) (lf 8412634141899923931268) (lf 68726792429613) (lf 13892911144))) (node (node (node (lf 110512261111941) (lf 15435874383) (lf 110512261111941) (lf 110512261111941)) (lf 129204227498147) (lf 132506252353681) (lf 8389615707)) (node (lf 15944596496389) (lf 132503030849705) (lf 69825498701855) (lf 3178785)) (node (lf 10537361557) (lf 17114325175) (lf 62129454227529) (lf 1695879)) (node (lf 3020234789) (lf 3837319128084159954952) (lf 139104396091565) (lf 123156845821996)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 1026915284114751620) (lf 1925327) (lf 132507192090799)) (node (node (lf 918828892453707908) (lf 131956697071716) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486540) (lf 6510288983) (lf 69827176415294)) (node (lf 118207768879251) (lf 12416639127) (lf 15101321425) (lf 3342661)) (node (lf 35736342749209) (lf 141300197695665) (lf 1080992019110461608) (lf 125354526933016))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 15906480325) (lf 508966138500743216)) (node (lf 2214731785) (lf 12819226791) (lf 123709622395033) (lf 3162371)) (node (lf 119307280507017) (lf 104466222497946) (lf 486444291670442020) (lf 3211615)) (node (lf 106113677910169) (lf 1613893) (lf 68727060930667) (lf 125354795368476))) (node (node (node (lf 22541666230281) (lf 123158724870216) (lf 22541666230281) (lf 22541666230281)) (lf 128105521225897) (lf 62128917192781) (lf 811059)) (node (lf 1812111379) (lf 62125695672337) (lf 16980385949) (lf 3211535)) (node (lf 120407194820755) (lf 1432213954964602910) (lf 1908841) (lf 3187075)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 110016824881924623630434348) (lf 126455112319016))) (node (node (node (lf 110512261243017) (lf 16912449615) (lf 110512261243017) (lf 110512261243017)) (lf 15771984035) (lf 6107619411) (lf 8389607532)) (node (lf 10182728842672787832836) (lf 132503030833321) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 2214846487) (lf 1581121) (lf 57731139051561) (lf 15436144742)) (node (lf 6778331173) (lf 8560262142083443769540) (lf 130307497500845) (lf 138550008840236))))) (node (node (node (node (node (lf 286725) (lf 13423263816) (lf 286725) (lf 286725)) (lf 6778298373) (lf 8560262142083443753096) (lf 62129856929895)) (node (node (lf 24740957921293) (lf 125358687682646) (lf 24740957921293) (lf 24740957921293)) (lf 216197523944275980) (lf 14564237461) (lf 17249050861)) (node (lf 10537345173) (lf 132504104607913) (lf 140202833862815) (lf 3178801)) (node (lf 6375596055) (lf 4362469408) (lf 132506789404901) (lf 92369177608216))) (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (lf 1324114368627269666) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 1216014783430770704) (lf 139653412798566) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4228259887) (lf 6510288969) (lf 141304359002305)) (node (lf 1253401) (lf 855785096552431766) (lf 6913040483) (lf 3195211)) (node (lf 53328528777241) (lf 9445602264933595545760) (lf 7315742819) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 15435874371) (lf 13221798021) (lf 13221798021)) (lf 468400752277372964) (lf 663631) (lf 132506789224625)) (node (lf 5436219409) (lf 26941189365801) (lf 1827035) (lf 3260675)) (node (lf 7969714099905612644488) (lf 16980123837) (lf 129757741613220) (lf 3178861)) (node (lf 123705863938201) (lf 13758963909) (lf 68727060930661) (lf 94569274638376))) (node (node (node (lf 9740205143287027277828) (lf 139651399532616) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 2089143)) (node (lf 10403094675) (lf 91880723694654925561987088) (lf 1135030266031079580) (lf 3178773)) (node (lf 18143888187405) (lf 106115691372719) (lf 7584161895) (lf 11543830572)) (node (lf 93469629776035) (lf 40136939708425) (lf 139104127639781) (lf 105564659515436)))) (node (node (node (node (lf 1161964990027153412) (lf 15033876576) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 125905692565667) (lf 876623) (lf 69826572574767)) (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 103915460059301) (lf 423386749323591750) (lf 140754468831420)) (node (lf 1237015) (lf 417811) (lf 53332689952801) (lf 3244351)) (node (lf 12819112095) (lf 141300197744825) (lf 132506789404841) (lf 10201096216))) (node (node (node (lf 1409392645) (lf 138551351017536) (lf 1409392645) (lf 1409392645)) (lf 100617059377319) (lf 7315497029) (lf 62129856946257)) (node (lf 1302663) (lf 7449468967) (lf 14564384969) (lf 141304224686305)) (node (lf 396330512580509704) (lf 106115288604825) (lf 6913024035) (lf 3342667)) (node (lf 35736342700049) (lf 1597507) (lf 4501501009324950700074) (lf 10469531676))) (node (node (node (lf 1368199) (lf 16912449603) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 1712335) (lf 9445818464107209818288)) (node (lf 14026940553) (lf 62125695688745) (lf 2072795) (lf 3178761)) (node (lf 7969822190145161560200) (lf 106115557073053) (lf 61029808136231) (lf 3162479)) (node (lf 123705863905425) (lf 125907571875973) (lf 68727060930605) (lf 13087604776))) (node (node (node (lf 110510650499205) (lf 15034081376) (lf 110510650499205) (lf 110510650499205)) (lf 11745468587) (lf 132506252353737) (lf 139653413519542)) (node (lf 15944596496403) (lf 106114751783085) (lf 53332690034719) (lf 3227927)) (node (lf 17594132414476) (lf 140200686117023) (lf 7047274537) (lf 1597575)) (node (lf 3020202019) (lf 3837283095438648967176) (lf 132507057823949) (lf 11543371820)))) (node (node (node (node (lf 1597573) (lf 16912924796) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 1794253) (lf 110621361574202983892762670)) (node (node (lf 95118293049477) (lf 138553498501216) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 69826438225983)) (node (lf 1252047977422446610) (lf 294932) (lf 436900846807679008) (lf 3178821)) (node (lf 1318945) (lf 106115557105825) (lf 128108474212521) (lf 13892780056))) (node (node (node (lf 2508919334607006007301) (lf 1695811) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 6715398561535624495238) (lf 1712333) (lf 508967238281003088)) (node (lf 927837191354318982) (lf 11745452199) (lf 15101272265) (lf 1157564759124345056)) (node (lf 84122774184073) (lf 12819194011) (lf 486445941139456068) (lf 3342673)) (node (lf 87046200935750735069642768) (lf 811075) (lf 130857723322538) (lf 13892812828))) (node (node (node (lf 22541666164741) (lf 13422420040) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402121) (lf 1712209) (lf 1007699)) (node (lf 7674638256168252833928) (lf 62125695672361) (lf 2072801) (lf 3178765)) (node (lf 10537361555) (lf 69823350956079) (lf 495453140528185382) (lf 3309935)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 59930162339885) (lf 117659019165736))) (node (node (node (lf 92919001391241) (lf 15436734566) (lf 92919001391241) (lf 92919001391241)) (lf 15772000427) (lf 8855446076609906966728) (lf 8523833451)) (node (lf 1946361877) (lf 132504104607919) (lf 69825364451415) (lf 3277089)) (node (lf 10805813389) (lf 17114325167) (lf 62129454227497) (lf 14362402902)) (node (lf 24741763391493) (lf 128106595147913) (lf 132507057627309) (lf 125355869110316)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 1794243) (lf 140203907735783)) (node (node (lf 385041) (lf 138553766936676) (lf 385041) (lf 385041)) (lf 8707709974640019669132) (lf 53332287348761) (lf 69826371108926)) (node (lf 100615985504407) (lf 105015642742935) (lf 15101321377) (lf 3211591)) (node (lf 53328528793625) (lf 141300197695649) (lf 1049465172316979368) (lf 126454038577176))) (node (node (node (lf 10000375941) (lf 15033172035) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 13758931085) (lf 132507192107241)) (node (lf 3288473609) (lf 16040452263) (lf 1008925627905540248) (lf 3187075)) (node (lf 101715094446217) (lf 12617859226) (lf 486445941139210276) (lf 3277151)) (node (lf 123705863954585) (lf 55530505183301) (lf 62129722712109) (lf 126454307012636))) (node (node (node (lf 40133852274697) (lf 125357748158536) (lf 40133852274697) (lf 40133852274697)) (lf 6789194545579406164104) (lf 62128917192777) (lf 679987)) (node (lf 3422724115) (lf 35737416572945) (lf 2072781) (lf 3244303)) (node (lf 14698143899) (lf 12953575607) (lf 62129454243941) (lf 3219847)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 110016824868412175078228012) (lf 131952670539816))) (node (node (node (lf 7379382255801213173892) (lf 16913129596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 5839151123) (lf 8389607532)) (node (lf 86321931657363) (lf 106114751766673) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 4228128799) (lf 35738356162593) (lf 7584161865) (lf 16107233392)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 139104127393965) (lf 139649520484396))))) (node (node (node (node (node (lf 548869) (lf 1491023) (lf 548869) (lf 548869)) (lf 88255274378863047984037892) (lf 647245) (lf 69826572574827)) (node (node (lf 42334217805837) (lf 126458199326806) (lf 42334217805837) (lf 42334217805837)) (lf 486415151055323172) (lf 1613973) (lf 141304224653501)) (node (lf 10268876933) (lf 132503030800529) (lf 8265145767599913156766) (lf 3244337)) (node (lf 6375858207) (lf 106115691421873) (lf 128108608659657) (lf 94568200896536))) (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (lf 96218610196643) (lf 5436448837) (lf 9372026984762097385646)) (node (node (lf 1302673) (lf 138554572243056) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 53332287234073) (lf 141304358904033)) (node (lf 18143619751945) (lf 106115288719529) (lf 7181475939) (lf 3244363)) (node (lf 35736342732817) (lf 9445602264933595480224) (lf 7315742763) (lf 94568469331996))) (node (node (node (lf 7231862348606289805445) (lf 15436636262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468396903785332744) (lf 647239) (lf 9445818464107210014928)) (node (lf 9731940489) (lf 35737416622125) (lf 1794203) (lf 3285391)) (node (lf 7969822190145161576596) (lf 12684992669) (lf 1062977070777794724) (lf 3195245)) (node (lf 106113677893777) (lf 125907840344261) (lf 62129722662989) (lf 12215189544))) (node (node (node (lf 9740205152083120300036) (lf 14362001487) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8560118009301034107016) (lf 101553901283135817486237712) (lf 1892567)) (node (lf 10403111059) (lf 91882494582086001678942224) (lf 1826911) (lf 3195157)) (node (lf 144131132739452940) (lf 106115691372703) (lf 62129454243913) (lf 1491079)) (node (lf 1351717) (lf 44535120453641) (lf 130307900350637) (lf 11543273516)))) (node (node (node (node (lf 1106053) (lf 15302312036) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 876635) (lf 69826438324327)) (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 130304007577765) (lf 423386749323591702) (lf 2089087)) (node (lf 47830433718291) (lf 409636) (lf 53332622901328) (lf 3277119)) (node (lf 10671579287) (lf 141300197744817) (lf 128108608430249) (lf 13087473688))) (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 7315496973) (lf 62129856946225)) (node (lf 1433759) (lf 7449600047) (lf 14564384921) (lf 141304224686273)) (node (lf 396334361072549896) (lf 105565532897448) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 53328528744465) (lf 565315) (lf 16040960235) (lf 13087506460))) (node (node (node (lf 1630343) (lf 16913031292) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 1695943) (lf 9445818464106941382832)) (node (lf 11879587985) (lf 62126769446959) (lf 1794205) (lf 3211529)) (node (lf 1269787) (lf 139101174472877) (lf 495453140528414790) (lf 3211631)) (node (lf 123708011454617) (lf 15369609413) (lf 62129722466349) (lf 109962437656616))) (node (node (node (lf 92919001325701) (lf 15301640271) (lf 92919001325701) (lf 92919001325701)) (lf 129204361732267) (lf 123709085524113) (lf 8523849851)) (node (lf 1677893651) (lf 132503030849709) (lf 69825498701911) (lf 3277079)) (node (lf 17594132365324) (lf 12819292335) (lf 57731273269289) (lf 13422878792)) (node (lf 55528357404707) (lf 3837319124235667931144) (lf 132507057823917) (lf 13892943916)))) (node (node (node (node (lf 1204359) (lf 17047142526) (lf 1204359) (lf 1204359)) (lf 774711505958748292) (lf 1925325) (lf 132507192090855)) (node (node (lf 112711552966797) (lf 139653010145376) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 1777753) (lf 69827176546398)) (node (lf 87421443301523) (lf 105015777091735) (lf 53332220182560) (lf 3195205)) (node (lf 35736342749213) (lf 141300197728433) (lf 132506789159081) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 1597519) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 15906513101) (lf 508967238281003056)) (node (lf 1187857) (lf 12819226795) (lf 15101272217) (lf 1157564758318907584)) (node (lf 88520954929289) (lf 12752224426) (lf 486445941139456036) (lf 3277139)) (node (lf 88521357631641) (lf 1614019) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 40133852209157) (lf 13893173320) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289445) (lf 53331750395977) (lf 1007667)) (node (lf 1204243) (lf 35737416605713) (lf 1843357) (lf 3244301)) (node (lf 14698127515) (lf 69823350956063) (lf 495452590436827174) (lf 3342703)) (node (lf 1335331) (lf 12027664488512367419458) (lf 68726792233005) (lf 123156577386536))) (node (node (node (lf 110511187435657) (lf 16107044943) (lf 110511187435657) (lf 110511187435657)) (lf 11745452195) (lf 8265082710607389065360) (lf 8523833435)) (node (lf 1677893637) (lf 106114751766697) (lf 52232909938719) (lf 3178789)) (node (lf 6936696433977169445004) (lf 17114325151) (lf 7047258185) (lf 15033491552)) (node (lf 55528357437477) (lf 128107132035269) (lf 139104127590605) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 56627600613411) (lf 1925315) (lf 140203907735727)) (node (node (lf 647185) (lf 139653278580836) (lf 647185) (lf 647185)) (lf 8707709976289488437388) (lf 5973401673) (lf 1153061708313116862)) (node (lf 118209782161559) (lf 12819292327) (lf 123710025113761) (lf 3227975)) (node (lf 53330676293663) (lf 141300197630113) (lf 1080992019110232232) (lf 131951596797976))) (node (node (node (lf 11074117765) (lf 15033983072) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1941709) (lf 132507192107185)) (node (lf 5435957257) (lf 16040583343) (lf 6376087635) (lf 3195139)) (node (lf 119307280490633) (lf 12752076954) (lf 129757943210180) (lf 3318163)) (node (lf 123708011454623) (lf 55530236715013) (lf 68726792478821) (lf 131951865233436))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123428) (lf 53331750363153) (lf 67076786634802)) (node (lf 5570207763) (lf 62126769446953) (lf 1679517) (lf 3260687)) (node (lf 14698111123) (lf 12953575599) (lf 7047274597) (lf 10201653272)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 132507057873125) (lf 138549740404776))) (node (node (node (lf 7379454313395251101828) (lf 17046683727) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 12470404365078690807826) (lf 1024122)) (node (lf 10268876947) (lf 132504104607917) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 6375612447) (lf 4362584112) (lf 7584161833) (lf 16912539772)) (node (lf 3020201989) (lf 8560226109437932765320) (lf 9298240007368016167116) (lf 12886392896))))) (node (node (node (node (node (lf 286739) (lf 1695926) (lf 286739) (lf 286739)) (lf 95119098552483) (lf 745549) (lf 69826572574823)) (node (node (lf 9887797112474236461060) (lf 131955757547606) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 486415151055273996) (lf 14497120404) (lf 17249050813)) (node (lf 10537312389) (lf 132504104607889) (lf 9371950412022486253726) (lf 3309873)) (node (lf 10805829787) (lf 106115691421857) (lf 128108608659625) (lf 12215058456))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 7315529805) (lf 9372022478413690945710)) (node (node (lf 1433745) (lf 139654083887216) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 6510288921) (lf 141304358904001)) (node (lf 144128933447761928) (lf 106115288719513) (lf 6778806307) (lf 3260747)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 7449960547) (lf 12215091228))) (node (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (lf 468400752277372936) (lf 778319) (lf 9445818464107210014896)) (node (lf 10805715081) (lf 62125695688749) (lf 14967070875) (lf 3326211)) (node (lf 7969822186296669536392) (lf 16980091053) (lf 1892455) (lf 3244397)) (node (lf 123708011454621) (lf 15369576645) (lf 62129722662957) (lf 105564391079976))) (node (node (node (lf 84122371432581) (lf 14362992726) (lf 84122371432581) (lf 84122371432581)) (lf 1400875) (lf 101553901350691461298487312) (lf 1892535)) (node (lf 84672462880915) (lf 91882494649641645491191824) (lf 53332690034775) (lf 3227925)) (node (lf 144131132739452940) (lf 140200686117047) (lf 62129454243881) (lf 12886007872)) (node (lf 2751766563) (lf 44535120437257) (lf 139104127639725) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 15436529766) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 103915460010125) (lf 396364601467912214) (lf 69827243663423)) (node (lf 47830836387863) (lf 409620) (lf 53332622901280) (lf 3326271)) (node (lf 12819095707) (lf 141300197744801) (lf 132506789388489) (lf 109961363914776))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 486432745389064204) (lf 62129856716849)) (node (lf 1695903) (lf 11879702699) (lf 123709622509721) (lf 141304224555201)) (node (lf 396334361072533512) (lf 101717040758936) (lf 1876069) (lf 3211601)) (node (lf 53330676293657) (lf 581699) (lf 15906726059) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 1827023) (lf 9445818463007429755056)) (node (lf 14027071633) (lf 35737416605737) (lf 16980336797) (lf 3227913)) (node (lf 1270064574955216914) (lf 139101174472861) (lf 495453140528414758) (lf 3244399)) (node (lf 123708011454609) (lf 15369543813) (lf 68726792429645) (lf 11274936360))) (node (node (node (lf 110511187370117) (lf 15302516836) (lf 110511187370117) (lf 110511187370117)) (lf 11611234467) (lf 132505178546321) (lf 8389615723)) (node (lf 1946329107) (lf 106114751783081) (lf 53332690001951) (lf 3277083)) (node (lf 10805813403) (lf 12819292319) (lf 7584161893) (lf 1105999)) (node (lf 6778298403) (lf 3837319128084159971336) (lf 139104396091597) (lf 117659287601196)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 1026913085091496068) (lf 1794255) (lf 140203907735787)) (node (node (lf 918820095555379332) (lf 126459138850916) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 53332287348809) (lf 69827176546366)) (node (lf 100615582834835) (lf 12819308727) (lf 15101321433) (lf 3227973)) (node (lf 53328528793629) (lf 106115288670369) (lf 1080992019110461640) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 14362001475) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 1679557) (lf 508967238012370992)) (node (lf 1140957193) (lf 16040452267) (lf 14564270233) (lf 1157563658807279808)) (node (lf 119307817394327) (lf 12752224410) (lf 468429893160960036) (lf 3293523)) (node (lf 106113677910173) (lf 1630403) (lf 62129722712165) (lf 123155772080156))) (node (node (node (lf 40134925950981) (lf 117661166649416) (lf 40134925950981) (lf 40134925950981)) (lf 128104447385737) (lf 62127843418185) (lf 811091)) (node (lf 1543675923) (lf 62126769446957) (lf 16980385997) (lf 3162383)) (node (lf 10671579283) (lf 1432179870104141854) (lf 1071984270166769830) (lf 3252619)) (node (lf 2617548835) (lf 12027736546106405347394) (lf 110016382146554406048989228) (lf 125355600674856))) (node (node (node (lf 110512261177481) (lf 16107823216) (lf 110512261177481) (lf 110512261177481)) (lf 15772016811) (lf 8855446076609906966672) (lf 2072701)) (node (lf 1946329093) (lf 97318390276241) (lf 69825364418591) (lf 3211559)) (node (lf 1302559) (lf 9371810785588483047582) (lf 7047258153) (lf 15301927012)) (node (lf 2751766533) (lf 128106595131529) (lf 139104127590573) (lf 131952938975276)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 1925339) (lf 140203773485287)) (node (node (lf 647199) (lf 131956831289446) (lf 647199) (lf 647199)) (lf 1433647) (lf 48934106505241) (lf 141304359002353)) (node (lf 7895918115861830975622) (lf 12819292311) (lf 17248821457) (lf 3342663)) (node (lf 18143888220177) (lf 7121298999747529801888) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 13221601413) (lf 15301640259) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 1679501) (lf 141303419347177)) (node (lf 3288604689) (lf 8781505959783715651750) (lf 8255168603) (lf 3227907)) (node (lf 119309428007049) (lf 12953559213) (lf 129757943210148) (lf 3342687)) (node (lf 88521223381137) (lf 11953832472922519257092) (lf 59930565189677) (lf 138548935098396))) (node (node (node (lf 40134926082057) (lf 131954818023496) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 62127843385361) (lf 2089191)) (node (lf 3422740499) (lf 62125695639569) (lf 2072733) (lf 3293455)) (node (lf 981871590655615122) (lf 12953575583) (lf 57731273498697) (lf 10470088732)) (node (lf 11476967587) (lf 1646665) (lf 139104396091627) (lf 139649252048936))) (node (node (node (lf 7379454317793297612932) (lf 17047347326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26941055082509) (lf 1777861) (lf 8389607532)) (node (lf 10537312403) (lf 132503030833297) (lf 140202833862875) (lf 3195179)) (node (lf 4228112411) (lf 4362584096) (lf 62129453998121) (lf 17046757502)) (node (lf 6778363941) (lf 8560262138234951729288) (lf 9298226494919463764140) (lf 1491011))))))
set_option maxRecDepth 524288 in
private def p2470728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16544d4494d896e25324b7c5e712dd256634f8958929315744a4491d8b22247247fc32511fd11f61d8847c8a5b0ecc296461188921842232c44308c9184e224861289fb111c27e44f9888e13e227dc44709f50f061d683c0877f0eb41df44638886118a233c44308cd01f6023807c80f7011c03d4475889611d223bc44b08ed11ce2258472823f012408f412180920482466c2b3119908d602582348c4711443114233809608ca11bc04b046d0f461da83d08c431144310462588a21892283c44f0a0d1416227850487bb0edc1ee43d9876e0f62313c4510c4d0f6e1db83da80ff011c03f4965856e26ba0b8c17112c924961a587710ed60d6c507892494670d9c35383a69463181c291854e8dbb1b7405149478016251c3744a2f86160c240fb86be945b1a5c31a82cb0d2a18d40c282df0e1b1c341ab46bd8d7a002a515c6070d2d28a61d9865c944f15dc2be889884e309c414a4a2582fa1432481c6010a9d033606689029447196429a4a218a6a19641884a1f85ee02ca176c2ff05da02ca50ec26f0669234603a88d086670ccc149403b80e6271c0a5843f0076026250dc0210d7d286608e8492942f02cc50ac04900960c8a509c079029528461a28a0f84e60cd2506c1f91131282e2f68544941316bc19a49e7868228044f34a0782be0cda502c32f0751280e27b84f311c928061b083410e42054419b49ff81461b5c3ac86f093fb17b4107854493f726d443f49f98d761c4a4fbc04f02851c3638680a28dbb1d4436e49f583f21fca4f9c4ed134927c6262833691a311bc46849ef83ca26f24f6c08f02e9276619f83a49397272c4ec49eb86a20e924f4c33f13cf0d841d249e58b12186c32649e383f225224f0c1930749277e2e1868093bb16442a249db822e05024ecc64d0c9e10f42d6842093af158c2bd885c93ab0d941b180b293a70d043d34997932e0c324e8c1ff03e21f5a4e7c3610d3927360f887c491b7236c2c085690fb1272e1da83b707f1236e46d87cc91fb0c0447e49c9823a05224e3c07301a52716228844b0c99270e0ff89bc93830d0419b49bf88b618e24dec937061926ee49b88d29373163c29e49b78b961a024dac66d0cf926ce18183a6936324dc18749af8b6209ea4d6c20704de0a4a4d5c26f03c526a6182807704c5269e23c84e70915269633686988d731d6435c800a8e2f1d5c38b49a3832614524d0c22f133f01e413146cf8eae1b3a480c3251201267621f80968e571cac207499b8b6a1a024ccc45d07dd265e32a867e932b14a429588be932716d42a1497987a61542381c2fb05d602ca171c2e30e06028a252c4a512f1264616b83828db31b64051498f85ae26124c6c3d31317148c2a64989859e0e0a4c3c1ff11dd26160d483829307160c29f498188b61452392c725081d25fe0d0837e92fb148c299497b8436090a4bcc1a312ef017c097497583ca0c424b9c5870a7d1c9e0c98382826b04d412d41f383e60922362c40f0d8a1c9a4b8c095053904ae02f84a9025525be1a38273053525562c3895492db15fc22d83ee92d714d44b4c6510cf5259e1ad833692cb038c4b1c4c502bd25860e4830106560e9a1acc0a306b21c3636e87510e19257e06680b28dc7002c07c86b90eb21b8a4aec3c70b0a15024adc211079e15024acc6170bbe19124abc19306fd2556104853e92a70bc405949518bba14f24a7c105090d253603783c907fd1c8618382f301651aee35d8721081d252e30384ed0d3525262918534928f1d6c35e494588c218e24a1c66d0f812506336867a927f0fb405e83e8927b195434c493b8c3a0bc4326490f839a243a49cc5b5053124de32a867c926b24ac49180b2925709ac4954933878e14f2498c6070c6524be351868a925b054c07347238e46103a495c36d0669231e1b988c6925320942f48828924f09bc19d492582aa1082491c15106de0cda483c35d120d248627686989237061c19b833b0316246a2d2c22b06da0c8a134c283050e1694134491f84c60774132491d85f2083c132491b856a02ca48cc20904c1245e2fb853e922b17a429f4913804a0c4a488c66d0ba219ea487c6af075124361e385409217089c12d4909803e0ed41db83fe920f0d7c059490184562402482c2270645240e158818b016524061b1832291ff0bbc115826291fb0bbc05948fb84ca098c0ee821891f30d8419b48f78b8e15bc29d48f58ade14da479c5f70d1523c625b80fd028d1bfe3ad86fe91df148c2ae853691db1a8441148eb8f9a216c2c8885e91d30c0c32648e78c12180c472c0a3081e1b643ad872291c706a428748e189da143a46fc1a107052376250885691b715ac42e48bb86ce22ea46cc30303720e9a46bc04f02591c7e05180650dae1d6436546e18e3e1b2605186c90dc123560f2830c91a707c418648d1811e034a467c1ff061923360f0823691770cac1b58303016601cc45d48cb83f20c32464c1af06fd231e1ba80b2918b06a41bf48c38a4623060fa85348d83002c05186bd0eb61b6235fc00b0d821afa45fc00b081e1afc3ab8724917b16d433d48bb84c609940ee82368d8f002c36486c69173028c17287038dae1d6438148b7868e1a2a20ec41d003d22d622c8514916722cc24c84a310ad22ce440849d10b122c624c84a70f2922be45688970ac62262456c56f0aba227a455c2d706f9) (q (ReplayFast.packedGroup 6 0x116c2b28930964b068c2874b238436154a22fc05d08be2c6a590c565163f182431b4b1d81ae044258dc56507a60fba58cc6eb022128c62ad8a30931b181c4c64b17805e1b8a58ac4ed09de0d62589c70307412c4622d8512961f28ac328854c961b07c412440878dae1b4c0434b098ce62c2253bc5b714ed2c2e3038a2b0d3619cc52e4b098cea2392583c2c104b52c1632b854c807304142438039028d2c0e33a869496030f244a74a4d88c2293257fc0f30949299e0fc8a6695fb0f4c2a64afb88b615fc31b4af9838a0c041d44a5785a6295a57bc5e90d1524562c88914898312dc243402b898205ac0b4802b01112bd619e83350682057a579c19d06fd2bc6074819302952bbe38d83d495d30acc5744aed84060c42575c153066d2ba60f0827a92a70c144a94ae787aa1c7439246e18a9e153410f86e107a903c602980f1025d2b6e2df8ada95cb1c9427a86c28d83043c08686c08e2b0efc38a86cc95c70bf41a583a495c313b434a4adf8ba2230246fc2dd11bd2b762d3865c91cf18e431a846108b2239a56dc52511812b660bc81830a1d2b5e15582a504852b56292853295a7195c2a845278e4a149c35f4ad18f562392567c2c906a60df2566c1e70d79175e2eb840f0e912b2e16d8ac983560e0a563c05f07dd2b162e486789587110c223850c9583110c22486329543149c5504abf90da20fc4724abd835a016c09741f380a607ca55dc1ab0d850a161428283085a021a55cc05303f6092255bc09300892ad612481d7048d2ace0d18128956321ec00e801300361d8a528caab14a10b461688248955f293c2f78828833f01640cf812e955b17c42fd8aa8955717a42fa8aa990ee0074009801b003d294644c886f0bde00740098a50951717c45454aa78fee17a43f94aa5835e0e0a551c2d305ba1f8a510c1f914412a860f48534953f066c54ec18102512a6e0d78a9985ba0e0a54bc1a70a292a5616e837c9527090c0138246848b017c1224a9189d6143a547c6a30d5e2252476c8ed10591a8635088a70d562252350c6a10d3e2242546c443089218da545c5f711312a2622184470a252a1e029803104912a1635786ad11212a0e1608242950329fc416869f105129fe35186ad114d29f64a3811294f705ec0be869894f31124223869494530ec45144a758fa229d253bc5c50e4929d6009801d00361cf2537c34d14dd29ce3038694937316dc2928534878b0f144dc4a71878a161429e4a6f87520e8c1b28702949f207c527473b80261cea4fac1f113e929b632a831094d707c41894a6986a60d543614a678a46158429a4a65835e06843db4a63900e0074009801b0eb5298622e845514b9297e291855094bb13a427888e494b7016452cc1ad025d295e02f857f04912956029824494a71fb43fb85ef1497004c5254a5180361d12527c01d0036004c3ac4a4d88b22392525c01b003a1cda524c2cf06f91cee00e801b0e9513e639d84f8948f0b5c31c4a4583ea0922521c88d0aee1f52520c18d01ca048251fc345011e0a4a09dc25f0276097251ec83b10d21b0251dc61f0b6528e61378207044e078a51bc0fd022e04540a085a500e602ca175c35b067e0c9c51a839f05d61c0c08d89e6946b0bd4195839e93cf0c8c333833504de08d24e5ca0f0035271643584a70f252336466886a9303202c2538786926b1dac253875e923722c444084a10f2d237644a84991115233624c886691771e84254886290a3214446e878e90a312742548794909b21243cb84a910b1212625384a30f1d211603a846f01a521060aa89ae907b0c2418586be9073056c4b3483586e20cd240cc33f05d60bec40c46db89d213b439586c50db61b1c293865c90631f5c2e187da822b04540ab80e69033241c059815106712006262833a8fcf057420d47cb86a20d844f9887e8deb00fc04b42058d721afc37a87250b9e081210bc299052617842f6801d0026085a3d6c81f04e6004c40f826f04e6006c3ac478d86d222ea3bdc6a713cd1dde1a289348ee3128c4c0476d8156246a00fc77b003d1dae3ba87ca8ec71df43d6475f8eba1e323adc7650eb51d663b387588eaf1dcc3ab47518ef21d423a5c75f0e951d163bb87448e831dfc3a0473d8ec21cf239bc7630e6d1cd63b6873488431dc421047118ede1c421dbc04d076d0eae3b483aa8097012c46643dd889a0f721ecc44d07b10f6e22683da87af11141eb43d5888a0f521ebc3af07ad0f561d783d488431dac210401d803a1082009c0130841006e00d8420803f212400f47cb907a007a3d6c84d003d1e363c6801e8eb7200400f47599032007a3abc839003d1d46422801e8e971eb400f47459082007a3a0c851003d1cf63e5801e8e6f1f9c00f47359062007a388c835003d106e20d801e876f0edc00f43ab8756007a1dac3b5003d1c3e388870e8e131c4438446fd8e221bf223ec73d08f9103e39e840e81471cf405146d18e7a1b42005c75100151be63ab86f88dd71d5c37546e78eae1b9a38ec7570e391c8e3ad87228d7b1d6c35e47298eb61d1238ac75b0e291b963ad86e48daf1d6436b46df8eb21d2a296c7410a5911f639b847c8db71cd423e440f8e52103a051c6df01451b5e36b80a28d871b6c051400b8d86002a4e0c9c5139526561d98994923702bc48d48c38ac2230a46cc32b11b126be1ad89c09353) (ReplayFast.packedGroup 6 0x79414982c1103218941a882b506fa1f1a15ac35103f20ad2312ca0d0fb50ac604a834509be28fc00b892704de305c1a889e30b6a0a64160881905620df441442b1868a005c493826f012a305c2da829910320d4415887d7056b2a5441242b1868a249c1378095147e16d414c82b10b86204c41a86250b660ad24f1c4df183e0d445d1837113c61f5c3ed8b9f0fb1278e4098c1513c620a25d1cba3183a308444c8949113d30866108a95104d30865d58c18983f156c1a284df1806306c60ec8a511362e7c4504c1b8cf2194433685351139306654a882c97471f5c3ee87db17461f624f1c82713c6209260bc20b05220a6a60ac37d0d021f7416e88a4947f09bc1a283350676063c04a8017124e0bb451f8216918f1f5416e889086ef09bc1a2833a856b137400e42918bca305204ac26f002e249c1a28095011e007448388c70676063c3bb8377056a0af414885b2947f09bc00b8345040e28fc19d82b5031e02ca10bc2990be6085a60ac5f90039156e2ad8c15112e159c44c4c158ac215cc44f455b8fae1f6c2ad87d898270f240838486982310f4345499980ba2662607c4cb09b6298a606c38306fe0c4c18682db181729a4604c0f71079249e1a28155124d301e16f82cb14b9301633a84e90d2a18ac2864c0386c20cd221ac64d086a191a600c5b512812ffe0ff831297fb024c14e47538d320ab434a435d81461d4a13bc35d04ee0cd25fdc05f10052fd65fa8765100e1dec5fd89b510292fd63b2880716b605bc0e28bf5120e09dc19c4bfb89be204a5fcc0e913612fde2ee853e97eb13742668a6297e7055419b4bf18bbe298a5f7c1f90409044e36e86ed02252b7e2b08ade97db07e432a830c97d7173c3404bcf83ee079c35f4bc98bd6177455849ff93fe06ca4d5c207135529162bc8a44977f17cc2f08ab096fb09cc2f086150b652dde2b7863694530cac03981408db728a436d4a37802a28da573c3af15cd2a3622684510aad1b6e22386da945b29e4516428b88860a2a473ca8d11cd2dce5448b7296bb162c5bb4b2f875a2efa530c44714c12c562238b1496270d2c5894a4d88862932273c44709cd2b962238ae49407111c5014a9f894e2a7a51bc329146d29762238a5c95cf111c5734b1f864a2f3a4f1c56713c52b461d68b7c955b19d45974aab8f622b42553c32517912a3e1658b1e931b156c4c649718be625c2138c5e504e10f162f583c494a7292c529476d814a1db2545c5e916b9292e2f38aac91db178c55546f5951e23b22d5ca8b154d10ee3f68a4a822b03f408a43dd88761bd2026c04d07b90f6e02683da84e3082c138403f807e00f42a1423590fe004c2d541e183c208d25f4c26b066901f6063807c97cf09cc19d4be5804a1b8a5f1c3c7090d2f862f3868a97bf116c2b283e8885b10b40b54acd861e0c3407b8acc82430294039812102912f761de82030a6d16ae43f801d00361d02145c6310b550a26291855f0a6900de046800f006e0a2c144833701a605bc0af4bdb867a063457a4bd98aca0f4c582cb05091d2f5e1a18963066d2f562fb829c823f19a408f4ae789da13a45734bd3878e2f462c9853c979f2f1457c89d4979b0f3c2a14bcb8bc61a2a5e4c8ff04560bbc5e4803704b90f6602683d89793029c03d88fe978f171c5cf4bc587420e8c1778b5a97871594303895e94bf157c52f445d88ba06c428a4bc188ba144a4bcc55f0a4625e25dfc3bb077a22fa5dec4ed1242194c2454bbb8b8e07fc5cf4b0783ca2c1a1e8c487086e0f425dcc25d006e098a5dbc20d04c92b4e569848e976b07ac35f4bb38b96250208fc0e5023d2ec63038ae0975f0d4c3078696975b08441324bab8cda28aa5d4c82105ae1fba5d3c35b07412e962d7827a9747170c5cf4ba189e21a625cfc5230ab614d25cec07904c918be03b82648b57293431785aa823f063408f4b9b81ea01540974b9980fa05225cbc27503c500d60a2803502912e5612e80c904c1287e1588a1e8e771ecc39d495f87a613b42a686510d290ae60c3895e856b0ad415c81e29727006c0098108972307e418580ed06212e3e33785bd0cf52e362e88b8b83fe2cfa5c4c1ff0ade2cfa5c3c4e90a1d2e1622d850c8a4f14942934b838c0e153a5c0c11711e12dfe07989b0921f0cac1a682f5121d2df635c8713077d2dee2e1894096f30ca408d81488313052c0c4814696ef0ca411782630296051c0c4895296eb10ac1df4b738546145428780c3030a1b0a5b8c6f90d852dbe41e8b6896db0a94150854e96d719644654b5f83de080c41e8b5e96d303bc1874b67861a2d9632c853696c307e45b04b6383de1afa5b0c1ff05c92d7e18780ef0d792d762c1853c96b707145ad497185f225c25adc1b70165059e0a7816696b302ec05e863896af00a41e04b55817a02e42894b5395a6122a5a8c1d706192d3e33785c10cf52d3639281d70d7d1ce61e9849089f71ce427d4b4b8ce219f25a4c2db03620e0a273c4ef09ce23925a3cad70c212d16079831296870c4c18680f510792d0636c86c30d7a20f4076830e967f288c18649e38b86278a589c1c5036e27545894b3d92d214ca59dc0cf07f52ce62b98b3783f2090a59ac30b0d792cce0f28312966303a41894b2f89e629ca596c35306aa239258fc567163d2cae2dc866f0cf528be1898a2f061d2ca622d8b1a964f))) (q (ReplayFast.packedGroup 6 0x137c26987b310d606a41c182d7059a1fb41a384170d0617dc34e886f10fe0d54403863f05620cd428a850f170e21cc13386910a460a2a20bca0d10f60d1c11986290d16273c35a4411835e264213dca0d10f609ec3d984d30152207c119885510d606a43b8437787a62f7a158c3770b1a2a3213dca0d082102be506887b0152207c0578a0d10f60dfc0d484d310d509661708ac8849f06c40e8c2e1070502c62308a96815f137c3d940a981520d6c40340a9941a21ec05880a90d5e02bc433880704f621fc1bb83250cce0ac443940af81621e4c506887b01521abc4e2886b0466113422784df0f66068c07987710252215408584ab092502a63c98419046609ec43f8a0d10f61a2c2da824f0cca21cc2b186070c6a0b041d280af015209640e8816f066d096650687ca849f106443384a1082e21ac13d887f10ce13b41bb844d08a2143c0c983a3074a0c9412c824f0aae19aa20cca0d0881105e250827b10fe283443d84d90de61eca058c27b016221fa158c2330c0e158c435863f09da2b8432886530a9e123410d810b064509ee506887b089e114415840b1941a21ec20b80b1015e10641a18335066e09ec11983770656283443d8417015e28d44878193038221ac0af80e512f6219c46684ed1622215403c88f092f71134227897a97fb116c31b4bc5838228d25d1c0ed01ea1b1a3e8c32506450dde1bb87d0951b0ddc3e8822f15192dc61e9848a95f31724340437795f226d41bb4af9939e21fa50fc35114390dde1bb880688830d0c43d43778882207c43d8417016202bc20c835b06860cdc19a837704f709ec00c88df89be057a08fc11f064521de19381c1073d0dde220881f10f60d6c1a18337082e02bc1bb815f0823137c43d43778882207c43d8451089e0ddc43f835b06860cdc11c841701621064208866901ca054c43389e70e760c9c3c988770de7134c43584ed1649110643d8af90466201c2208419082e104450f88df0de5110620c841708220d44331887f16e20cdc50f850904660b741c18441034a1bce26c873a8883105c1aa8353106611040578a690dba1b6437981b302c2057c06a8bcf159a2e7e604831296e3106420b841104660b74419844106920d1c39d87ed03e20e0c18988d3034a302a59bcb7104452be654a8232943f106420b8411046621ac16e8a1e95eb194c5394a538216124251fc1f9049128ee10f8246943f287c1c14233941a21ec2698233141a201c43d86690cc621fc435886709da233420c84170822143c50fc1a909be1cea31fc63f1389286607a812f004e0c4a506ca0d0cf927ee0d886c893c708345fe42338466201a4d6c5d1129126ae061851492f712b424946e58dca03e24a3c1f9137923060f88242846708cc40f4877894226aa3e5c4d310f508ce43b88c104661f2c43d42338466249e1a1868a8f971f2c4fd48c18d4e1ab443f89b510f518fe226844f092a2862312c35b074508ce43b84170b6a249c119863f118217b447687ed10f6251c312881e928f0b3c4d648c190de249c2da84170832230452988071186199c43948c18b6a249c119886f10f6156422547cb889e11444f1444b83f225aa119c927118216d443b8947143e112c35886ad10d621ec4bd88730cce2a3411c8417016202bc11980190cca2bd43e5886692f721bc0fc8a3a889721bc2da844b08a2193416082fd0fda07d44bd8a3b10e525ee43787ed03ea15dc4bd4a3b929221ba50fc927128e21bc2da8a1f10fe299c32f8872943f21dc20b8927128e287c5258c01177d287e40f886f0aee16d43f681f5059e2524439897b92f62a324a3c5b5082e23b44a34a0d941a201a50cca1911992836336866310fd278e1b3869c935719a4433492790ee249c20b8a4b13362efa493c7d10b6a251c49387ed0b6a105c20c8a5103fe2524439822f100d249e3f689ab124d26b6227845106fa25041a8869d10fd26ae43b89ad10e6105c20c89ab14a1230643b84170832249c5258a5314a22ba446049cf8cc6201a460c5b5139e1f440fa88c1151a278a460c7d10b6a23024f1c94910e523062ac8b6b1181273e4d58873135b162c54649ab8b6a07fc4a449478d0221ea493c99b10f51896312844f08a2273a312c94110fd0dde1b082b18d461a72146c34115f2241c5e24231944e1f6a114c1f9112d085e4a38b1c812b0d14493826f012a305c26f82b1045218941468217113615dc5b582b4842f0d14493826f012a305c15882290c4a0a3410b823103c6079414c85b5144e0ddc4d5868d183526ae453883510210dde1a2826f012a0a3414c85b512820ac411480950c4a0d141378927182e26ac11881e303ca0a3410b82990b6a289c1a88377183220d454a87fc86ef300c60d428d84de0ac411881e3135602541a28017124e305c1608819051a0ddc0c782ed135a0d4426e89e3147600724f1c37d105a20945bd8828935b005c4d5826f10320b041a884df06fa20aa118c2b1045202543128345124e09bc60b821b03ba08c414982c1101a15dc59b49ab868a287204ac345012a2872114c2291355189600b826f0c4a137c3ee834504de0a642da89ad12821f7a4d6c8350f8918961a282c110321f1c19a835106f90ac61a282b114390ad614c82930b6a079429a42b1812a0d1400b8377031e0ac450f89ac856302541a28a3f002e249c1378c170562) (q (ReplayFast.packedGroup 6 0x1bac4d280e9061e195432d848b19070f4c33e8860934b0ca46418351120a321c036814103262a242898383018629a2383c329020632142d2892d0d220d441b780b3134a1df2348c329190a241450a832316ba06d40a8892302820cf41a2806d083a2ba2223cc5f0652199c383810b023a045c08d8139096e125426f8c65088e13b444288570f6a15a40d48b69130a0b041bf83510d26286c53480b505aa1a443f783471255286e41b8b9f03ca096c10d82270a9e1d5c2958a1a98cb322c63284909917238c3da4707896e317c333870709be13b41948495095a221441b88570f6a15a40d4837f06a20d4c34983230436153c2948a610a291c1e62f8667092a322c421887110ba137c3dd81a9034e0e0c5888af306fe29a444f8353173e028c0f28707122a2d8444b4c8b98be137c25684950652323464580e9020a323c1a8890506461cd43ab821b07a615a45a94c8f927a0c3a646cc890f19322e1948c8306a22414643806d028232260c9850e990f238c3a54c838652320c19485a5008e01b403980b306de241439a875707a62ef2642c073037e0502613c1b5184d2d7650a8b5d0645320e4ab814098d717b4176829c83c30acc0f04c5f98d6317c4168c81936a20aa62fcc6b18be224c63dc9b51129317e635866718f6125462f884f0fbe31fe3e081a9051b26145b48c4d0519317e6228495096e236c2568c770246314462f844918fe21c262fcaf3136a13b43df8c5f10c12c6658c8a6898f731ac63d8c450fbd31ee24a81610cce048c2568c7b109e21f4451888b0ad6315425b886307a6122c247899909de312c37686dd0592087c1be82ad0aa531ee63584ad18f531fe4af885298f7125433384b718f631f64da88a098f7058409189b518d131e65aa824898d331dc4448c6910c131de1d783b1106e13b42454c6989da31a2635c667092a048c635881d105a1f1c41188270ad6137c3d484ad104213b425b881b07a6257c0d384910916183c329847b1242060436e8c758dda0442639c1b502e931ae635889510d220ec3ea8c7189be1edc629cb69189a2b3c6294c6f859e29240f88989159e0d541248c6d817227fa635c667092a31ac427887d0fbe228c26f87c103522da4626838306fe0b6c16484ad096e1b0c445886309de060439c4c6b895a125426f8c6b0f461f4c0d488e098d7137c2568667096e314424a84ed18ce0d540918c6b03522da44c28a8905b629a456686eb075e04442484c6b892a13b409187bb0f561ebc634c3d318aa122a633c4ed177a319628781a918c71eec630c3d30f5d314643288370f6a06a45b4898506fe31346284c5f834e2b3262ec7b5188e1fba62dc2d5070530860238c2093db00540a989ed016531662fb854298af07e46064bc186fa0dfc16781a90f492c760cb850e959b2da462686e90ea61b0a0d3c1a717811ba65b486550ca60c3c566848d0dd22c7262ac65b08f60c3c18681f703ce1b8a629cc4f07060dfc628c2db14d1313e0ca81a50d8531365e78b9e96d30c2c5b44af386aa2bca625cb1d0222037c1874c49936a1efa5cfcb9f0619311e1678984988b26d43ee4c43936a1fe2541c21b150531060ce850e925b045c496493f87da24fc0304c3f8996136c6144c3d8ff20d2c3df4c3b869a23ca614c013003a30a261ccafb055a0d6261bc9850f0130d60808c33837e050a618c2dd1309253e1e7894e850f17340428286985f0f3c1098542985b07240dc80b280eb01d40a54c2b81a211d255bc101156d245e10789169853006c3af4c27837e02ca468c013003600743a242ff85fe06fc4684c2581a2191a48cc2271231022e108808b0089308e033814a983f01d460f4c2180ea02ca60fc1bf02952bee16e8afa983b235412d4c1b869e207a60cc5e30a85305e26f87ba982b03cc4874c0b89b62a32604cc09113215d442f4c098af615bc42d4b93815e099a5aec22b01652d6e2108540963f0d2419b4b1389b62b262658234955f1a8c1a18c10906720cc2434a978026006c00e8756951b006c009801d0ed529be0f88a56946f004c10a446588ca143250bc4dd002510861e783cd0842283600d801d0769280607984a510bd27d600d801d00261d424eac5851266132c47649d18c36162432249cf803a1cd245ec8bd1265272e5a2890e938b20a42ef8aae92f703cc4a9c4df0f51243e26f87b6920f03cc47ec4df0f79233626f80f30f7521fe0c0812c90f70a8c5a04873821621be10d857986a20c8a2b0c4db149d157e2b087cd0abe1f622b0c5790ac22172435c9d113ea1f0a433c73f09f90a365b9837e815302a41464855815223f2148c0a9052102560548094857302a415c483381522e4a40fc0a9163d20660548b12900f02a45ae47ed81522d6a3e5c0a912a51ece0548a6e802702a4009401b8152006a3c9c0a913951e360548a368e0702a4381477b8152206200ec0a900390bae05482ea8eef02a44ea40cd81520332390c0a914011bce054877a8d2302a450b42ed81520bb2335c0a90e4118fe054877688a302a4483444f81521e32059c0a90165113626f80af04e61e92220c0cb01a2098a20cc5730a69105e2d587f90bda2292158c8a10ff22df4452428b89be1e9a13dc8830bee1fba133c7bf046713742668ab0815f137c26584db0e7502a611980a9103e283443d8833089e1144057835104f6) (ReplayFast.packedGroup 6 0xe447187ba807313b424c83290aba21bc1e98c690f5e01e401c810b0092045c08d848d0ca629cc3de8c4d8b2a1f2c4a68c4c807301e419488f10072051c3a580e9120a0d446474a1b9632137c3348067065204f444287b503520dfc1c183510582286c03c8c570642098c12d859503ca221c35a8949175216d445b4c57865200e462b4a1b8f6a06a42ae837f06a20e0c291852f065222cc6458b690d26153c10d8323022e286c036813307a1286e1608a1b16e5303603c8b969633137c334804d00ce04f458c8079181a2e5e1e3859307fd2c6633488b30cd2048c5cb8871110a21743dd84ed034e06a46328b6915e62c641bf4b9786522e5c2768c690f5e318c2b4886e972f19a419488830f6a253c0d4898506fe0b041a88a1518ba01cc62f811702360c843ab80b304122e5a62fc329120a2d7408a875698bb253c334832918ae045c19087570412096a62bc329028e2414628c0fd0ead313648f8908986b1a4c2874c0d8f722ff663488829783045c07d8146960f15a41e9886e95bf2f0c39a4a538c0e2ff2437ca5310dd27b63dd87bd17861eba374c9b511251586265856080cf1ba403389ec952f060424649ed8cce209a374c6e900ce199c3ec46e980ce1ba4333884310e2314a374c06713da1ba250fca0f015d27b603384df0cce31f2374c6670f750c565b58536846705446394067827a08cc41180670faa15ac41d88690246314c3db8c6f160e02543f840678faa15ac3ba883b10d2048c62987b718de1fc404a8345136a224c18a863f1256248c0df89ed0296019c3b54315868a1dd431f892b124606fc4f684cf09c21dac5468067186a0c54508423b96d23132119c23319021ba4119c233020608ec6068c44847708cc07e8105020603a43348a1f152e08ec1194a1f8fa61ed43ab81a914d61fbc1a38a1f06fd2b362918ade86330f1c2c783f884670c646228c0d0cd22f9433489a509da31dc0b081230466042c62f43198cd20c6426f87d3152f31a43d143198cd20c6424c88b310ca20dc26f8c5d0f6a0d1c65481a918ae220a18cc319027a137c3348c5118d215ac3348c5109da31dc0918a9718aa2b3424683471256042c5e089e68e1713b424643198632320418c86e98f8e205c09186691042137c3d4849909da2da4626870b0dd21d4c4908b1d06ad1ba624c84ed0ca61ba456c848c995317dc47986b5194f163c4994ca588562b42473c9b10fb90c6618c88e70f4631a4651c6690fa531a60d48c6789da2dbe24c850e91cf0c6426f8c448f63030c2894319863203a4081823b159e2bcc5b7830f06261eac3d88309061607dc35e8b490db108ee08180e9024619a418783130caa07c4566834704761ed408280fd1242287c3a5423b83520dfc189856b061e195432c830b14f2261416d823b0aa20ebc5e78a6886330c644734c5f98aa1232619c3c900892f9624c89a4952f0b3c0f888d304920c4c184830b17c927de2d78a9691cf239c4fb8c0d98922dbe0d4837f07060b6c4da88791096303453481f716de31324fbc8e7027a15ac4fb81230cd22b34619849911661ed44328837035230341c181e503f20b7444188870b1e2432619c347125604f462884ed1782283c47180ae978313b42a3835106de319c610850f0326050a566cc5d0f4a2f043f587e509da12640d48355159a0b6c1c148e789be08cc24c8669134908ce09e8c330cd2239c50889b50465239e4da816102461df44738c68986715ac62189f7859e07c44c48249032627da4fcc2db0d85239e1b7836d01663084619469188a6145209ec13d105a22543338c5f095a222c4518495096e218c10b8495114612dc43183d3134e15a4194810b023604e4248848f160a13bc32d86570aa2086c46a88a310c60f4c2b4877f10fa213c12d826105821f2c453859708b6239c5ef86030a5e2c6c21589f916ad085e1e98569109e0ca409186910f8206a45b4837f06a20c8c10d85510cb2195c295830f0916123c07b84ef042d1a463bf8690994311ec06b848e993f26543718c9d83ae154264dc5950b26229c5dd889c9923081c12d82e905ee02ca646cbbb0ff530765018a72888f08ac12d413d888e208c333888f18be0ca409e810b023a046c09c84b7110212543ba88590ad20f4c2478b050cb6195c30385511122086c3e58c1c827b223c25684b702792c1e0808c8c93530ca42d28775044e241451c835106de1fc405988ab1352224209ecc91027a220424a883b065208e442c856907a6040c08280fd10de1edc3b58c99192a089c583837c992312dc4408495107621a4194823910b215a41e98c910f6e2da443784f309ee325464c837f06fa064c0d28141009e0fbc1f68425006226542a88b6d03ae28f264cc3510d262c8c1914c9786de241264acb6906260c3407b86550cb20c245d7855119271af437b822099231dd43484c8d81f61daa223c447191a13b42568820991b111c3338827092a3234085811d104212dc39c881a991b111c333882718be0ca424a84ad104212dc40d856907a621be24586530cae1a644378550990f01b40808c85028206d405946918652040c64285a5125a1a441b780b2888f199c24a8447096e3234085811d190e320e63e89a5091a12443298c82991b111c62f8667092a12b43838c8789da26964da88888e0f1c1c6328c7d024632345798c8b1896)))) (q (q (ReplayFast.packedGroup 6 0x32ce00a800d0ebd0c560fc83148937126c4704cb18fc202544d4875a995f0b5c3ed4cad8f560d143f245c18baa17043954cab8dae1cb42334333866605d2654c5290a99327e2b285670f99326e5a18bcf01da28ba64cc5cf165932561668aba9923164c4864c6985b631a263ac6070aca15325f8c0430769002e0058c748bdf17bc5f84c8f820a007a611c10518452d9618683b916c9322e26e84cd1351322603c806d07a1321e37e87549907222408e879e91eb0eb41d988f5107d3206575875098b3161c48b441386920d1c3d24037882600da232c20b18b1110e5618464806f029401b413d888604f24b7c41512dd149e1d98526989700346254c7f801a321a604c0171921022e034808a97170d1c5c5492d81fe24b2580c4b7160126a61a289a89453072451449a589a6269220bc52f082d2efe2f88bbe979317a45e449a18652156445789a1181131f6039825a98e70c2c1874c6f8afa091a231c6350c6e109c2314c6b85c231a60d2838298cb17c445b4c4d83323132549c37d06fe0b841668a9298bf1be411049cf8036004c4e74c5d82a20bb255dc199157518be2ca87cb0c5e08ac12e462f8b2a1f2c31780b288af115c5014c5780e6052a62ac3af07661532503c41f140d2f1e0fa8bc6989b06ac36c4c4b842631aa620c5ed0c9d30ae02f858104911cce348864a88cb1b2452e873308c9307e154854e981707e40f885d69717179c139829496bf02ec0138b40842f19d427486988073085c01c88148e0f01b41e7870693f30e0c11d89f8961f137c3e04a93832a291a145c607161d085e145821693db161c2a0428b80720a2c3fe496f8bce0d1c139896f052a0bdc04b428b80720a2c3d8491593da1ed236ec81110122f0c401428b952600e414584df0f4e06a4462835506a60d1c3f088050ffe0e0c16a82d70d86291c4088b9f101a079448a428b80720a2c26f87a70dba128c4018b01118a0d441aa835316be03f43ad833504f2303a5afc7a70352121c1e38c0f101a1e9c40287ff07060b0452380b505c20b541ee88110fc2177c1398298948f1b643618b5f173d1b760d488050ffe053e5b4837f07060d541a98b870a2a2dcc0618b9f0dba1b5c37786d3029e05a40b580f7085209fc04448e38aea2e2a145c039092a12b440484ed11c60a2a2b8c5710b8e116c5234be580da051a4c5c55d13152f062788c4096a70834103875a969b083c29f4b19907a07ac1864a1b81fa286a58bc4970ada0f4c5a94af589da125c5c24a9380722a4c3fe49fb866a27ec19d4af19856191a55bc4cb08412a4e01c87b100721f1401c84df0ffe201462987a68dd3181c37449fb831e057a4d4c15317ce006a1e5ca9300c501be03783ca934b132c6054995833a27ea437c30f005e0f023d8c9b51025085e01c880a827b03044ff40d78bee22da067c0bf0f61019e1e88043090d00e63338039105a04f406b886f0f8222540d483291146085c03c8669009a0e0c160806701d203f408283130e820794485406780f20ca43bf81470296062408b81d3019e10041fd8c9b07921fec0338740842f228c4318669111606a42b484a306fe0f4c5b48985109e085c085848f0cb6195c187830d0aa203dc0eb89578d7e2dca437c039105a04f406b866710dd23760ff8b6690df040c0b0889506521dfc451866911162374026895710c601e460f8bc102960624059819310de08ac1c188a705820b5c12d87fb040e08343a04957909e048c2b483d3042e042c247865b0cae11ec187830d0aa200b40eb86e281af199c06b477583f22dac18683130a6e14d414fc309061600bc65241b586120c2c37140d7807220b444a87df109e228c33488dd111606d402780d710c60a7c63f40d7807220b444a856b109e0f4c1f683ef08aa31fc01c8895134e21f42b5884f0246058426f88a918aa26c449b848f01ae00bc64f830c836b00e44168895109e06d463f46ed84762dca0dac1b5053f00e4451884f027a048c0b0829f113a07e447783f3861a0c4c184830b162d0a7e0818be2836b00e44168895114615ac43e884f10c6128c334888b07a626640da87c103520e0c1bf823b05921b0c2778181092106d601c889510fa1dfc427813d024605840818c550916123c277810b1896050c37681b5037e1b7414f80b287b70fcc1ed43cb87961c1e1098ab68dd3153c3288a7280cf089c64840398cce00e43748039111e208c3ba8067065204f426f87b70e0e19a4026895711651c1e44788230eea20ec4348067065208e409e866911020134383885912af01e45cb888d12ae045c08d886f0d6a22445dd87f1116e17ec2f384cb1519123657a848c92af01e4194814711e204144d4876a8e0f2da42b483d3160e32542798707009e0fb41f78425006226542a685510c1a2d32383cb0707a615a4383810b091e2c1432d8693061e2bc41bf47079932062e4ab8148807300e464086670072019c09e866917ca2694276818b00f21c1c0858c828317269427683290316042c246865b061e03a4644814a83170ca46448148807300e4333876700ce0ca409e88270cd2013441084ed09322c1c40d8b01163201e43b38329029223c43ac890506a2062c4a5886f10512c66085811702361234437865314e620a250dc1050eb100e6333803890df01e462640399632137c3348067027a286c24c84ed009a) (q (ReplayFast.packedGroup 6 0xea41d182fb08a103ee07d81011975113e0d181a7113e21c4421838312fe2d7c12c82cd153e0d62179c09506961de464584dd099a1d444fa809319d9069e671882713d221142678ce3104e138457187f5034e113c179855f171a32fa270cce3104e0d6c40744cf8ef2338c4138845099e0d040e081c50fda09dc27044cf86820bfc0e287ed08a2342217fc3a313460ea2179cce3104e21141a0899704ee338c4138779034e211417f84cf08a20d044cb82f30742138642281a719c6209c197884113ea13840d387d9089e15dc4508b8d1995265e6718827108a0d043bc81a705fe133c22880b302a21fb466983a2899f0d0418381c507520e941ad832e85ff338c41388450ef20bfc3fa89971142138426789f50bbe249a58fc151163d268e183845085ff070417f845115c521166718827108a0d0c19f88a10fea265e22785d1089e069c3ec81f9132d211642289a319c6209c3bc866b06be0bcc1d182b9066d211667188271972228c4228ba7101d21164228d050f3521166718845104d34160d38ce3104e048c4da88a118221a2c2ef89f5098a334e4b3832e9973338c41383610742268e3dd89a311423044686868a9347338c4138b7f0f362116193880e851f0cac67e41a7901e338c41389e9034d08661ad83a6834f338c41382190f76069c3cd8ce3104e0c941818b7f163a228210cc3251345069e671882706b6198c45181a70ef2338c41383250606113c29780790b2a099448f88ff185a0e7c10c8845016612dc5bc4219851e00f410c41a790ba128c65c87bb19c6209c192830310e219a444281a70cda22843568b1d86862e9a0d3c4ed034e24843a98b1d0e1932e6671882706062eb61a0835b10ed282e0368bac8de7089c6694643811e024c2288c80889f113c3dd864319c6209c26f88a103821de44da86f31145268e3bc80a88c871e6c22787bb09be228425386428e4303d465c464399c6209c3bc89b50cfa1a044518d0b0b6a1a9c1a087210c85113e44b8ce3104e34142278d110f35113e227885d0b1e268c3ec83c7141612dc598cb31090d268e671882713d2338c4138303089e21742c787791346344c3cd8079101e23fc1ad8c2d074d344e67188271a232dfc68849a399c6209c192880e889f34144d187d90b22338c41384a31a22338c4138779136a2dfc451879b0656113a682cce3104e27a635686a71a0a22824d1cce3104e21c442184a30476344c46987f505fa345445089b50cfa1a045a588a30cde1c944f48427134534561a68af69a27338c41386550cfa344645085e9124d338e1bc850910e2210c688868d0072338c3cd8b5f0f7632fc4da8d119a1e228a58acb150a1d21ee1878309062606bc094812f06fe0e0c0c080bb004e21ea687c663101d278616788d3130a24dc65f87ba927719c433c4643874a1fb430e86470c961a7427284530c862784289444f8606113c35388d912c20e9c05981930d2224ea686c4cb0bbe27d2685c66d06c2228a684c2f3074134061d483a306ca215260bc5771a01223e3ec889f111e0b744c28c169a0f19a44074ce3911e00e46714d05936a228a2f5c5dd0bd6004a681c2910a8531b61be8243049205ec1548c6c9a0317440fa896a99ff08ec3924cf5936e1fd2674c4d3111d2d7e0d080f312fe0c3c1c1835506a60c241898b5f025d20ce2648832997f137c4504c95835e126a62eca6906fe32541be4939835a016428a80c3049105be49c816f104a025462e821319161d6262ec34509ba133467a8cbe927320ac4dd87e283cf079c184830c8ecf26d4416417383e205ca0bac0ed18e505ce2e5899682df07e42bb882b0ece270c3f18cff012a33a40b784dd099a322c3d6875912d6024c2da85c302ea0a6462e882882df15dc4e187e303f233fc3b3817302de137426687ad067225ac066893899ff25ac2e883450fc532fe04a89a90f5a32fc3ac4387870e0c7c0a24cfd87520e840e48450973300d45cc4cfb886611d267cc34d0d1528361e483c314192cce1e38b330a8533de304821f0aa533d62fc85e5149d33ce071833699e30b7c16588e4829f06a40a74cef936a1e7a09ec6350c72182409e4af78d5a2bda654c603195133b6139877b053109e613c833499d7170c2b7896a998f0b4c6634ce9820e03fc3ac4c418b223102673c1af094e143c0c28a8906b133960d784a7136a2a941518b250a2a2a240c280c306b132663368c691696326433d4caf859e32ba671c4a70f3533862c8826499bf072c616803899bb0f4c2b4855090ff05ec43f435d88920d743084ccf999e07f45a14cdb875e0ec42474cd9894e06bc1c182d5058a23241ac81af030a143a66bc5eb0c9d292e45b84cb1495318e63187b4986708340498c3299ab179429f4c3380e230ca631cc630921334e104825c97bf0ebc1d6882f17be210a668cb4b0e49333e41e830f01da32da666c5d1051307fc1444b6384062d8a034c069041a0112476c8ed14a2177c44c4a0b83ca07c450587f499971de431f87f499931b0c64d88b88c4710dc2fa853c8b63158c2a742b78b620adc3114cc78ae607d41214a9d82f62a72662c5b115d1330e2ea8680998329e4336887898b729a455d8c5a844b08940f14cbf81260a6a2d5c5b50b5615dc5104cbd812a1f8265dc0950ea132e60fe8312996f2c6435f49039206191a65ac5950c99) (ReplayFast.packedGroup 6 0x2336303856307a62c8c2bc48af873e0cdc0a8884291470e0c0f88c6c90bb046c0594807820221740dc8702844b09d411243018602271a3fac7f51146201a456c01904de02544fd48a39052203c2d789a31021203e26d84cb1551201e4538c0111491fd6414880f100e1fd2006c00d1a0122860068c1a85e7003417940fb801a03ea114c00d0451211600688448203003408042ff801a0bfa147c00d051d227e0068cde912f0034676488f801a2832442c00d184d21c60068bf090bb003467e462f801a18ba42ac00d185902a600680a89087003442a42b9801a0ae240fc00d103d206600688188d6f003435b47ed801a1fb23e5c00d0f951ece00687b28fcf00343f34703801a1c0a1dac00d0769106e006841a904f0034484441d801a10723bdc00d0ef50bae00682ea8eef00343bb40cd801a0332176c00d05d919ae006866a8c7f003431f4451801a1142059c00d0165201e35188068feb20a4601882906c21fd434e82b70c351fd6414836111f2282426387f4901f20a41a18807933622923fac43d15511f6665e87a68f771ff43d38bf510211e6e2788a7b0a1d1dfe0798ab28a8f00343be875f06f21074346854700711df600b877c8eb32e3c0ba89c3126e19f4340830d002a19c40f78bee802f0de400b89b50ec5151e28489a4802f1d6409185470e220eac00b8b5f0efb1d04331875a8ef30b4c31a457987a615a43038bd9021615e4145454789a624d215bc547056d01be4b9806e8ee7151c5ef476f8a8e318a3b4cc5900dd1d964f6806e8ec3151c48a43db8a8e0f6a3aec9d500dd1d464e8806e83c3151c0f0470b96fa01ba35bc80700dd199e4c1806e8ccb2a2c037465f94e201ba321c54711b5189e4f2806e8c4b2554037462192ba01ba116c22d00dd187e30f806e8c2b1854037422f845e01ba30dc65f00dd184e332806e8b17162c03745878b0e01ba2c6c58d00dd166e2a3859a8b3b199c03745858b0a01ba2c4c58900dd012e2a3804a846f151c11b45578aae01ba2ccc5470c41165e2a388ae8b07186c037404d8a8e01322adc5470c4d133e2a38598862f151c2cb418b8b0601ba055c5470b39012618185910c9d011e1d283a305ea0cba00bc4df0e95005607a8aec801b1d94331877f01560d441ad83170ab6005c00a800d008e1d2c26c8017002a00343ac876b007223246594047802e00540068759008e00e40244047802e011c024c97f1965011e0238049096a062a055c7650156198c3bf8015099e184c31289b517ae1df2312c4d5099d184e33487730c26198c3bf8017002a00343ac84a10ed21dbc3128b5f0e95189626f855a8c272854331877f0ed21dbc00b800d002a1d7419383290eb21d8462984d50e95133e3b28a150cc6133c3ae83270071156e4da877c899f1d943348773002e003400a876b0cc61dfc50a84cf002e00540068c950eb1133e3b286690ee6198c3bf84ed0932005c0068015064a1d84267877d164a1d2c4d78017001a005426e89bb124a1cda267c0ab002a0d0c4b384df12c5113e128832285e70cac1a18cfd07460c0422842cd864e189212bcc870c2501be407806f114226d433188a2829b2d2c595814c834f164446a8bf682d307c45a2414d95f233fa037c06f19d103ee03c811d099e2404616406f834e227c07d87d904ae209c61887bb05ba0e0c54a817b06a227843fa814d0f36142401c868d049e05a444b8871059a01bc61c885c84af069c44f80fb0fb221c44218257114205cc3408b2b0cfa1fd42da85c90ce20bcc392823b0f75095e40781a7113e03ec3ec857d029a1e6c19382570fea0b4c46981f10486196c10d835b0cd20c8c33188850216228c24c870a84af1de4114c34d05d624ac6164169834e227c07d87d90afa05343cd87790452113c450880f0fea0d1c4958169185a0baa0b4c0fb034e08a44508509111e209a07dc257112e03ec45084df0f7605a441381a9034e227c43888431526093c4c282a31a0e291c44284ef16dd05a607d88a10996136c4fa84df04ae225c0a6879b034e227c457844f0fea0d340b4444f919e07fc2e38a2284af069c44f80fb1142132c26d89f50bc62f4c42e845b09be1eec0a6879b13ae1dc425181930352209c195844f009e0fc41dc82571831113e26584db13ea0ccc60c81e504120844189875101d2276c407433388fe12140a540fb834e227c67a814d0f36142407d8d0f00710b361a28095190103ee0d3889f0cee05343cd899b01f6079410788970b8622b44b540fb85ea0cfc19585090ef20a7407d8295087e138c13584c5185a259c51a804b18fa114207dc2f5067e07045e280fb0ab60cca0b4c2730bce0cac17a8b8b053200f4103899d0ea2072403980fd028203945f3414d829a0b340d38509104e113c35b414d829a233432188a0829b0b3432188a1101e1a1c26f89670f7605340d1816886630cc419789a386b60cd24cbc34d17c1113e26f844f0f750b364cb87bb059a209c227c0f3094e113a166c2cd1142136c26589f5101e0d0c493835b1411265e65f82cd834e227c3218827035e232412c8383136a0b346734643834e227c5bf87bb0d0216d42e582f30fe9156e04a87790c8508a644f85c30a5e1f642ad822912d5242e104890a908b30b409b8900908312dc606425784ae14f22afc07906560992270cb630e49133e25889c88203))) (q (ReplayFast.packedGroup 6 0x632354c6a90319071e0e3818c8d571abc0c644b38966063200bc69f0d56005a269c4d3031a00e4432cac30932184c43248b38bc624ca44ac5f50cbd1c4600e801b00261c42449c3430d5a2236181828e90670c0c1d2406f841e01ba224c0390892186c43e480589a60632224c449031a134c66045558b02224a224c4a3158500e640280390cc621f201cc0390ca229e201cc03910da15744464039807221d42b1888c807322543e785910892111444685550ad2086c42988df0d1a330441988b311b200e2419c90f1066005a487c5e911ef1ab449348df90fa198c40248d98606155a459c591097217c2419c4d1078e12cc4a884d5106522562b5888c912712a45634891893a2dc2446c44508921532440c7ab083e10543f28cad012a26a42f089e3075521a625381af15120e0c46486810cfa14545b987590ce2109c3188ccf0bad21660d7883b91922d2440ec3830546339a405c5150a1e030c273480788aa14523b3cc110bce2b22209c44b1151005e3b380171056063401c881d0f1220b440b8953004f05d4253877f01e6068c187812f062619541848027029e29f4276892116aa1d4c386414f953a2e8200bc18d029e06bc2538a89002e104c3e0884f01e621ea209c017031a053c25381af15122bcc464838302ea0a8c20987ab18ee1dfc0798489025e02ec0894413831a053c25388c906a21d9c0d78a89002e201c5af82b10f4a104c50f42b1835e129c1c188c905462bcc54482b0900f1efc4258b5e802f06340a784a7035e2a243b384df1152212c00b8af311920e0c15182b1900e316a00bc76709be053c454818d094e06bc3fc8c8b012a005c26684dd0026126c28a850f11120ac443084ab18250ac62cf884b0ee229841588353175e15a41be865116d9201e0d784a707060b54544887b01ea2c645a0414f8ece00e43cf814f0f23137c3c0414f807206343c587910f42053c01c818d116219a44c047678072201c4da818d094e1d9c0d78a8911920d444058cd90ff60d145088bf31047137411a44e189c2175a405c039101626d43e0480b96fe201e4da87a08fe30cfc40342e7817e1c1455d82e68ae707e4477444b8b8615cc22547d5893e2c6a3bdc33f0ef60a4a17bc2f705d202ca09ac855045604d448047b78b2a2e723cbc2730bca0a6a37ac1c918ad1a862e881ff0aba25aa0c6c18d135e31ea344c2ad0c2117c61e380791922082410888270b1703f424345578656267a240c11b1731113e49a81b90cd510e62f4866683e7162c2ab418d9126132c44985f10d4206340f9880a8863178c2c3853c83e71fc40f987d50cd2137c3db879701e61fc4411832508620c4c448895503fe0d0c1ad896713461bd4446859d023e2ba42408a0917a510c619286ad06062c720f9c8230872208c21882d30afa07c43cb883b10d21bd4460824903e601642ce8669043a087c3038881123618d4360848d0b9a16ec501418d8d4217c441188931016063421cca8508610e1e1e38664831b0e1c3ea818d0fe110c61a1835b124e28244d2418d8afa208c19388c104360d0c1ad89670646063408b88de870f1fc4411844f07720e1c5468421087210c444681ff0d12224454283030c9e23bc2c54387870e1674405468983fe23da1c3c44f0fe2202c411832b0cd2121423f8689070e1bd454288d90903220442c88b311990e1e242847f0d121a2c487847f090a19a402688810656210442c88b30cc60e1c44a896119f612044668890921f0ee44c3888c8d130cac2f185ad0b5e1a0c3448c89001a062442a884306c608ac15f48d99776243a240c96106062364240864a889f113c411490f97a622323b5c5e317a5113e227880a89031864059444f86561dac240884506b6231c421811b089e05023b5c32b090e03f4082876b121e0d8c3bb831f10aa01cc0a4490f8656241408d81311086231e1cf8687074d213642a81488d43224c2f889a510460d3413989a3101517c6449884d0faa17c444888c70afa1a843f88a9506a20d1c50789a48d4307c4455898911a623041898249055205ec184830b0172009451e45f18d4216d42f885e9111a290c4358b3e8d431f5441d886918e2243c31486a1116d243e3f8890f135e2252487c1f106f21a3401c89cb0f2d21364498963121e21341bc89af007121364c187f10f2e03cc426895917fe22324acc6290d4222542f4859109b626944ac861717a62bc2426c79701e6260c3f8883b10d22d7c4268bff111a17a45e949838c520de417c84df0f6e292c1a3869f134a136c265803917161e5c106820712fe1dac1a8879292c7224c487896306f2260c30d86b493a3171c5c44983912227544c189d093ab224445b89d18fe20b5c0b083790706299430d80390f2d258e11c896313a2137c3db889106f2058445b87f105ae26bc1c1803914ca1e5a4e8c379135e1ad24e4c19506fd25ce153828292c716d44b18973135f198c40549838bce26924b9c379007230543cb49639122158c1bc8869061e195432c83091016198c44a80390c0e2ebc3cb854f0c6a088417086f918b92576228833692ab0c941a1835b066a259c0068ba7124b0abc15c42f3924a210c0dc82f2926b236c1d0836310a924961a1828e922b1ddc1d34909864e28ca47cc5b5124d236e19383a307520c1c3bb48c185a623021c6c32b071a210c46ac11b0645) (q (ReplayFast.packedGroup 6 0x2dd253bca55114a29c63fb8a69118a0d441a38a0f101d29a652a88fd11492996140868094c310ac21383e894ab20444da8663114d291e0e58a43837602ca420c669108201342ce496b92d626f24b9c8470fb632bc524898903e229ac11d816312e61f3a50bc2d5058a113a3cbc345012613343cb8a1692d725ac3404a3d921a0f1c1058487146f03f46474a338ab217c42cb4a138d7e1f3a419c6af1065169e25c8a1287af169c1eb8ae10e3619cc36c45a78d1e19742a485a69447168433d416f82de1ea22d3c5a707ae1c742694a0d87c214324fec303073d0bbe17788549303006c00e8980934b269428749e189da126428649d789da12640678c788a9313b432b848b0ca2152457049a980f212dc0a549a58182143244bc6af039a0e9a067c4ed019d208e00b8c6489f326944fe4437864a1aac00689e1037a210c1d042b9864a0c0c15c86af07410ae635789e085371b1427c413f92ba055c0594101867e1dec40a835b13e2040409f882311521f0419b892b02ae02cc5bf8a0d05d61e8209fc8ad0e810406080882311521dec3e08213112d040640a8101067e259a080c4c5104622a43bd87c1067e26a44c18235087a10dc21f829b053a09bc38182fd0572055c3a0850916fe04043d08105008a04fc24349a9904622a43bd87c107ba225e395889c87bb09cc19f85e50f2e0a542a182fb07b9208e19f8b1304e6268c40a477b867e02544118415083e09cc4d487410126225c3bd85e50bce17840f2820d113a22a445389d70fbd1d9e3b3868a83f707ec52a4a1f802e14824ffcb6306251cae33b88a9109e287c3fd872b137a25ae2e785bd0b862d2c5b484e08e5722a44b581ef0e56218c4ef89ff114d1cae2ba867b0caa19443378671061e14cc077872a93ff07e43ef88a904fa27fa50fc1ff0ba225aa4ffc9ff0ff60be42ca8079102a0ca44f78264942b01e4431496b99d6229c4b589490aee15d43ef8863062603a407988150f4212dc35bc0790d6d208e2668822941b071442a87c113ff2dfc3d0487786b6259c43b811e8b47168c2d089f493fb035c290880493f713543e049f985560d72018c031005e0c4a439c607160a0a2c439855280a30b7c028824893eb15a457e49ed88a20cd24f4c49d09da2c1a4f2c201077a14da4f0c777039e0032176c2ed0c95276e0de81cf0165275e2e186790ca210624eac1ff1689272e238818c913f165444f49af867e04041d081cf08a10ae60668be90571269600b80d6933f18545fb89510bba16cc385821503be21c2240c0a5090126565fb8b5a930f0f1c4a8898389a2132411a45ab91522c3c07988a7002e29ac2d588b70ff50c1e0e78307074926060af89fb015a2e924b1c0c504b50efe1df87158e2e134a214c71500c9022626884c914c5008e01184290111256635f844e807300e466840278072009a270c03909c10b9e01c82e6829b00e40a6475980721d62451c0391145254e01c8cc8926b00e45af49338072317243dc03910f5246e01c8b36921f00e453b48e5807233c246fc0391931170601c85c0917f00e445f48db807232aa45cc039165921f601c8c4c90f300e45234875807222e2436c0391815219601c89f890a700e458448198072314a293c0390a4d1fae01c89948e1b00e438647cf8072313a3a8c03913fd0b8e01c82e28e5700e4597472580722c2a391c0391681021e01c80868d8300e436046e180721b8238fc03914d11c4601c88e48baf00e42eb440f8072103a35dc0390d751b1601c86c48db300e439146d780721caa364c0390d911b0e01c86d8814700e4051462780721b5a269c0390e49113e01c86c2840b00e4102435980720d62224c0390e3d085600780190429102e527801b003a004c2a3410982c20422204c01d146d101622788da814320641d183a906ca1c0a04fc609058e18da04ec577062900e601c8865013a102443e86a5013d0276269840b10da02842248039013a214c43a846b0ea21f3c388862708091c4617c87110fd51d46224885308d600e426988790aee07e4204887d0ea216d44b5471189a621e43e58503122221f2222c1cd0289102e04f80a1088a0f1c2c7895109861344388440989a63302050c03909a6027c05084d1088a1624235818d09921c444e08615019a1a74202ccc110f902862598444813f21d404ec4d310f2102c20484050142027c04e84490072214c46f8ac10afa15bc3e78abf0c42083c4db87ea91bf1124429803909a621e42058409080a028404f809d0b6a170c55f88d98b0a24ca44fc46b0c9d11162248852822711140894135865604d22f8c4b70be1113e193844e8deb159c67b46b586561bd2180c1c9060103ee19380fa801b0c9400646b3814e227a358c59113f9005e35680168a13142435941d38a12074a271c50909c512ee28484ba8a43142435a44758a1211d223bc50908ed11ce28484728a0b1424282418d8a4206320e5c1cb0319073e0e7818c837706ec0c641bd837a0632264c4c9031907360e6818c895f12bc0c644b98972063228fc51f031911c6238818c8a3b14740c6446d88da0632235c46b0319146e28d818c8a3314640c645018a020632281c503031913fe27f818c88d311a40c644d189a2063226bc4d703191a96352818c89ab13540c641c38386063226cc4d90319145e28b818c8d5f1ac40c644b5896a) (ReplayFast.packedGroup 6 0x235200fc08d096a010c426859d0cd21d5c07d8303003e198c18e40fb8086023425a832904c6086c426859d0cd21d5c39a8329120e042c1c6866307290236021884d0b3a19a447f8855065209345bc810b1086247c13187350eae086c48340438b3a19a4026884d11fe215419484b7129a2de44138843123d00ee2ce80350652095401d80fb0b2a013402184b703be0fec046866302620d6c0e4832907a22582046c59d01f6013425b83fb039a11b43bb851f0119093619486ec83bf0ca45c08595006a093412a887107ea0f0c0ef8207063e198c1948b810b3a106c0e488550eee240415f8599083e2f6a20dc4b7065226a4081809906021ddc04683d1873e0d0c284431f865207341994043809a010c02084b7118e1ad41fd8131886611da01dc31f109a23f401d81310cc61d02098c59d006a081c10483170c52198c3fd889d122e00d4104825506520d6c48283a7108a04c41e8403b91fa21342ce8669063e00d401d8757040e08243f7831711062444449888880771a34426859d0cd200d412682550652127448a81cd096a231c5bc81030076106c28389570af2007a4abc1cd112e1abc4e587768077073401a82550b3a0ca41038209062e225c3bb8471007524562ce832913d123f618f8035065201041c688c70b3a00d410883170cc618a4106804111fa22743fd8917122a2114033491794fe33344544915806a0954194821892132b4c4fc8b0491fb167401a8211062e08343348329024627a444187ef1222224c64148c7839a12d40a5431f806a2134463873504220c7a463c03504120c7a426c11701fa0e3218fc59d0cd2215c01a82550652216c18b866310c621341c6806702160c7c42283a7136a1902426c04101fa1cd410387e91222224c430476180821cd2376c90110990e36194890110aa0502190c0350652092c039877706450bbe3b087c0823b03f447e40358652047419082ef006a094625a8148806b0e3408e8035065201cc128891486430e34115803506410e3601a811d001a0ca43768843070a2352190c11b06362584059431d95be1d02177c11d0cc600d42ce8329063a1bb41d382270eee0c6c0398a2905de052218ec035023a0034331859d0652210c1c2811b120a0c8c1288b7902820bbe25b831c826b13b4374411d85de04d2046c329074e2de442140358cd2047401a8663111500d6046838d0456215408e803506420ca43318a15029100d608e859d011a0e3411588c710aa089c10d8329120e042c331803501fa1d02483c49d120d04761c68321011a0e3411588c710aa089c1948149006a01e408e80fd0e6904761c6822b0652023408e859d118e089c24e89e90d5e233451b411d811a0e3411588c710aa089c194811d006a19a4628411d811a0e3411588c7044e045c08e88fd820a1d5a463c85506521ad442e8144871b16741948669071a096c03c806d00e6198c3bb8323022e04d408d80b30246013c46389b5044a1d02463c379118e222c43188a9093a1aac5948a80918f042c32088c71905190632088610d5a1aac42f875d89321a16276848c8c8312742a089e90d5e23f22a0c9e90d55023625a88450b3a0ca425b808d10860e3408d8663044e09440a0831d820a0e52046c08d108a0ca41cf877700e60c7412d43958cd21a12129c88704a6222a046c4b70119094e5188882811b0ca41c48669072a167442284950246094c2a08117023604e412d8265043608ac113875d062e02cc48486ad0c82271c241808d12ae245c4ac885b10c624443f4495992f227a444e4917936a222a2a0c3290cc60e2448286690b3a12d42a081050d0b03f42414541896a0e241948663120a2404334859d108a0504514806d0906045405944838eae1cd44f4874084a70e54194825304ba1bcc1328a0b045601cc0598541022a0ed2129c3290712211434289170646150c12984830281245e1948395122d255e0858c8310c2241e1e98cdd0cae123a342c5910d0a241a48bc1390642096a483c6630a1212d247ec8a511522184466888890e704143b1475d912e12e418b4719914e323444e45658aca0f4c24e88728ddb0ca412d813500e62452363c97f058a0b5454e835888632954452880503d729544528a7103d6261453441eb94aa229440881eb118a23f20f5c7190f3a10c437686c703d6161c2c9885f09461d7416a82c5065219a444389e906b11d760ce881106fe19a40c081850e72221a38cca55114a211c253890683d7295445281eb11f91bb642387db195e2d244c488d3149207c4535824904860674184830b004a0aa44ac41eb908e06a44c288c50e32217c25181eb0dda1f6a0f5c6c714aa22940f589170fed07ae38c885f0eba128c5b48985118a06a442381eb03fa255a3aec23916d223144c282a3108e0c3418988110cb20c2407b86690b3a324c66e88868e331b1c25b8a3d0fee2044420897288631b1c52a88a50ab21d7442f87190f3a12dc26f87bd147a26143fb8caf146610c238cc719093229544528847120f241c43d4431878e14bc218853d099629423aec5690b3a204238cca55114a1b1c443871910be15a43094719878e1d742b5880f0fb6178c5e846c794aa229447e889914ee2044467830b061219645ff81ff108e06a44c288c512e603dc079898905820a8c363879d19261c644d086690b3a237429a888712f2))))) (q (q (q (ReplayFast.packedGroup 6 0xec19485930b221fa43fb849d0cc623343fd41bb8f86077c3f9859d00760ca433187fb0376164c2c887e90fee12742bc41bb83be1fcc3e1832912b609340dd811b022e02cc39b8209044906ee2d281bb064509363e1832903be1fcc4ad866300e61acc48c878d0e6d077e2ce87c303be1fa403c803b09120ca43f1855d009a198c3fd84b7049a09442ca87f71462181c12a81e503de096c160838306fa2ddc060835318be1c7a12ac30d16ce2cfc184830b00623292128c26107fe07945b2424d80f20ca45c0803b0912013410d822714621cdc3fb85951299077e3e1803b0aea1f94126865906120c2c5ee859d12f2077c4fa424d8f8600ec24e87e5061e0c3401681ef0b3a148c4bc83d313ea32840ef42118546017c16d887f06b1077626d843a83ab19b45d841d3896a11120dac6af13b60e9a0c7c39f074214244ed4159841e258c09cc34d17a904de19f811d823e0cda063c4b707922cec611408b85f21eda015c02b0a1d01b636c84fa807719a401d4045836a0c3201dc663003e2084194888b00761ed402288831082040c42b859d01f624b4063811b00da1d5c1138209044a02cc4428073172a09444858591096a0b04529843080db210407d8103065201b41e7821112b6022c2c880b3086208ac303818e808b00ec3da801f1042040c022811d0aea15742b788570d6e10c208ec03b0f6a04dc08e87ee826f031c4968345012a046c3ab82f70126137410689e3052613344fb404580761ed40818329096e215c2ba80c7125a04dc09c811d0fde02543ab8093041a0ccc022411d971a137c444403b803e20844458329023a220c2ce803b096a26d44c288890582031c27c811702722ea448584310eae1644505411d803e20844458837023a12d44da81a911120e0c50f88c515e60d4c43c824f05aa292c3f7411d8b3a007c01d8820818f007c41083290cc616940ac811d120a0dbc05980730d66052406384b482b30ca42d28159096a051c0a28073148505660ea801f10420ca40638147028a01cc0ac81d3192e0932063c1d5018e1ed20eac3290b4a24b40818c8518fe02cc64b8756818f0ca4331888b096e26144da88c511120d44482811d018e1e340a0806d0a8d031e19483230cc6007c50f82c10d662d740c3876d067a0d1c6628ae9175210542d7843108ea192a01dc3290076045c07e878d028e031c0ac403b91160ca40ee811b03aa1d5c08e806d0296064c359838301660b04115803b04b5075641b801f065228e43f781d507060dfc1608ba905aa0b141aa843110f2220c2c886f283ab07540c9825101d20c3c1898655061607f45d78a1284a30ca40a5825100e602ca128c22704ea078c1048c8883bb0ca4126890506a20dfc0c9814900e60772126c757023a2f92125c3d3093a336c247865b08f60c3c07b8ad3160a123c1558c930cb62d42103c6691115077e1558c9283bb16940ddc36f0165019e07e8067022e0ca40acc15901cd019e08b832900e6198c35980fd0281010e021806701fa045c07383290d1a1e34359815982ae1694059413b85d2111a021c04300cf198c43140438086217c07d83290d1a181c334885700ce1cd4036810502761acc0ac818f0422083442d8bbb0fd1063e12d826105820c5c31a83cf1325056610d822b026a290a09dc1410296042c24a86850969019e00f881b0cd2215c303882f01f628e43f488ab05ae0d4c1aa8637070618d421380c10b76214c60e404381f608e4314804311d604ec39a815903ba019c43041598d4228e43f4413b8c5208e402188eb105e03ec010866310c604ec3f482f900ce21844a0896b0b6a1ebc1a289e2827707fc5ff88cf11ba063c4a4406790461fa2021c0fb0652077c0338159008604ec3e5811b0376094209dc265123e1d82021c32901f6077c033806d00861cd442d822703ba1fa417c82070275056619480fb03be019c0ac87cb016608ac13181330b49077e039830504ca247c13181e50e6a086c108820d10b61fa429189490d4216d443080171205019e194806703be046c0dd84b50289077e03383290f9602cc115825d04c62ee4021873510b6081c33187e910c62444098c80510c1019e194813102b21f2c059822b04ba098c03385a482b3007c40d80fb0262216c194815903ba1fa40ef8735044e081c12e41df80da2eda0eec1ff17fe2374186829f1291063e18480db1949056616082f9130a1fa43d789c306fa21841a88b1e8263007c40d8329006a1cd450582c10f960bc44c2811b18fe1eba07dc01f065215642b185690aba217c40d885b006a010c07d873514160b043e5811b020a1c9c0a040fb8ad2157442d81170ab2158c42f8043065203f40738141030e1f2c131822b0166198c3594043806a0ca403680730e6a045c021824b064603f4073818f06da02ca021c06d006a1cd408b8073065203f4073804316ba05644ca404380e60ca4021818f04ba08ac0594043822e1f2c0c780fd01cd00d619482270de61f2c08d836f0645007e00f8079064204cc01a80430412019e09c8066808700d400f8321026604e408b803b90e2121a00fc03b01f623fc01a859d065219a4021801f04220104106838d0216046c42180b304c6086c18d89610cc604c444588830fde24445dd88890d5a221a098c9070fd2216c43189110c8103ee01a832903ba247c421808d86ca) (q (ReplayFast.packedGroup 6 0x328a06ec1d9058a01740d485750946262419e83bd07760eb42b8852301be076c579818502fe144c1f08a5f0a9a03744a485bf0db21d3434440dd83da09fc1108c9302ca1bdc06d80dd048a1b6206fc5750946148c28a836d01bd076e19e83ad03b20b1416a844f0df201740d4898903b60eec38885bf129207b411041db8a4615d425181d905aa0b14364873f00ba06a419e8a5f12f2153c1f0836f0a261a4c27e41d9930a017206fc3e10a9901762ba805d058a148c199837c80bb0cf42918575094601742a683e101be0d5c28a40df8aea128c19e852300ba15341f0854f01be0ef41dd83ad03b2093437d82830cba076c59a4283850611f406e8bfe849b128c2ba8523067a0eb41dd80df00ba15341f081d907c60c742a7824d0cba0a0c36c85bf051107660ec86d90ce61454286819d0fd6219a18ec2cf14890a0e25e850c849b076c11041d9897e1432043c4e91605017619e83bd07760eb42ba84a30ae207640fa8adb059e090c522854b043a01741f3831d0a2606741ab80870dfe09a20ecc57109460cf41dd83bd049a10341b7819d03620d5c1ae80870dfe13a433a869906f607fc134828303b2283452f436f8ae20dfc1b6c4a308ba10341b68c3506b90db62518a9086af06740d886c2849b15c4251833d075a0eec1ab85bf0ae2128c2ba8523067a0eb41dd835701be25240f6824d033a0db4287424d88ba1834364844f0e7e1be427e850d07c209321b6c18506fd0d5e36c83570e9a0b543088bc10e21037e2ba84a312f2148c1e9854d0556269c19e83bb075a15c41b68adb01bd0db636c86d70e9a1fac3088c351779037e2ba84a312f2148c1e9854d0556269c19e83bd07760eb406f82d506da075c4a485bf0dae139c3f5850e86db128c051c3d30a9a0aac1268c930df611ec051848f0306224206fc575094625e429183d30a9a0aac4d3833d077a0eec1d6857106ae16fc4a481ed192611ec12280df091d0d5e36c86d70e9a1fac308838108ba22e219ec5230aea07fc29b4333855a307a190c2a904410c7e126893f0da21bea18ec52314be15341558a5d0c220d743a684eb0db10c6e0fe830c828f309423a407d828a01f40a343159456153c1548224860b0b644a2420984123242174c1ff04a90b9e2da89be81370c9404d835b115d0b6e2118a4e845b08b42ab42b3897207340a5429f83461dc20c8c4c703221412146c5c30ade2cf2122c5a915b908161e58c6e83ef066c54841df971e19e42e786d683bb03bc1024007800e1f820dec66f0ce2134a07cc63501f218ca0ddc66b13d506e62c0824483671abc1d183a1037a19aa060c967124a268a04dc9a3073a1fb41598876800f198c3fd800706f21f9404d87f701821fe400b81b3003e22840ee87848367026c3fb80c10ff2198c3fd81b30372163c1e384db0996254421d41b98f86198c3fd809b01821fe40d983df0fe621ac2bb82548367001c3f481b30f8606e4193878509be1e9457f8804837306cc3fb800706f21f940dd82c10cd606e43c284df03bb201401387a483731fa43e18581000e06e40468481043612d425682430fde079443589e9087106ee00b8b1d000d06ce3fb801712aa001a09ec6af113d030633189b50ff502e6215842707e1026e33187fb000e02e43fc866d06f21f94060859d0cd22eac3038a730fde061457084f3027a17242dc86d70db21c3c397835701360aa4151855307a6118a09eca2d0c6a18cc15180f981860b8a060c5630b3902e633187fb0b3a19a43f78563000e0de4402849909da04d44a5850f134a0aa40bd870c800f001c3fb81dd0fe606ec3f187e501721fe420b84df100a1e940d48ca70fd2128c14640b9800e1fdc0ee87f301721e1406087e90b1e0f1c25b890d03ca2cc2060c0070fee07743f981bb0fca160433e89370d0219bc338830d0b6a175c0f286670cd21fbc24e83d314c102e63f1800703761f9405c8acb19361c7c0ef40b98fca0dfc1be8c9b05920b9a003c7e303762a8c2be87e515322a540bd8007048e092455a82a903ee02e45658722817306ec3f18aa30afa001c54a824705522a640bd81dd0fe61f943c280b90fd203042278a2f01d20f1c26040c1953206c40d2829e817306ec3f18aa30afa001c12481f703ca2a5412382a9156a2a640bd862903ba1fcc11c87e507be02e435e86bf0dee1b0c3e782230362030409e80ab0c6e16d42a5854507720faa05cc7e303762a54551857d000e091c1548ab5153205ec185830f01de1e9405c891b0ea2128c4b6854b15f502e60d884d4800f1f8c0dd8a95153205ec551857d03ba1f9405c81df10322b3c38f862701461b3c3738a2f0de2009409281b3107a03e4031800701ba2bec4df85a10c0e1a3c296865c857f0f1c2a1429f89aa1e920eec1bb0fc61f940fc857703ba2a8c51f8b39062a2a641868a95006205ec05c883d05521c7c1ac41dd837615dc0fc8255037615dc0fc87e5062a2cfc1868031077620f43a389470ff21764265859f03b90996291854f16da0aa41be42618c220ab4152837c84a30f54126c54d0aa20aac11041bb8376077c3f1878518861f9426f88050f4a129c49a422582ea324c1848b50837706ec0efc6630ff506ee0ef87f30f8606ec42087e8837708943e181bb0456089c0ef87f30b3a00ec19489e9148e1e344ad8736844b1f0c0ef87f30b3a) (ReplayFast.packedGroup 6 0x22e0458006827304e400345fb8ef6001a176c2ed000d17e64d7800687bb0f7400345f7985e001a2f9c767000d17c661980068bdf1e5c00344f989f2001a2f6c7f1000d179e38380068bcb22b400342f785ee001a050c0a1000d102613e8408842b09f410a406f80de001a2f0c997000d08a611480068bb71c2c0034047808e001a2ebcc41000d01a603480068b83292c00345a999aa001a2d0c6b1000d16665f3800681af035c00345978ed2001a2bccb53000d15c65c580068acf312c00345579812001a232c465000d025604a80068aa32efc00342918522001a138c271000d0ad615a80068a9b28740034037806e001a2a5c971000d151e3d680068a831e4c003452d946a001a294c703000d141e4f380068a0b28e400342eb85d6001a280c27d12c913f6507800689f7284400344f59256001a278c91d000d13ae31f800689cb09f447d408f811e001a136c26d000d026613e809884e709cc00344c78bce001a261c5e5000d12fe13e85fe8127024c003426f84de001a17ac2f5000d0a5e14b800685330a6400340918122001a249c5f9000d0fde2fd8006852b0a54003429d853a001a1cdc5e1000d0d2e2f98006868b17dc003420d841a001a109c213000d0be617c800685f70bec00343178696001a168c345000d016602c82d0815310c441480a9062e1e721c8c5d5196e06f2054c391114a02a45bf87bc872310c441481011021026e1a0809a81530cb41c880a90682026c4084391865a0c94408432d886220a218bc01f102109ae479800684bb09ac00341dd84b6097403c83168287157412a4133894e128c3c38803160212fc2518803094e1e1c09981430f8a082c40688130d421ffc2618b8f03de080c19687a70d0226c45a581dc865b13742668cb08417164c2f8414382661f1425f84a31006137c607876b101a157412a87c503ca07fc4b780068267128c40181330286204c196880d03f212fc24a820b16610cb64598c0e828712fc2b584a3100612543ba880d17c6243445e80e903ca29b2099c239097e126440484a31006129c3c3849502660fdc3ad811901fa050c4788be3065a0e6c40684cf072207e424984c3937a204a249c4cb0bde1a2a1fbc4bf0ad6128c40184991012125433088150416121c4da80e9102629ac003877508ca20321edc4a304a9082e1dc83c70ae62032099c4a31006129c3c3849507ee162c3ad84a310060fdc25f83db0ad6126440484a70f0e125424380e90266124c2618a6b000e1dd4406820b1a0512fe24c84bd8c262022149c293000d12463fe803b0f8d122e35d87430bb506ee35784e50a0206ec34c4149875e0ecc2a840e1829203840a5447d900a20aa13dc0071112208413d86ab19f111ee297881b105620a44948ca688f3340c0034475865e0e9a236c4d115611186328867c888b0d1c3c4410186860402221c3830582111221ac55d00ba0ba21a3c9b50f3e11b4230868d06f21e2c50f84df0f022064462878306a211d41a38799088610d223ac68b141230fa236c80519dd119e411800688c333bc3c38245100910d634683790a4210d4223cbcb187d10d63c88161086a10fa1a3c3470f4111163438732868f06a43c5838315e60dfc1a98347000e0b5443c4443835217a42c8801708830e0c16086910c9d10fe1a38006887717b40034437868624bc1b08aaf14120cdc2658980886b10c4208c2d7082230da219c82d114e10443d042a58c720a94319438188d60e02211c5911699106e2b3860708b6118422c808707f61ba434d8695043e1944329867310a6153436c839515dd0fee2b3860708b6118422c84ed09e21b842948a5d15ce1bd21fac3ef16ae0fa217ec2fd13b10fae55b866487c3082c003439787220e5c14c43b7803a004c00d83b6841f083c00340cb8c9a10d4053c4750882029c06583d7923e08da1eac05304910f465fd87c48797172c31a43c9949a18ca1e1c57b137d0ef6277817b0a250e562778a96871b0df416a86c9169617043404381948e06321b7c4ed15c2021c34d86550ca60f5c245436d980a24ea1a6c66d0c161a5c1518636867f1d4c4d286c2867b14ac10e8b82863b1ecc00342ef85fa001a144c3a505070cfc00342538b6a171c0c3c8b7000d04d64d287530885047e1a68006820310dc1928663003e25541ad859d0d5a268c4b3809b023e04040c38ae90bc619a45e982ef026a1e8453f829f10c504d61bc81350a821e5441b8026826b20bc013878e8203007c192835b12ce047c10d89550136198c2ce86ad086e165c33482530202001c38c81350f3a1ef44ea889882032554356801f064a0d6c4b3811f0436198c2ce8597086e19a41298a0f020204d440742458cd222c20c3c2f5041e04e421f88f3064a0d6c4b3809b171627c41cf81870036057a0edc89b09be1ee20b2c3ad0e2a0f02051c5230aea0b3c0b2820103da0a0429985230aea25e424e83ad0145059647781db077a0eec1d682c505ae0b3c1e9849d0a4615d42a6894907de16fc1228061049a280c130835d0e9a13d40b2424d87a62dc42488479021e1c42122c5bf07760eb436686cf02ca2b9423c8b7083b7017416b83bb08ce1cb436f872f075a0b141e985230aea15344a488db0b7e059430884f50cea0d5434c41d98f921ffc01d878a82cb16fc2e986d881bb15d44f2405d80ba037446240df8076))) (q (ReplayFast.packedGroup 6 0x9bc16240198bee1d2c13781e2801f044c06d8283021a003c00c87a706b633cc07240e381b60b94089820f07c2084c3a580db0506038c3d38327022e13d428340e3821a044c1f082130e96036c14180e30f4e039627e80e701ca0cda073c0e70fce19a421084bb090d038e06d80e3050104360ea80e90226266c0ae8781094e036c1bc82f70f8219b43cd82bf041e1e8c52d810d0f4e19a43da42bf93360afa17bc0db05060d842a68cf3058b17dc3a541d5822619dc0ea84e3098a036c141828192ce1e9a0eac3c7090e12ac3da84930cbe0f143de87a70cc607543e0415d878e130406d83c7020a03f43a5847904de0a0c40041138f4e1eac0898781025b05d439086408227036c00f89bb0f45036e06d815d0f7216ac3d4843501b605743dc89c3100a1efa06dc2810d020a045a5815d0f721ea45c785ab0a4615743d585c30b9e1b5c36c89b501361bf4384874d01b604b40f7811285031efc40287a70f7e10dc3318a1e8357198c3d3415d8f4e198c0ae417d88b6128c1f8415d82fa1f0427c8c4882af10ec2114091866a0cdc12e815d02ae02cc2a082f701220a72036c06d091d05f620887bd0f521eac0be81ab05022e4c1c682c50f450a063d485ab0f562d3c5a5867d126e1a04328830d0baa0a0436c837d07060ccc1ab438d8b2216ac20a841f0c4e138c45981e50f5e0c3432d87a70cc619a43e087b509da2242162c2cf0ce506ae0be87a90b561eac2b4856b0f5e1e8c1058781034f05d40d784a706fe0e0c43d80f50d1105f620887bd0b5605f42ac85690f5e0f1c26489510333134439d417d8f521eac162817d06fa069c66781ab0e3e06620d3c2c502fa10443de88050f7e1ea445187a309a2132449b81a70e750dee667844e858b20143df87a90b561eac1bf8383058a0b5434342c586aa06663d386630f8105f63d482cf0f4620143df85ab0f560dec3d382c5033205e40be8781007619a410587af093a1dba162c2c507191a1e5a7867d0d02194433885d506661c42208c9b70f7e20143d482d70b56158c20886370c0e1a3a208c7a908220b5c2d585630f56116c343468f8f52093c45582d7070605ec2d5860906b11a1e3d7820b0f4619ce0f38124886f10dc0c3412583e229ac46989890492009418581250dc5199e21d86668b5716743d3440f839a0baa200c2f9113d0f761648a3a80db060c03642e586b61e9a156c5d9081e1d2211fc55d0c0e28c420d8087043e2ddc49882df047e16dc2e2872510fe1c42086c66d09da04344f94217894e1e6c172821709d2021c15689a50e190b96269883d094e1e6c36c86db067d086610b84e9021b1d4c386409b8cfa24dc340866f10da0c3202dc05b021a22a410c81af105a026c17287de8137016c10c81a30f8206bc4168193102a0d0404d800c84330434454805b07ba227410c87df0aee16ac41681f9167e0c4c2e880f30801086602d82190b5620b210cc81506061abc02d8193064a086232ec35b05f911e61f0847887bb016c2d583dd105916ae0d089fa87bb13544c187c101e60c4c0f283dd0c4e29ac3ef410d80b6137c3e081a3100903ae08680eb0251016e32e868711522dfc3e0817500b620b450c884f0ce5016e32e805b0d0e22a40ba85ab0fbe213c1c188c90eb221ec44e80f50b221a24107843b0a7d1a2665b8b728d0f016c32e884f09be1f04079868710f620b2343c5ab0d0b1f7c08088148b57016c31485ab05ca20ec41642e582ea2dfc3e0884f05ca03d4339c5fb0c831a041c8867c85cb0c4c0f885fa827b11a466b405b8c8219cc416805b05ca227409e886314d61f7c1818684836b0c0c2c88325154e06d2342c65d062620540f28977025e1f7c027832519c119ce02d865d07060b54162837f06b2190454e405b827a218c32e86290ce620b41c1805b06fd19ce172889d08761abc17785fb0f8203cc189881503ca0d6c17e89db0506199612e8294880317ec3e0405b8c820a8c4bb812f153a016c43a42e58a5e1974314840103f207fc17287df05f220b432086af0cc91006320831285cb213c0ba8b630e0a07fc0fc838306fe0a8c17280bb0c8204ba09ec84f07be19cc44e8401027a1224309855d0a4605d412a81f903de080c35e871b0dee0942200c3df0ab216543ba87de827b13243428673113a12cc235865d109e18a4026855d0a4610041fc804f0772223c477859f03f207bc10181ff02ea04bc3ef8ba30d7e1af41cd82f90eaa1c1437b813d022604b441646858ce622743428641062607fc1a5839b04691a1623589830c2a191432486af05820e0c416465d8246129c45d865d0ce7163c4c3465d894e201445484a70cba2272332c89d06262ffc40a81f90bf20c943ef465d8e5627ea320c0f313f518fe4d888a88adb13ec1688bf30bfd0f8e1bc89d30f750bfe22881cf05fd0f5e21d853c864300ec40442658ada2bf2131c3d704c5098605487da825b1574291837d06fe2db405f8b6082271a24190854e81b715745c785230d4223bc189830d075a00c418480db107a25ac35e874f0dc6095413084a913ea09944c5854f10fa0f8c112837f025a21fc56581128bff00742ff46278b222fda2ffc01b00261df43af4437898e02ba148c2910a7d001e61d800684fb09f421b44238846001a17ec2fd000d0e5e1cb800682b305640034137826e001a09dc13b000d) (q (ReplayFast.packedGroup 6 0x17c4282874080b7017441680a10016016c0d788c904c2096440e405d807e22a4050800b102a1f7c00f87a100b609842848b7f001e207c4db8316807f002c3ef8815020200fc05087a100b610cc50f810c807f00fc00587df102a0174420889c80bb002c3ef8815003e20b40508a1f0b3a10d4086403f81ce00fc44e8863014203ec4168a1f00ba043621f85f2807f218c07380a100161f7c40a86690946222c07d882d007e1e84033806f00161f7c40a87a1065202842b48b6904962614462810b03020d4408889050dd61d0450b83450bed00fe42784df007e21ea07dc00b0d09039e2ce88148143201407280a10f422dfc45440a18c7e205400587df0142218c074859d01f6167401d8329096a026c2d2810b0496039626a800e814303a440a800b0fbe00ec2448329115212e403c85a70386003c2ce872b009a2e5c44e409b948e052c0a2807310b900fe079800e801700fc005809b0f42003c42c84d4813700fc00588150136039444e800f0142084c2f740a18142003c54a835105a20254575874081cb026c00588150142003c26f84128143048c42780a1113a07e42bb83f316cd028600788a702060b4404a892d0e82024c1198566813700fc005884f059e026c45480a1114e234c4e186550612227433d81250b6a16046538862814305cc454409b801601be26f800e807f002c0078815105a00fc26f88a8807f003c33b803f0f420c9c26a806f0c5205cc2848317014101be00788a706822eb4491866a807f003c02d88a702e617ea019c2d30b9601ba015c49706ed002e40a809b115200ac453801700162274019803f0be500ce04d88a9007e10fa005c815013622a44028815013622a401588a7109e17a411d803300b608e4589859f194e218c2518b6903ce0394334888b07a6269c4cc84d308aa14341f783e909de00a4005890881cb062c4cf40338ad615dc2c0889d070e218a015c57d102a026c454802b113a00cc0fc8b3f062603cc3d088050452287c129402b8afa213c11d809b115200ac4168a951532039c1a887cf0552230421f84fc8057026c454857d02c200ac53588c101e6086c1ad87a1064e0c8c046811717ad00ae072884f04760434269809b1152001c355802b0932081a015c6d5016200ac0d182290f41043604d88a90b3e2c4a073c09b115215f4427823b18622a5454c83510f9e0aa4460843f13e2135c11a40e5909e08ec20380e701ca2272073c57d03f22dac487853481cb026c454857d015e213c11d880508b22c4c07282cb05be113c0cb85110cd213bc44540e5868a116431b860101b709cc2d940af85a607c4143409b909e053404d882d114e016c3d089bd03e20bac14184f510a9026e453872b113a026c164837d137a19f40f281f10ca2199c2b58332813731a4427823b0d022d2c3e7844f06fe05fc216809a8103071c007406f8afe26fa01fc03f138622a201fc4df001e005c58988050bbe249c623882c80670b4c2e381f50aee252431a85c703ea331c56b8adb1542095c111400f801e1ee401f87bd13a2036c03780330f7d01be01f87bd001e277c3dc40538d5e276c17e403f83561f0402989b5007d014e0d587c1001e1ee406d8343050624443df403f81b61efc356868b0bbe2e4a007c00f0f7e02bc01f800f0f7e036c3d5859f0bc6201403787bd00a61ebc1e3876b11b230643d1856303ca0b4c121821f0f4e198c10a87c10c0e18dc043834305ca29340bb8a0680a701bc3de800f0f7e00fc2cf85e300a6036c402827d0f822bd430386130f6901be00787bf0bc623dc06d405381b620143d5857b0946116c31986370b9a0b6416380530d461f040438a5d15562c440bd869a80a7249c06d403f801e1efc06d8033823e11344d187a6801f00cc3de806f001e00fc06d80e308760bbc35782e5060e0bf44ed825d072e00f614a803d133900ce3d380330cc6250a019c0e50b9216e42da85ab0ac618a4037803f001e19dc06d8663081e0d6c07387c10f0213f43d18bab14e60cf40c2805300660a7429488390331014e3d581e504260f843a580d50cd21ed427988e507aa22fa019c7a301b6103c3c087ab0102043406a86690f6a13cc36b84d311ca22fc5d18bcf150e014c019410d81b6006416240e7841e0bd4192829504ba063a072c1ab12821f02037c681007e003c06d87ab0b961ef4357806f0cfa24dc18d839081c71abc17f81b280df036c185817511a61e0444687a2807f16ac06d87ab136a1f0401f83b9078e1ebc2b486610f6a318424e83e907da1a0433e89b1084e009465081bd196e0a0a01fc0db05061a042da85cb0f7a24dc18688d303ca27743d1400f8a5e036c089810d0f5e0a0c00787a305ea00fc21d806f01ce16aa037c10d0f5e044c01f843b0f7a15ec2da83c301b624ec00784a30a5e0de433087b50c36116c31982a50c060ddc58d802916b205941718a25100d00fe08980db0506003c3d182f501c604343d7852f003201bc14e80e501ce0d84048803f0e95039e3de845b0ad2128c33b80db0f561f04284866d12620db45398607069a0a3c56285b90c6e29743c084d3035a02ec38b8b9b078205f2072c5910a7d003e4cd80e30226036c141800f0f4e0c9c17585ed10aa0e743324019850609bc4f682fb0529003e071810d0f5e044c007878100be036c14185810032086c12382c1052a) (ReplayFast.packedGroup 6 0x1a2c2ef801b002600741d58c0f080a009c61f40858ba602141dd842e86731ab447c8b3e831720141f585e90316188c30a8146844f0cac0e083a88237089c25b80790aae096c08d8b79019a0c8a0f9c24103e505be258804c824f07e418980f3024e05ba18dc817105605340b74317829a0392183c59d0ff90bfe1e9849f07d90bde1ff83f900ee11da172c24b04de17940aa833a805f05943888055005e296216fc6010015054e0a9859885af1f2c65a416187360bb204cc1610131025e0b08096801f136400741b7836e003a047c08f001d024e049800e820f041c00741c5838a003a0dfc1bf001d07060e0800e85a30d3c00740ff81fe003a163c4dd001d05460a8800e82a7054c00742c58d1a148215fc68d0a110ac6346855a80171a7400542a78a06002a148c6a900150a3e30f800a851b0dcc005428786ea002a142c36b00150a061b4800a84fb0d84005426d86ce002a12cc61d0015094e30b800a8483160c005423386e2002a118c6a70015085634f800a84271a8c00542118cc2002a106c66300150816221880483a31e6c19f41c38afa08120dec49d160d009e01b802682830e240a041b5803e06d20d9c57d0ef1028e16a80a282b30bd40ac417d8af605f200cc3e10031026e194809a83630eb41df41af89720e02063c3e1052101ae03580c6826f0d6c09b40cf8932033a0d3c02908510666336869682eb12a44bb415d895a162a060c393018100d62c88034824f00dc4bd411985f2175a05bc52f02310236193808c804702dc01140f5823e30f204ac0a9046100f625481c2806f03d404a8037007a212c15880ba812b02540b0803703a203d626a8095806e00f44258095001e24d405dc00b0cc6204a01ec805007a06bc26f8383001e03cc0b6827f062500de0de819911922d2c55282a3006e09645958af91172339a01bc199012a05d40de887b01ea190401b8431087602ec2ac812703ca14fa093c199012a06bc0de8aa5024e232205dc199012a06bc0de8aa5119202ec093cb4316e502ee2308199012a06bc55289ab033202540ba81bd10f603d43208037086207943338aa511920a8c119887f04820894434854f0cde288a052c4ff0015025625380370952070c11184310246029416b8212806f02ec00784d5012a085405d800f006e137c4254037806e025425388cf06122ffc07a81af02ea0dfc1c182cf05aa07fc05d81b10d7221fc0c286cb00ca144c2ba83e711b9025601b883f034e057201bc0bb001e135409381b30d1a02ec0078123035e129c464838306a20b04168809515d613343a28253041a1f5c4068a9b042213ac41a856d1132216c237803684a7024c1688293053a16bc21e88d0836702ec0ae81af06fe0d4401e82150365049e05d800f024e085426a81d1835e0dfc1a8803d0367003c27d826682bb02ec0724127807a057444d40bb8176049c01e827c824f049c0e881b3034203cc363838283a302ec41f81a101e60dfc1c1831302ea0d540fe8252824f09f405dc1a1070603cc5ff82810942129c10a81a101e6048c0e88805109609b40058819061e0dfc184830b05460d5443a80bb0626049c1018a7c83a3129c0d080f3024600f413681d1001500f6091803c85030684079897f061e0a8c32c831317fe04bc54e81f9040602ec43c844906b221d41d787ff18ea167213ecb7f113509de4da889a83a3085442581d0814b1324052827c84db12a40e1826d04ee09f626a800f01e62cca13bc4a104ee066444d426d894209b413bc2150cc22222136c4c9014a16d40afc6811135029624984c30bfd00f626584df09b617fc402800f035209cc263843f07060dfc1608351007a0ce42a080a502bd095e07b80ef117d06c61868309107a1af436a8a1707060df40d88357054e0a1201ec03d0531094e5da8a1684970b440074045808a0c4a0e8c1d1126605d44ff4247884a109c29d42358d4a002a119c37b12a5088e26484b3078e11ac2c7831912a213441db41bd8332129c46481af07060a8c672800f076206f441b8c77072a1ffc1ac80b505aa13aa10ac9370eb20eb414688470246270c187830d01e607940fc800f0f920be416888810a9613342ff42138706068407242078682003a0a3c1470c8905063bb838508e2193a062c0c5028104fe13b813e83ab130c2fb411991da2f24452407d823201f20e3c4cd001d070e0d98861024621440dec66102b905560aa800e8367129c40241ab84ba276c023419989aa2dfc007418f8a5632720bfc26d0b6505de29285bf0a6905ce356881082bb26d40054145961a1f72092c16f0f8d04862558be282270f1c2648478822319ac44b410d8c36002a070c07301c20482081c7cd17861f4a07dc86117862222073ca4106750286199818501f101a6081800e80cf0c5c007405d835a2d64097405b81e601ba01fc349001d002e01f88a901420174416800b0fbe2054427805b0f4200ec24c80e710c6019c007867d03522614462866f100e0a8c4054067814200fc454881500161f7c02d87a101ce01a444e8067021a09844db80fa821b002c3ef88150b2200d44ad874081f700ec244859d0652179c282848280d3016c3d08103007e22a440a800b0fbe0ca44e18505125a13ac3a081bf011e308c23f806881cf002c3ef881500b61e84194803f115201e44208b81113a1cac00789c30206)))) (q (q (ReplayFast.packedGroup 6 0xa4414185f903560cc20f9c27d0159076e14881da82bf02b4060815f03e6204c1208111114909065dd859c83e708bc0f9815f845e057c05d422f841a1f120afc0ad018208bc3c389df0f3a057c06080ad052209b44ef82fd0f3908d60408067074908be05680c104fa112c148822f00160834044c81104a60222117c1cd05220a9c294828883e7305c06041af8522134405281af14e9076e16085290c6a0a9c16f40c985de2812056c80506a600dc056879f0f1608bc06040ad869e030406480bb13a202a411a81ff171a26b42ba8241015a0766401821103b5032605d834f047203044ef80a9046a039406481f3091207640f741f384720c84086855d0a4607bc1d7800500120eb4417849d063d076e1ec804303e502b623580ac8397072c4e5411d8496076c08e80b2815b02b416b435388fa030440b822f83de03920f9c22f03e50d3e1a782b701820d3c07282038f9207be5f589bd03de080c5a58b8f117e095c639434f868e201405d4347928e03020d7c253054e14640b040ad815a06ba191c20d0ff90b36402879e857b112c06042b7900a1f72159c2310bd90ac6192801f06b60a0c13f80cf13b50aae17a85f881930324200422d864e225a0d7c2a7035d0306060822c851b020413e8207106509de040829104fa081c1d140c1818209da143c23309f90a061d182850a5109fe17a8325073d030606088250cee01ac116c20d10190186030817c818320fc06086ad04261aac037827f004e1e64116880c84ff01bc06086ab042620fc013879904522032116c899003e0c9c3eb8a271182086c1ad86690b3a0c8c441810b0eb903060608101101903063eb822d01821e640b4806e81830d0c4068327059a07243bb80c1074108b649384c707ee132c468422b8192192a100c00b066a0adc0864191801608440c841f592ba054405941ed838a02ca0edc28703b50476146811c83b7092c0a88336837b0c1c0d2c9b500d504d63cd8134810b1154042418d854e210a09dc05f02f904de11d844e81f703ec409411d84ba0cd207dc20d0cd203ea08dc037105503d61168854819f08ac08e40a3913601ac05182551056212c0ff82f50506204c00f8325026e2e9c1ad822b0f3e0e7c4ed802703fe03d417a81e5057e033c0db839f06ca204a067c8610c5e204a051c0a3034902fe00f88128147204c44d852317ba08e4035882b1096007c3cf80a30cd22222051c52312f227d4307822480d7033c425889b006e1e7c0c6881303b61f7401d83290912028c0d28523009a01ac0de869313e901ae194886104aa12dc03c81e503fe2e0409d850510e61d8c0c4806b0165028e01b879f1096063440981db0fba0ca401d837f06fa064c05f878d0b3a148c5b680a310c209544d481e503fe046c43940a3814626340de84f710e9076e01b81f916d620640228bdd04a9068632c8bdc831b15740d24187858a061a067c805019e00dc1a340cf831a033c0d086690ffd06861bc806f0352033c1c18af3118a0d4c3098879086a0b84233832c819f01bc0678809019e20dc01d88190fa5033e0d4848909320e0c63b8af3118a033c1a98878831b01bc5fe848903b620fc40c87d7007620320c3c4db030e132c263840a82870734357832b06060e9c1af81cd0d5e19ac1d3880506b6204a088c18d039a1abc29780130556050c2cd84b5032a10141938141090204420cac8051025050e1ef8142831b0394402879f02d21f720a1c80505561f740fa814282db013c159416b864e023408840d98026191c28f86488027201431485b500261324064884b016e154444d8281105603940c68445034206944a4837f070607b4100835306aa0b5413f844f02d605b406c86be831b063406488050b6a004c26485510c5202dc44d8281105603940ca87dd0b2a12cc235807908060ee4155855d12f90aae40281a58b3a204a0cac57703ea0b3c4a48383034a065456782431542246a140c0c9100a10f42648ab10b5a06341b187dd0aa218a405b889b03ea15dc1ef8254831b201426480c90c5202dc44d85510b6a238c43040cd8cd2204a064cc010025026604c845108e20c02009c4c9002618f431d806d08d608d425989c080271324064801305020e6c40285b5019a04344cd82b0819b01b423582350c9a16d4402846b046a0aac16b82a700160334259818c8503004c1cd8805019201b42da85890b2a0a04155c6810fb90a0634082b082bf276c14082bc80272014064806d046a10f425f88d1002616242ca8a750b6a299a009c01d0036004c1da83b708d619341fc82ef09720d3a064c06d08d608d421e85dd0b1e17ac1db801d003619341da83f907fa145c25c80c900160d9c1a7406d80da18a44cd84c9016d01b640285b5099201b44cd85511136230c086406d899210f42da815f073615444688013003a006c4e7821107561d5c2ba867f0ca2194c33786710a6601b4086415f900a16d4155815e80db12741e983bb00da2242155c805087a12fc2cf85b50c52266c430810d0a460844444897913ea25240eb82ab0c22317c3a742bd8d5e146c1b089da8563230c44d4263857a0ac4131807306cf0a1414080b286c7165423586af11d10d8612c800a869f17fc527434d8eee0d8c1c28471056219321a4c10d06770d0c19d43418346126a19fc3a1074a2154197433b900a1ab426584db00de) (q (ReplayFast.packedGroup 6 0x11c035803f018207fc03c8041010a02b41a4855d067102b642580270f3d021640b80270889010603c803f008202b203cc03f018207fc023809504c2211c12a84a3010a234c5b481e70caa0c4c0bb80788083011c06081ff0082233c1898b6702ee2cfc32a830906160eb42e983db00f303dc06882568083011c06085590aba15d42bb833b10c21f7403c84b706060cac07a84e500821eda056c04700d600fc06081ff102e02b412a84a3010a2da41868313173e05dc32a830901ee134c068c6bd09d20742056c0c10aba02b2051c0cf032100fe023803f1222030201fc0a3007e039202cc111018100fe02c80d1007e011c035820701b90346023806b0182049c2224059807e011c035805901a2229416880dd8b3a1eea068c059018215dc0ff816107c50166056803f818207fc01f80d100b207d4119879c80b303040ff804711de0eb453385d30aee148c56d811d0f3e129c02c8151185606e402f80dd058608744698a5d0e4621fc49e41518aee0ba208ec57703fe0ce2068c04700d60474414403f818207fc02388ef077215dc11c806b007e0704045832702c2229426782d10cd20d6c4d18967110e0e7c0a889e9055e02cc42f8c2101a205ba0b0c3270382081c1ad839f058219ac121821b011900fe060804714ce16d403588291056005c01f40a38146011c03581610b3a022a0b0c1bd008d028e060855d008e01bc05187dc823b011c060806b1056252400b85b5007f00fc34540ad808e01ac183408b90260b443dd407586b60b040ed404780ea011c5bf81ec808f0624045804705020802023c1ed00ea03040c4808b008e112c045818900ce02b419281ab03e502b606081ed00ea022c0c4804719d607943148067024619dc19782f5015a023c14e829304e610f42fe40ad83120472023c123008e08e41978289050209b403383a5046206ac14382c71551011e130820d0246011a03ac0750182251c0f6407583da030403a80ad02c207b40c4808b0182277c1598260815b07b403a808b018202b40b0c78b03dd02b6195820280eb07b40c4808b015a03040b081c9046201d43c182f50403019c13e8289073d01d613085c303820984033820104fa01d41cf87cd05820f0a100c1c100ce14b41008367058e11cc047830082c3022c0c4806702c209d413e8155858e0cdc19a815504e630a2023c27d00ce08c40238289838a047213ac1ed0312022c03380c1065607041638275106209f417282890732071c4b48a750a8209cc39e809305690a2613e8067074a0a0617d811c84eb0704033823105de09f41d2416182c203020e4c06704ea072417a878284eb07240e0828083db07b405d422f8b1a157a113c6310a2907b60c4808b036f084c2f082aa8297019c17a822681eb01e42c680f5029506460db81ec8313064408640f58312210c07a41f5978e22920e4c3a1075207141b341918392022c05680c1045e2eec350879f13aa229410381910cd60f8c0a88966832308c413e8207074a0cdc0e28335032207d413a8500845f022c06081c9045e275410687868467016c189422f97760b441bc820d0f75072604580c1039208bc56680ba845f15741178b8d0fb908be00f89c3102507260608bbb03920304045821311f2230a0e4c22f04c2224c04540e1803e0724070420180d226a2045c08b064505be201816f07f9022e05680c10402022a092c0370f0d022e191808b024a02b41448232857b069c2994289887e0a24155c20d181d0a2626d81a906fe0d441c182c1083e0a1c2b885410af108ce037808a837f131c0df408b846600dc05d8233024a02b4060828d0512022a147c03b0265022e05482f9057a1a04045878b03de16d41478254811702a415e82ab015224dc18681e503de20bc04587fe85571a042da82aa81170ca4045428f83ca0a3a15ec239057a128c0d48985118a143c22e82a305af061443a42bd8d0216d405482ab926e0c340f282f9051f092c14e808f02390a364ef80c084670304092882b035e08cc05482c7038e293c2a3839b04a616ca119c9df1055080621a810c824b049411741eb89962712092c32303d60b3c056898500de04920f5c125064602b4037820103d608542e04201986202b20d5c233035506fe14780da824b049408d81be824b06fc01b81bf16fe04920dfc1bf0fba03043e481ef04010a263408531137908063e289c30466092c10081ab82aa0cda03ac069096e06ac03a811c8403092c0f9c23309fa0b1c53a41bf837e0d1c42580ad018207e42bb8b6b04aa128c5ee88cb008a20f40d4898516e623120dfc0c1024a20ac0d7c81703dd06ae0df811c831b0a44100818d03b502b640280ac812b03042b78094815b0834056881282bf0bd411a40ad841a07cc0af80ad0182043414881ab0d420aaa0d5c32b035e06aa120c2c1048106ae148828303560cd2120c843054e002c30083ca839f073c25a80e084030a44103828d0401076e04082070749038619580e082bf083440980c102be06be2e881ff167e05862ae810c82bf057c056829102c2076c13081af03e6002c12c8052835f02b40ed81af04c1076e05680c103e608342e1856f0246076c120416182be0af41068123015a0a440f9816100160a244ed847505de2042144c259102105860918291054e0294294847513b61474408825905da05841a58a628483) (ReplayFast.packedGroup 6 0x69e2c28000834b188400041a188f200020cfc7650001046608c8000831b2ccc00041898b5200020c3c5a1000105e62b3800082ef2e5c000416f863200020b3cca70001057660c800082b711940004155929e00020a8c421000104be20b800082572f4c000412984e20002088cbcd0001041e486800081eb256c00040f189e20002076c5dd000103ae261800081ab178c00040c18b1e0002056c0030781028e2498000814317d40004095879a000203ec3cf000101e629e800080d714fc00040658a86000202cc5450001014621d8000808f164400040418bd2000201fc3c70001008e2c98000804312b403e401584fa0632001c52f0003030400a8001075a205c01080030f16007c3e481f911de1672001c015000200fc40b80210182000c5bf884b08ce040442387c903f223d2010c0150ffe000200ac1a5008d0006000802100d5000600a8001007e08a4334803f00460bac0c980788047030406f89471111005600a802310560086020803f0042011a011c059000500560208047018200fc00a857703f226f4099881308ce20444dc80231012184c303894908362ddc2e28c070a19008e0238041018207e42bb8af504a900560008041008e030401f81550f8a0bd4195889304c20054518821b03ba07942bc88ef01fa0ee4260815d0db900560208047007e00544018af50979005619584b700a203d407e85788003000c0208047002a0004042402188ce061a000c041048a00fc050811f09b600041ad84fd187e00fc020804700060304233857703f2068c07980f1170e2884188883d121e203a000c0a1025603040208047007e047c00181a301e61dfc5c3812f06b6040427a846712ce13f42a68a75012a09840ad87e7116a008c0598021000202d403281a70d9a2b5436c40a18006011c020805d936a02b200ac787007e028c0018041008e030425380f308ce00542528811047e028200ac03f000601042338095094e068c079812f0252030413088b50046000400a805d0a460af2011c041053e000a00ac0410006068c00a40018082011c00188b5170e030401f85b7121e1b1435d86cf0dde1b4c058851515b20194011800102cd028e0238cef00062dfc40940a18082129c02380c10006068c5c380f1102222d4309880909da0dbc07585130c0a149c45f862b036207a429c40798082319c023400380de000c035c079008e01ac415400380060eb4060816f014215cc3e440a1807e054400f80a2802b0104253804711c212f2001c06f020e010401f80470182129c00180a10aee07e449c80d5047e299c477842b002a103433a84e90bb21ca40e840158182299c2918b91008200fc02381110f360ab4306854f15c2087c10e86e1089e005435f40d5808203040508577020e000c253804703f224e41bc80d501da19d40fb821881ab03042bb8041008e091c4f080d481db02840838003022203b409ac59f04cd04465f680c081db1b6402084a7008e074427680d58c262222050c107000600fc0aa812301461f72001c0470cda041c02084a701820de4001857703f22e4433c8b8f0f3624e408885cf04321c4455c82a103f5000e023866d020e0104253815506f204d43cd8179000613a44d28218800703040238041020e157433683790cf2173c2da8b8f007e028413082ef094e019c0ef84d30db21bf438e81d109da000c088883d01aa03b418881e502ed05e60bc81068007148c0018bdd04a104d60238041020e19b425380c102aa00fc0338379051a19e45c782610b6a173c1778179026a15d400a811101aa03b40bb830b12e905de14e8295012609bc39e40158342005209ac041008e05dc09a4179824600fc05141778082011c27686130fa5028e192806706b6028c13f415580f2204a088c0c1008e01043368941171e173c10b4107820e0554083803f0221041e037816f007e0de4083879f02ee1e0c050879d02c20bd4033839b04e60a6404789ec820f05dc01f806706f20104083804682ef204c0b7803f00ce0de406081f91292170c3dd416f8b3a05420aac03f00ce0d6c0aa415180de0542083c7bb0f8a052c31482be81ff041c07f875e82c30b1c0e38c2882a3204c060803f00ce0de40238b7b0f75050e20d89e10f2904ae080878282230704175409d839a007c19387dd0d560c72028c2f5045d010607281110082014402380c1035e25045f585bd159e31a45a5812b075a0272095c0c1008e1c4446f89c882230144088405388a20bf2028c051068e0102028c05300a20104060803f0896049e207819480a30304020805101ca07e404e8beb06260c345a58b8f075a0c2412b405180a2014e01f8805114a0654141835b09ea014a028c2cd024e03941ef80c10082011c5c881f90aee0de407983110caa196418484190a6e1714568805115720b2c31686970d2a06143864127859a039401e80c1008207e447a8b9101e60c440cf8659061204c40fc8577185604ac0ba8bdd05961b040bc8a7c823b1f643ad411781fa045c0e94111808e01ac23e40d181fe041c3b140a18182011c2b785c30cda00fc291860717560284539405983de0302020c079100a011c035847d0fba0654158803f8182274406080471222016401f80c10082275416640598182011c4888041008e01ac23e80d100b2037640288a481a3050c0544041808201e64da80468083))) (q (q (ReplayFast.packedGroup 6 0x29e3d8805910210286000832b003602843038563018201bc40181330ffe116c04380a6818300040fd806f023e136c17a82030272044414a809700960562050c001003602a402386ad00820282053cb270c6e027c2e685bb05b2297438881971621028618184db014e0122013c0010f62009c00d86431092028402c80ab016e1dcc06a80d10181035600d81fb00f20ee4401878702761f1205bc26114021e72013c7b10142006c4248001003602dc3b980270f0d02de1a180b6814301bc3d8408d94ea07540a9873c80fb26d4430879f15fe1f7203dc3d303e9008e00083030036019c028818704060a7403e8295011e012c03d825e8037008c050801b007e12dc04640af8002181c2b18c55010e0cf453580af036616ec12b408d8002007c1a189671346121c0f0808d02e10346000860701a10286011801b0996044c074818d014203545314113807e1302011c023100a006a011c01b0046084c089834303d1044e011820d0036008c0db806f02d21f141008c0e821b0834084c2111011034620d82d30c6d02de10580a880b31ab4026c041124d008e00d8023009a016433480b7116231dc03780c1000222c463b8143019b00040d18b2507f61452060c0270f0502de443879d068201ba02cc04d00460de402c88110002181c3e288b10f0e20243ff84ed08361a6c2898a8f077a06b43864059803604840748c0f01aa0632026c03f003603040264023807e006c011804d00b204043c388b118ee053a02cc201004600fc25584cb09b60edc17b404d808201e200dc00101a2006c06681c9042e1f74452856b10260c9c08b804d14d60b4c0a280e902d9013601f84b9022621cc243401b8002034402c879f019a02dc2648211009a134400d8ab10fba05a4141811303aa09f42a0876280b303443cf80cd016e00fc2648217114a01643ee881302d20d6c14184fd08d9016600085630c0e03cc42582390046016418783130caa19640fe831480b30694101805881a30334259803f136203a4243407783ca0192038cb7f0f05006e06684d1052212cc264803f016e008c0bb83f900ee01c428c8367001607b4084801b0b5a04aa066c001021a0334444804d01a2072425b87dd0176000424c884b13c2114c20d816f1149041e01f8106821b00fc34085b513de019206bc0f70c81033606b80cc820f030410440d181a21e7c42580b71026009c10640d1816e03d4067cb7f0f0d02de07280b7019312dc03481ec801b0d6c103820d064a033c0c8800d13fa0afa05bc0b7019203d41ad8207020e034413c8b92820f0004103835b0f3e129c3ee884b024222245c98a0902ce2294106841b13c1039e000841b1261038653a835b09f9032640980e7007e03240e381a08193019c16381c714c607540a9841c816f00040ef80c901c203d442580d1024222245c981c70b3e04ac05b85b50ac608342a484ed0c0e252c199848d010e06041e440f5936a0832064c8130192039e073878681c3129c07040e78ffe04b2070c8b101fe048206bcbf9024103260118203020d0266355800681170cac3578303027a225c0e8809880b71abc0644055825a204a00cc05d00cd00062ce818b100a016c0c580190f8a022c1838001086230c403740198032062c02d805503920004037832d131e1ff202dc05b0219022e00c808b0315031610982f280b7062c1a4837900320d0c402861300b61f1406285b50fea15f446986550cb60c244048133145a23041828921072a182c48d40c58316201430981dd124e05cc4018af51011016e0c5861300aa0bcc34181b101ea0d0c02a81af00f2132c23f83b502a2038409f40198b3a062c0fd81dd018a016c00c81bf09b620142b0880f099601bc0d48771139d031600c80c48003005c00040c58316035c26d8805058a132c2ed840a8033062c26d84cb03f6047c00381f300aa0064309875b01fa04542a0801b0a5211441c5838f04e60a6407380c4834b028c0758ab08317062c086419f81d6071c531418b8b3a1ec20beca6f10c1053e013806e80ab16743ff80550219022e0d381a5037a074c0a7405b842a000202ac7b1100a1ec402a805b02fa07940fc8219024a1e1c3e28803060e295c0b4808a82fb077406a81bd03f2053e265840880b71e1c02a81a50f6207e410c8037060e009c04589cd0f8a295c40140558f6201543c381e5046501563c387b1033e06c403585b5077206e405481a50316200c02d857b08b605f41878abd054a015432a8309029e1c8a0fcc8050f0e07ec0ee81f90f8a200c57f806e843319dc10c4047808e02a20a6c14d0f8908663d8810c8317184c458402f862e1f12000c18b0001000e001802e83ab075400042178446000205bc0b70001006600c800080930124000420f8c4e0002105caf7000108261eb8000827b04f4000412182420002089c113000106d60da80008407083c00042018ed600020ffc00304f507ee1a2800083f3165c00041f784d60002003c007000107d600183f482af055c00041f38bee000206bc0d7000107be001848a818f031c00041ed97c600020f4c4470001079e23d800082b305640004035806a00020efc209000104e609c800083bb23640004165800605920edc9950001074e459800083a3282c00041c9841600020dec895000106e621c80008363161c00041af8c4a00020d5c00310dd) (ReplayFast.packedGroup 6 0x641f2828b18ea1c34328818514e5006600d81308023049c06e8001100a07c42b5881306b608b4541816a801f001c001801b136a0b340078011100a05f2008c00100360b3401e856b06f202644308813002219a40ff40118002017c3038c5507a61f5400e845f19521bd422b400f80060b3400881690002000c00882cd003604c402f82390ad6003c45286af040e038c0a28075065d004600d81310472026445286af05de00440408067046a016c1b2877708e2023c069817900fd004616686af047203cc0ba82830326197402d40078006001c40289b5017e1f72003c0110006007c00382b70036122442888050002006c4308813064a2332003c01f1766000400d80110912214400183790132001c303856318aa00643ee87cd0f0606641e98aad17b227d46548553021e14ac154822101f21bdc2e486d88033000400d80110912214400380030132158c30389b510c20f4c5ec828b0aa6042c1a8821b0fa2204a003c003003600442448851000e26d4011401180060044010801900670c843e9401980322ecc33481948033026400c809d1025006601987c9003100ce0e68032803300043368607033229cc5a58b2b15f20062019c00117560d44141852c8043000400885630c0e000c01080e517660b34079830f0caa196451585b10666315418981fd044900860018099188a000c04c89b50562204a008c0030022007c130880501ca3114023808a803f000c1308805004201640018047003e000c40287b0803f1abc00d81b5003e0ae2010c00301c9007e000834d01da050200cc18505350046000800304c21abc02882ef0022073401087d3008e080c00f832b0c8e00641d34021839a09843578805095e055c3ee866d0506014c0dd81ca8023098400d8011007a055c3c140118002001c13080030036008442b80110fa5008e0008261100a006c43087dd002315a400840218002001c0018261100a00842b48c450023000417780510d5e011c0c381190406191c09e83b908a611c41f8804f01e2097c192804b057608dc14b8011012d008600d86691005001e13082ef00061abc0408007046a019c1ad805a8033083c13140078d5e046423880470296057c3bb80228007000c10680010042158c001801b000e084c0db80191006116c3e282d311f218e200cc003000e03140038021003601bc401829f0f0d001e00080210c52000c00d80550246001c055801909461dcc409805d009a00cc030405d80021dcc0a6404d80020b1c0cf8211101200ac1dc8078800f006c003805d0002013400384a300361dcc11c8123017e018600085630b962be45958b4b060a19ec36c80390caa1b3438b830d035607f4030405d8002128c3b9845b0ac603ec57c8b2b169619f405885150ca2065c3888b6d1641001e00d8861136e080c17a868104fa0a0c2da80070a5901560108003003621243c380550032000422d801b07a22c6c08440558036019402e87870002006c3b9805480cb000406780fa80bb0bd4101806700ba01cc03e829d00ca023c1b3407d81d60582039c00108b6019c17a82030472158c314801b06f201cc1b380b5038a023c14e85b5014618e41528b8508e60b8c069819b0306235a039c0650146067a032c0670a9a0bd4101829d0122024c1da806480bb09f403382f50036017405180eb00e3071c4e7405d8a9a080c14e809101261cd2026c00105ea080c19581c100ce14b41b38073011e096c02582928043000c10688110042000c109804c8043000c106802100060f8c408805d00e2204c4d8893701ee03bc46987c90c8101c600180210462017402882ef1026000c49b830d03ca09f41418665067d0176000823100360cac023830300ba032c12c885480bb0004118801b0656011c18183a70196094c13140218006083401083e310262dfc5b489b10f16035a010c003041a006c00c8021016e009c02c8aff0f0d016603887dc804f0144023820300d500861bc80670f75006600d8802801b0004303808708b62c9c31b809f0b9a16ec16c87250e2229740bd8b10800f0a5412e88548007000c0038019001900760008b710cae099200cc001003619a400f8019020601bc0578228803300043348327003227a402c88868033006c02c885e801b0004001800700362124080800d00de00645e18771034619a43ca40198002006c3b9878f019a1f32006c01b00de016405b4003800e007400680030032000430380870036327c62a8849136a21843cf87dd01ce017c57f80b9026a07ba001c00700060076000801b064e19a44da886113d22222001c00300330004006801b0c862124010801918ee26d43cf87dd111207c41e984ed12be275c2aa860f0c1a115412640198cd2001a001c001001a001c00d8019114a1e74130864310922dfc33480028033003400d807d0002001c006801b0c86006442482ef004e19a425d82c7038e0174094801c80bb071c00180ff00b9000e0008c77003626d4430888904ce017c1e982ff12be126c4f0859f134e183c0cd8455000501761ad84fd02a2121a013c019058e071c070400d800e007c02e8007003e0032010c8610f1e20bc096400780021ec401380a10036029c31480ab0002181c00d8c9f18aa001c09980d10f89001e0008629003607ec003811f09b6132c60781d50312031c03c8871090a1b74010838b0a81)) (q (ReplayFast.packedGroup 6 0x19ec18985b503ca01aa003c005100a0004003856b0012001400782dd01ca31ac1c1837d02f6004c425823b0e62113c3048a8f0dea0f741f284628027000400482dd06fa15ac1c1817b000a039463589b5002a19f2007c007000a0024072800f1096206405d400f8016000c002832d0026001c26484b5136a26ec243815104a6036a003c005100a001c3ee80f50f89001e0058001000e0724019800f1026004601d83290aca0832007c00b0036000400280e5039200cc2b18b2b136a26c449b867d169603dc57c8211061a19440b2832119ba12741e981d7063d001e0018001000a0cb410b80070fba1f2432187cd0f8a328c007801101c9003e00083d3093a00140728681136224dc5a580ef0b462984270830c800f000c0058005065a132425a8047000e07942438151137a204c04d82f10c320362006c26f0436078a004c009000a2012003c003065a011c0034009800620ac07a87fc800f001426481da800b0034003800500120b4c4c280030002006c169856b102e07c453588d3173e230412480f701de0c24380821f0d7209a4365808302c61dc40314009800a001c0068c310002000c0028007001a205c011800f0012206c22d8a8f0ee202c40cb8136801f000c005803f02b6286c26040058002001c006802105ba15ac002806f002e003c1738860802f03240054007801a001c00b8c470002006c0068007002e0b3c2b581f10706234c535824304920c2c10f80250dca0d5a00bc0030002001c196800d0ad60014083812f001e06a41c1837f0592006400e801703ee143c10281850c023154432401d800206a4002884b10c221940c28181102619a439c8888801f000400d800d0ad60014037884b10c2128c40986691112003c00e83b9006201dc022401d8002006c1e983e907da142c02b8b17047a0112007c4a316920e0c1bf82c91629001e0018001001a001440b882b000e01bc2b0859f03ce128c334882104760f4c4d384d308aa2784007400d804e007c00681a9132200b4006801f004e007401487cd094600043e481a90ac60e0c170837f054622d43e28ca316220f4c65484e68053002c0fd803f031a03a4260401d803e0034013800b039206a43b88032801b007c0008003003a205c2b184a30052003419140298002000c3e3801d0946158c101800b0002000c00e845b000a20ac24883d3163600ac4d38ca9077200a40b284cb02ba0b6a00fc003004e0cb40178037035200b402080170996136c345801f0f9229d42cf81670f9a0e0c1bf84a305aa145410284550c02094c04388b8803f002c0d48047003e1102016c00b000200143ee81c9005a218201bc0030016000419680050f8e007441580170392011c2b4800f03d6001c26d814701be18044af402f80060cb42338003065a00140ab87dc804f01bc0058001000a009c3ee802d9026037c19489e90419009e00580c900de2182010c003000a01bc415400597f2000400285630cee00840118a95049e2a640ce8027075e315437a860706b1009e000801b153206741278b4b15f22cac16e80390e221b3c304821f15f6070a011c003063500860108005136e0014011802703521a041138984804f002c0008b4b15f22cac2b18027005a1dcc35d8713006e00bc3e640378002116c03d403380160004017c043100500b600581c9038e0b94163824b0119009e00580df1012092c2568155038e0b1c08e815314c5008e00e80010006002c22d88170ac62cac57c8b4b0d761c4c0fa83d3092100165fc8005092a07b400cc4a30932215c3348132800b00144dd8001000a008c2b5802707a626644da80010cfa006432984ef1121009e4da810c8047000c196810701ea200a002c0050043126425180210f9a04843e940218016007e24c828e803b000c00587c70392206a004c0030946206a002c01d003e001433e89850caa29941864005803e26d4005800101922d3c00286430f9a1f2466180390f8a009c1e98ca2800b002c00d8001169e09840648211004215a4661802307a6009c01c800500120eb41d9831e804f1c5c3678027006202b2013c01b07da24fc0fe891280470c84005402183b2002a00fc01d003e06a446283830a2a030c15182d70a1d007e4da801b00020984108801f004215a41e980270f9219f432a830f061a00b4650818f0dc5008613081070f9a061c1018095041e01c200fc033001500764da800e8037048c0054019800219f4328866f13ea337410f835c802b0004328833306b100465b4867d13621a0407b839080170044005820d02490046005800f841a001a005c003088a00dc0018445136a002c402808500dd002e001811a800f1ff4001c007041a000c0ca80030022001c005800f0ffe00ba007c00f04fa000419585630031003e19581cd05220bd41d3801506cd002e000801b001e190c00588030f8a2734108880907c600043ff88d309a2132432c823b14c627d43a7859f168d002e148800b050a0d9c294881108e20224115400b85222044177808900a2002c32580a5054e11c42348a6302fe02ca007c1cd05220cac054800f136500660e6829104820e9a00ac211039d0046003820d000606540088007041900460678007000600541978276801f0a4400d836708e201b402440078002000c1bc80070ad6003c4da80110c0e049c16981f11182092431b821f017a) (ReplayFast.packedGroup 2 0x1800701d229ac00580050012001c0748069020a03f4001880500020c3c32a820d0cfa204a000c0010ad60c4c40c81e5029200341d54003800a201400580010006003c3ee881303920044019400f97f2001a001c00701d2239c001800b065a001c07e800f10e600d4409400f808e001c074830f0caa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470728 : (runProg 6 (evenMask 217) (s2470728,get4 s2470728 0) p2470728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  intro h3 h26 h27 h28 h30 h58 h60 h64 h90 h93 h106 h110 h123 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4037 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,Z1869,Z2806⟩,⟨⟨Z247,Z4140,Z247,Z247⟩,Z1089,(R u110 (R u106 Z2156 106) 110),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z477,Z1225,Z2415,Z3521⟩,⟨(R u7 Z722 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 Z2667 60),Z3939⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R (R Z938 u3 3) u27 27),(R u101 (R Z1904 u69 69) 101),Z2853⟩,⟨⟨(R u7 Z316 7),Z4160,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),(R u60 Z2233 60),Z3293⟩,⟨Z545,(R u123 Z1387 123),Z2486,Z3661⟩,⟨Z770,Z1654,(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,Z1958,Z2902⟩,⟨(R u7 Z343 7),Z1182,(R u37 Z2291 37),Z3322⟩,⟨Z593,(R u93 Z1529 93),(R (R Z2591 u113 113) u122 122),Z3773⟩,⟨Z796,(R Z1737 u42 42),Z2762,Z3979⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4112,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1020,Z2031,(R u123 (R u121 Z3037 121) 123)⟩,⟨(R u65 Z415 65),Z1202,(R u110 Z2375 110),Z3390⟩,⟨Z652,(R u93 Z1583 93),Z2651,Z3900⟩,⟨(R u65 Z849 65),Z1819,Z2783,(R Z4000 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,Z894,(R u37 Z1879 37),Z2813⟩,⟨⟨(R Z270 u5 5),Z4145,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1103,Z2170,(R u110 Z3204 110)⟩,⟨(R Z487 u90 90),(R u57 (R u26 Z1244 26) 57),Z2435,Z3551⟩,⟨(R u71 Z736 71),Z1636,Z2679,Z3945⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4075,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u37 Z1909 37),Z2859⟩,⟨⟨(R u71 Z322 71),Z4167,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),(R u60 Z2243 60),Z3300⟩,⟨(R (R Z569 u28 28) u140 140),Z1428,(R u57 Z2499 57),Z3668⟩,⟨Z774,Z1658,(R u37 Z2714 37),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2908⟩,⟨(R u71 Z366 71),Z1187,(R u110 (R u106 Z2356 106) 110),Z3328⟩,⟨Z597,(R u93 Z1536 93),Z2606,Z3816⟩,⟨Z801,(R u106 Z1753 106),Z2767,Z3985⟩⟩,⟨⟨⟨Z179,Z4118,Z179,Z179⟩,(R (R Z1049 u5 5) u29 29),Z2051,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z440,Z1209,Z2385,Z3424⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1588,(R u60 Z2655 60),Z3913⟩,⟨Z868,(R Z1839 u164 164),Z2790,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u101 Z1889 101),Z2830⟩,⟨⟨Z289,Z4149,Z289,Z289⟩,Z1121,(R (R Z2195 u59 59) u171 171),Z3227⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3613⟩,⟨(R u71 Z746 71),Z1644,Z2686,Z3949⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,(R u101 Z1932 101),Z2875⟩,⟨(R u71 Z332 71),(R u71 Z1163 71),Z2258,Z3310⟩,⟨Z573,(R (R Z1446 u90 90) u124 124),Z2554,Z3691⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3969⟩⟩,⟨⟨⟨Z153,Z4102,Z153,Z153⟩,Z1002,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨(R u71 Z370 71),Z1194,(R u110 (R u106 Z2366 106) 110),Z3357⟩,⟨(R u93 Z628 93),Z1553,(R (R Z2618 u59 59) u179 179),Z3823⟩,⟨Z806,Z1761,Z2771,Z3989⟩⟩,⟨⟨⟨Z183,Z4122,Z183,Z183⟩,Z1056,Z2057,(R u57 Z3111 57)⟩,⟨Z451,Z1215,Z2392,Z3469⟩,⟨(R u110 Z685 110),(R u93 Z1592 93),Z2659,Z3920⟩,⟨(R u26 Z875 26),(R Z1844 u164 164),Z2794,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z915 u90 90),(R u101 Z1896 101),Z2836⟩,⟨⟨(R Z298 u69 69),Z4154,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1126,(R u60 Z2229 60),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z523,(R u123 Z1377 123),(R u110 Z2463 110),Z3641⟩,⟨Z764,Z1650,(R Z2695 u124 124),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1937 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z339 7),(R u71 Z1172 71),Z2267,Z3317⟩,⟨Z581,(R (R u93 Z1497 93) u125 125),(R (R Z2566 u58 58) u178 178),Z3752⟩,⟨Z790,Z1712,Z2755,Z3974⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,Z1014,Z2025,(R u57 Z2927 57)⟩,⟨(R u1 Z392 1),Z1198,(R u110 Z2371 110),Z3384⟩,⟨Z638,(R (R Z1579 u27 27) u29 29),Z2647,Z3866⟩,⟨(R u1 Z823 1),Z1813,Z2777,Z3994⟩⟩,⟨⟨⟨Z187,Z4128,Z187,Z187⟩,(R u93 Z1067 93),(R u57 Z2076 57),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z462 u42 42),Z1221,Z2404,Z3501⟩,⟨(R u7 Z710 7),Z1606,Z2663,Z3930⟩,⟨(R u26 Z879 26),Z1865,Z2798,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z884 26),Z1870,Z2807⟩,⟨⟨Z261,Z4141,Z261,Z261⟩,(R (R Z1097 u30 30) u150 150),(R u106 Z2158 106),(R u110 Z3198 110)⟩,⟨(R u106 Z479 106),Z1226,Z2418,Z3545⟩,⟨(R u7 Z723 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2674,Z3940⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z943 u3 3) u27 27),Z1905,Z2855⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4161,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1137 7),(R u60 Z2240 60),Z3294⟩,⟨Z546,(R Z1388 u89 89),(R u57 Z2490 57),Z3663⟩,⟨Z771,Z1655,(R u37 Z2706 37),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2904⟩,⟨(R u7 Z344 7),Z1183,(R u110 (R u101 Z2304 101) 110),Z3323⟩,⟨Z594,(R u93 Z1530 93),(R (R Z2592 u113 113) u122 122),Z3810⟩,⟨Z797,(R u106 Z1749 106),Z2764,Z3980⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4113,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1021,Z2033,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u65 Z418 65),Z1203,(R u110 Z2379 110),Z3412⟩,⟨Z663,Z1584,(R u60 Z2652 60),Z3902⟩,⟨(R (R Z859 u89 89) u113 113),Z1822,Z2784,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4043 u27 27),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z897,(R u37 Z1880 37),Z2815⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,Z1107,(R (R Z2191 u59 59) u171 171),(R (R Z3206 u122 122) u125 125)⟩,⟨Z493,(R u57 (R u26 Z1245 26) 57),Z2444,Z3609⟩,⟨(R u71 Z739 71),Z1639,Z2680,Z3946⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4077,(R u1 Z40 1),(R u1 Z40 1)⟩,Z948,(R u37 Z1911 37),Z2862⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),(R u106 Z2251 106),Z3304⟩,⟨(R (R Z570 u28 28) u140 140),Z1437,(R u57 Z2503 57),Z3670⟩,⟨Z775,Z1659,(R Z2722 u181 181),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u101 (R u71 Z1988 71) 101),Z2909⟩,⟨(R u71 Z367 71),Z1189,(R u110 (R u106 Z2361 106) 110),Z3351⟩,⟨Z598,Z1540,Z2613,Z3818⟩,⟨Z802,Z1754,Z2768,Z3986⟩⟩,⟨⟨⟨Z180,Z4119,Z180,Z180⟩,(R u93 Z1051 93),Z2054,(R (R u123 Z3050 123) u124 124)⟩,⟨Z441,Z1210,Z2386,Z3425⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1589,(R u60 Z2656 60),Z3914⟩,⟨(R u26 Z869 26),(R Z1841 u164 164),Z2791,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,(R u101 Z1891 101),Z2832⟩,⟨⟨Z290,Z4151,Z290,Z290⟩,Z1123,(R Z2218 u105 105),Z3231⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2460 u64 64) u176 176),Z3632⟩,⟨Z758,Z1646,Z2689,Z3950⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4082,(R Z61 u130 130),(R Z61 u130 130)⟩,Z964,(R u110 (R u101 Z1933 101) 110),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1167 71),(R u106 Z2260 106),(R Z3311 u124 124)⟩,⟨Z574,(R u93 Z1487 93),(R (R Z2562 u58 58) u178 178),Z3696⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),Z3970⟩⟩,⟨⟨⟨Z155,Z4103,Z155,Z155⟩,Z1006,Z2011,(R u57 Z2924 57)⟩,⟨Z386,Z1195,(R u110 (R u106 Z2367 106) 110),Z3372⟩,⟨(R u93 Z631 93),Z1562,(R (R Z2619 u59 59) u179 179),Z3824⟩,⟨Z808,Z1773,Z2772,Z3991⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,(R u93 Z1058 93),Z2058,(R u57 Z3116 57)⟩,⟨(R u26 Z452 26),Z1217,Z2394,Z3472⟩,⟨(R u110 Z693 110),(R u93 Z1594 93),Z2660,Z3924⟩,⟨Z876,Z1854,Z2795,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u101 Z1898 101),Z2837⟩,⟨⟨(R u7 Z305 7),Z4156,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1127,Z2230,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z525,Z1384,(R u110 Z2465 110),Z3644⟩,⟨Z765,Z1651,(R Z2697 u124 124),Z3955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4089,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u101 Z1938 101),Z2886⟩,⟨(R u7 Z340 7),(R u71 Z1174 71),(R Z2274 u124 124),Z3318⟩,⟨Z586,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨Z791,Z1724,Z2757,Z3975⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,Z1017,Z2028,(R u57 Z2928 57)⟩,⟨(R u1 Z395 1),Z1199,(R u110 (R u106 Z2372 106) 110),Z3385⟩,⟨(R u93 Z641 93),(R u93 Z1580 93),Z2648,Z3868⟩,⟨(R u1 Z825 1),Z1814,Z2778,Z3995⟩⟩,⟨⟨⟨Z189,Z4129,Z189,Z189⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z467,Z1222,Z2406,Z3505⟩,⟨(R u7 Z713 7),Z1614,(R u60 Z2664 60),Z3932⟩,⟨Z880,Z1866,Z2799,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4039 u27 27),(R u1 Z7 1),(R u1 Z7 1)⟩,Z887,(R u37 Z1873 37),Z2808⟩,⟨⟨Z267,Z4142,Z267,Z267⟩,(R (R Z1098 u30 30) u150 150),(R u110 (R u106 Z2161 106) 110),Z3199⟩,⟨(R u106 Z481 106),Z1227,Z2430,Z3547⟩,⟨(R u7 Z725 7),Z1634,Z2676,Z3941⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4073,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u37 Z1906 37),Z2857⟩,⟨⟨(R u71 Z320 71),Z4163,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2241,Z3298⟩,⟨Z557,Z1425,(R u57 Z2493 57),Z3665⟩,⟨Z772,Z1656,(R u37 Z2710 37),Z3961⟩⟩,⟨⟨⟨Z87,Z4094,Z87,Z87⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2906⟩,⟨(R u71 Z361 71),Z1184,(R u110 (R u101 Z2311 101) 110),Z3324⟩,⟨Z595,(R u93 Z1534 93),(R Z2593 u122 122),Z3811⟩,⟨Z798,Z1750,Z2765,(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4116,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1022,Z2034,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u65 Z424 65),Z1205,Z2382,Z3413⟩,⟨(R (R Z673 u30 30) u142 142),Z1585,Z2653,(R Z3906 u27 27)⟩,⟨Z864,Z1825,Z2786,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,(R u37 Z1885 37),Z2817⟩,⟨⟨Z285,Z4147,Z285,Z285⟩,Z1115,(R (R Z2193 u59 59) u171 171),Z3211⟩,⟨Z497,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3610⟩,⟨(R u71 Z742 71),Z1641,Z2683,Z3947⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R u37 Z1915 37),Z2863⟩,⟨(R u71 Z330 71),(R u7 Z1149 7),(R u106 Z2253 106),Z3305⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1442 u90 90) u124 124),Z2511,Z3689⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),Z2910⟩,⟨(R u71 Z368 71),Z1191,(R u110 (R u106 Z2362 106) 110),Z3352⟩,⟨Z599,Z1541,(R (R Z2615 u59 59) u179 179),Z3820⟩,⟨Z803,(R u106 Z1755 106),Z2769,Z3987⟩⟩,⟨⟨⟨Z181,Z4120,Z181,Z181⟩,Z1053,Z2055,(R u57 Z3106 57)⟩,⟨(R u26 Z443 26),Z1212,Z2388,Z3427⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u93 Z1590 93),Z2657,Z3916⟩,⟨Z871,(R Z1842 u164 164),Z2792,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z911 u90 90),(R u101 Z1892 101),Z2833⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,Z1124,Z2223,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1373,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3633⟩,⟨Z761,Z1647,Z2692,Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,Z966,(R u101 Z1934 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z334,(R u71 Z1169 71),(R u106 Z2262 106),(R Z3315 u124 124)⟩,⟨Z577,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R Z2563 u58 58) u178 178),Z3703⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2753,Z3972⟩⟩,⟨⟨⟨Z156,Z4104,Z156,Z156⟩,Z1009,Z2022,(R u57 Z2925 57)⟩,⟨Z387,Z1196,(R u110 (R u106 Z2368 106) 110),Z3375⟩,⟨(R u93 Z635 93),Z1563,(R (R Z2620 u59 59) u179 179),Z3825⟩,⟨Z811,(R Z1787 u3 3),Z2773,Z3992⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,(R u93 Z1060 93),Z2059,(R u57 Z3117 57)⟩,⟨(R u26 Z454 26),Z1219,Z2395,Z3488⟩,⟨Z699,(R u93 Z1595 93),(R u60 Z2661 60),Z3926⟩,⟨Z877,Z1856,Z2796,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,Z921,(R u101 Z1899 101),Z2841⟩,⟨⟨(R u7 Z306 7),Z4157,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1128,(R u60 Z2231 60),(R Z3261 u125 125)⟩,⟨Z529,(R u123 Z1385 123),Z2470,Z3645⟩,⟨Z768,Z1652,(R Z2698 u124 124),Z3956⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,Z973,(R u110 (R u101 Z1939 101) 110),Z2889⟩,⟨(R u7 Z341 7),(R u71 Z1175 71),(R u37 Z2287 37),Z3319⟩,⟨Z587,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z2588 u113 113) u122 122),Z3756⟩,⟨Z794,Z1728,Z2758,Z3976⟩⟩,⟨⟨⟨Z160,Z4109,Z160,Z160⟩,Z1018,Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z396 1),Z1200,(R u110 (R u106 Z2373 106) 110),Z3386⟩,⟨(R u93 Z644 93),(R u93 Z1581 93),(R u60 Z2649 60),Z3896⟩,⟨(R u65 Z840 65),Z1817,Z2780,Z3997⟩⟩,⟨⟨⟨Z190,Z4130,Z190,Z190⟩,Z1076,(R Z2086 u42 42),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u106 Z470 106),Z1223,Z2408,Z3506⟩,⟨(R u7 Z714 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2665 60),Z3936⟩,⟨(R u26 Z881 26),Z1867,Z2800,(R Z4035 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4040 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,Z891,(R u37 Z1875 37),Z2811⟩,⟨⟨(R Z269 u5 5),Z4143,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1102 u30 30) u150 150),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u110 Z3200 110)⟩,⟨(R u106 Z484 106),Z1228,Z2434,Z3550⟩,⟨(R u71 Z733 71),Z1635,Z2677,(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u37 Z1908 37),Z2858⟩,⟨⟨(R u71 Z321 71),Z4164,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R u60 Z2242 60),Z3299⟩,⟨(R (R Z567 u28 28) u140 140),Z1426,(R u57 Z2497 57),Z3666⟩,⟨Z773,Z1657,(R u37 Z2712 37),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2907⟩,⟨(R u71 Z365 71),Z1186,(R u101 Z2317 101),Z3327⟩,⟨Z596,(R u93 Z1535 93),Z2594,Z3813⟩,⟨Z800,(R u106 Z1752 106),Z2766,Z3984⟩⟩,⟨⟨⟨Z178,Z4117,Z178,Z178⟩,Z1023,Z2035,(R u123 (R u121 Z3040 121) 123)⟩,⟨(R (R Z436 u89 89) u105 105),Z1206,Z2383,Z3415⟩,⟨(R (R Z674 u46 46) u142 142),Z1586,Z2654,Z3910⟩,⟨(R u26 Z866 26),Z1831,Z2788,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4045 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨Z287,Z4148,Z287,Z287⟩,Z1119,(R (R Z2194 u59 59) u171 171),Z3226⟩,⟨Z500,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3612⟩,⟨(R u71 Z745 71),Z1642,Z2685,Z3948⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,Z952,(R (R Z1931 u46 46) u166 166),Z2869⟩,⟨(R u71 Z331 71),(R u71 Z1158 71),Z2256,Z3306⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1444 u90 90) u124 124),Z2541,Z3690⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3968⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,Z1001,(R u101 (R u71 Z1999 71) 101),Z2911⟩,⟨(R u71 Z369 71),Z1193,(R u110 Z2365 110),Z3353⟩,⟨(R (R Z625 u5 5) u29 29),Z1542,(R (R Z2616 u59 59) u179 179),Z3821⟩,⟨Z804,(R u106 Z1758 106),Z2770,Z3988⟩⟩,⟨⟨⟨Z182,Z4121,Z182,Z182⟩,(R u93 Z1054 93),Z2056,(R u57 Z3110 57)⟩,⟨(R u26 Z446 26),Z1213,Z2389,Z3446⟩,⟨(R u110 Z682 110),(R u93 Z1591 93),(R u60 Z2658 60),Z3919⟩,⟨(R u26 Z873 26),(R Z1843 u164 164),Z2793,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z914 u90 90),(R u101 Z1895 101),Z2834⟩,⟨⟨(R Z295 u69 69),Z4153,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,Z2228,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z522,(R u123 Z1374 123),(R u110 Z2462 110),Z3635⟩,⟨Z762,Z1649,(R Z2694 u124 124),Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4087,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u110 (R u101 Z1936 101) 110),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z335 7),(R u71 Z1171 71),(R u106 Z2264 106),(R Z3316 u124 124)⟩,⟨Z579,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z2565 u58 58) u178 178),Z3704⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2754,Z3973⟩⟩,⟨⟨⟨Z157,Z4106,Z157,Z157⟩,Z1012,Z2023,(R u57 Z2926 57)⟩,⟨(R u1 Z389 1),Z1197,(R u110 Z2369 110),Z3382⟩,⟨(R u93 Z637 93),(R (R Z1574 u27 27) u29 29),(R Z2643 u113 113),Z3854⟩,⟨(R u1 Z814 1),(R Z1788 u3 3),Z2776,Z3993⟩⟩,⟨⟨⟨Z186,Z4125,Z186,Z186⟩,(R u93 Z1064 93),Z2061,Z3158⟩,⟨(R u26 Z457 26),Z1220,Z2401,Z3500⟩,⟨Z705,Z1604,(R u60 Z2662 60),Z3928⟩,⟨(R u26 Z878 26),Z1860,Z2797,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R u101 Z1901 101),Z2843⟩,⟨⟨(R u7 Z315 7),Z4158,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,Z2232,Z3292⟩,⟨Z541,(R u123 Z1386 123),(R u110 Z2475 110),Z3651⟩,⟨Z769,Z1653,Z2700,Z3958⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,(R u110 (R u101 Z1940 101) 110),Z2896⟩,⟨(R u7 Z342 7),Z1177,(R u37 Z2290 37),Z3321⟩,⟨Z592,(R u93 Z1528 93),(R (R Z2589 u113 113) u122 122),Z3757⟩,⟨Z795,(R Z1734 u42 42),Z2760,Z3978⟩⟩,⟨⟨⟨Z161,Z4110,Z161,Z161⟩,Z1019,Z2030,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u1 Z401 1),Z1201,(R u110 (R u106 Z2374 106) 110),Z3388⟩,⟨(R Z647 u69 69),(R u93 Z1582 93),Z2650,Z3898⟩,⟨(R u65 Z843 65),Z1818,Z2781,Z3998⟩⟩,⟨⟨⟨Z191,Z4131,Z191,Z191⟩,Z1088,(R u110 (R u106 Z2154 106) 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R u106 Z473 106),Z1224,Z2411,Z3519⟩,⟨(R u7 Z719 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2666,Z3938⟩,⟨(R u26 Z882 26),Z1868,Z2804,(R Z4036 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470728 ok2470728)
