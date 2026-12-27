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
private def s2469963 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (lf 130303739125901) (lf 14698569875) (lf 508966138500743216)) (node (node (lf 1302663) (lf 139652339056726) (lf 1302663) (lf 1302663)) (lf 507942) (lf 1679517) (lf 17249050861)) (node (lf 1270064574955216914) (lf 141300197630113) (lf 61029808365639) (lf 3277079)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 68726792478821) (lf 13422878792))) (node (node (node (lf 107761535877253) (lf 13422362691) (lf 107761535877253) (lf 107761535877253)) (lf 16040468655) (lf 9076798002144061571270) (lf 1007699)) (node (lf 14026940557) (lf 1126004373065187498) (lf 140202833862875) (lf 9445881521099733975230)) (node (lf 1302559) (lf 1613893) (lf 62129454243941) (lf 3309873)) (node (lf 827427) (lf 14027432133) (lf 139104127639781) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 5973286937) (lf 1859763)) (node (lf 237593) (lf 1564735) (lf 15101321425) (lf 1157564759124213952)) (node (lf 12819095703) (lf 12027664488512367419458) (lf 7047028777) (lf 3260747)) (node (lf 96218610196643) (lf 1958095) (lf 9298226494919463764140) (lf 10469629980))) (node (node (node (lf 112711552868493) (lf 15034081376) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607919) (lf 1827035) (lf 13946306041455445885018)) (node (lf 1677910025) (lf 1144019871287591070) (lf 8634112179769926238370) (lf 3293449)) (node (lf 53328528744465) (lf 128107668906183) (lf 7449976939) (lf 3244399)) (node (lf 1044931881915957384) (lf 123709085524113) (lf 132507192058031) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 8707709976289488486540) (lf 134154915823812) (lf 141303419363561)) (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 106115288604825) (lf 1826911) (lf 2089087)) (node (lf 10671579283) (lf 9445602264933595480224) (lf 468430992672604198) (lf 3277083)) (node (lf 1335331) (lf 1925325) (lf 62129722662957) (lf 15033491552))) (node (node (node (lf 1630343) (lf 1597519) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 9076798002144061472918) (lf 2056437)) (node (lf 11879587985) (lf 1126004372394033306) (lf 140202699612375) (lf 141304359002353)) (node (lf 2080595991) (lf 13758963909) (lf 7584161895) (lf 3309887)) (node (lf 827437) (lf 13758931085) (lf 132507057823949) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 123709622509769) (lf 2072821)) (node (lf 2080579607) (lf 69823350956079) (lf 9445746397715736690848) (lf 3187075)) (node (lf 1318945) (lf 7896134315035445444742) (lf 132506789404873) (lf 3244369)) (node (lf 1035923583082487942) (lf 53331750395921) (lf 69826572574827) (lf 125354795368476))) (node (node (node (lf 918828891648401540) (lf 15436734566) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 14967070931) (lf 2072827)) (node (lf 396334361072549896) (lf 4362584096) (lf 7315693637) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 8560262142083443769540) (lf 16040960235) (lf 3252619)) (node (lf 11745468587) (lf 8265082710607389065360) (lf 140203773452463) (lf 131952670539816)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 52232641372183) (lf 132506789224625)) (node (node (lf 3288473609) (lf 138553766936676) (lf 3288473609) (lf 3288473609)) (lf 12819341491) (lf 53332690001951) (lf 69827176546366)) (node (lf 17594132414476) (lf 565315) (lf 131407143297191) (lf 3227941)) (node (lf 12013854883) (lf 1925315) (lf 68726792429645) (lf 16912539772))) (node (node (node (lf 40134926016521) (lf 15033172035) (lf 40134926016521) (lf 40134926016521)) (lf 26941189365801) (lf 6510288983) (lf 2056439)) (node (lf 188435) (lf 12684992669) (lf 9371954918371161129118) (lf 141304358904001)) (node (lf 3468267126628559306774) (lf 125907571875973) (lf 7047274537) (lf 3227973)) (node (lf 56627600613411) (lf 1695823) (lf 132507057627309) (lf 138548666662936))) (node (node (node (lf 7379454313395251101828) (lf 125357748158536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91880723694654925561987088) (lf 15101272217) (lf 16577781975)) (node (lf 10256777031044749778962) (lf 11732696719620923834398) (lf 6913024035) (lf 3260675)) (node (lf 53328528793625) (lf 44535120453701) (lf 132506789388457) (lf 3244383)) (node (lf 2751782921) (lf 62127843385361) (lf 69826438324327) (lf 139648446742556))) (node (node (node (lf 647185) (lf 16913129596) (lf 647185) (lf 647185)) (lf 132504104607913) (lf 2072795) (lf 2056427)) (node (lf 119309428007049) (lf 106115691389089) (lf 9003074085041039229124) (lf 3293455)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 16846282987) (lf 3309947)) (node (lf 15772000427) (lf 6107619411) (lf 9372022478413690945710) (lf 11543273516)))) (node (node (node (node (lf 873787397950718084) (lf 126456722931776) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 423386749323493398) (lf 9445818464107209818288)) (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (lf 16845889691) (lf 105784551419033653416149022) (lf 140204578824415)) (node (lf 12684861595) (lf 1614019) (lf 9076843046387410583718) (lf 3227943)) (node (lf 3020234787) (lf 5436448837) (lf 110016824868412175078228012) (lf 94568200896536))) (node (node (node (lf 1188989886728896521) (lf 15435874371) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 62125695688745) (lf 5973401625) (lf 2056419)) (node (lf 12013756563) (lf 139101174472877) (lf 53332622901280) (lf 141304224555201)) (node (lf 14966595743) (lf 15369543813) (lf 7047258153) (lf 3342663)) (node (lf 3154436131) (lf 909391) (lf 139104127393965) (lf 105563585773596))) (node (node (node (lf 1207006484530069517) (lf 139651399532616) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 106114751783085) (lf 1794139) (lf 8389615723)) (node (lf 711652314142883974) (lf 140200686117039) (lf 15369789603) (lf 3350935)) (node (lf 35736342732817) (lf 3837319124235667931144) (lf 1049465172316979368) (lf 3195245)) (node (lf 101716168335497) (lf 132505178579145) (lf 110621361574202983892762670) (lf 13087604776))) (node (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (lf 8855301943827497287824) (lf 2072801) (lf 8389607532)) (node (lf 972878684850667656) (lf 106115557171361) (lf 1099008066820260036) (lf 3227925)) (node (lf 106113677893777) (lf 745551) (lf 1941613) (lf 11543830572)) (node (lf 1053937981860438178) (lf 1794259) (lf 62129722499121) (lf 13892943916))))) (node (node (node (node (node (lf 548899) (lf 131952938975276) (lf 548899) (lf 548899)) (lf 846773498580123788) (lf 1777875) (lf 132507192107241)) (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (lf 507926) (lf 2072733) (lf 17249050813)) (node (lf 10671595675) (lf 7121298999747529801888) (lf 61029808136231) (lf 3326231)) (node (lf 123708011454609) (lf 1695949) (lf 68726792478765) (lf 1105999))) (node (node (node (lf 1122439) (lf 13423370312) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 8191327264458147414166) (lf 811091)) (node (lf 10805715081) (lf 1126004373065187482) (lf 140202833862871) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 55530505183301) (lf 7047274597) (lf 3326257)) (node (lf 368681) (lf 1712333) (lf 130307900350637) (lf 10201194520))) (node (node (node (lf 110511187370117) (lf 16913031292) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 15101272279) (lf 1728691)) (node (lf 151734483877906) (lf 4362592303) (lf 141302345490593) (lf 1157564758318907584)) (node (lf 14966579351) (lf 12027736546106405347394) (lf 132506789404901) (lf 3293515)) (node (lf 127004935774371) (lf 1712209) (lf 9298240007367613317292) (lf 13892812828))) (node (node (node (lf 95118293049477) (lf 15301640271) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 1794259) (lf 17114833147)) (node (lf 5972893719) (lf 1581121) (lf 1876069) (lf 3326217)) (node (lf 53330676293657) (lf 128107132035269) (lf 8255283307) (lf 3285391)) (node (lf 1044936279962468488) (lf 132505178546321) (lf 140203907735727) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 1062952877763674252) (lf 1761367) (lf 132507192074417)) (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 12886417576) (lf 53332690034775) (lf 69827243663423)) (node (lf 14698111123) (lf 9445602264933327044768) (lf 495453140528185382) (lf 3178785)) (node (lf 319523) (lf 1794255) (lf 68727060930637) (lf 15301927012))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 9076798001593970114710) (lf 2007267)) (node (lf 14027202705) (lf 12953559213) (lf 140202699612319) (lf 141304359002337)) (node (lf 4228112407) (lf 125907840344261) (lf 62129454243913) (lf 3350935)) (node (lf 1315106069726691362) (lf 1941709) (lf 132507057823917) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 13893173320) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 123709622509721) (lf 2007269)) (node (lf 5838675991) (lf 69823350956063) (lf 1859683) (lf 3195139)) (node (lf 35736342749213) (lf 8486430125394151096454) (lf 132506789404841) (lf 3342673)) (node (lf 1035923583015338118) (lf 62127843418129) (lf 69826572574823) (lf 126454307012636))) (node (node (node (lf 918828892453707908) (lf 16107044943) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607917) (lf 16846151899) (lf 17114816747)) (node (lf 119307817394327) (lf 35738289045536) (lf 486445941139456068) (lf 3211535)) (node (lf 88521357631641) (lf 7969930299079227113608) (lf 15906726115) (lf 3187075)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 8855513644349823500462) (lf 138549740404776)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 423386749323591750) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 139653278580836) (lf 5435957257) (lf 5435957257)) (lf 12819341483) (lf 69825498701855) (lf 69827176415294)) (node (lf 88521223397517) (lf 581699) (lf 9076870068535266394310) (lf 3309861)) (node (lf 15235080355) (lf 1925339) (lf 68726792429613) (lf 17046757502))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622125) (lf 53332287348761) (lf 2023651)) (node (lf 679955) (lf 16980091053) (lf 9371950412022486253726) (lf 141304358772929)) (node (lf 10805829787) (lf 15369609413) (lf 57731273269289) (lf 3342661)) (node (lf 3154452519) (lf 663631) (lf 139104127590605) (lf 139648178307096))) (node (node (node (lf 7379454317793767399558) (lf 126457259802696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 91882494582086001678942224) (lf 14564270233) (lf 139654554501334)) (node (lf 87421443301523) (lf 12953575599) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 53330676293663) (lf 44535120453641) (lf 128108474212521) (lf 3277151)) (node (lf 3288670217) (lf 62128917192721) (lf 69826438291503) (lf 94569274638376))) (node (node (node (lf 647199) (lf 17046683727) (lf 647199) (lf 647199)) (lf 132503030800529) (lf 1794205) (lf 2056411)) (node (lf 828750302635278472) (lf 141300197744825) (lf 1099008067021611234) (lf 3326223)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 16040943787) (lf 10201653272)) (node (lf 11745452195) (lf 5839151123) (lf 1974385) (lf 13087637548)))) (node (node (node (node (lf 9463472261) (lf 131954281152576) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 122610110881991) (lf 9445818464106941382832)) (node (node (lf 2951695242168969035784) (lf 138554572243056) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12013887643) (lf 105785658228184424664121374) (lf 140203773386943)) (node (lf 10805813389) (lf 1630403) (lf 9076870068535266164902) (lf 3309863)) (node (lf 335907) (lf 7315529805) (lf 132507057873125) (lf 105563317338136))) (node (node (node (lf 1188989886728962057) (lf 15436636262) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 62126769446959) (lf 6510288969) (lf 2056403)) (node (lf 945853788618670227) (lf 139101174472861) (lf 53332622835744) (lf 141303419248833)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 7584161865) (lf 3162443)) (node (lf 6912532515) (lf 1712335) (lf 9298240007368016167116) (lf 10469531676))) (node (node (node (lf 86321394720901) (lf 14362001487) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849709) (lf 6376087635) (lf 8389615707)) (node (lf 963857191810515078) (lf 140200686117023) (lf 15772475619) (lf 3178761)) (node (lf 53328528777233) (lf 3837319128084159971336) (lf 1080992019110232232) (lf 3244397)) (node (lf 128104984289417) (lf 132506252353741) (lf 132507192090855) (lf 109962437656616))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 1466531) (lf 1843357) (lf 1024122)) (node (lf 7969822190145161576584) (lf 141300197728417) (lf 1099008067021611204) (lf 3326229)) (node (lf 123708011454621) (lf 876623) (lf 62129722712165) (lf 12886007872)) (node (lf 1417261) (lf 1728659) (lf 508967238281003088) (lf 117659287601196))))) (node (node (node (node (node (lf 141841429446674) (lf 138550008840236) (lf 141841429446674) (lf 141841429446674)) (lf 1062952877965025450) (lf 1728709) (lf 141303419363565)) (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 311318) (lf 16980222109) (lf 16980484285)) (node (lf 10537361555) (lf 9445602264933595545776) (lf 495453140528414790) (lf 3195163)) (node (lf 8264866511433774596240) (lf 1679555) (lf 68727060930661) (lf 1695879))) (node (node (node (lf 1237127) (lf 647235) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 9076798002144061571222) (lf 8188084306)) (node (lf 11879456905) (lf 1126004373065121946) (lf 123710025162911) (lf 9445881518900173848766)) (node (lf 4228128799) (lf 1459208065542299714) (lf 57731273498697) (lf 3244351)) (node (lf 6778363945) (lf 15906513101) (lf 139104127639725) (lf 13892780056))) (node (node (node (lf 110512261111941) (lf 17046683715) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446957) (lf 14564384969) (lf 9224480056518695862450)) (node (lf 1237015) (lf 4362592287) (lf 17248821465) (lf 1157563658807279808)) (node (lf 14966841503) (lf 12027736550504854511682) (lf 128108608659657) (lf 3342667)) (node (lf 127005338443943) (lf 53331750395977) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 15302516836) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 2056411) (lf 16980599019)) (node (lf 48930482233367) (lf 35738356162593) (lf 7315693667) (lf 3178765)) (node (lf 53330676293649) (lf 119310502109321) (lf 7449960547) (lf 3309935)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 140203773485287) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 109964048269376) (lf 1597573) (lf 1597573)) (lf 1062952877965025420) (lf 52232641470487) (lf 141303419363537)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 12886417560) (lf 69825498701915) (lf 69826438225983)) (node (lf 981871590655615122) (lf 9445602263833815416992) (lf 495452590436827174) (lf 3178789)) (node (lf 811043) (lf 1925327) (lf 68727060930605) (lf 15436144742))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 1777753) (lf 2007251)) (node (lf 7674638256168252833928) (lf 12953559197) (lf 140202699579551) (lf 141304359002305)) (node (lf 6375596055) (lf 15369576645) (lf 62129454243881) (lf 3178821)) (node (lf 1368103) (lf 1679501) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 62125695639569) (lf 119311441666201) (lf 17114783975)) (node (lf 5838659603) (lf 8523341871) (lf 6913040483) (lf 3227907)) (node (lf 53328528793629) (lf 8486466157489704943750) (lf 128108608430249) (lf 3277139)) (node (lf 1384489) (lf 62128917192777) (lf 62129856897071) (lf 131951865233436))) (node (node (node (lf 253969) (lf 16107823216) (lf 253969) (lf 253969)) (lf 132503030833297) (lf 14967070875) (lf 17114816731)) (node (lf 101715094462601) (lf 4362469408) (lf 130307497681093) (lf 3244303)) (node (lf 106113677910173) (lf 8560226109437932765320) (lf 16846266603) (lf 3195259)) (node (lf 11611234467) (lf 8855446076609906966672) (lf 9372026984762365821102) (lf 139649252048936)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 423386749323591702) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 12685041819) (lf 69825364451415) (lf 69826371108926)) (node (lf 10805813403) (lf 680003) (lf 9076870068535266394278) (lf 3326245)) (node (lf 15235113123) (lf 1053962173398220994) (lf 68726792233005) (lf 85772107743256))) (node (node (node (lf 1188972293469110281) (lf 15301640259) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 62125695688749) (lf 5973401673) (lf 2023635)) (node (lf 10403111059) (lf 16980091037) (lf 1843297) (lf 141304224686305)) (node (lf 10805829783) (lf 13758931077) (lf 7584161893) (lf 3211591)) (node (lf 56628003282983) (lf 647239) (lf 139104127590573) (lf 92369446043676))) (node (node (node (lf 1155085) (lf 131954818023496) (lf 1155085) (lf 1155085)) (lf 91882494649641645491191824) (lf 123709622395033) (lf 2056315)) (node (lf 118207768879251) (lf 12953575583) (lf 15504023779) (lf 3293443)) (node (lf 35736342732825) (lf 3837319128084159971396) (lf 132506789159081) (lf 3318163)) (node (lf 468400752277372936) (lf 101553310987325458780586000) (lf 110620845065368920025317422) (lf 105564391079976))) (node (node (node (lf 647215) (lf 17047347326) (lf 647215) (lf 647215)) (lf 132504104607889) (lf 16980336797) (lf 2072701)) (node (lf 972865490711134344) (lf 141300197744817) (lf 1062977070778040516) (lf 3178773)) (node (lf 106113677893785) (lf 647245) (lf 15772442795) (lf 10470088732)) (node (lf 15772016811) (lf 12470404365078690807826) (lf 62129856946257) (lf 109962706092076)))) (node (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 122610110881943) (lf 9445818463007429755056)) (node (node (lf 9731940489) (lf 139654083887216) (lf 9731940489) (lf 9731940489)) (lf 16845725851) (lf 105785658223678075989245982) (lf 9445881521099734106334)) (node (lf 12684894365) (lf 1728707) (lf 9076870067985174806694) (lf 3326247)) (node (lf 6778331171) (lf 5436448781) (lf 139104396091627) (lf 10201096216))) (node (node (node (lf 84122371432581) (lf 16107044931) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 53332287234073) (lf 2056371)) (node (lf 204819) (lf 139100905906333) (lf 436900846807679008) (lf 1157564759124345056)) (node (lf 12819095707) (lf 1630279) (lf 7584161833) (lf 3195211)) (node (lf 6912598055) (lf 1695943) (lf 9298240007368016167084) (lf 13087506460))) (node (node (node (lf 95117487743109) (lf 14362992726) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 8255168603) (lf 8523833451)) (node (lf 1253401) (lf 17114325167) (lf 15504007331) (lf 3211529)) (node (lf 53330676293661) (lf 3837319128084159954952) (lf 1080992018976014504) (lf 3309933)) (node (lf 828759099802173576) (lf 132505178579089) (lf 140203907735787) (lf 11274936360))) (node (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 1466515) (lf 16980385949) (lf 8389607532)) (node (lf 972878685320454280) (lf 106115288670369) (lf 1892455) (lf 3211543)) (node (lf 106113677861009) (lf 745539) (lf 68727060930667) (lf 1105987)) (node (lf 3288702989) (lf 14698602707) (lf 508967238281003056) (lf 123156845821996))))) (node (node (node (node (node (lf 1106053) (lf 139649520484396) (lf 1106053) (lf 1106053)) (lf 1062946280693907596) (lf 1777861) (lf 132507192107185)) (node (node (lf 1695903) (lf 131956428636256) (lf 1695903) (lf 1695903)) (lf 4161060886) (lf 1135030266031079580) (lf 9445872513900345131196)) (node (lf 14698127515) (lf 9445602264933595545760) (lf 495453140528414758) (lf 3244315)) (node (lf 8265006124671624773776) (lf 1794253) (lf 62129722662989) (lf 14362402902))) (node (node (node (lf 1368199) (lf 1695811) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 9076770979996205891734) (lf 2023669)) (node (lf 14026940553) (lf 1126003272882405530) (lf 140202833862815) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 1459221259950268482) (lf 57731273498665) (lf 3277119)) (node (lf 827433) (lf 1679557) (lf 139104396091621) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672337) (lf 14564384921) (lf 16980549861)) (node (lf 1677910035) (lf 8523358271) (lf 17248821457) (lf 3162371)) (node (lf 8191210140627843104918) (lf 127008023060679) (lf 128108608659625) (lf 3178833)) (node (lf 783718705347707014) (lf 62128917192781) (lf 62129856929895) (lf 123155772080156))) (node (node (node (lf 918820095555379332) (lf 15435874383) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030833321) (lf 1794203) (lf 16980599003)) (node (lf 2214797321) (lf 4362584112) (lf 7315726437) (lf 3195149)) (node (lf 87045020344130017658339344) (lf 128107668906121) (lf 8255299691) (lf 3342703)) (node (lf 1044936280432255112) (lf 8855446076609906966728) (lf 140203773485231) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 12885549120) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 47834326425623) (lf 132507057856721)) (node (node (lf 2214731785) (lf 131956697071716) (lf 2214731785) (lf 2214731785)) (lf 12416516248) (lf 69825498701911) (lf 69827176546398)) (node (lf 1286173) (lf 1597507) (lf 135805726957799) (lf 3195173)) (node (lf 11476983971) (lf 1794243) (lf 62129722466349) (lf 16107233392))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 53332287348809) (lf 2007219)) (node (lf 1204243) (lf 16980123837) (lf 8265145767599913156766) (lf 141304358904033)) (node (lf 6375858207) (lf 13490495621) (lf 7047274569) (lf 3195205)) (node (lf 2751782947) (lf 15906480269) (lf 139104396091565) (lf 131951596797976))) (node (node (node (lf 7379382255801213173892) (lf 123158724870216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446929) (lf 15101272265) (lf 17114783959)) (node (lf 5838725143) (lf 8523341855) (lf 7181492323) (lf 3252619)) (node (lf 35736342749209) (lf 1646665) (lf 132506789388489) (lf 3211615)) (node (lf 3288670247) (lf 53331750363153) (lf 69826572574767) (lf 138548935098396))) (node (node (node (lf 385041) (lf 16912449615) (lf 385041) (lf 385041)) (lf 106114751733905) (lf 1843419) (lf 2089211)) (node (lf 119307280507017) (lf 106115691389105) (lf 130307766132933) (lf 3260687)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 15906726059) (lf 3219847)) (node (lf 129204227498147) (lf 1728595) (lf 9372026984762097385646) (lf 105564659515436)))) (node (node (node (node (lf 1597603) (lf 125357211287616) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 396364601467912214) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 138553901154406) (lf 5436088337) (lf 5436088337)) (lf 12819259547) (lf 69825364418591) (lf 141304358953151)) (node (lf 10537361549) (lf 811075) (lf 8781695141208057757862) (lf 3211559)) (node (lf 1017911383730471075) (lf 1679437) (lf 110016382146554406048989228) (lf 92369177608216))) (node (node (node (lf 1188989885655154697) (lf 15302418532) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 35737416622121) (lf 48934106505241) (lf 2023603)) (node (lf 12013723795) (lf 106115557073053) (lf 53332622901328) (lf 141304224686273)) (node (lf 12819112095) (lf 125907840311429) (lf 7047258185) (lf 3227975)) (node (lf 6912548903) (lf 778319) (lf 130307497500845) (lf 94568469331996))) (node (node (node (lf 24740957921293) (lf 138551887888456) (lf 24740957921293) (lf 24740957921293)) (lf 97318524526761) (lf 1008925627905540248) (lf 8523849851)) (node (lf 118208171548823) (lf 17114341567) (lf 15772459235) (lf 3326211)) (node (lf 53328528777241) (lf 3246987285079943315464) (lf 1080992019110461640) (lf 3342691)) (node (lf 128104984289447) (lf 101553901283135817486237712) (lf 110621361578709332567638062) (lf 11274838056))) (node (node (node (lf 1216014783430770704) (lf 123159664394326) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8855234388183685070992) (lf 1843405) (lf 8389607532)) (node (lf 972878685320454294) (lf 141300197744801) (lf 1099005867797004484) (lf 3195157)) (node (lf 123705863938201) (lf 876621) (lf 9224444023324234498218) (lf 11275395112)) (node (lf 15771984035) (lf 1761491) (lf 62129856946225) (lf 11543371820)))) (node (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 122609976533143) (lf 1007715)) (node (node (lf 11879456909) (lf 139654889193596) (lf 11879456909) (lf 11879456909)) (lf 855787295240175770) (lf 123710025195735) (lf 9445881521099734106302)) (node (lf 846764701413228684) (lf 1859779) (lf 1908841) (lf 3178801)) (node (lf 368675) (lf 7315497029) (lf 132507057873069) (lf 13087473688))) (node (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 6510288921) (lf 1859795)) (node (lf 237587) (lf 1135012671898615964) (lf 53332220182560) (lf 1157564759124345024)) (node (lf 14966579355) (lf 56630687899719) (lf 62129453998121) (lf 3244363)) (node (lf 10847144907794660253730) (lf 1827023) (lf 9298240007368015970476) (lf 109961632350236))) (node (node (node (lf 95118293082253) (lf 15033172047) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 6376087579) (lf 8523833435)) (node (lf 2214797335) (lf 17114325151) (lf 15772442787) (lf 3227913)) (node (lf 35736342700049) (lf 110514274869385) (lf 1925227) (lf 3211631)) (node (lf 1044936280432255142) (lf 132506252353737) (lf 140203907735783) (lf 13892911144))) (node (node (node (lf 1695889) (lf 138552827412566) (lf 1695889) (lf 1695889)) (lf 4228177943) (lf 2072781) (lf 1024108)) (node (lf 1269787) (lf 141300197695665) (lf 61029942616135) (lf 3227927)) (node (lf 123705863905425) (lf 876611) (lf 62129722712109) (lf 1597575)) (node (lf 7315267629) (lf 14430134419) (lf 508967238012370992) (lf 125355869110316))))))
set_option maxRecDepth 524288 in
private def p2469963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a448e46c7800a06ac363876b0e1909b6132808a84b709b412d808a94a307b41504a4f8ce20a82526c4890d251cf61c085d50e7a1dbc3af446588ca11843504a4b8562292633881f10541291e2ee869e948b0e8c1d586189487069c4474a41808203ca50cc6710ad215bc520869e83270ab451c8a188323064c0c88644948318dc1504a3f821a0a8a51ec28f061928ae5158282892f125c24a89009477122425b4a398cde0b5c15682610d62258c081829f054618dc13d89db0d3d1c2e3858076946f1354328851c82cf01dc0b3870b8dd21dac3854a358b5613d24c1c5e50d3d252e359866f1306252a519c3bf07761322518c1b70b96142a214c9e710e9108e2118635085128be106856f040528b60d587170e1f1dbc3874a2b818a03da514c239049a2606168898100ed1bbe3b186ee944f09fc20b42a58bbe25944e5429f854a18f414f4a25834e1ffa511c48f13a5288623284670545287e02f811e940b0aac18449f593ea281250ec2c10611286e1558a1985ae0c2250bc5490bbe186a50ac1490611284e2ee859f0c312846144830c941f0b044614a0d83de15da505c5850cfd282606a8424940f154427a4a058c3618741d585690729280e294853b10a528060a0808a88c7118c230842093ff0f041df87df10d21a8c4fec2c1116527ee0d481a30fc927e616b86a293ef068c3ed48e191c2150429787e693eb0c6418d836891c323843ed49f38eee15043c0491b84de246a352c04701591a8e35286310d4513ee1e083bb0c35075e0eb830289eb13ec31584f493e3164c2c6888e93df010c2ad49ed879a18024f5c54f09e127a62c6867e93cf195c33d49e5818a10924f1c4d513952786138830a93bf0314244842493bb135426b85f093b715cc0fc49d983da080a4ebc1ed032d1786313862b038a178428a49d587e2122c20949d38cae1a4a4e8c76b0d8e0012398c7690e61273e10885fc939b052425f41e5809a079236fc7690dbd272e32685df0a25272632684dd0c89271e295833f06a9262631d831d0c5a1a1c2318988938b098c18249c3875a019a3a2c745070127062bc867e937f0f3c1ad49bd8c7e14724ddc04d06dd26e606480c70d9d26de1e6835c936b122421549b381960a0a4d8c33f0a1126be1348259011522de12888b700ed26b621e899a9357091417646eb8dd601da4d4c245133d269e19f89a5899a14124d1c23d05d9268606a80ba933f0574176499d8a8613ca4cdc3cd097d1cfe39f8380933305541744741866613e2369c3810da61d024cbc065041926560db850893270acc0f8820a932313542a384f2931f14fc1e6835a931b151c0ef498b8c3e19e249dc687074e24ea4c4c3ab0ade0e524c3c467021926160be826f05120c2a4c1c66f0c6e193415082a303e204fc2f586a293031bbc3b187268deb001406186c70ed61bd24bfc4d5065a151427b497d8f7e14ec3e6497b8c960ce427b49798cc617944bbc2d70d3d25d62ee859d0c2525ce2ed84db0a2525c624f83fd084125be163869292db097c045496b8b3625a626b84f092cf010c197836e92cb18e434f496384ea0984045473b87ca1322364c6c90e760e024b0c5cb091e1a524afc3d30c0125761a6854d0691256e32b867892b315842b284ea92af04fc23684b092ab0d64049835492a7178c12f861a924f06044934951865a13c24a7c5cb0bf523f635688fc929b1cf41c0494b894e1a82465c2dd1195252640b85a71035251e251864f0d4125160f682a692870b0416382a3128319a4337889e923f0b4c48f493f891e1a4a49bc13305460a9c09b8936927b114c07a493b8cca199c1ca48c58f8e1f3c3e887b70d56231249cc2d905b6022a49bc225011524d626a84f0926716d427949318b4e13ca497c3470ca2109a496c6571257164c33c48c58cc62312494c6310545249e35c830c924b192c19684f69247006418c831b06dd24861018205075e019a48fc2d50115247610f81370115246e12e808a92330b5c15148c58c92231248bc18101e9245631f84089227193c21247058ede1c12488c55504ce0782487c90f04c6099c40d490f8fde09c4401490d8c8e16d4343490b88a603e2484c3df06e1241e1fd80ba920b205c0c08882920704fc086490180ee0e04375876f0e7923fe1c98486918b1a1c2d288c491fb198c34348fb858e0b9a47cc3f7084d015602a820c91ef057425c48f589aa151c28a48f3827602d406c48f1891e12e2477c15505d923b61fb842491d715e434348e9836e141a473c5ab04da0834050861c91cb10e442648e387ee1082470c53110a5237e138816f0615237601580e891b701dc01c86e90ed61b6a46cc0a703c1235e02f820c8de71ce436cc0770db21bca46ac18f0395234e1fb842a91a30a2416d82710116011c0f348cf8b5613ca466c16305d1232e16f808a91930574174440188021912367c00500ee1b2c3b786ea8d9b001436786cc918f0ff421548c588e211fc1ca48c3818a0a0a460c00507021b343b4873e917f011c07948bd8af219e245dc3e504e6186a36bc0050db21b5a45cc07704a622de374876b0e3d22d6159868687230e4400c48b3836e0a02458c0cb0866105a457c1bd0b9a141a456c0cf11570b1414148a9878e12fa453c48b09712296452843108762132452c877086a213a451c431087e1e9a450c24505cd) (ReplayFast.packedGroup 6 0xcc1ad4b178b1619da58ac3b3076e12da589c3b3077217ea588c4d50a8a13ca587c863106a2402586c3fd0c892c2e0af86d49613136427c4b0780c60082582c14f05d12c0e0c581d4960321c400b800d002a1e7a556cafb15592bfe55585ad10352bf62d785b915f12bee2d385b315f321b400b800d002a0062556c88f10ca16b400b800d15592b862d78ae095ef200c2d387fe95eb1f342d387c895e7058c1764af1859e0b343754aef82c62bb612582ec95d7056c25f4ae984960b9a573cae7113a1ad44454ae78d561aa44434ae587660ee42ff4ae38eca1762570c5b5111d2b7e18e831f0c892b761d983b709792b6e43986ad101d2b6656b881f0d52206a56bc6ad0d6e227256ac125024e1a4a569c3b9076e1a3a52cc31514b12b3e3ef8ace95a3161c39f4acf801a005c00a8758959b1ce41a24acb8b961a3a564c5c90af617f24f5c32b13d52b1e195854509e12aae4088aaa958b14744344a9f801a2a7a561c1a314492b0616482cb0da92afe1eb86c90e8d2af62b485ea9577144c28c822b0bd9088611085ea95730f3c1e28ab0956f0c8455ac33d06a92ace36a873706852ac62468493120126f64de842a955f1fe440185ad154700345514aad802a1da2555c017002a00343b84aa980ee1d942ea4aa7878e2402552c489067a108a551c015002e1d5a550c63f08412a7e00b80150ed5263e019843d131d12663a98498953b12243504a9b876a1bcc1a24a998c9a17942894a97827602d406d4a958562017c1014a9391060684548c83110be1b3a547c23b0afa24020ecc1ad050a031407a81d901ed2a362f284db0aed2a2e187872b0d9d2a26131828906052a1e19c85bb0419293e0f68a4f002d292613e8a4900292a16430843f0f4929ee53d8860950718a41514a818eea10e43b74a7f914621dc21c87a894fb222c218888094f710c442e4a798f66110442c48e594f223943d04a79886a11043d34a7794ea1ea4220884e94eb10fc21d87a094e7108c2128651069529c63258a6f89ae1912531c27d04f60e3a100c201004128a6339883f0545014e19c864b09ea2574010863f00a60d9c2044a238cde0a8201fc03f01592466337891893370aac12c826911a924a631b892892bb192c27c494d84fa241a4a5c7e50b0a1fa249bc27d07f6034c08480ba91ab247c0458103053d234613d82a6918b18a431d8408908f03f4079844701b5210e3da81a70f91145e28b86330a3520fe085838e90770b0416b8a2310e920de0f481ed0e9a022a419c01f00cd20be4e886cd0e1a1cfc2c881aa905720440f8800d102207b40f880150ee120a616c88d09047021c4a541938d62064a405c7c311891f6621d899a8f7b020449b40198f1e00623c4c7890fb11e7e3c887bc8eeb1dcc3cf47718ef61dc23b7c7870edd1db63c6876c8ed71dd43b547698f161da23b1c7930ec51d663bb87588eaf1de43ab47558f021d523f9c3bd12b90e563c283948e571e0c395431b80520c6a187c77d061d1dfe01388d4869b0ef41a64349877a0d221a5c3bd06951d363c2874c868b0ed41a24343876a0d0a1a0c3b506810d16189834486870c4c1a1434186260d021cac77f0729005e00b8394801b00341ca4015802a0e5200cc83f00311f6641980188f7b210c00c479f8f3e00623b8c80b00311dbe41780188edb20ec00c476b8f7a00623b4c83700311d8e42380188eb31f6400c47578fe600623aac82300311d3641580188e5720a400c438f871e006218dc31b00310c3e1878018863b0c7400c4385870a006218cc31900310c7e18f80188e471cac391471d8e561c7238ac72b0e291c0e39587028df71cac37d46e38e561b8a1c0c755070101de3aa8076800b1d5400246e18eaa1b82368c7630da11c663b487188e231da438846ff8ed21bfa37cc7690df11cde3b487368ddb1dbc37647438ede2532365c76f0d951cbe3b787588def1dbc39746f18ede1bda373c76f0dcd1ba63b586e88cc31dc433046ed8eda1982269c75709a50fd63a683f487031d0c1c040778de201da374c6e900ed1b563768076800b1b5400246d18da200124a5c2d71295064e531819293eb092c51444fb89f627d24bcc64d12f123163de88c4947309ac51c473d87721cf249dc319127524de043893691bf0a2446f4a6384d6298a4b3c45312cd264e2d2899292eb1aa44ba495d863625721fac31507e9134e18b84d28baf0ee42eb43d787660f5a2eac3b90ba917661dc85d8893b0edc24e4499876e126224dc3b709350c9e1888326864b0c4419243d587660f522f0c54b0bc127761e089dc92ff192c4bf405180460142027c023009d014e011805287d70eec1f543e987760fa21f6c3bb07d90f9e1dd83e681b7009406d40d9804a036246ac22311a9072601381c88bd70f042f541c7804e071a0e5c027039512c61df84b086770c6419d45ed878217b22f7c3c10bdd138618f84e089670efc25944af877e12ba1a6c31b06990d2618d83488be30f042f8434b86360d2a4edc22713b5255e1df895691e700944794a6d8d66286a535c4cd0a0d29a6215885c94cf1acc1854a658ca20d1c28949bb868e26ea377c6ef00ed298e3588a1a94c319bc3534a5f81960a1252ec6330c4e13e2365c6cb0009296e2e5869094b30c5c31245398a7214f44474a5783de081252ac127096d294e24486a6923b)) (q (ReplayFast.packedGroup 6 0x66c366470b8b52166c58041698e1605a2635c27b09ba275a634c1b70509319e5a88c0a98cb16c42cf8b0098c707c42cf85db0aed3186338856f0551317e4a88c5d865a114c5a24c5b8a6a17fa62cc1a9100d315e14488be950f00b45e24335866a2a1a616c02f18592d561898b5490470aac4114a29801e28a25a6c4df169930e601380290a2d170e1de83c10a2d16f62de83890b852e362478b8c9743093c5d04bf395ba2fca543c01f150d30b621e89be982f0c446164ab9876e2ae2553c3b3154d2ea61db8ba8892f0edc24b4ab1876e2ac25aac3b716a92e5e3238c3896b70ac45ad4b4f862a2d3a593c873164d2cbe3e08b2e91ab0ab446a4a4f84f6293a411c0851045269e11c8b968a4314844d34bdf8b622f7a152c64d054925e6356897894af168c52b4a298ce628a24b4c64b12d101162a9804497cf1ac460b499d89aa2672498c64712612d3613d8b4c958f135456349eb8b5227aa46bc2b711ad26861ff89a0955f2bec55747bd80f61ef25f0c54917c12bf62d38be695f7169457e4af78b422bea570cae115ed2a363358a8c9533136c54c4aa38ff22a8a605c671181520ce1d488328fe700a43f9434d80520d321a5c029069531563138633003e13e260dc875001a306a629c6250a0e159c2eb4c5183d20a82627c14901ed028e0518050989b07c41534c4b865a1022624c5a50d0d311e1e6852b06a931161e68354988711bc23b8016983721d400b80150ec528a6085827d002600241c98a2918360a9a620c52b067e2e065c08416987f18cc31384f2987b16d41064b55891e12345aa4c3b8aa613c24b4c32d0aa625a261cc33909f2135c238847f00192da62a38b68986f1684343434980520d22607cc0f009e078a61ac48f1721271615c89c4981b14ac2e58c0c986713740e1851498630f3c0b284be93630f3c25e45258a4a13344d84c2f879e0d72616c323118130ae00e81dc80b7016c08f4c2992f6135c240847300190db620483a706750116022833106d9309e0cf86cc984b16344ad4c238592174c3484c218cae296a60fc813048a1fea60ec6d90b0216443a24c1b844a07e260cc56f03f1305e16c85e30d3d30561e083bf0d39304e5b98414982301340f3493b8c8e169c49d86870c7213e21b0c51506c21472607c1df014a078a136c21f04d92a7e3e18a9e981b0cfc24785050c3e1a3a28dc6510a9a0d1c28d4c0b8cd219cc5804c09844a08a40cb4c078b6a23f2586c66d0c9e2c32602c6590b0219e2601c48d09710fd639f83f50cba1892600c1ad03b92ffe1e684b697fb068405f882e97ef19345fb492785120ae4131892697f7123425b4bf9888e10225fbc5e905b21a7a5fac555035a078209ac0fd026a03e25f9c213097e12e404c812f0da92fc605f86cc97df0b0c36a4bed842a08442834be983422fa2129c1a704a52fae0d086cc84a706a41294be9817e1b2a5f3c54317cb13545f1c64709e12f760bc8bdc97c3176c26d8a6497bf099c4cb4bdd82da022a5edc11f075a01a25b6c64716d92f6604880930c012f5e0ba8a1097ab132c4ae49e38a86278a4a8c64b12a12efe33d867f0cb216545df4bd38bbe193434e81450d3d2f46049808f09792f3e5998412979b099c30a4bcb833e2e9a547c2c3058a2a3a5e4c6590b0619e2547c6e90e3e19ec33f86590cb62a3c480859504a52f1e1278a8f8b162a3a3a7c74f09352f160b080e8978706cc0d786ce96572cac0744bc1858e0a025dacbb505cd2efe5db8bb0977b135426c81ca9777162c4804bb98c6a10225dbc65b0cf52ed60e78280976705241814bb185ce0bb45b282c302ca24025d7c249175b05941764bab8286036a5d4c491091624025d3c6eb017a1b2a5d2c98b09d52e8e16482cb12012e5e2968b96973f15f45cf4ba184762a3c4808b9f8cb219e25cec3cd0a56253a5cdc15709712e662958b978b9a17fa5cac52b067e0d6a5c9c5210b9626924d3c5cb134d259632685df0d5e259428e4b91879a12f25c7ca5b0c3e14125c6c2eb0d2a24fc0a985cf0b92197c55384b697170cfc2854b878cba2e1a568c57b15a12e262e58a5b0d2a19745584b878cbe24025c2c02b06b52e0e06284229703188c2824b7f89b619125bec65f0d1d2dee1978408954f0f4c5534b79867e14125bbc6d70e652dd61e6853f0bfd2dce3108b3e96e306dc52f4b6f915e26e25b6c5a70d0e24ec31c84f096d70e9c27a4b6989aa1462498c55112612d9e229840888bf117c02c811096cb0b145b1c15305d12d8614282810da204ac38080d096bf1b2c5aec735068125b6111896c96b72d643cf8a5184f629425acc27d020a0a8a4b6c18f03f109ce139896c96af0b1c1414b5586821cdc39f46f38a0e14140da86f306812d4e05b80da96a30e9c4624b4f87e20fcc4604b4d83ee065a5a5c64b065a2d1427b4b498c9e11445a3c4a311c52d1631589149687123c25b4b418bce1a7a59fc48f0d1d2cf611581c69677163433c48ef849623ba59cc5650c49235e13488d6966f048c09684b8966b17642ff4b338c461422598c5dd0cd61a72597c7bb12012cb626b84f8965709fc0ea4b29846e0b241734b0383361b2a390c6eb00ee1b2c390825516051d762cb83810eb92c9e4228900964b0924591c15f05d92c8644788830d5e224a58fc151019203a258ec18d0c492c6e2e486909633) (ReplayFast.packedGroup 6 0x161443284d509fa15f42c5853d10ea195c2f98827077a0e341e0851d157606b42a2884b088200cc0ea824d047217dc2fc86910d1e0d6c0978497153522f61df83c110da0b04353864f0c9a21745b88868853b06744a18655053a2cec3fc429d92861e9414e865513be08bc45e820493bf250c0ce853d0cde0a74314863d0c7201fc51b820b13be161443284f9003e20cc082874d032e06b40ea8033065a212a4efc9df128528de4a1819d0a7a21d431886390cea17cc1de838d070615e42dd85fd0b9621a46548abb035a151464781d4937b0ef41df83c11379250e6638943102221c41de838b010e0efc3348cc90d7228dc2168a7b19862a1465984230c6e0b0406a89ff054528de4388cc71286204466486b910c2067429e83c1077e325c43a81cd104e0ef451b8869036e22cc2e5828505820b3c1668507018a187c2678acb167e123442e8aa7084612fc2ff8149045e0c0c223828e946f21c466386691956068c3fc85b50c8e250c4088cc90d7221840ce83c1077e325c43a81cd077a0224588884b079a12dc247885d196628dc1608a51038d33264388669198e332434381a710ca16d465a4cc98c9221c2663c94310220abc4384caf82b612f2656c1f9002627fe241810c831f0ef41e08195031e14724a1c871039a250c4308cad10ea1aac33189fe995b067412588fa928706741258827076212d44a18875058e32cc42e8a7b1719250e43881a710ca191c0ce807f039a17cc04482e304f232b453086330c6e068c3fc82b30b6a250c10684f9022e20ca656c3bd078222cc1408869035a1354326851c993f18845654bbf877a02241e0864104f6071c28e48d1831e071a436ccb3136621720cec8d107820eec64f886d033a184c5df86af19592efe468887107820eec64f886d033a185c6578bbf102209c465a87de99870ef41df8cc2977f1fe4430822f104e0ec45df4caf90da067464f83bb0782185c30988d1045e09ac13388110d8232bc3ef4cc3885a238c53d4caf85ce29840d38c3f10c929861df83c114c123460ce88d0954306d40ea48d190da0f041dd8c9f0c261adc40886b50c2e2184117838b071a0e0c65782ec833b2344438847911a221c455082b3033a2344438886d10c219a464f838b071a0e0c32486870d52120c43a8a9f197f0b1c4644caf82ba120c54f4c9b840a314e1068063106d2a86550886c975b090c5d648d190da2344550c7f9035221942a881a30fbd23460ce81fb0a3e2344430886d077e0f0433f867b13ce1954310865b0cb221d45b28aa105820b0c353864d0c9e21a442e8a7b18a609fc0db84170fbe0cfc2aa884a9543209c1d88281050632bc0c580b1105d2346468842893ff326c4ff4287877a0efc1e0844b0846031414381ad036e21a43288aa10a39234664f886d07760efc1e086af0c3223443514c53876219ec30f8621050a142462984110ece12e465bc1650db132be5b28827077a0ec417482e71166059411b88691202278c2c88864833b327c43683bb078220440ce87df04e232bc30c419d9022327c43683bb0782067443086bb196d2b163188639077a0f040d681b7158906764088c9f10da0eec1e0819d10e21adc65bccb70c3132a61de83c10c7218c428e419d997e06741404c8f8066212a0cecc8f0f4a12d4542851f10da20446548875050a0b340ce8161005a2cac390c099097d067606380c90a3e21b441383b1137206640ce872110ca00cc2a7884a991f21b46478cc310b933161de83bf0c4e18b42154cc3877a0efc14280c5197b111c2114c8f902232a443a86570a3e0a1465e8869191e212c2a78865099a1894660c40f0a1132fe43681b710d232f62a18caa99770ef41df86511973111c4714cb784d632d60d187f899670ef41df83c111660a041418869035a03144de4cb182a212e2657c6b10d6e32b643a89e710e132ae0d38864946706045194bf197e21cfa654c6b113f1329e0588284994b090c5474ca384862402530c2c114c132863a1823304861baa64fc38b071a327c55781a91559327e4e0887093f30efc1e089f8993b031c1424c9b8c9a30524dec651137932664ad8874992f0b5c64ac6ad0d4531ae11685ee9813040c5ed4a4f8a721fa2468c22f11a1277e32a867893b3277c3494945838631aa468c2c105cd09b6158826d0022002c4a28481149d0a6623d86bc84db3024158801111a204f414c826d13b10a6660482b111a20a6464a8011001625140f68c97040608bc4cd8a430582326417387d499330b040d38c989487290c3f44c9995d2205a64bcc930415325613d81ed05620a84153813d1812004412d82028e8316dc3a048d183da004400589450562234424080169927168c6494c0983da00440058945056209ec032805f002e137c4688c09027a022a649c5b7002d32461d58686937f00c44df4c8f8a6606dc19f84351166142428586230d1a104a47fc38911fd251615881070ce6298c4a24c8d8cbe123434785f5096d288e16b8a2299170b4c14f4c898cde2f9a643c61b074a1852642c57912b5320e0fb88d0990317743514c7f80c6083263ec69304361a3a63dc0770ec931e616981f5054131de31c86a0948f19ac52348d18ce2234263ac59b09e531ce0f48202940319cc08382a2843f008c1868307043e02945004a0987fe2822638c2c7112531be2c8867e98db))) (q (q (ReplayFast.packedGroup 6 0x10b420681dd03be0d9c223884b0056067441383b10f4a031c5b786d707a21d142fd839f06b901fe0228871081a0a2403f87a4816b0114438819d045e0bd447585fc810f014c05a82c1010e26cc3d24087808a021c43840b58816067402982c1104e218453d893f091e188432e865f0d2a10542e780cf01132a9c25b405380a61e94022887100ff120c1dd405380fe014c43a40878d721144519407f808a21c41df83c11929014e02986310c6e0114438838b0112021c1c682af05420a8c656819d081a0a2402288710716021c5448927029205d4430810d016a01fc42e8a7b091e2e44425804d121501fe1de83bf1979014e0228871077a02241c683bf07060f04029828718160abc43a807f01d6063c151829f0c82190c13d851d085607e4434849510b9063e2068289008a21c4157838318160e2c043818f054209ec13e810d0e9a05d4520418f833a011443882af081a02241c6842910ba134c2e1854d031e212c0fc84351512249c0a48c3510c1134e0228871055e0e2c0448087071a21a46568495833a172c0228871081a209c5448927029221846618961091e2cfc60182cf059a12f432e8aa68853011443883bd0716021c1df842b07fe27fa075c04510e20e2c04380eb016a27fa0ebc3cd0bfd03ae0228871055e0e0c605840d077a0224043838d077e0a8c14f864304f62d4c21081f901d62a2203fc04510e20abc1c18c0b010e01fc47980d9016e0a8a03fc28710ea01144388053081a01fc43489bd0b8615344728479109621740ce8861079a2d0a03fc28710ea075c3d2819d0b9601fc42e8439085221842478c1288530114438847d077703043e141d78f4a032c03f885c839305d454440538392075c3bf81ad050232ec02941d7808a21c415783831816103414483bd0716022404383c1053e0a84320827b04fa072c086851302ea075a029c85d008a21c41e083bf192e21d416682cf033a0abc171840d00a6209c1d8838d0efe25b421481fb1512249c432814910c229ec29a848f180612f41e98aa7116e2b220e4c1ad0f4a01fc52f885c80ff01fc0228871077a021c1df838318160abc151864304fa0364215407f877a0efc47988d2808b134c4f388750392204433a819d0be61034043838d07060a1c33782d7055a18dc5ac8a23008a0a240ba884700fe0c0c54481db0b7e30fa022c9e710ea134c0e48811055a0a1c31b8a230cde0b5c5ac804500ff072440882ad033a19d42f9840d0f0a021c03f838d070621942dd81a90ff2098c6294045833a1e14043807f008a20dc4f487f8808b279c43a864f0c6a189c24a840d077a0eec022833908ae10223efc0bd0dad134e24a867507160e0c243449593ce21d40e488110d66279c43a81c913f22042214c40d077a0f0426a85470a25103602987de8797013c0ee429d867e104a0e4c429033a072411d824f00a6209c1d88a8f104e0ec41748283050202c4091829983161b3a0e4c19d05c619d42f9838b071a0efc1c183c105ce0bb416082c3058a1a8c36281c902b211ec54f41c9833a2e7c41383b10db22edc13c874480a7067404381cd0a7a0724029881104960a2c57482ed11f6052443a829d14c21e94326864f10d2036c0db829901e5014e02981a31075014e4a1819d10da014c16082d711660a04659828310ea217406786570d261a440668495081a172431281af1286067429e882707621b3436b8bc30e7e0934269859107961802029c943033a014c29e81cd077a0efc15189290c862efc143886910ea06dc2e58657050a1a3c28580c5082229a2436c19d00a614f40e683bd01120efc1e086390c7618c432a8ac50cde0a141408875018a0b04215829f10ba234428e88690b962b2c208850a90770aac3fc45f78caa19ea13cc58b0cfd014e13c8053056232d2029c05304f10a1e1df83c10cde0b5c3534279810e0e2c08681c9815e06744a1882707622e7c5db8c6d0cfe162c39f4053833a250c02982c115d232cc408885d107611ec43040539286067408280530cea07342f983bf0782072440882790516092c176887502920a1c35180f7092f131436241c983461fe40ce81050a7a0ec41df83c103921a2433786a714a219343a6886900c6069c45981b710ca0a14095833913ea008414cc02b03a9072643a805302ea06744a186750be607241178299061107264a186570cee250c0ce810500a614f40e688270f0a0ef41d88089010e01fc1df85790b0a219424b88370e9a062413d8a5109b2065c314863b0c622b140e4828503aa0a0458880c5109610ac018885d15e203343654497839a06742f98063067213d44ae802109aa27ba13cc943033a07342f987850112021c03f827912b615e42c68c9b0ff10a1e4a1819d00a619d42f983bf078219bc54b864f182a1a9c16082d7050e1b12029c053128606743d2838b071a0e0c24b86790b1a1fe415882ab153e23bc40844979286195c14e887480a7250c3d2805319320a7633788bc80a71e9414e8053117a21d2029c9430cae1a240ce858d0ff20a7424b886900a6296c1608a5080a707342bc8943033a1614432858d0ff21e941c5807f071a0e0c0608a9f020a1d340318052892f250c0ce858510ca15e43d2853d10ea209c1d884970c4e29743288b1106422174472884b019600cc074835d017a025c43682cf17860a1224bc943033a) (ReplayFast.packedGroup 6 0x25bc2168aa9101e20243ea87b91026203424789b1171a0b3c1668cb70da934d640786d90ece123c404847108fe12dc5ff8aab078a157c5c385d5167d32de4048d1a971b123c65b4aa9888e25bc65f842d0f6a1f043dd87c5058e123c4598b8d115a2aa41404cb78d2622cc34a84b717fe197432f8281078a34d256ac153196d25be6a08447085a25bc4098483103a0374407848f021e195c56a4d43834e205a4b7c447090634fc3f087eb091e25ba554c1b31552059425c433b803e0cea6a0c8150fc634fe1638bb499ab09f406a8cd492df195c4b74d3d83461fba69dcb3701a105a604b81689a73005400687549a6f16d445a4d13812a344a554c96f0d2a19741dc8aa89a6b06cc39e468b8c4a1a2c28340bb820a2d6431d80ba99ab0ffc66a4d338d9a2fca698c18b0de934be23084b09283195433d894099cb191c6724d2d86622c1a695c5070c3e2b2a694c5b90b4a11c45104c9f993e1052693c04d065a154c1b74d25804603e2606c7fb0fea30344014d2393ce222246ac47111a9348609584149a3f11c42584d1d97a20752678c10319e1346e05f8c6c9a330cb42a7836898bf153c62f4d178cd219243224d15886212e2689c099097934463258c4a9a1f12e40a480f49a1b092436a4d0b878612fa684c64709ed341e3af85d69a0b0fcc05884169a07062c2844d0184ca022a67cc04119f203cc0b5808a99ff279c43f4cfd829212e267dc33f06b133e6023817301e530a60b58c28916b19a445a4c7d93ce207256acc7d097212dc56a809702cd33de4f3888a90eb05744cf80bf18da21d267ac9e7112d33ce1898315105a123c2094cf182d6047a677c491083133b62418b298f8e2b0605f8c6d16522b02675c33f0f7d33a612182ec9687008c5a14b8d84962e3250fc00f020a287c0454ce78b4e153c2794ce58b6a2c22671c0b10de926c60ad89b095832d8c17682e904922b025b1c14b02b21b52165c2cb16c52ace1da8ab299c3279c3e74cd98c9211c423f840319b219141ca800d002e005418f4cdf93ce1faa66ec9e71009336e334868699b319945bf4cd78dbe00d266ac1050175334e36f8cd186b2255401a4cad995a1a82667c47108fe314a666c805056e1f3a665c2b91219314e006801718a533261908954998f2a6c1aa4cc5933e1e52661c66b0cda005a65ec1490fb132ee1e18354996b092c4cf4cb38c960ce420449838cd6260a656c4ad011532ae20f86a6995319b425486a6993719bc5ac4c998672257264bc17d02de022a64ac409003a0db2649c04901f92f362a58bcc991f19b4254869c98c702ac1f449338c8e24ca629c0150ee9310e07b80fd01ae011c0454c35858608ec1734c2982e6022a60ac00d002a005c3b44c1383e22a325eec47313dd2efe3098b97815618525b7ca7113dd2db616085c509121a8a5a1c04901152cee1258b748fe714743f9851490d311bc4344b238bca136c28e4aa5818a2a92588c5a109f12bfe3ec885295d7120c3e54ae181822582564c47f14412a16542888f0a6e2152562c0c114f52a1629d853510a129ee02980fe94d319b4530c9ef09ed292623f8a4188e2306a51cc67313dd28de3568649055e3242434c477088621a400680150636238a519c00d002a005c3b74a21802a003400b878893ff0c6427b49f9878618621ebc3d7096d27d6240800c93df0ce4199839513bf005400b83189393005400b800d0ed926f6193839f0ced26be19985b709e9266e00b8754931315e44ae496d9036167457f496389061ee24b0c4830f8d250e24187cc9277150429e88549273120c493c0c10f95247e0128029084d247609580e892370b04174490b89aa13da463c4a9118d23be2ef851491d70b044a348d588fe2aaa469c9fb15861f4a467c63f080a13e2465c27d0f1122f6458849c90eb2fcc174421f89aa233a022c045043d21c6022891a90db01146494869808a310a136c04504d921960228b9690c3011449d485d808a30a2425c04517b920ee0228b6c84e70114139400d808a003200ac045002920de0228a48905301144d74827808a266a408c04511a9005e02280168ff3011448e47c3808a232a3d2c04512711e160228a38832701140c9425b808a096a3a6c0451311170e022896289a7011448f4495808a20a2045c045011511ae26a85ab12a110a6337827b139110361fb8408866f16dc19b84f487a301145108015001a0e5456f43c18906014c0f887b6877f068441743bd88d619121ddc4db0ce2318a1d8c39308e203fa1c5cae1100a16ac44d419d8ce2225c402889b09b6318a0c7c8790b6a1fea07fc7cf090211cc5804053890611c423f8a9e808b06740298811008a21c41df83c10c92063c160838b090611e43e1886102ba0bb411782450ff203fc34086a3058e21d207fc04510e20acc408886102ba06742f983bf07821a1c36186a7125203fc02ac05502210e360b189aa871701143348870870705743ec4287867e311a0c7c04510e2014c408818f008a21c4174815d08f221820fcc24f164503ae04985fe816b0594043c24f05d9014e0228871077e0f040298c9710e901fe1e98aea80a7014c043885d033a0b0402288710706302c1578283050203140d689bd198a21a429485cb14b606ec34a861f08ba197405a807f01d5063e24187c281d7067406289bd10d2172c1df83bd0846)) (q (ReplayFast.packedGroup 6 0x342626a8d089a6f114c5bd4ce78c8e339a654c2b11a8d233e31688ce843f150c10f490b8a8e242a235c54308d5315e0be8c568e8313643a04c078572301a647c6471a6d2b2623c8ac89623191c5884c658c9e32a2591c64f191d260e326898291a31934591438b89c60e2a385c5af18c90ea62d3870a86770ea419d422384462342499c4d5126535ee02381dc9af314f40ea4d778bfa17fc1cd83d49aeb093c6b9c15905d92d5e5ab8d679ace0ba26b8c5af116931f617382e9049e08ec63e4d6f8b662a8a4cdc015001a266a585c14f161535b6188831709d535ae3398b589ad300cc0ea4d479a8e19c400a4d6782460a626b2c26d0031358e02380fc9ac3147419e84169abf02441ad49098aaa24226aec313062e141251fc3930ce228fa6adc58d0f9935662d5861c9aaf342c30c4d55844e17c26a6c673020e298c1514d3b842e141a69ac5c50c2d1d2e371874a97a32f440744d31834e068c3ae4ca194022882242c5a503e2081223ac48508ea314a62cc4d709e5312e334826d1a8a121423a8d470ee92c7636586dd007129f632f848d0d251b965b28ca117610176372881f163a227c02e888b10e6211453e8c4b112606a440382b10fa206a40d3867f17fb30145db8bfc9897192c6254a7d90e621145b2867b0cfe0a6432c865b058634d440382b11a9901764458d310c96224c0d387ed0c5a18a4313862f10e6211462c81a9085a29f421d880710b201346aa804d0f260b0415182a114a2255c0f48a09084a1d8c06b832f011601740104d319a76224c69887ed111621cc4228c59085a29f421d8859009a35541fb8b7b058206a44038873108a19ec33f8c050342195432d882f14a202bc3b14d5585d2052446180f498b32d9433d867f180a0a6432d859118b134ee69887ed1116312c69d4ca396ca2f246518bb09897222c2168a7d08760fdc62588589a7721cc4228b650cf619fc32a86590cb634d4403829905820b0c69d8d4d8fa2057405f81fd05d934ee1368b590ec62c1e0208339160d0a6614180b1053134d60ff8595176134c6599888b10e621145d78bb516ca0b0c33d867f03361bac36a86590cb615e436687430162162c142889d036e267444c4c598e862ec416182e50e421baa58ec6e5103e222c4398d3109061f440ae8d35058a0b0c6a68b1d110229f405f8d3b05d92c763e8864910e621141fb8b1d087621645bd864908e21024194832d1836224c6a08c58963b0b0c162815d017e0bb425c81fd17e6116c22e8b1d0d993536372881f09061f4469a82c3058a222c0ae8873085a111c05f82ed110234ee45381fc9a6b23244454bad833e2eb214cc2e705d20a0404a82989a631b9440f888b0fda21cc42284830fa2057446482c5058634361768d1b1a19348e24187d09667069c44946e58dca2ccc6914c7d82960e725c7c5cb171d2cce372881509061f1c163828317820b9c17480b1031608440a5809515212c4626b8b108dcb1b9463e86e51a62204c24786491012203c4b784311a7634d416782cd166620346a683ef090610243dc832d102e12dc25c809707393536218804d082a03146874d358dca34c44098431091e25bc140893f0d2a06b431085c508260cf428188190a2e153469a4d3b88a61b9469acb331019256629b895896671b9469888130862123c404880f01ba34ec16782cd1666120c3dc89b11a692cce297833f0832104c13f8b329a77123c14082830d2a062c06680cf04321bd436589b10dd534262a38d089a631b94223848307ee19244b7840908e211fc5558d4d0c920fdc223847f0dca11c4555866512de1dec6988d3b06da1dc42d084d7132207dc5a689310aee07042f74d4d96f60cb440b81a90fde35062d282b303e2264c102826500cd34ee1fb844704fa035469d89a09a6319241fb844708fe11c455584091966007c40b899317d306a43f746e58e1232fc06e8d5317821b945ab470989060b1c5e08b57195e0b2c46482e905ce02c43dd81650533084414c46e5816234c21cecbe90dd507f625f80990dde1ba438486e5020204441ce81fd00b1269629189a49a77255c5394caf87720edc34a4c7384ae31ca5d6c6cb175a1baa4b7c96f1a812f3e2178533067e2f3a5c6c48f085e2ffa4ecc9d905051cf626f873c92df353463e8d4d1a76204c218848f1aae1ee43ea8809101e25bc1458b8d058232bc6aa86690c860fbc1fc83fb082a0314151810d026603da657c2b31a792e36218848f127e0a0c45982810d2a2e34310865d0cbe033c0d98413079232bc5594d3b87ee355c6a687d512de34ec1608d5588e211fc6a186691966068c3f782b314a220dc3b84d3b81ba0fdc20586490f7220242048d3b1aaa203269dc43b017e066c36582830dfa34ea6abcd4d090631f26aac32d1a85354e4208d518cae29621e0c2b30cd2190c1fc83fb0782352e1508d4b054d1d9e26e873d84f6345a1e4caa70baa1cf43b383c90db1318e63186149a9f11c44f74d4d9a9a34fc66f4d4d890634fc65f87b49a57172c6954d4b827a04326a4c79f18162c04200c27d0801351e13e8105189a00526a2c475090a018c4c9800c9a5b2a9c2ff4b83836e14c42858285067a2e0a535c1b714d532de108828093cb18dc32189e505052ca601b81d49553010c696496f92de2aa442f88310fc62ca440a4ac988e22b22554c44708a6) (ReplayFast.packedGroup 6 0x15a434f863718c1376638d81be9bab17340da850a9ba300c46e7c24d03a935a62db85a315552f160178bc48837106c1a44b8194a61062299c5331ad12db606589b317022db420c4db783f6243c63f4bdd98ea2f7251cc671147136c612682391201367e33782a11b4e1a7a1f1c3e30c353636338864496af0b1c3d1879d16ad361624784189ab70b1c5ab4c5193ce1ec2169c6290c5e0b4c6284cdb855e336a6acc1ff0bfd218635b88609a4b171c6c2414b976e0b9c174814b1741322e0f888270411307e158884b03d2322a149ca8d0526260a5cdc54b11df193447745c1870e0e4c2e04b7f882a104c0678ab2960b15446ac475382c610fc25c812f15ba1bbc3a984bf093a19fc33d839b0cb224040658ddc917b058c21f89e715e6084c5db867f0cf62e6c25f8add0736188432c812f0132240437783130ea622f2526c3e5149a132254ec0251a49130e35384c30d3d29fe11e8d8c933330145e487fe923f19ac5bf491d888e103224dc12d0505055619f852f0a11053e092891c81cb03940a781550ff610e406587f70d1229fc58284b50d5e200c0fc8c35093505560a780e50d12247c25a86af183d053e1fb864f01ca0b8c0a787f10fee055436287fd0be6058c21f82ed119a26641608a8f018a344c3378489122610ac2228d9e82ab0fdc35784a30886200c48980c50fee1fc40fc8b05186a1bac14280bd03161b2a0a7c0e50d120b8c06e814f0d8a17cc0aa842d087e29dc2aa81a916962c820aac1551bb60b0c1628db11bb60b14161815508161a2454e8add1b9e1bbc1be8753093a356a6cfc64f0836367c1a54c7b877231ec2eb414f8d5e05544758b0513d220f44358bca81cb053c0728805111236ce0b1884110de0bb411980bd160a2eb2072c14f0d12039453fc91f14fe1fc43fb87fd1b6e233253fc0dd14fe247c3fb87fb0ffa032c0b18998923f037453f8b0511d605546d9891e960b0b145824db382c62b746e78ce986260c544b2c8b11059247e43b80cb1bbd05560af8ce881cb053c32780e502aa10fc3fe883110be221c1228dd482ab05546ed82c31b6637644b240e58c9e03746e8842d087e29dc48f82e901ca0a0a48fc55507ee193c48f82c10cde1a7c35085dd0bc612a4256808b1442012c1ee832906e537466e8815582aa1ff26e8cddb0cde37426edc8eb119a0ba46ecc83110be36ec5854dd191d60b0416286a10912356c0af8db182c620c442f8bca9ab712e454ec83110be37624b2c9ab1b620bb20aac7f70fe2233457982c1151e344c3378a9c829f05544378841100a356c43f8965029e057c4d982c31795356e4348dd111352f9642b897f112d259643f84390196210443789ab05da03a4174889b048608cc16082c50daa2f941a78285069206b44b28897067e06ec20b83f30d9905560aa8ddb0fe21fdc3fd80cb087226cc14282c3058a062c5d3815f03f2266260fcd5b029e057c6f182e310fa307c42d882d1ba9376e25a86891bb6053c0af8de11bc7032c21c88eb1bbd378642d882d11d62f2a6edc4b50d12376c065843905da090c11982e9058a377e24d83b5076e10626eec313062a105a6edc85b105a3766176824304660ba41628bca9ab723ac17682e9048a090c162886b10fa032c21c849a933303a417682e901220b0c16288b889371bbc3a9867b0c42196c24d841491d70b0c11982e682ab21a40aa88eb133211ec3db41559bb2055423d8d5b0cfd376647582e890d3128c3278b3110d1375e09784b89bab30d445082ed058a057c5e54dd38b5218726e8c8a111d719bc4754dcf82c60bb41218a8f119937362388ace95f722d42388afa9b972e4442b49d78c8618fc4eb4a2f8912344a19ac2b100c60084517833497bb2f742044c598b4631624ffc85d063e27fa6e4c5551b8f0cb451a4dc5818a370e244841889e327bc27849b5936a2e42534c64b0c7229a2623c3130622208462388389b8312042398a209b7f12a44f74dbd976e1cfa6ddc0bd184d36e60c586c69b6f2bcc6dac0b5151d36ce1c68af31b6320f44358ca4968f110c5a34aaf95f62abc2ce880295ef0ff42548424955b2bdc556859d111d36be0d18a351001360e36a8d8311712f96048823d11b50e9e1d385b317c9265e151810314021c2c12d89969b5b17fc25e8dab8b8a294a6d4c69f08ca324434385691b49369e2b982270bd536961ca80151a8d368e0b18adc9b4304fc23684ae9b3f177c3534d9d940200326cdc85b1b35240e23689029b3720b44804d998b2a19fa6cbcad30cae21ba0e0c1c1032d31363388c4c9b2b018c1054d938aaa186a6c8c00f000e1dd2478c281050606f40dd89b8886710cc4784d8f900209b4654876c9b1b09143f44d8b8f760ac43f84d178ece345c6c4c27d0635361e0cf86d70b0716542c1874494e319c453844f18b5213c26c2c4cf0a0914ae295852d0fb5360e05e8c6c98eb135c63a4d818aa62d2a6bfc2491ae535f6240847319510db6026804106d915d6297852310a113862c884ea832b15d40ca84e09a8f003400b8ade9a832d643b6412382460a0a67cc1b3050104a609482829267151c49949bb8a9a26ea3a0c64b0e81301e3238c0683fb084c0fe43c987720f220b4c3b302d1312e1c48d40943f0ac450f42bd857a312a535c00719f1149e2938a6a817709f405d49bb889a26ea242c2b30909)))) (q (q (q (ReplayFast.packedGroup 6 0x9e46f446058f5a0d8c4934373840234f21b1c20108f62212100c373112a08043f38605103232d43e58ae90582068c4008bcf0f5a12d402e8363111a19bc6a08d4515522eec44b460586e6225410087e710ce20e43028897034619fc5cf867b100215e42c5865b12561cfc68d87ca8c0b0d8c44682010fce068c40085b5191e183417f82f50c09183615c8485041a0eb423889c88c0b0d8c446837304021f9c0d18801180e226415c85b5179e1eb43c68669191e29443028303105209a430680f701e6199c43d844d0ab6014400e84f48ccf0dcc44a8b8d08a6214a306c0d310ca1db2302c2b90b6a0c040ba817d041a21944e143638c0a08061b1888d0402225c241847f0f96199c47f881902ba0dcc44a8bcf0f5a12d402e8867107231f405a899f042618341ce887b0922345247fc201112e11c423f89c906c622340d48deb10010d8e1b988950402225c238847f139216844b48853079a120c3e58bcf0f5a280c3ec843b0292057440c828906c600ac1ae832116210d8e238847f13922c4420380fc84030dcc44a8de70cea2f3c3d68373112a12d4635881900ba34041d582010f9623fc0ae85bb12722bfa100c3ab03f60dcc25a878d056209b46a68c7319e2072c614808b023e099402386a5152a37ec0f083e706c60802680cc6b179e1eb425a805d103207ec3c68ded056235346398cf11a0208326f6c373112a35ee433883902961f2a6a0c2b104da35025ddc85306e6225443388390fb219ec0b281530cb6196461a8bbb0cfd31ae5e787ad1382098c15582890f1a08140f48c9715121dfc6bd84d28bdf0e4c6a586410aee31ac2f7829f010a261a6f5c263090936be1e9824d0c01312615c8c48979f249c5e78373112a36bc40c8163119a07e417689e704762edc3a94daf86e6225406087cb0cfe15e42c6892b100132b62298d26994b013414481e699170b045444aeb97d61cfa4e6c30d060e09a4269493988a63602495c26d056e1e346be848108e61db44e48063191518160d387e686e70dcc3f381a70c0921761448de08c2311c455746098c9e1e9465643738c22225c3048373103209c449c87ad055e0a243c68de08c2321743e5892b0c221eb2495c85d0f9618241b9881904e21814144817517ae0c2c15b8def1256200242ec60906e6206413886050f1a03043d681a9051220041558de08f0b01040f346058c0a1f2c3c283731032120c44b81750f1a279c0c988988f0b1eb430287cb0906225c308c43f06e620643c689e70cf619fc44c8def0af21ac415687850c211816446860510a6153c42e87e7065a36ba4a9c4531695217630288530a9e0dcc40c827110ba030460887ac90bb0dcc40c828901821eb2302c6090c0a1f9c2a88373103210ec42e88970b4e191c66d485d86e620643c689e7018222643d6828912a518261b988190d6e1ac46fc88968c0b0dcc40c8867107210ec68d81a3100209ac1ec889713ce19ec33f8bb71132196439f8a1b073627321ecc2b910c10dce1b988671072356a1b9c89906e62bac1b986a90c922d942f98867107223241618afb100202fc5d6437396ca219c41c889710ba1f2c4cf815d11920dcc4d18ca486e7219c44b87cb02ba363c218887b05860b0457b87ad0cde17cc40086050c12200421d8853085a225c3e58af70f5a08bc2f984b510ce37b46f587e711721554026808d03c21dfc103883306e60f642434d8f817e2edc0fe485d96ca219c41c885d0f5a233457982c3045e02f45d688011a9a0ac42398e0090bb2d946c788eb10ba06a4446485d90ce20e432581a30fce154442e8bad015e1db426c89c109e5363e4008e031a9b2004158878d00c6017c0328d8f0f863532701c2b10f1a11cc678825b1c0308342d8859f139133e62a789508cef196c33b4a15859a33e2308c3091096178c30a86190d4612241e18611142a12f26ffc3df089e34626fecab303660a124a9c271092a1ac446f89850616022c0a48d0b12a531de3198c768ccf199c33289c89bdf195c16b8898983b193c34f4af7917a2322306c81904961f9c127823b10ce20e422383f716ca0e744468cb31b020d2c6f746098cde193c16088950952319435086090c1a1aa444b8895058231942f184a908b2193c43388390f1a111c57b88e301ae0d2c0458b43058a0b0c0468373065a223460e867e8c0b193c2cf85b1139212a463286050d4137ee0838d8e9bf3279c44c45f78cea17dc44b4df7833e1b2c17382ed186a04943754df58b3616a40064df3885e0f3c25b486d90da2c226f8c89900ba195c23c88969bdf192c223864f07ee0ffc1fe84090eda09ec5b74ded8876317c4294deb911a2edc6028867107219fc2c88de99a361cfa6f3c9e9100134f623c8884979f120c44b4b6d8a5e0cfc5b646cf8a8206dc19f8bcf02aa142c24884d105020a1410d80cd0d9d247e326891e97fb34f40d38817056212042398d6917f937964f3881e9b2b045414f4bfd84da32a44158d950ee125c633f859317f90ff61fe842112e212a402e4de38472093437743ff87fe035421346cf937e1b3a6f0c30d060a05f42694ddf82fa0c326b9c62509c30fcc1f88b4f182e13825d0c2b90d0d03461428281025603420a5cc3504f22e84162814a97432e7c5db827912022e846b94ddd8c8636924efc32f0652277a5a0c66b1681376e481829e98c3) (ReplayFast.packedGroup 6 0x20e192878700aa11143c083f706a2038c0088007001e1e2439380830af20d843c7859d0b5a11c41ca40838c920c943c38055088a1e041fb80e300223644003800f0f12020c0408029004a26b43c78471090611fc25c810d072a1224332842b0d0e193c49486b705c11c9e1a88011064a1e1c1fb8007001e1e241b9c79101c600a40088007004a003c25c89e709121d8c327842a86c300a40128b91091210ac328864f04022e743c943518022364406f8011000e003c3c48d9105060a1410b815102c202f40c58a8a864b0044003800f01c61e246c880550816115c1b080cb06e6105419280e902c2124406589b30e4e0a12192c0111b2226cc0088007001e1e240718d9101960154205845706e610542458491091222c41a883610ec60d3c160876d0f1a0d0c32687350e6e1a9c37b85c50bbe1e3c1928777150e37f2192c34f0052009c3be87830a9a2da428c878b099614d456884eb0bf60e64192476d8022364407180cb00aa102c22b8007001e1e241b9841509220d3c3c18285042e06dc46d81610f590dce0718011000e003c3c48361069e032c1f989b3050a0dcc248876d02c203a43d6c093097d1db610b80e30efa1e0c37486db0e4e03a45e180388e4f1e0c10b86ef0e4e058c168437381c626cc0658285042e0fcc0088007001e1e241a7841906e606dc0dd871d15161df458e814e8e3b05845e84373842e0d3c1a187390e3a0dcc333c18b037d0dce39c877d035e1b5a1b0c34f0196123c4d98d85082a0b341678621050a2cfc28185c50f1a2acc61c8a870a9a1dda1a8c0cb004e18e431886550cde1e4c59f8d850b8a0d8410085030509015602a86710ce62d441ca4055810200a4012876d01c6004402a8d91000e003c3c480cb06a2058c21980e9097212fc24580930022001c00789b301820b0c3b587530ccd0d4600880551b22032c0718007001e1e244d98285042e0d443d6820103760dcc1f98801025e32c2400c77d0f970b44366872486e7032c14281bb1366085c20a849106e51eb60088007001e1e2402a8d910ef60d443b180e31366032c14282170582102c3be87830c9a1eb42ef878f0f96188420a84890922122c35086ad0f2219644c08aa70fcf058425f47cb8022001c007878900aa36441a887630052009c46887cb072a0304240876a8f9711c433d87908f5b193404087ad0d4d0d4607189b301960a1410b877d091e36141678433096e10540b0862107e22cfc2e285030f1a0f245598c390b920d444ac878f0a861e2a383c33f0401108e35886a085f31e3c4d5877880ab108c3c38011000e003c3c480550f26123c0718023004a343a0c3c079000e11fc4e1899307290156011802501ea052454e80e308461e1c0088007001e1e2404080790efa1f2c3b58187017e229c14482f905fa1ddc0d381a31a361e2c3ab8707180e1e4425c867f092204042bc80548f97038c011802501ea052454e8011000e003c3c4877d0f0605d43b8828b05da0ba40e684830f221c8454747ad88c212ba211c0810052009421140e3810200a40088007004a003c21680e30f1210c43b6c787084723e4211864f1a5d038e3b68791085a00a40118011000e009400787ad1b222a0422083f711f2108c3c0892f0c9e122410087930cae2b2c3c789090eee06dc07182848f5b1db43c8842d0052008c3be87830022001c012800f0f5a1dc43e581cd1ab61d8c07a8b4902ee1e1c3b5843512e21e04693878a8f971eb4216828b15391eb62168023004a245a3b6c479085a02040148011000e0094007878908621e1c47c84230c9e347a333c4830f21181623d876a86e71df41b1c2d10e4a02f436642018402221423c8363103208044428373112a1aec44b860503021db433387e68edb0804442860506c620640c08373112a1aec44b89e703462264400826b1435199e1448271061637bc33d4373912e1eb43b683730fce068c4008df904022214302836310320604536437386e60804442860506c620640c0878d039a0a240ec81dd0cce03dc023858d0b0a03140458285041e062c51681be8f5b225c6f385f3112e0d8c40c8201110a279c41188988edb0d8c40c878d10e220a43f381a31001199e10088850c0a0d8c40c81810cf2256c6f78a67113117de14482af1bc20c1c13784d286e718141008451110905a62fe8601024a086c0b4436386c60b8c1b98667057e1f2c3b68867107217dc05f8c6d176a35fc1628bee8bef1f9c1b98897040222143d6888d0aa216ac2fb864b146a233c61f84f308de19045b747ad86e6225c433883912e11db63b688948c1b2edc5cf860c8e7719bc34f86a10e76276c150829f04fa240a39dc01304f6240c15146678cce2004100888508ee11bc4e481a9111a192c39d87ad112a214e2a88c748f5b0dcc4f488968e77068c3f346678cce080423b88848ccf1f2c39d8373112e080444288671072199c357814b11291cee3b688950e761eb443d86050402221422882e30f1a0b040a2825b10a605fc23789c9142622646f88a4c8f5b1cec10088850eda22541b988970f1a0f943d6887b8402221423789c9106e07c46ed473b8c0a0804442876d112a0dcc44b82e30e7611bc33d89c9190237c239dc201110a1814228873b10a70dcc44b878d0f5b1f0c6fc473b82fe1cea3b6c3731af6225a333c8990402221423c8cf48c1b)) (q (ReplayFast.packedGroup 6 0x566443824505da2584418885f02b2091405f8df6932f221c418885f09061f1c05f8c35132e1ff4122819f05da1b345b149978b4a2b224c8cae10f5126362308a209307078c261897f8d3e2efc3e1497989a60a8a4b9c95910e205bc0034959855e21724a2c647186d232e13d88ca8d2f18dc34b8a4b19412256493890b02de20a20e0c27b03e60702352c26f0d4917de23288950bed24d600981ed04da352a499c1fb0b7922562328894925f0fdc26a8644925709ec13e8018912b22541c98aaf03522ab244ac5f710f711fc2388af88bef2274642889a88cb206c44a887b08c9001e00385f6924f001c4e6485d800e2172304c0070c11248e0038c1e923f001c4ef4917800e30a2485c0071bc12426003899691ff001c4ff48f5800e351a477c007192d23860038c4290e3001c438484b800e212a139c00704e523460038ade907f001c41f4899800e298a414c00710510c660038318863f001c18f438f800e0e3a44bc00712450e460038390863b001c18e4827800e209a1c2c007070920460038810911b001c53947f9800e1fe23e1c0070f851e9600387a48327001c0c9425b800e096a2e1c0070b85134e00384d2892b001c24a408b800e022a43dc6ad1119119640d82d70cde28642328a23053e18dc43d86a088cb206c16b866f08ca1a8c35087ad09b5119640d82d708ca286443dc46d10f5119616b8a1912520eac2328af8912b206c157888d9382226a442c0c10f5d21ee1d58af890cf070c1704823888a108240cc0071031200600385930eea0b8c1c88689104601721dfcc05017a06a433d867f0cb60efa2c9c00710021e7c18f872b061e0c6405e867b0cfe196432d857912ba1da42c983bf834e0efa41cc80113ce1e7a411c4b51591200633a880090330e4453d4801800e0e4456245ef8bc60b6435144fd89fa17ba110c4fd04411fce27e8d54832b13f40ca47ad89fa369a100c91f04011e4e27e8d9e85270a4c1004791973608023c7c8ef04011e3627e8abc8f1713f462343a7874e08023c3cd1704011e0e4b982008f0330cc100477f926608023becd0904011d9e3b382008ef73364100477991ea08023bbcc1304011dce5e68200843f087c100476d93060802393c93504011c1e46882008ca7242c100465193760802326c7f3040110a6214820088d711ac10043bb87760802302c9450401146e28d82008be32da410045eb97ee08022f4ca6504010a9615282008bcb2aec10045e197c208022efc99d0401176e57e82008b5b2f4c100455b93c608022accac70401155e54682008a9b2a64100454b8bc208022a4c4fd11c1151e50b82008a8b272c10045439322080228ec97f040114664bc82008a2f24bc10041c5838a0802288c5110401070e0e18200868f0d1c10045158bd20802289c5e50401143e2ed820089bb137410044db8c9a080226ac6510401130e2a58200872b151c10043738a9a08021b0c4fd0ab10d462a28200869b1524100434b89fa1dfa192c4fd0bd5072e27e81ca85f3147410042e18a2e080215ac51504010a6628c820083fb144c10041e38bbe08020ebc50f0401061e26d820081c71354100408389fa0d3203cc4fd0be1015627e8556805313f41a540278a860802012c4fd0ab5008e27e865280230b5c3378c1c801f09c42a8861c800f001c23d8026800f0154171802700461df43c18011000e0094007876b1ab603043b187730cde114407a814905d20b04014808301c601e42618637055207c423c82be80f301e400380e30712019c02a800f00221dac060877300460094013845101ea0524176822f0f061df46ad87630ae615a42ee820705f1038e013846f08ee0e52041c46f0cde24a42618477053e15cc1ca408186120c1c131828e80ab1dec003800f0022009c3028023004a03043b98451122d00a6040800f130d009e0088007001e00a43c8802709061daa013c0e300521e440fe80550106111c3c384530f020044003800f0f12009c011877d0f06009408780bf030e1de40d181a9033e1ddc3c586d7051203cc0ee81e3029209c428f8547114e1e3c10088a9067e34943a2418788e2061a014c1fd01c6015404184470f0e114c3c080dd0022001c0078789010200a401380230efa1e0c14c876b02ea211c144877713e61b3c0d3819b0f1a1e2c37a84d5016602c41428415039e123c3b1864d13c635843c785c503ad0a660fe80550106111c3c384530f020044003800f0f12009c5db80bf0cfe19ec30f82990eae0ad40cd818b03421ddc0aa878b0512098c4c6878c856b038c5db80bf0cfe0a6433d86590022001c00789e70ec600a43be8783105e230436781a704f21e343c589e30f1d0a663be87831b0d07f6041805d0022003c003877101c60154223878708a61e043c4877d0f0607f43bb828b0d9e1e340148023004a069c3c580f313c60524576878e83fb0044003800f0f12038c02a8083088e1e1c3b888ad08a61e0406e877d0f0607340fe879105320b0c15a82ed133e059437586d50de21c64061800101623414142833f037d0ad60e6802700461df43c1822f151e078412783cf0122147c3c7835b0a961c1a0fec0830022003c003877100aa111c3c3878901c622b43c18011000e003c241876b02ba23244cf88a7017e07f2041c351064a1e1c0088d91000e003c3c483f7010603043b582b506e5) (ReplayFast.packedGroup 6 0x18642e285070c3e255c4b7c0c50509255e1fb888d11f21224327868f1115241e1fb864b0811232e2a78b4a914b272419587bd110e16ac452884f19f2132c28448a5807e1f8c1a787410f5200cc19587bd110e27242d58a770a1614cc1ad85c5045e27e23a0c029036221dc1fb89c90f7a221c195844719660e643c4845709b216ac3258b090c9e1d0447185dd1b7d1d063a0864b16122c8c6618a0d13dd115e19587bd110e16ac3258b09007e1f8c445896f11660b0446581ed14720aac1504399888e0fdc1ff80d50c6e193c4838957111906c61cc803f0fc607440d8439988ae2724205803f0fc614c44eb884f067e229419587bd110e16ac0aa850b0996188c2e2895d053a0c84244835507861864135825b00ba0b7c35141b19392102c01f87e30a62275c427833f114a0cac3de88870b56138c418835b06b20e64190895d064e132c3968155036234144e844579392102c01f87e30a62275c427833f114a0cac3de88870b561ea422b803306b20c845a2895c93af0cac3de88870a9e371a4e4c88312eb00fc413c1a70fc5189e3138bb88f7b00fc3f1815910be20c40d3888313fe18343e3478f8cde1ef2304c4db0d410cd615588270405099601f89fd0fc5095e13282570115089e5f38608807f0cd401f881506560aac131878f10ba05bc477817d05ee07a414f832b03d200fc40a82ab044e098c4908009130d1ef609c87bd0c6e1a823c7c22713921f1a19ac2270f8e00fc40a832b05560cd454489c8866b089c3e3803f102a0b0426989c9007e20544618c56844f00fc195826d102a0adc1318d7d0f12018c10181f11b8103c62d58551040a089c30a403f8656056433a89750f5200fc07882b114260104031833519e231cc132808a81e3056401f888710be20c40a587c6807f03c4195803f0b56154451a82670f1e004c4eb834b03960814103807d056220ca4ebc64b043d1e3e195803f0aa228d42d5826710be20c430782c3058a1e3c0f683390f111e3e1958205040e0ac400f87c710661e2405f808d03122a42078c32b007e15442d58c3f146a0c8417189750f52017413381df0f1e07840158041009a03c4076802912e2109c1ff89d7063925c6427852f10ee229467d403f90be20c401f82c10c1f359c141403f92ea1ea4441815905c601741958267039a217c4188a2112e21f1c13682b119361e24020806318fe07846788c730c1e022c48b803e944325d444181cd035a2882516c1a112e21bd2510c15910be20c40d0828512e2338a50bc5551821284e195826d1afa1e224bac9751106056442f8831077d25d64ba89ff865609b41588d7d0f12018c6e089f383e2168c10547fd8d6232243fe873a935b153c492479189ba070c3c8499d88421a8c01481e292c305f46b147fd9096064a1b2c64b10a50cae3fe832b06ca25844d6899d13e627fc3f185510f52192c0608c751b821f1a4ffc7e30c96154427185f302b220c406e89ff10ee020c656884f0a5e0cfc0cf8d05184e1b2c4e887610dba1cb46688321064e13dc1bb84cb13ce1414501c21b0bad27fe325855102b20fdc2238d81005231d44f3888b0c9e102423189ee93e710b41b289610fc626b42a887fd13e622941fb864b02b2217c4188bdd0cf62f2433f819f0f8e196c2ca8bf093e726b421689611b021f8a4cec9610fc60d944d68159133a222c32b86790af2272e32585de933b038c2a8855b0c9625ec28e8c7509ee232c1a48b0d13dd0d960ac888713d21ff21afc4d9063d0cae0ac87fd10be20c4141899d13d2221c1958d6710290cae0ac82830502272c0d48883037606b4062885f106209c42a881df03c20a243d489b3018e23c443b86d7011a27cc445895b0af2160c61f84f508b20074027836506560d7c51084270c5a31d24f9c6b10c9e1e944f986090cd629a24f9c5e316462d042f18c871441079614481e49397272c4f48158939706b40ac888719ee1e3c4e5499d933a1ff23c7c02701c61e3a4f1c4db03c61a7a4efc0e30c8927360b785c2932f0d1c1ff49918b4e177a175c1e30d3908ee11d82c305d5222626182e08a2f111428b4159911211c44448159132125d606087c682b325d43fe888902b2265c4cec1a30fc5265e3fe899d132e27bc4e549978ffa273432481a9132e220a4e6c815133a19943fe89cd080a101c14486490352220c26b8cb319b61a0c35688cb0c8a31e401188ef11c126764ce87fc939f16844b4499d933a2b224ddc4c3137527362d089cb8352220a4ddc6b704e21674287861481f7011c07d499d83522c444414975911205644ba8ac892ff0b342e789cf050125d640a89751bd61f8a4bacd29159225d40f882b90906082c242886504d2270a4bac1a71105056644481590fc625d40d187fd0c9220c442f81a7110616d45648b1118b2120c19687c7004a2b043bb888a92eb25d42d785a711a525d63f1883110be33b432489610be62b9c45a496183461ff20acc88902b225844e482e300ba1a244ba88831376267231ac5dd0aaa114c026861512fe09cc3198635126e15dc69b81f7112d272606087a892eb17cc573888b0b4e154423f8ac912ea17744b48c629377099c2428ac89307136c4c1415982b222224d6c883133b06a43fe49978b42150a0acc99702b21ff444384830f8e35d45648c35017e312c242886504ae099454981210115))) (q (q (ReplayFast.packedGroup 6 0x5ec358884b0bde19bc5f38637055a05e44bc85e3002236822c4c3ab16d5017635486b500b911e62c487dd05c2212411083b9076611e41a6835110d6218c62d822f048211fc23887f7090a194223cc2210e82061c23c803f0b120b844248221162a10c442d84d5053217a41fb876716791d0623f87888b130b8442482210b1216cc3a0878988e219423a0c0e306e61cae2d089508b67191c2d985588ca3005c00a800d0e55162623c803f05c221242c484530f4610b456e815709061f022c4c2e1109211e401f8589101e20e43d1822100ba136c43181a90fee10cc58a843110b60d1c32883fd123d162643182e1109208842c487a308f200fc21f8b148b130abc171837307720ecc2d6886b0a6a2b942fd822f0b1225640f287f715b6071465788ef191516b615786b70a8b09c442e43b784e20c221dac5350bf50a6626a834705310b861da8579076e0b821dac2e10a761d0401f83b50fba08845898545097a218a2a2c58508f221ba25ec64b0a850b863a0803f076a1f741a7822110d6130c25e887303c61abc45d8789069215141708639038a16b404547898d5e21a23adc479007d12f63a0878d007d0ede29d8b12876b0d3c1da83b30a821d6c3d187a906aa20941ba83b7076a1ef44398b15007e11443c4841307e6069c0cd84bc8f7b0edc1d98d9708f212dc01f47a98a820d3c216843b086a00fc3c488730f1b11e46cb47898442216c1fb84d5094622340628283050a0b043c4886b039e2b923c4c4a30d5e26723adc5410f7912f65bb83268443088401f84bd10921d0621d8b14897b12f4266886309960ee41d9864b065a26b443585290bf615e427c4221897a1334431822110d61f8c25e874110e6188c1db802910921ddc42d864f168d088625e84cd09a2187c1dc83b30a52088440787a90bfe17ec122837b06ea06ac388875b0cf61662110c2210f46030423d87c0844314a41dc83b504420a243c4422183021d0443986b30be612f426688630f8e021425382db0d460c2c110878d0cd61a844a3885b109e0ecc52e8c3f0642154c4248435138d213e29483b9076a1e263c487dc8f8f1f1c507874110e61f1c16087a5116622fc3ee47c7861621c441487dd03461fda3a0c4bd0c3e2b4a25ec4bd10c6148c3a044bd897a21ac2948740897b1f1c3ee87410a5e212425e86891b2e213c3f1805c909f169c32388318d6e336a25ec7e3007e20c43d1843f1072203c43987a3007e0edc1d984bd0292055c0c987c0907310fc6d148318aa2254a413c103095a035c0a3481584e207923f1c64b065a37fc227840d01051f1e29887408f7b110458c47a98a620ed41dc8789836e142a3bbc43505391d061da83b90a091cb63dd839307121fc46c5826d1952167c63f830e8d2f10fc0b18add05da233433f867b097e2fcc1df865b073617e46dd875c886716943bb432b878a12fa164cc910b4a29020a7c26717be31fc2cf8c1a80bb053c164881d00ba1e6c060896285930cac164843308af03043e84433807e0cac165c2c711990b2601f832b02c6053c241889f10820b2416588cd05da084c22b42c9829e043c53d814f09060cac44f82c90c5e201401f81631236292a164c03f087e058c4028d7d04da20e42398481001a10cc25f84b910fe0fdc1648857088a2dea164c55f10821f6455c819d0592308c29782e70c3e2fb222bc163087e0bb41218add17950cae02e8b570f65053e02e814f0656279c422432b807e10fc6f2816315ba0bb4466821308ae0cac1218bca8657115c195803f1bca058c21f8add05da233410987211b05115e01f8b651bc90e662408c1a865700fc6f28163087e2b7417688cd049636d2132caeb0eb906c64f387d0829f279c3d9403f807e053c413888282b30aac44a414f8656192c3de8887043e0e6443b87bd007e1f8c298888710be20c422b8815029e05643e38d1b16c608dc0da82e7034e086c441850b0a0e0cfc26589ad109d05660d881590cea1ef422b86c10cde053c0a48399110e0cac1588a1300c6047c2408dc11b421a5c2ee82650d4d115e0ac87bd0362221c3588cf6829f0e6443b87bd007e1f8c443832b03f6217c418881505da0ba40a787a903a6073c0d388830b56317c427897102aa0c845ea414f846e092421c8d8303a6053a1ccc741109e056401f87e30a6220c40db897505020a1409583990f5229dc0198533018e066c10989d115221cb404c835d064e0e7c33f4399807e1f8c0db8285018a25d4441874100520fdc2238399196623e43c4864f08ad1d064eb89c8836300fc3f181b7007e1f8c4e481b10a6221dc19587bd110e16ac42f88310e8210b42228447109e1ea40198533114a193c52e888b06420ce41ae809914260a043e38af1017e2c0a452c1b110ee0fdc01f87e3139214c4452833d120e10ac3a08445109e111c3d4842d0a6608bc19587bd110e16ac4ab85c51196141a4abc84f007e1f8c3d4803306561ef444385ab0c320f0c1ae832112ba135c522898c920f00fc3f181b110ee1d04222884f088e1ea401989c90a6205642168533045e0cac3de88870b56107448385070b8a18641e1835d0642257431c869d19ed241e3a089c906561ef444385ab1197132c203895c8e8300fc3f189c9036214c4452833d10ee0cac3de88870b56232c42787410f5229dc0198533045e241c190835d0786) (ReplayFast.packedGroup 6 0x1ddc1f78a708e9b206c1b288d48807190420189311035100e49f85ad0bee219449541958d12008c2018195127e16b43a6888e927f1ebc35b8cdb0b3a333a3a6c27d0c860abc33486890b5a17dc49584831a6e21ec27e81f103523032201c93f102d065633482af08060a843d781950d6e1d34322493f945a2bec5f444038cd20a2415782a10546065454b86450806313c25c465f809a114c07e43c9891e10c42058cf3050624fc34a80cf0c42197c32e82810826086428183c9096d29ce04b84b694cf123c5338d1c94df0aac0d187b694db1ae40c0830a94cf123c6894a65858e183a531c7cd12361eda506cc310eb5246e02e8d708da7246c50644998da61262530cc01050929360f882ab0b46192c26b89f3040a13e41348832873309b41cc8389072607c4654876300c60cd2491c11512450b2633482c90d0d29060168dce945b017435d48958cea227c42281a9100e2254510c5910b0216145db80bf04c9225644f81a11442216450588951139288629b86790c3e196432d84eb017e1fda44ac1a70fda227c0fd8a2101ba201c0e68845017e372444a8892873311cc1cc4a2181821eca509c5531249283664789ff8d761d6a4fcc47b0fa1275e438826f020625e24e4c6d51a0d271e5b28baf077208dc16182e6810f2fac42d8087077111262978b7880e7112403949b989a60a82175c4f30c2a08ac4ee407589420baa039c3df094601cc2f78075007d26b62aa827109f5265e046886291ef1224251843b11ed06160d6833d05f102a60548184931b178c0454981894610824bac387072616ea4b8c4d5068e118a4b1c25b0c31060e0b88183011508fe1f2803e846306dc2998199046208fc1d0496180f201f41f44959886a0cfc29281ad170a07723d4c5550f51255e32784a30d41254602581e0928f09cc30d491f973e19dc55344e58556249c182818309a502ce5f584e50166189248dc05d191d245623684b0920f192c63a8a6092030cb44b588f188ee11bc60d48db913e232e0608d2285d7136c17548c18c9e19ac537472b8e5611c400a48bf821a352c0428c18917702740ee47c189aa0fdc3e048b98e620ef245bc33f082e10641f984910d9a0ee2452c5c503f901c60388dbc84cb01c4132460d80e21832307c0710c1d22560388a2c877f01c41df488b80e2360a0a5c0710295221e0388d8e8d9f01c436744e180e21382441c0711bc521de0388ad090e701c46d8486f80e235ca435c071157d160e038858290d301c4460486380e223c242fc07118f921760388ba290b701c4585439d80e20e72427c0711759212e03888b88dcb01c4372484980e234c241cc071194520be0388d0c904701c45c3481580e22b02407c07115a9059e0388166900301c45b147fd80e222da1fac07107e91fde0388c168fc701c45c447dd80e22f0a3aec071174d1d160388bb08e8701c4547473f80e22d3a379c07113011bbe03886f28dd701c457846e980e2240236cc0710eb90e0603883808d9301c436446d380e21b4a36ac0710e85194603887448a8f01c436c447980e21bba234c0710dd501de038807687c301c437443bd80e21cfa1dcc0710da90ed6038882e876701c45e343a180e226e21bdc07111b50de629d87da86eb2aac00a8017001a2002170c469077908862e682350bfd01d60b8808a80e70f840c1803e80e30e841da807110b610c41dc407180e201cc3158445122901ce22280710c6608840c383470ca101c6170886308f221bc03883b310d501c61bd807100ea01cc1ba8379076a0ee42188d9b0876151c424465188c6247a2a3c221069a17a441181e310e50b861708849044214721dccb15076b151c41188730d5e1ff21d9c3b9076616141da454788f21944431880f05c208843f1884910d60f7c0d387dd0fee151c40a47f784ce1fdc23c886f04e6129c4968872904b060407b46518ffa203c1d0864b065a153c4b5846108ee1942411c4791b2d203e11084790ffa203c23b83a1069a0f7c01f846f0ca213ec28787f90d4620566cb8872901f113c1d047fd90d61f8e1bd837906ea01d4039807105c2088442487e3162614d428e8b0e8fc70b84424822108f221bc1bd837906ea01d403980710af2161458787c786a2038c4a847c1868e208a3dec64f09462cc23d4c3df0c390e86170884886e30dc41b783a1001910de21b8b6c81cb07340724123824a048a278c38709e10f060fd83c08f470b5c3fe478f8a5a37523c6c53f1ba110f621e8bc48f13155440a474185be1e3a362c28912c11b0e22689968d4b05f435245ef8d6217ba35ec5511469017635b805c896b12d435e46c1896a1b020c2c4b50309121e25a84868d7712d436144c9896a1b121f4c4b507d10fb625a83ec87cf12d41f344b1896a12c2257c4b5095d00fe264803e82ff05fc01f4183830600fa0b8c171007d127e24f803e88df11bc01f4181830200fa221c443007d112e225803e8893112401f445588aa00fa263c4c7007d0f961f2803e87c30f8401f43df87be00fa260c4c1007d1296252803e894f129c01f44a1894200fa251c4a3007d0f6e1ed803e88ef11dc01f46af8d5e00fa23dc47b007d05de0bb803e88fb11f401f46b98d7600fa262c4c5007d1146228803e8d571aac01f46b38d6600fa0bdc17b007d1ad635c803e889f113c01f4193810a01ec40840118326)) (q (ReplayFast.packedGroup 6 0x1ffc14085070fa6192c2a882c10b8a31d4534869e95bf110c22887fb086e1e62539c64f14e52b7632c865b07792b062fe8ac10bf52b6e2e18a1c931b1bf412681cf08d203440678284892b1ac424a8271130a237c4c6861491d314c44744ad58e5e11a24efc66913bd2b4e35c8307060a05c42e14ad18c92153c196847f08e225ac5514ac98d721ea2563c39f07360d72562c1f713de2a8c2d484f8958302643fe4abf867e1fea55ec6490d5a0abc6d44abb976e346c5cf83bc95670cfc4d84aaf88f61eda554c4830f6d2a3e3378a8e953b11fc2388aa2953301744014a9588fe2a8a308c66310061aa430886868d170dcc3454a9389b2284a548c47715452a3e35789e293bf191c4ef4a8d830e3632518c52d14612a2e05e87dc950316846b74a779b5612da149c68505252096228882494e7110c47c48bb9176299e15c8c3c9487061c2bb445f88be12e2510c3211975287e0bf8d628e9f1b543a7494987d218624a1c1550a4a134436348f78eb6215a443c18108a203f23b2c04718011c7e49b808a8e3b11842574415882a226c3ad86098e3a1c7c4cf86088e3f2d941198415113620f442780bf12851a5e0cf8d328c1310544a1889a882b105444781a90e39105633d88f70c12215421d84148c1319644a487e911ee20f449c86970f5d105632b889d0c42195444387cd12921fa4171867511ee132441e876502c61ebc38f8803033e27cc37a82e701620b0450f887d082a3414244833f0c11287e325844707ee193c659840908e624ac5b7471f960e1c7c6b249f383fe19fa3b2c657113a196c4a487e911ee20f417682e906560b0410987651072200a443c9490fd223dc57b815d0f5e24e442a843b05da23246eb88869303110c1fb864f130126264c4867e93630e7c1cd83549293068c38e48f788ee11ec2378af90abe1f3441e871d0cfe067c05f8595176e21a218ec3fb063922fe4f3889c8e8f090c11983b88e3b1d1c40188bf04da1c74158806308e627cc4fa48bf8e8e138c41e87cd017e20043f486c7117e062c5e0889c9003346c30782c3058a200441748bf8f9a1d1c40188bf11360e2c4328c4b10f522fe41e874709c6073436380c10f5e19fc49c88550af212f4014818d0316055443e864f11ee32e23a3c803107a223c3a3889b14ca183c44e8a4305821d943e6883b944219fa3b2c26d0562326c00c8063090211cc57c81f104060a7c08182568e8f250c41e87471006183c1638ae7133e08bc242887a8e8f200c3248afa8e3f19bc1588b590f860b7416f8173143d1c766be80188e370844425468b89ba070c14c4043808603d2333c6cd100117561f284d2876f1ae41db400783021ad400344ff98da0ee2209c1950eb633820cac9e703290f261f980cd082909861448403096a0c1a0cac3770862008c6a983c9059a0b3c163848f103a09840ca82ab055a20143e780bf0352068c0cf86cd11221fac1dc89391362215a130c431091e33f212ac2610512130c0e281de832b008c1e482c7103a0ddc1608689032a09542f984b5060e0a243f581a711222e345f242559136100c3f581a7034622441c589ca832b008c1e482c7103a06541bb419984aa1c6a0cac2c1032a066444d87eb08070a241a1437793ce10c401183c9059a0b3c24787b10196030438e8285082a106403b86210eca2cfc1bb850301fe2e342af85d487df2ff43dc43d78e6e0ef21bbc48f01961c7420c82cd059e2acc1f784ff0a061a2a1a1c271060506661e484311075022600a8017117d008e1e482c70582123c2188667033202241a180230faa0f5c3f4402387920b1c01180890d12104c1bb881b0986100c40d81a90fde177e324891a86ef0acc3f781a906ed104e218848f07920b0416380230cce06640448343059a0b3c247840b19e616b425b825500ee1d9443d855f0baa2cfc3108823078a2dfa1a1c79b0f2e0d0c3d740898862008c1e482cd059e123c04443d7855e1adc43088d304d6246c16988ef06110dde40d88171292191c2ef4343855e1adc1388cfd0611095653984b88333008c1e482cd059e123c21881990a7a150412a83e100ee2dfc3a387650c422cfc2ea837707ad0956247843104aa025c25c4255891e10c425b41af81c613ca0ccc43100460f2416682cf091e0664044c08907a612da044c48f081633cc5c68ab316fe27545b985c901110666218848f081633cc333802307920664533827f035e105420c83f30d961cd46f983428333123c2058cf3059a0b3c16386eb07c21c7c12a8a81082a104c066827f033229dc0ea4a8187720fcc6364255859e0b341f0871f0db61bac163848f15662dfc6c283f304fe2ca40ccc25503321b2a53bc353096d1c6e0b384b88ccf0f24167848f0862102c0658cf3082a1c7414283f30fba123c065843107920a1401182cd059e1c7403b871b0ccd29c61ca80270fd124fe3ea8395102d008e24784310046032c20a8419050a18842818b3e80470f242188023107706dc29883ef0d151d3635b883a8d171a2c14243ef891e188c1f784128d1733043454403945a206c41d881687df187c2808b3e832b0f2424784310329008e1e482c70582123c2188023032b327c294827f1a55008e33480230faa1fa432482af0d6e336c648859d1b99008e32486890816008c041848f08620654201874d127e16b4656885510f6) (ReplayFast.packedGroup 6 0x1fc433d867f0cb2196c00882d70f6e030405f879904ca10141cb87fb090e193c1fb84470952267212fc7f51522046440380590fde120c35686630f6e097c06080bf0f3211c43ad847f1546157c13b80290526200c2ee84050ff6193c22388f9141e3072202c0590fde1fc43678943067e1f4c0c589d5121e0a243638869078a2562149c0bf00b21fc41e687d9096e056c0a684890526193c3fd86cf1286062c0de839d0d8d0a4e350869d0582171414088b30bfe06f43fe427788e211fc551875b0cc6192402c87ef0d5a2a4426d82930a26184434e83cd1475097e40380590fde14bc28c8a9c8233279c402864900b21fbc08c84710eb6120c23f8aa3032a1edc33287fb01820fdc2228799081234dc19688d305121b140268135011603e41578c7901aa09ec3ab41198fea046446989e7100a192402c87ef0eb6120c0ca87b70ff603041fb8799088e0db42d68289100632f407e420182b605343fe411993ce20143ad811900b21fbc1578861100606543fd83f70fea2a4424188650f6e11c423f80c117fe2a8c3cc8489088e223406b80d5021a107a02cc7f100b229944034059880a08043ff8059100a0b8c3f8866f08be15342188ae70ff60b14161825f100613242c28535183a171448f85fa84bf09dc2028059100a29a43fa854d087e1e6421887fb08be043c10087ff0fe2234c0d08555009a1bd465381ad03c2097c1398917104d153623d827689df161429a8ba488bf0b04573441f99061d5a202c059100a1014100899904ee1ffc3f8867b0cfe196c2c8874508f51016573827705ca101404c84bf08f5101602c880504021ffc505820115ce0b0c16287ff034e212a13bc7b700b2201410087ff0fe220ea100c201083e138c02c88050fe2117c3fa8a9108f611dc33d89e70f6e2a8c32c865b100e052c33f88030db21abc3de87fb069215342ad42018c9609dc02c88050fe22d9433f867b0402158c32d88030766162c3a242018be6117c3fa8059100a192c20f84e30fe219fc4f3867b0af2158c40386550cb61b641cb832b1546121c0b185dd09ae15dc3cc8ac509de0ce4202875704fa335410087fb0a9b14bc55944ef89ae257222fc059100a192c20f84e30fe20cb422f88030a9e25ac5518397176e19ec33f86590db1117e02c8805065a107c3f8814b0f6e120455184d71311107e02c8805138211bc20f845909c6016440287f108be1fd454884730cf619fc3db865902ba0cac36c445f883e200c2a7832d09e9107e02c88050fe2052c23987b6881b159c59c4111811a093c0b283d30f8636b2080c1bd05860a0204fcb37115500de01b8d7880b3027c02c8a988177032409484930261016605d87f10c1e027c55482c7058a0b0c40386ab02ba103417680bf049e11a445486e70e0a016422f810102211036355864904ef10b454884310fea1fec076c32d081902ee3ff87f1090602943db409f8fe2120c3db809f017603b43ad809f09061edc0ae87d90fea11c423f8aa312d22bb43e9411988e22a02076c09f09061edc3f88471150202ee3ff80a590be35d461a82c50739027e04f8807058e120c3db88c90eb5027e40184830f6e1fc404f875b08e2057454a80a50fea2a444cf860f04260b144178c311095029624187b70c9219a456888d3018218d43cc409f8c921a14308404586721d5a021c3df007d006e02282890fa602ec0ba80dd05c6043c241847b08e612044028aa3003603d406280430ff6035c04f8a910fea31a41a387f50bc21f4c05287070a9a088c1a885bd0aad02963fa84b111c6189c1968a24813f031402187fb05060a140d681b3036e1354338809f11c61c1c258409f89aa0b042af87f1067a0d1c20f87f50a8226fc024880712b60b3c4d88ab10331012628986a6808710c40ca88070cd60a0c14282c1035a06dc383851309b60cf45c0401b890211cc551847b008a03b400d87fb0862010c3fa83491279006e2408473154605d466a8049055a320c08f801b0ead012608c83f7008a03b42408473154611ec05d809f009200f44468757122a09ec277409f8ce2040c0458c790c5e09ec204801d0ead01164eb848302ea02ec07b80d7018a03f423d847309022a8c04f811905060a140228671058206b418188710b8602943e984b504ee06dc327851519561c1a4ebc175017603dc06280fd152e027e14182c1055a047c1818481013e2bfa05dc175085a114c22884470fea0d242398481154624f43fd8195100e19ac15680bb05ae00441818803045e275c1e6853b0bfe18dc53b493d851202ee3fd86710fa61fc40ca86cf100e0b5c26d87070a26088c3538193095d010e0ba84530902010c49e804900d211cc55182ad09a602ec67886710eae2d0c13d8c789187230c0794aff803601a248ac13f12292bf626c827b0c892bc607184f709f2009c2df48a58a763112277c1f714450f861e685fb042a0d6c5ec81d3006a1b6c1f080cf19dd13b62bc84ef09da22942fd4aeb89b607f2573c7f10c1d2b9605f83b495c312243bb4a9188761d6c4028a69100e10ec3ad8cdc94d310d43fd843b085a0d3c3f884a30c9e238c0148a6910062a4435987ef02962aba548ca910a2611dc2378aa29523193c2518b230d3a19ac5484a698c9e128c3578b3103c611dc5918aa2854b1abc0f184c30d460a942518348831b06840c5818d0336))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35745b88685087e142c64e88e909a222cc30f84fd09c623d2342c0a90d0a13f427181b70a6232741428d5d11d2142c459861f09a223d42208b5e91eb06dc47a8b5f0a621d0447ec03301320d7436b873313791a1647e875b108213fe29880a9036e29043428c9d050a14cc064823909fd1a1629881b7148232746ae88e90a160a1426888f50682032411c868491fb1d6c27e88fd10fe0d3c0148981113e110c1fb889b108202a427e81b711660a145c182c1058e031411884a5093e2074213801b07161ae431b8a5d055622ac491833313de20dc51f48fd8eb6192c42b889b0a9e0cb4237896b08ee2c0227ec0a9121a06dc29888b3050a149c28580c501960cf443c84fd14e631c227ec0a908ea2434293889111fa073440b82af051e13f2486c43f036e14c464e82851aba23a428580cb09a21cd448683408e6b1b2c39a490d921a247e0b0891b879e12fa486c1b7050a1d0445948fd8a4e23a40db85310a16134441a81b7193a0a1406588f5036e0a142688835047209341d048f58a662d7a3a0c0e101be2cac10983a089fb22cc29382c1102e2b4c44740a981521ec423ac8e90c3e19ea15ecca70de902a63ad85270f56191c05481a30036246c15e87af196a1e52054c5270f5619a445982c1039a0a3c3cd82af0152333c1c483930b4209dc35b81a300360af40f8883709f902a6157875b0d5a09dc183830508ea1d040544293994e2d82128c4cd0b962e4c457854d06820a4c39c87370e4621dc2fd85fd07a60942018c3cd137e0934018860091cf312466748d396ae1e6a45cc55512a11a0e176822f0d0522de19f89a483ef07dc6a548239236006a3f8c277199d1a0e3418d568c3b0bb41178d0b0c390ace159801a8b5716ac00d46ef91321912296c8e7003502261578649011223f222bc45308ae1eca044c66905ae1ab451b873b143218dc494847101111416122838d1989124e4e08b08842b180410a85fa891f154461f43c78a5a172c1e683d3078e15342478d2b0d2a1a3c0da861f0c42197441185050daa1fc45ae448f8a5a172c1e683d3078e123c24986ef099e2ac45aa878e82630c9c1aa4031868a2a6c39a8031158e1b52094c493059e2cdc0948123026122d633285690ae61a1c31782a090e715f44398d2c915709ac50248a995ae065435a45db9a9e176a430cd110c860fec1fc83ab11e9217e00b800d002a0c6a41dc4dd063d209e334890c900f186c64380a787d2029c0f34805867e204a401c58d0bf91ffe14487f48ff714ec4f647f583021acc18547f1892234822c1c5830cfd1fbe19f84350c3e188451381548fa72edc37247bd976e1ede4758d9910711e6631187768eaf323433b47278cae173c34882130bfd1b9e1e686d50dd21cd41a2895506b60244373845c8e1b28d400d40a3818a028a383c66f12ed1c1619f8c2d14be032c0dd81bd116d1b9e2c289ec87bb0f7430e46e384d6006a355c2ab0035096e12d8202855322d400d413f8f861a8434f813f0f5a0aa2169c2ab05a51a1639b83b88c230a2430888ef05b2097418246358572006a308c307061a0b6c43845bd8c92312402945679122120c3e4445d862222e419343f1805e0d6c04b80e8853b0fc4312845d0539033e36680cf0771158e22188e288b7116c25b455788ba12da2a6c48d16f914660a9816508d113863f584830f69117e10d8d3a883f1a1422f84830566107a22fc32d1622235220fc41f0f7110a65cb83e8814703dc05180f8883f192446a84d7101a1d6c00d84f30a3e138c40481a3033e1f5449f8931103602fc1e687d90d9a0884202c14d02b60ee21cbc24712bd0dde1bb87a68527172c1a087390e6e0a4c4a785fd01320f1c2a382cf0fc50a4e2bf858f16aa2df41de42778cca2512132c1c503b9097e29485cb171e0a0c552869483cb07140f240bb82a20b3c05d418d87f60fdc06d405988da04fc2574045865a0d44393401b80360114402864900b20cb423f847115022cb4551405980b21fbc022880509061edc00d80c10f32114c4698289009a04d407c887102330314530404580360114401867f0af216143ff864b065a147427c84f5168a154c22284530ff61f4c5b88798808b006c022832d0a9e270427a40458be6006c08c880700b21fbc469890f0aaa32943cc80c100221eda00dc119100e097c402801b008a200c33d80590fde1ac432a82d713c5011608c88070036136c12f88050cf619fc32a85790b0a1ffc32580e3119e19144ae842904fa011200dc7f5031a01643f78119100e09dc35983cd04be2014548852f173e1fc4132867b0cfe1f6425b801b0c3e196c2c581270f6e22bc36a815b08d109de12f88050fea2a44297818d173e046440380590fde1fc433d867f0caa196c2c2858b0ca20ef416b86e30e620c9c13280dd00361edc1498abb12ae2afc6684265831a097c40287f5152219fc2c2858b0fe22e7c33d865b077a1cc4193879901822abc29780bd09de26dc07080331b720a120c6c0590fde046440388030d621fd4548852f04be20141328adf08f611dc23787b71546030405f855f0f7a17743cc87fb03020cfc13b866b0642189c0c6427786aa0d641e1802b007e371407a418d80b21fbc358852f0fe2063434e869f13a21224160870d0eee22cc0d5862309c1099602c87ef0232201c40186b10fea2a44297825f100a) (ReplayFast.packedGroup 6 0x2f7c00d473596b6006a397c8d700351a4e415801a8d1f20dc00d46859512006a2dfc829003516e650d801a8b6f07ec4ed45b59326006a2d8c9210035017e02f801a83d707ac00d425984b2006a035c1fb00d507c60f8801a83df07bc00d45af83f616fa2d2c5a50035168e2d1801a80c7018c00d41ed83da006a131c263003501a60fd80688417082c00d4207840e006a104c20900350196032801a80c3018400d459f8b6e006a2c1c5b900350816102801a841b083400d44658b3e006a1dac5b100350afe2d7801a856f16d400d426784ce006a134c26900350ac615b801a85570ac400d413f83f60afa011c0230f9a221420a82ab113622fc232813f097a008c3e682ab11362edc05f81cd107a223c0d481a1180a0ed433f44cf8c9606ba09fc13f1136160c3d782ab882a206c4b988a910fa0abc27f8012827f19fc01187cd039a20f426780230f9a160c3d78579082a206c4f3889d111e24e442a80bf05ae0a2441e8bb70cf6196409f843b03b6006c48786d905562ecc19541db8b2a309c56e413f85ae19bc2c187af051211f444386b30fea24ac023887103b630fc09f45df8582265c2694583804603043e6416f85120774438816f01e511f60208886864b08b419241c98886244a011c83d00461ebc0778483113611f417182ad0bee35f40e4447d80360aee5db819f0fbe160a0e4c26d1b6e0062011c023051203be20a881a804703bc44d847d01de226c20a881b057613fc44e8175004621f40e481fb02760c0c438826f04ba035c5358c088393105440d80ef11360aec0ba801b039204ee16088c3008e134a077c415103605d409d86750bbe006c48782b703922f5c16088c301de011c3d284b51049177e09d842d01ba043c41e85df08a6111c0d48855069221f4447819f032a1bd444e8ca71a0a06b419f84db0be1177e228813b882a206c0ba86c501ee03f420a881b00820ab420a881b018a05d414182c107d60c0c5ed813b10e10fae15b81c8874700fc1d183ea8b33209c00d41f78cd2332a009c48308e211fc3ad86490cd20abc2cc801304f607dc00b459985120fdc22386c5081202142698599009a34dc07c80d506310216144808502de23822ccc4470962022c04283f7111a03544c38929053e32e40fa800d0635083e32488ef02fa16644b982f7060205bc0ba86b5055e13fc144820f085a10ec218884d07ee11c4258888d01aa1d544c3840918560a7c1a581c4841f23bc0be8599041e25cc0a486b5055e13fc2d685df107a215456b84b9097e21ec2af8ab88bbf177c3ec88588bbf083c601847f08e21f6425f812910422a9c2af8d3883d307a400d4599855e19a413d81f3137113fe356861080ab07740ef804d00a913f610c821b0501126e097849a816719fc291843b087e30140d081a90036069c21885850b2213f437a89e700e2329c39b80b3037a0d0432d89c9134913f63eb879d03a6208441e804d035a2442267c1a9180a19fc5db81a115c91296625801a8407080c00d447589aa1b0c1a3804d06e61a2c4b3889687ab172c04943178cba2c6a15cc6b90912129456d86928527069443c423182ce023c04a81d483a70c4c18b8508831f1e5406587c48153066c14940938152024c20580dd036e14c46ae84ce81d70cb4325895d0c4e23142d188608127024c0e98527057214c40db80eb03aa09041258475031d03ae15c8093015203740db85310462142c07585ff06a600dc3a58d768463074c15c8093049608c4126c75b103908c615c824100360aac05480930302074c29382b9049609040c7822f11660b040db853106121ad4359889f146231a42088d2a831f006c43f88791026063c32386690d6a2e820e9c2b9046206dc298850b0152037404981d301d617f42ff858b06a60f543a5803681d709340754231815214c40db80dd057222cc142812b03aa220c38082310a6206dc15c81d508eb08e44598285025609341dc8d5d019a31b215cc4750571133e47484d105250f762d185b715f10ae60418093015206dc29882b910fe226c5c5885708aa0f7c2938d1911210f663248cda8573024c3ad426b90da006a049c1b70a620a1404984310152037421d850b06821ce43818230812714c404988e909a235740db89c7194e1b32118c0b101a1024e11888e9099e134430f84cb036e14c445985271aba02a406e8ca70d961bf406886cf0cf6329c37e80d1032a068c00d8093071609ac15c889b180e206a15cc2b919f2215a15cc3d919ce2032135c89f103e0f6444e40938126084c4c6423191d2187c29382310cf62242118c8e9099e14c40db85270152037433a8231102e068c00d826b0bbe223a135c24b012508c611885270cea14c445982c1036e142c19e88e9099e0a1409580c51aba02a406e86ad057209ac0d18093058208bc109824d06120ee40ba8d1b0f91024e5ba81d50bfa17fc049839b006e166439786dc84d71ab444783dd09fa13fc184826b158513fe477816f0e3a17ba15cc2b90346006a27ec64f089a23e21eec88f0d5a198c0e6885106c21b3c43c864f183a231c11385dd155a09d41ee8c148463149c474861f0152224c011868f10f212242238b82815302a45b88685087e13f40db8531193a0a146ae88e90a1622cc26584d10e6a0d04019823111ea13fc1c58741121b30bc190895c91eb06dc29882850152)) (q (ReplayFast.packedGroup 6 0x13344568ceb053a0a1c6928323141a2cba061c7bb0f72025c06187b5086706dc3078c690586066c15e8b2507410ece0db82bc863f0f3421d835c827f02d437440c3827e073432584e3012e1eec06187cd0b56154435e848f09e60ce431f84d9063e02bc36385c1037625ba061c1cd027e1ee427180970f76040421982b30c1e1f3c1628b9f0cf619fc32d858b07662b7437482ed0df21c440af81ab0003000406144338f721eec2f9813f06ca299430787d10582270409f866f0f4a0d9433a864b012e042c3b58c990672233c31986410812125c3c9410b84fa0a8415181e902160424045868f04ae0186030820c86cb1f3c15b8865094a29ea0b4c74f082d04fe0b487cd0866133c26e8a7b06ca04fa26ec7b9012e1eec5e48bb70cf619fc30f859503fe1b5417382ed08be1462267c4330f72025c3dd852f0a621efc3da89390f2a116e05e8163087e0ba434b82ec886705a43e6864b03461ed423b846f10a62a7a0c4cdbb077105a64f487cf0eb61ee412280970a5205a40c485fe82d31ee428283cd02d106263dc80b50a0a06242bf858f114209141768125012e14a42e685f50a322cbc37b813f09c624e43df843b02620afe2ab845b0a0218920c4c0970f72091429489e90f9e1d6c28289ed02d31efc49c813f83461ed204bc7b90f7606240b482bf0346067c0d487b50f92150c1ca80e30a3a15e44bd87bf0ed602bc366813f048a228429d82ed0c0217f4092809704360ee209fc169031206a43e480e303461ed41ca897b0ed60afc2a187cd15ea241c09f874a857f192c0cbc1a90f9105a60b481970f92192c28e821f12f9065e0cb87d102d210cc271853510861f3415f867f0f9d0afe33182be832f05a4219895b0f9e065c4b187c90a6a1f32219c51f0af2139c26787c882d305a4324843282d305a4219c4330f9d05a60b487b50efe1f243dc88230cf21f321f5c3eb055110ce3dc81690f6a1eec219860f0f920b0c0d084dd126119e60d08a0b0f9e0acc3dd860f186a0b14163880b016a0ee426ec71917d606fc65344338312192c0718395097a1dfc436897b0fea15e43e78a9f063a256c33c87d10caa136c37741698f720734421864b043e1f34125851d0f7e1eec0b480331af202f45748aed18da085c42d41698f720734421851d0f7e038c0c48168832f1b4c219805282d30734421819b0f761bd4057876b193215e42d587cd04962ba457689ed02d106263dc87bb031213743b387b504f623ec3e6824b034607b40cb81ad1af2210c28e87bf00660af247dc7670f6a068c3b388430f23192c10f47678f721e4447d87d109b61f340e1860512ce0fdc3b389e90f9d259e26d81a90f9214741a485f091f71f34302824511f51e463dc87910fa21eec53249638cea0eec53d495f8cde19cc3e88a9f08262d444acc4470f8925461fb8516912f0b5c33786b303061a844a885b88e770b5c359873a8d170dcc026868b0d86225a4a8c4a70b7d24d61ed8912914b136c26a87d108261f122b0ca9b131e059a03bc24b0a7a2cec4f684fd0ac201dc57142bf80ba0afc4c145e5872a191c07184d50f9a1df42a183210b42179419e8347114a1efa484c2670f51240611b8aa08e9f04b43a7456598da024c0db88b30ec202a4501856502a91d362a8874c91b732cc69b840906760832465c62f1505212633d867f0cb22122124c6491211055e1248157113e24d40b18959103d1fce40f81a907311cbe0d486aa82af092424187d102ae1d6a124c8cb113e03043e880bd0492254440f42eb8aa2192c13886bd056216ac10f833310a61cbc10283e90fe6185a124c901126a232c44f80bd04921fb442282e305da23341df86c1045e224c32585510d2e20dc35e88c70b560ccc17588d907d1092649a88db176e256440f82ed119a08dc124875292b302f406087d112a321141cc894d8cfe25260ed867a928b0f6c6e9493f83d20812480c0dd087e29e449f854f120124fe21f875b113e10fc449893d912a27e249ac0c113f124063258900926319ec6378adc9217277430b45c1947209f44a6810b16dd0146437890b04ea134a004c00900a203f21c3c3870b822522437c307139a242a3f4c0230fd1094e29184cd05ce0ba45f6809504a5164e00b859289bf1efc3e284cd0a461fbc43741ef89be07bc2bb49278b4a2352473c067040d164e00a800d0b261dd21f5c5a500a5006e1f5801a83ef07dc00d40eb81d6006a1eec3dd003507ee473801a811307ec04448ab9156006a12dc25b003522ee45d801a924707ec578492194ce006a2dec5bd00350e661cc801a9227258c00d44e589ca006a488ca4d00350b26164801a8da71b4c00d49099ae2006a219c433003505660ac801a8f4707ec3d1414f829e006a47cc93500350cd619a801a84af095c00d40f181e2006a47aca4b00351816302801a87770eec00d446b88d6006a3b9c77300350206040801a91d3249c00d473b83f61cea169c2d3003517060fd85c091af35a400d48c7960a006a072c1fb01c922fe484801a915331cc00d488395f6006a436cc5900351af635e801a906f372400d482b989a006a414cc8f00351dfe3bf801a890b121400d43c18782006a413cce500351fd64d7801a843f087c00d426d84da006a19bc33700351c2e385801a8fbf295c00d47a594a2006a3a5c1fb14511d064e2801a8e6f) (ReplayFast.packedGroup 6 0x1ce02187d100621f2404b82af0d5624b43e74061812e1f3c35b864900c21a1c2ce8a7a80c31f3c3328a7a808700c43e4804303c6148c2e280610f8a133428381ad134a33ac2f180970d120b8c3dd8527037a06ec3da82710f121e544d988b9011604841b140438086018404b86b100621f2433782d70e0e1a8c31b80590e5e0a8a030c0311086025c138864f0d62022452380a100e61a642548227153e03b435583b500c103b6018819680e701cc04b40a18c9e1c1c04b408985ae025a021c09705ae010a029c451051203ea021c09701121ed413887ff0f2a010c24484a109461f140c784390832014c67582a480a71ac422783df1359010e04b86b100621f242f786a3030617140f189a500a61f14675844f0085022604b80310f9202240d286e28113073404b86b105ae29bc569830903020a3a039c66f0845014e4c08073005101161908ab509d900c602287cf00a601143e780310f7e0cb4588403181e21f3429d864b008a1f3c050855f0b4203b404b875b08760b8c3dd80890fa22e342e785cb0fb22ffc3e28127091a17943da80310ac103c602287cf0b42192c418809681db025c3ad87bb0a7610ec1e685fb0bfe163c123823501da1ab43e8854d15622cbc5c881250d2903b666d8096814301143e78669012e07dc15b863514f60ec423f84d71932028417a87a50d1e1daa050c0a10f6a01143e782b70cd2025c53d84d7193211fc1d886350c961f7c3b5831d04fa1a3c32289fd114902861b280458c96025c0228253066e04243e686b90dc616ac07680f1014103b607681090f9a0cdc0228253012e1ed42d586e30d7227f4455893f030504260848097066e098c129804506ce15e410281e9030606c435985b882130cdc0768045012e1ed41ea87d10d660d9c2bc85f30c96025c3da809307aa17143e887070c66042401284f286cf03b42948337008a025c17183670d661f4432b8c210b962b2c2fe812f04260f54560436786ce256c3e8436781da14a419b8253008a025c33782d712ae1f1408487bf19d610dc3ca81810d0a262c4ca87b48213192c196844f0212102219bc67f04a6011404b87bb0b1a1f3435c8949012e02f40d187950a8a1ed2129c0ed008a025c3dd89e70fa2094c190832d0f7e00a429789810f8a33ac21a83550cfe19ec1cd8d0515ba309c3554253812e1aac33f85790b1a1f340d18a070f6903b607681b082bf1acc39d866f0bd6225a076c66f008a025c35985eb008a025c4528675112e025c35980e30c96068c3da82d7072a150c547876d09ee0ccc2d740458c96138c04b80ed008a1efc488815f0f6a0cdc2d5859f153e0fe4339836704a6229432980e306721bba1b3c0450f7e03b419b85ab0f9a14ec2bc83cd0bf617143fd80971222167c54f867702be1ed421d84e305c60b5c63287c506920d9c1ca80e315d50d9e1e685fb042a171c1438b9517b211743fe8a5506550cde07680970d56057c3da8263008a1efc33a864b09c60ca425e820d040a07a405087ad04a619bc16b810b0ed60eb4243846118aa1a9a129c7cd079a14bc21d87bb0fa2195c4a787571596172c3938b170afa17fc55883bd01221cc4193831e8143098c10686bd0aa220cc29684f301421ac4485415f938201143df80ed012e094c19480dd08761eec19b876b063a02bc13e815f03361b3c0db8b60866f10ec3dd8c990672038c5a286cf12b10ca6355864b161207b413d8a39137209a41024253808a1efc3ca80bd0066150421d84e3012e0b8c3dd8b1f18da066c392825303aa0a04142821305a20e8432b88fc84a706dc3ee80e31219057e32588a501c62a344af86448213192c31f83f907f609ac3b58c990b3e168c54f404581da0cb432584930cea0cb40af844504a6042424384671382192c02287c5065a025c3558413066e1f443da89190c8230ea084c675065a057c1d6832902121daa19bc18f18d10426325859f0ab20cb44ae87f50c7219042a987b5012e1aac4fe820d054604242df432980420d9c19b415f8c9610245a2815e84a70cb433a864b18ba2d9c0afc3f907f6121c135859f19320e12076c64b02be10b421d84310f7e03b43e2415f836219fc0af87c5176e193c33d858d0f9a025c35885950af21eec32a82d70d42122442484b70f6a0f0c007415f8cfe102c0af83490f7e15e42c687cd012e1eec20987d10d62156c21b86cf0f2a1ed42a8849482bf1eec15d81a30f2a24e43da40c3863a2d9a04bc0970186065a088c75b0f9d025e06187c9012e133429187b90f760444602815f176e31bc32887230cfe16140d3825308be203c3a280b3097e02643a1415f822219fc0888bb701861f243dc8c05012e1eec2bc85850b221f3432889e70cf6212439187d10caa1ed412986af03420b044ab890909bd04463e7864914c61f3c32485f307820fac4ff875b06521e5421f87950f9e125c1a780970f720404088837b02be12961e984be8653192406187c9078217cc1f589ff0eb6125c5b38d37034e0ca423887b5094a2a7a1bdc7b90f8a22b406187c90f2a063c0d3816306f603a2088c7cf092e025c06187c90a461ee43dd8669020219243278445022229ec204809f0e7a0cbc1dc876b015e2faa24bc0970f721efc014843b079a125c3e2864f099e1e5451d8cb8899f0f340b184be892f1efc21d809701861f2429187b90202))) (q (q (ReplayFast.packedGroup 6 0x10b421d82918c8618bc69b8cb3050f06a4428425b834606a43eb87e5129a32cc1e484470fc108f614480410479094e244807d0c8618bc4048483103a11ec69b880d087606a440b8cb3129a111c1e48812847b03f4079841d175508763e1829100b70a5c02d407d8556018c08e811f08ce0a6c67881f504b6190c31b862f0c82043c1058203066a15e41d5800d0b6a168c2b4823d00fa087423d825309920a92129cd3700260a542ae867f058e0ad445987ea847b018c155811d023e0a6c19a8cf103ea09f4045803d0516211a0fac257040505de3de8890823b047423989f4823b245c0ba8149021e094c08e848302ee07d414a83bb05da0ba411e82430fd61f5c3a141f58c6e19040e284c3056905de241811d122e07d431e864104a615dc31b8177038a1de449982ab00c622a20bbc1750906245c0fa863d0c82094c2bb8149021e0a1c2d1817705290a963e18b40850f24cc03182ab050d0a561f787d4850f0a1c40b888f15da1f92143c1a70faa0bb4117820282ef29fc176411d922e07d40b9817700261f0c08e4177872605ac0bb86890962245c0fa863d0c82094c2bb86430c6e18bc69b80291972120c2bc819512b621fa129c91703ea08b408ec11d1b2908d6269829e844f0fdc2228d10841f0cb4237826a83a3170c53641cf88de2b3a03ac075002506e66488ace831706543f0413b889a01342aa85e109aa0d1c09d83fd06e105ee24d8123172105be2c5887282bf2a5c153829f02822d4a0abc2630c6a0c320a7c45f025e2b02099c041063503ae1588030802703ac00987b301db030408840eb80261ecc0ab889d108a030401880eb113e0aec09980ec81d7004c3d98055818203ea009c0130fda2ccc00987ed0346015444f80eb103e2924241891081d70b8c369405580261fb40d388930346015442c845318ba03aa02ac0130fda069c449864b0336068c06e884500aa227410f83b3017e159202ac0130fda15040cd81a701ba21143068b9f00620af40e781d108f62edc4f6831f0b161172009c14f037205bc00981d900aa2d34478405580aa227c0af814f0be61afc144817b037205bc07b80c5050a062c009847d039a21143b1867b015e1b1c0ed867e829f05ec44981cd0fd2004c0a7417b80aa227c009893c82bf015444f815f039a1fa4009817b108a065a0dcc01308a1065e0a5811082df015444f8013108a05dc0c080310296207a0afc055113e004c49e8893029f192c42988f08277135434540558eb6004e0e6814f113e015444980130fd2191c4298a4880270154449815f02de053c44f8197090600c449c88590a7602fc422819f0dae1ccc366876105120abc1078013045e04ec18141b1808e230a009c3cd0c0217fc2c7857f09fa17641938013050e22020cbc81f048a063e4cf80fa82df0154449814f113e1b4c3bf82b709060a241318635041a0814432834b1176270a093cb65077101560a7889f0c9206a40938289108a098c0d0818f00aa115c0268119823203e202ac845029e227c324863505922b5c0d0818f00621adc1318859017e1b2c38b80550582083c3424055834214d414484e3039a0a0c14080c5035a05bc02a802b037e0c7c27480a0831f0374087801b0dea0b040588282829f063c44a80310fe6065c0c7889500620734422867b0266183c32a87e9055609b41608b590ec611cc0a74197908a1ef20c7c675039a21144498bb7031e1fa42a88953032e207c36087b70c96214c2a8821f04ce16ac3fa88c712c218520cbc893108a063c32581cd0fd215444a9828904e21e140f381df008e06b4653894d043e0bac2d587f50696239a0c7c6750be612d4099817b903e0a2433f858d02b1057e21d893910b104ce5db80b5186a2d945cf8279164d049e51682b30591044623d80308213030401840fb890600c2076c399103d010e120858d0085031e2178286812f07c42bb408982f600c2021c53f13d900c601887c90086069c3da4043808600c43e4809701121e5414480c70352098c355815900a61a140c088ef096a07a43378a23053e1e9431b827d12061dac353804104560772029c2c105ae134c17b8283096a031402940c7812e02243ca82af09fe1f4420980130f89022604b87bb01120b0416b80c70fa2104c2ef87c5114a0fdc22189d90cae0442044c0ed011203ea063c0430f9a03b404b8031039a1f2429a82e30f760b0416b84d30fa2023420980bb062e29f42ef828105061f1406280c707ee145c3df83cd00e6161c37481b910d103ee02187cd012e00c4355829f03e21f245058a7a81e3172437340898086025c01887c9011218bc321827d052a09ec14d876b01e21d6c0d48263040a080c4ba801f021a102409984c5061103c601887c90352025c14d829504c6081410183af08ce2a7c24284868113025c01887c9011218c40d486ab054207c453d80430f9a00c450587c88113037447980310f9202240d480970d5603c43e884130f8a0fdc221842508da240c23b868e81e3010c04b86b30f26057a044c0430f9a025c01887c901121f443378abd14161f3a050c4fd0bfa084410982808113037447980430f9a025c01881cd0f9214d41718689082602ec48a87c507ee10ac212833d088a2e4c3df83cd035230b403985850f9e19a43bd407392fe1ff430040618d72060c455404380861f4403989e700c1) (ReplayFast.packedGroup 6 0xe36341875a8713192c4304385859a32da03ec63f00f907ee32481fa86f7098c45d431f8a760c7a1b8c6570d210d9e324888286cb19cc200425b8ce2096a107c64b041d0d8e13d88f8868709c456443178d5623a2165c267118d047626b811c81eb138c07a42ab8b56123a14bc5ab07b90a4626a86c283f3191c4c841898c6a33320b1c023149d01262208048824f0a4433f4109986a049a072c1f1053d021e076808701ca01546d94087821201540c4841501ca021c1c580ed02c60b2c17482c10cde0aac39a8339052e0c5a0f5ca530025062607681eb119a0b040b18aef0be6039404382e3018200c4165848309921fac25c87d90912215c63b8a1281cb039407688cd176e2bcc109818903f22e7c13c885d0ea5062607681eb02c62bcc39080ed01ca2bcc4668213058a0622136c4a1002507ae21f80ec810f021c0d48087106a116c0764087818200c423d8363010e03040188163119a0bb4160822f055609b464d84730ed2018c1558203041a15bc1d58c14810f0d8c060803101da11cc0b182ed05d2084c160822f068607ac42080310cde1cd415582c500c6021c106870b0c110d8e0608031059611ea1abc1a70fd50b2e1658012868f27a4447434381ba0cc219bc9e711210cd633f8890866311c4241847f0b261d6c018815d03e2169415982ed045e081218dc1f104050c5e45f88f51b3900460088d3f0025004618b831b09b6069c0cd88350c1e0b0416282c30cde0eec5d789c70eba346c63687ab006202bc00882ab04da234450089f4863707344fd43178346087a180c0bf10d10bd6325838909e10bae14082110a3104fe13c8b9f176e2d9409f42d1984e1d1a164c19f058602fc33342bd855600c2158cb65109d0ab613e8644852315e40d742618582183a043c0bd010d096e0f88a42847b1abc0094223976e1b620c4c18911150876325846f089e0cb41ef854f1a3225ac23b885e81cb03b40f588350c96037446688bd02c610fc160803101ca1824576838d0fae09b4155821d10da1fd447f8d6b0b2508762a9878b0729039618a831312ca07ac41a822710420ac421f816305da08bc46682c103d620d43258675043a150429787d701ca087a10ec311062603741ac835500660f0c3eb8551043a319430b859b0b52164a10ec5c51aba078a0f5c3bf062213bc41e80dd035203040d380310fae099c155872d0e6e11cc2c941c98946004a0c9c2ad006106364f8867e826b114c23a401984e21ae400c40f993ce0a240e680dd106a0b8c00984ff0c22224435886b3111e03e40ba865f10a22a145db8b9f04f20e04364845d0e521b6c18f802b006a230c037806d05a103e627f88910c221acc01886b1111e20d416b80f910a21f6405f8149129a1a1207cc61109fe2244229804d0d62223c144865f0d8a03e409a830111de06344f481e905a634dc2d8416f8852184a04ec09d01e504762d18c98820f088c2bb40f5955a0ea444d40d9832a21fa047c473006101f6196862d13d60fe44b58a32809310fc03e846f1336023c42b80dd11ca012406c885080ef279c42b404981ba0ac432583f70c9e128c4c081c90cd62304014807700910366047885710420efa04fc1070061023e21f875a80fb10fc23b4077828202dc06c405b83d2060c040403d89a2340a00fc33109f100760f5857680371e0443384d5069100660c08a10802311ec13e827b003a0c3c008877100322994009401984f6007413e801b0eb200443b8801f0032190c3178689061e0c640878b6708121d542168c31013e10cc03b401f84fa007413d801b0eb20c6432081a703461da42d5895c802309ec00e827d00361d6418783190c8618f431b862f021e2d9c40c84090eaa10b422385410ede065400982d7002200641e684b70912126c24586a70b8a17fc2fd823902dd006e13e827b003a0c64321862f0c82043c0e68b67103210243aa842d088e1dbc0ca8013003e1dc40ba82ad05ae0a241a1801b13d2006200fc30f063230c45db867b0cfe19642bc895d0ed231bc30787430e890076241801d023a08f4239807d04b618bc3218d3704f611ec10e82ad0902003402d827d0c7a18dc35086a7084616dc2f383e703260a7c4088117007a02b417f8846803b18dc03e811d047a096c317847b043a0ab42398481001a157c02d863d021e03740098261003e047c14d82bd0642007420380f5018a057c65c833d052210ec6a9828302520b340cc8ab906ae12fc0478166857b2474149c19503461f8200fc11d00fa08f412d862f0c8611ec10e82ad00b60984009847309020034320801f022e102414f84470ade25740ca82930fc1087640e821d0563279c00942878bfe200c1e6885684b711ec24182e3047a047410e8013032a0b1c12d844713c9096e67f8012843b11cc31e8637043a1a8435384c90bba27d211ec62f0c8611ec69b811d04b60874241823d05c601f42448461090200342af82b1050e10ec0d484b7112220d41e287d28563190c31e862f0c8232cc19c844709f201642cd84c918c10a960d48890852f18bc32084f884b7120c11e848900260b1c4e988410c1d08f611e847a80b70ab402d84d284a7068c3f5423d80fa120c13e811d04a608f412d811d055a122403e86430c6e18bc69b8857052e226c3d18013122a065408f887f003e2fe214bc43b17fd096e244864304b6)) (q (ReplayFast.packedGroup 6 0x2fc0cf86cd080a1f62112c2890be6098c355815908ce0b5c65e83028433284c26b8a7a83cb2f9444841898a5214d444880e30a3e14ec42b81890a7a1fac549897b089e0c7468841898a76215c29e87eb0a6a224429480e30a3e062414c887f12721ec40608195076a1de421480fe831314ec42b853d0fd614d4448893903110666043881c831314ec42b853511221ec40d6822714be21fa070c1e511dd006642080dd05c608bc131825d10e209c4477812111360c1c32f846710ae250429d843b050e171427e8019020624a400984890331006605f819f0d9a01fc1dc400591220774002881d0352098c42b80190f6203040c48111032a21fc2228c6700a6080c0f880fe80a7062402f806309a61e943cf827d020a25e2017c30d060a05e4269401990ae073440e8841194a0a240268a1706e6221c44d819504a10016017800508162104448834f00321ec405e81a10dae1ce41a286cb009203040888c2d01761bac3ae8281050629f410c80e10d220d6432e87f6800b0d3c01780190f6222440e6884110fe02f44d980cb03420b3414280051bb1006644881dd103a0a240d482630d560564112887f032a00640c0805306050896131828907ee111c362808501160b4c64a8264805f0d3c44881dd103a06a401786ab0f62089443f83f7088e1b14042808b05a622a419d8408844b14840ca8019113500be44881a1069e210402480bd17d61b44365802f10fe26cc19f80cb07e21baa017c0c1005e1bac48f8110805f102c2668863005e03b453e8c2f06460fd20eec1dd108229920a2c46d0c9205120eec7090eb507461fb8d3709161f0414884d5113220ec170414588fe0aa423885a506e9036e4b8848a801311440c086b9051209c418580f50686036c16a800881b7060435c828904e20c2c07a834301b605140a083f71119036e0c086b9051209c418585d503a2170c35c80f50c3208b404584e5143e123a004c1810d72170c1858009007f03d401f861908c211341ee400983020f940ee80f70012036a0eec5c301ea1ae40c0830b07ca022c11686150eb6089411483db061a15440ee82a50312019c103448f8eb6094a1b4c0f50c2a131c30b40f58eb611bc13985f301ea22440d4870a84e7321400b41a5891e1f52035c06b09a60f94352401788de005c303860302d20f7c11e844f09f5005e23784dd002e0da413984650eb627040d2427382d20f7c11e861b0af21d6c1ef823d09be09cc21784330ff2113c01f4369802e11943ad84dd02d215e42aa836909bf19fc3f543698cfe069200bc4dd02d20eac60a80170aaa069c5674017802e0054006831910be0f7c1b444dd82d20f7c1d5859b0a9e37d442f8017002a0c641b4c36908aa164a26dc85f03920eb4210844b0b2505a60b485f3138211bc07a44b387620ebc4cd41698eb611bc0b489c1034a1c2a19ac1c9075a11020b4c46f047a0eac2bc833508ca1c2c60a885f001a005c00a899b159e1344187876f0a6e19f432a861f0c42196432d84eb02d2078c25943358eb615e40d4833482d310d419f832302d21dda268c1c9075a158a0d2c1a51121133e1da8436898b024c56744b581261faa03cc22d00f2079c02382d985b60b6404541dd80820772259c4c3076a110421b84c1028a251a255c23d095a01d41da84aa89630ec41d78c14895b0ed431c83b1075e12ae42f81fc89431adc25081e3076a0e64254c2d7086d128615784a0894f0c1418488ef051d1286250875b0d6e1924238847f0cd21a1c2ce848b032a28ca245c95109161f02250c6b70492068c0d486b7094619d42b384a10fc9128e3ad85db0b4e009c1d3850f02dd128635b89bb0bb603044b987aa892f0a240ba830c87c70d341f1444383c622221d4c3f708860eb40e483a911191256060879a891f123c40d84951396350a24ac579091e125433f881c892b206c02e875b08fe11c446a896d0a1e061c6a1802719f205ba247c49301f6350c24788091a36124c071866911aa16843e3880d08761f6403f814d077208e45ba85c50aee068c0f844939012207430683ee891f20243ad881d06df183408841c785ba071a153c0c71025012e1b7836900960fb20f6c2bd03da0d8c04f82a6842308442ff445b867616d20a1c9510f82050c238845a891b249c3434427884e122e0a1845a890f171421b44838b8a10ca240c105105511f64a08438864b1104192843884e709cc6c9447b88ca244a23ac3fb086d047e2e288b703c5043e087848680d7043c0354067821e019a086c10f021900c608f803082d705ac018416d82da00c202fc05f0061046e08d803080c7018c018417982f200c20b9c173006105d60ba803080cb01940184473890200c208ac1150061045e08b80308207040c0184113822600c2082c105006111b634486ba88cf1a2425a445b8d1212c203cc68900f1115e34485ec889b1a2425940138d4e004a220c69d002510e63508012886f1a7c00944338d46004a217c4a7002510ae35980128853144c00944238956004a16ec2dd00250b7e16f801285b70b6c00942d985b2004a20ec4a90025104e25680128803145400942d785ae004a1fdc5e300250fae2ee801283c7078c00943dd8d36004a1e4c6b100250f063548012877f1ab400943b589b6004a1d8c66d00250ebe3358012875b193c00943a9888a23b21ccc6630025) (ReplayFast.packedGroup 6 0xd1e1d783eb06690d061f5842f098211ea18dc63b066908d63ad87b0831b069c00841318eb61faa07cc94103d903961d88074812b0b042434011826222444f38011046a03940988891012a03043d5828901f2063413883c905ae261446f808b07f60cdc21983ad142e0e1c25740f98262224404a8235018203e43d54011902e039441a81311122025411a81cd0022267c46482430e85004640b80e50262224418d8010866f250416e8474863702540988891106a052a111c15d08761f6405f867b097e19641e2894d044619fa11ac1311122279c11a42cf8792056211ac2cf046a20d40988891012a1f94306888f079203941f881a30dc60bbc45982c1079e25043558929086d0bbe1e4834d07c6321c18d42cf846a20d40988891012a1f94306888f07920394428843b03462edc33d819b0dc6196418082d70d560c240a4832a8593053424e426182ba19fc2188baf176e19ec25f8659022b0e6c43540f98d5603e2072c11501c9045e13184e481cb0b3c072881704c2045c13882c8822f04c408b42cf81ca205c13082630593205c2158261012a03043d58289120a0ac6228830b0d8a0b62072c1311122025441a80e502962c82072c835012a039416882c881cb0984098889105620394139c2731211039641a8261039a0ac44a0809510a2039416783ad076a21e42ba833f017e00f436342cf887210dc24481c90b8a078c43c879908910ac60988891012a20d40a5888e84c308d43f281311122025441a82610c1a223c1f883df034610ac09888910dc60fca130c7e503461f940988891046a10ac04a88350c1a223c1f886e308de29141b48c1506c20eea11ac8170fca025441a8800822f0d1c4484095822a04c44488095106a045c15d87aa836309c426181b083eb022416b8193076d06c6215834082ef022421582d703260c1a08bc095022e205c0888835026205da08bc09502ea045c44783c903461f941448271061605ae16081b105b1045e09888910be6063204ac1311122279c04a411582620cda04ac095010e1eac15e811702e605ac04582dd0229045e04a81110262224408b80118022223a08bc1f5057a0254088808f08e630540f882e3026217cc2648235053e045c1e787e50b8a024c2144235810e1eac16082df05ba2ba4461808b008e1f920fac095011e11cc171828b01ca045e60a81f1057a0a7c081811703e9039641a8260812b039415881110262119c40b8473011e1b8c0758c150ce207c423283630412025402f823481cb205c072817902da022c2df817501d6134c0f48305053e044c454828e81cb0ac440b80eb0262224418b80e509a60bbc0478473182a017c0f88c8504110ac640b80eb08e612c416b87a5011e1a3c60a876903e2018c14f81030b7e080a119c17902da022c08ac1e9022a0a7a072c81701d60c2404784730b7e305408180e4831f0c1c16d85be82630b3c09888170eb620d407d818f04660ac2168c60f058a02fc16842b1817e0ac20c7c75b0262063c40b42c985da0b2430742cf8262205c3ad80fb08fe0574176822f08e2121460a42cd806a0c7a098c83507b20efc35a80fb026203043d5819510f2068c3f282890c920fdc2238404826303ec06083d9077e1ad43d581310fca065443c82630c6a1adc447864907ee111c1668605026a1354428868108762ffc46d848914121da2166c26305c614a42e5825f05820b3c1668685158223bc2bc893e82630f6435b888f077e14e407d86b5032a0f5450a88790c9211fc0e8885108760f340bd84710d0201fc60a85471536096c3998355026217141cf85fa889b15ac2b485e883db09ec0f643d987b201543d543d992e61f940d183d90b4a160c2388c14882f0b5c21c4405833e02fc365836d010a1bf44388c0101a10fd62e18dde87e709cc30c43f18b8a024c0f143dd928210cc15084390f5a0ed21e7c941086610dc1d68058868725e4081808a8683078c30d8c8707ca0c6a16ac1790115060e182830704b2060a114c569088210dc16d871c820b250416f83f28163250416e8228812b0af404f8105182a1da40f88063041100462f98b6500220b9c17480950705004641a8a65002225043f280870f560b041e7808d02ca0bb404c83dd01620fc400985c507f6022c49b8341057a1e9416a87688683021c05f867b097e1b1c30f843b086206ec286834306810fce15e810305450fc61d68879086212fa058c09902ca02c21eec09903c60ed400980b1891212ea008c83514ca271c5da8d1b18da0b0415e80b1194e31a40d683bb03c60ed4008862b11960be404f847310bd0f3e5b282c308d21c3c37880870e8606ac4cf800087072ed4140871b05cd0d3e4f381dc86871ce438180d086370ed40f182d9095a0a42163c2c7010e1ec2163c523099a117c1a78029087606a442080dd058e149419f82c504fe06ec20b83f317d61bd41dc899f079e357a163c1dd10fe0eb43f582c5088e32e41ff848908260cec12b815d057a0b1c3cf8063063629ea19dc43b05da2e44689884a858f0b0416389410f490b86217887085ab018c133820d07561194047800c8553021c4094107876a10a41d7810705f10a9607183b5035e16bc21483af03fa0cd41a4429183c60f2421b422d9a360ee2112c857044a0e0c40e422581821ec41128856845307a41504225879a062442082250442)))) (q (q (q (ReplayFast.packedGroup 6 0x97606280cb12a221fa07ec44706da021407e887104ca23ba070c3730cbe23bc12e80e0849305b416a423b876a0f240f1820b928212a20f9c7a110ae208415d41eb85b205b418341a9860a0c340bc82d882831bcc141413b84e204e61e482d71282064c09b83090c6e24a40bc82a1079e0d0c0f985b6826f0f244a082d703260cdc184843902720b5208dc0c10f4103ce43782db07ea0b62052c141026e03ca041c8eb107100861f981a90042020c1a380228107020c00b811b0042004433a815d047635d45b280a508d20df41bf86ed14b104ce1d68063041608342b9825708261102063c391015709f424040838042020c56c83668107020c060811a810700840d4801700221e6c08d813b026614d421884cd115e102c04185f310120e6433a82b308fe031c4068453009a02ac2bd858711aa01fc0f88ba902be343a055c4cd09d60c841b5847107da02ac2428aaa818f1334218829d018e11240aa83230b8e06ec1c0873f0cc218920b3c3cd014218042fd81bf07c21764142840f081904ee3cd88130352111c1fb80210c9204ec69b840908b6235209dc399056611c446a83630ee224dc12b8484826702cc46a411b81f60082059c5a505c100860b3808702ce06a400b80110166008401182670f62046c0998523099a008c3d88841039a183c0d080bf05860b1c36686d110ae1d84380804d0aaa07840d6828501a21424283840f081a175a099c1e3076a057442081cd0266215c09a887f08620bb445688c905820b0c4a0839d145e004a099c15d1082267c307821305820b144a081eb0675046e13387b11082073408d860f03420b1c37a8857194e01345fa411b8f62210426181a102361bd2010c841014a1ec442081cd0c1e30d45b280b503420ee437a80f90e3202bc653879f037e018c02082c700420cbc42b40b382ce06a400b8011039e0b7c059411b876a078c3c080af194e06b4221813303c102ce33f811b0f3a0da40e6879d0b221604059411b80460b9408d815d05da2324109802304ce07345b283691096208404c804d0aaa12fc0f08431035a20b40e9813a823719fc2bc85910b02099c0e680b31042362c229804d0aaa08340f0811b03b102ce0d08bb712621b5437a860f0e8a1c6465382c30e8609240df8099016612fa175c12f10950b9633f843b186216442c081cd09d210ec5db8b6507060b0c37483b90626334a124c2e505d5073e505801082e70834102805f00c60d2c1e54167802206a440e817302ce243c0118941057a11cc0478aab0d2611941f582090aee017c320810482cf282c40e41238142048c0b341a9802206a40c681cf073e1fa41e08248873f06343ea81cf01f600443eb80a4866b11fc343847106690d86324868708e225b21a3c3c106cd0b86214825a84e7192424641cf839e021c0e780c10529073e0e78017031a1fac00887970fae0da413942df89ce19fa139c28b03521f5c0b187db0cf610ec307867f0cb6196416182c50b2230c4374416381f2114c0b1862f0c8609f469b875882c7058c6498104839f004414a881d02e720241b4416382e6041208fc4930fa9045e20084ce821b10ac0e782e1023d018645786e8802f1d6c00b405b802214d40b14017802206a402d801700c210ac08b405b80b6004400b806105121ec41a380c1085606a413182de80b70d1c030801700220434011842b04e610ac138805b023d04361a38061002e0044215810d04e706a408b4171845e0d82086c27300b70a240d4894108561aac02d8081054205c431b83e3021909ce29a842b04e608bc131836190e210bc21985c5100509ce0d482de839f10ac4a0819303ea10e431b83dc823f02240c98308821b10ac4a086ab00b60a8414f827d02190186030848f039e018400b842b023e0b5c21985c5096a0ed423e411f81ba10bc2df836080c30fcc0e780170856063408f87e904e60d1c21983fb00c109ce00b811f04e61fa208fc01700220d1c2c2853501ba047c1b0c42b051e13921a3c2d7002d047e215811e85bf02240758308839f0fcc00881cf06ad0b761da83af085210da0e7c017085600440c68797141611443f486e3047e11dc16e843307d6073a16ec01704e710ac23b826d06822b3a11fc18108560b6c16c83e502fe072401f411f845e16fc2fe842f090503964a0841681af1b8c51e407585ae020200bc75b07be021c00b87b10f3a0f640084017802206a41ef839f002201d44208111014a008c11e801701ca134406b802903c5039642b8841014a008c43f811f047a039416e82df01160f941b040e5847a10cc21784c106c101d6008839f00ea08f4202407587be0e7c00881111416008c139807509a20d1c23b802901ca217a03ac02304ce0d242278475076a0edc0f184c3047e0e940fe84ad0c56190403a44758a4622b41b483130622208452c84350fde25541c1444f905a0da203ac075076a078c2618783190e3692212c5c5002508fe0f184c30c3505fe0bf823e802f099c00b87a8820b0af408280b101151016505802287e706a400843df87be09321f1c26d08710f7e008880907b30da408843b783c61dca1cfc18d073704c4008818d02220e1e3eb836998de02fc5f58bb7180a0ef2180cbb706010cd62d28ace81af0d1c22581c9075a0cd431d83b1084a1c2c26d80d712690d8600b8912869b11dc1a3846f0b25) (ReplayFast.packedGroup 6 0x192400880170012128402d807705121fa40ca80dd01e20384426843b020501de14483f701f9001600b8011000a148c4f380f2800b005c66f80170012065467f8017002204d403b853713ce001203bc077002d063600481d1002d05164118144829f279c090414381e2005c08b8009002e0fcc008814f026e19a40fd819500ba1e9c3d7805b031a10ec3d08143034e09420c6c011034e002400b8011026e053c1f9866903f601743d7805b032a03c40c684cd033b172c12888af079a316c10087d8831b002400b8011026e053c1f9866903f601743d7805b032a1e9c07881430f42040e1e6817b17f6040c2bd887704061b7c03f8034820700241e68017032a0fcc2fd810300e5053e00b8c51026f030407841038b92040a078c0fb01e204dc00b81dd103903c607d80f1108203c46a8801682072f6410140f181f600440d38011026e005c3f580f10a460012078c0f1026e0fcc3f58263002e002400880bb032a21fc07582e300a629ec081819d03e2215c29a83cd0fb208240b0857900e50506075816d02f216fc269808b03d2050410440f181f603c41f982e304221ec40c68797029e1ebc0f5826301d611940f882048423005c1f980eb001205d40c68195026e1fac43f82890d0a111c1608a2a81e303ec078420380120f3421d801106b60c7c1a2832307ad03c610887b1002e00240ca87a707e6004408187a10a6e10ec10180170cae00240088585079a1d5c0508b1702f603c42fd41038012040c00b4211831a05d41f98009002e065409b84e110fe0a24132844707ee119c470854b01f9080e3d783bb03d711cc0478c52839f114c223884c80cb03ac317862905a60d0a029c06500a506fe14482630d0a0b042698765050106a626988aa819f19c41b140cd819a033a004c011034e00220d0c0c1046900261cd81a10022002429a81a880a7302c02941a9802e1d6c00241a1839e00220a7c011002e14d42c2865707e613342e58c21029e2b2a0c7c3690021002609b87e90eb6005c0ee824d0fd600240c3c75b01db03b43d8417d818203aa0b3c46302c7109c2104159811607a414f41578bd2113414c822b08ad05260d187e8826f279c00b412181821ec208bc0c111a5040e047848a81e700143f5404d8daa1baa01cc3090546040c2e14021879203ca00bc04d01820134008803907e6008400b81170192016c0d3843f01921fa42c28d6d034203a4171822f0b7e17f409084fd026d0506089829e822f00e4026802107e6045c2f980eb01ba19d414782630282017c106820303e20eac2dd414187e6004400b802105c600e407c82630b0a14d46b685f301d619d4082827d0342050404581e9115208140328063072216ea0a0c121087e028409bc13702c2129209bc3a10281045e06e8117039a0a3a08bc7e90dc6037408b411981d606a413481eb0b7d032607583c90dc606a2026c18d009902c62fd84610849027e35582d7128207341e486e307e2129c21b86370161013601c8011009a027c064803907e600840088a0b059e1fa204fc039009a0084008809f01931e741b4409f85120e1a026c03907e6008400b8011013e01341e480c90f2e098c074c0eb05ae046418140c98fd216140ba87e901d6032416b816306061f6c11787fa819305d407586850cbe0b6423983e700be1a9204fc02107e603ac06480e90f2e098c4a082d701f20464239809f04fa1dd403180310536080a04fc2a30542027c0f88c5282330b5c0758232822f0b5c07583c9026e020431b8179020903a601c83f3004203ac144817508e6037c3f4894b05ae03e407482ff011e2b3c34781f10eb2018c10140e985ae03ac184822f04d217f408285c501cf18dc10540df82ea03ac1e486e305ae0c22064c3f300420044291853700b60a743d082890fb50136075804d0352098c3cb404d835205d40c740398022069c01c80c100420fcc0ab87eb04c600e40088841002e1ec40d080df0792226c02d804d0192215c21d83cd017e2fac36587610dfa1c5c073828101a20b040b386ab10ee1a140a488a681cf06fc27e8210809b055c00b889b00420a241f982630072013411240df8fd61ec4144815881930dcc652407592860342026c04d08a6046201cc011034e055c00b817d0f6201d401083c900b6226c01c80c9079a10fc06f8285050610f40d6821705821f640a880e714f6151c1ad82c71599037e1e6843f01be12fa064c7eb10ae0dcc12e81868073055c008817d0f62005c21f807500420f2402d889b10820b8c26688af00720684064843d022e1d74062c49b172101b606280df136900e6266843f115e068405e86cb0dba032408b82d501d201b401c411782c205440a040c98192037c16a407580420fcc0ab87eb04c605f43d88017087e03ac0d482b3076a0b7c44d8075029205b40bc82f10116045c20081c50c7210cc32684890a36372a03ac0eb00e90b7e1da87eb04c604da159c0eb0f622104159823301010b5621f81a1094a1d720c3c285035a29ec1da818708520ad2163c3b5075e061c21482f900260cf46e142c38bf212fa0bec01102ae00841f9835702d705d4075828902d61a120abc3f300420efc1cc85bd02ae03040fd41578c920fcc01083bf0c6a0e640088157034e0cd20abc289077e055c3a0817d05b10ace160899705b10a760f186e305dd09960758263092d)) (q (ReplayFast.packedGroup 6 0x1b407081290361011619180af00da04d4071807703f20bfc0d9802302521e840ca853b079a01143d3412980aa01b2022c4d5008903863ad80e3056e04d40d381b30a3e07e4057838b056e0d44190819501f6015409487970f421ebc1e68a1500fe331a00dc21f042e05ec00d879d06220c4c33a80771042012417a87d701c2005c14642f58a8200cc1ac421f842e0ed400d879d06220c4c09a80e300ee087c4108049107a14ec1ac80330fae0c8c30280ed04a20d9418742179aa2006a0bdc01b0f3a0c54189813501c622c441684d507ee35444a0864506d209f404380c1061e202416b8473011e0a44006883d13d2047200dc675003503de0bd8022803703dc05d82f500360a3407081a5010e06c60d1879681c301dc1da80e3026a0c8c1288c0f042e070c0eb831d063203841a48511075212b405b864481c30c8c1da80e301c20bbc0fe4017885601dc19181b1002d0bd607b8135043e044444282e1018218343cb42e181c60c8c23780ec835f04d4093c387008a0db207bc01b026a049c15d81a301ed049e09a821f01de034c3cd811f01820f2a069cc35027d02be451822714e9006e05d80e300ee034c0d182bb0f2e25341918251015e1dd400d81e305dd03f609a825b0812231411c8ddc81a704d410f80d301e6030430680f7824e0c8c3cb40f3826a038c047867f0af2036e0d382e10545034e17183b501c604d444280eb0bee250416b80f905c20e0c239892b07a102ee05d89e714ca207205dc06d13ce02ec06d80d30646094a069c13508de01dc0c0845101c606bc10b81d1054615a40d187eb0512076400d80f703be1e7c069887081b702ec071846f0d56033c58082a3074d033e07180ed026a08e408e81a7019e1e7c11c827d01f902ee0ca887f088e135406d885708760c3407981a30fd60a2405d40f3832a21fc22383f705661354079885708760bd4186c89b03120f3422383f7026a102455b816685eb038c09a802705ea06141dd83291a910bbe19180e3026a0c3410b856903ae16ba12ac95b0b1a0522078c93b06f21fa2076c135042e0b9415140bb84e204d4071802704a2085c0ef81e704aa070c023871f063101b603680bb0f6203b4060889b0f6204d403b81110092215c0c480e3032a0f3443f84d501e21fac191830d008a085a076c0bb01c6009c19d8135042e03b40e883f901c604d40ca887f09aa0bbc37740bb80da04d44ad85790b1a06bc0d1834480db040c4f387b1113603043d880770092215c1e587eb142a04440ca80bb131e21fc19e8a9b07ee13540368a86879f19cc1b4437992760de21e5c13506da0c8c1dbc2e50757023c151402f88ce00ba1d3c1dd04b500165de800486bf128c002421986be00120f2c2190009002600481e48447002411142f585ea001208ec11d0009087610e800480fb01f4002401f803e0012093c12700090ca61948004801f003c0024045808a00121d2c85300090e7e3a68004873b25140024227844e0012107c20f00090e6e58880048733273c002439598ba001215bc2b700090e2e3bf80048713166400241f783ee0012155c2ab00090e1e25e80048707326400243818fea001214bc29700090dfe414800486fb0e24002437b9a2200121b9c7f100090db63298004843f087c002436b86f600121b4cafd00090d9e491800486c72a4c002435b924200121abc9df00090d463e38004869f002422e427784ee00121a3c41f00090d1653880048687284c002433b920e001219cc0090d8d0cde3958004835f06bc002433592720012199c96b00090cbe67c8004865b162400243278b6600120fcc1f900090c8e1ca800481c7038c002430d8a860012184c3a700090c162f88004804f009c002426b84d6001217fc77d00090be65f1800485e3235c00242ef94720012165c2cb00090b96436800485bf1af400242d5906e0012169cc7500090b3e62f8004858f209c00242b399660012152c8cf00090a8e4f7800485430e2c002429d92d2001214dc86500090a6649280048507002436c42698e1a001212eca5d0009096e4ae800484a325ec002424d8b36001211cc5a3000908ce2d08004842f13dc00242118a9e00120d5c0090355080e004859683f7002419341dd8b3e00120ebc3330009074619c8004836713cc00241a789f200120cec4f50009063e26c8004831b135c00241858b5600120bdc5510009055e2d38004828b191c0024143865a001209bc553000904d63258004821b0014071864b09f2041c4f741038f22001207ec00501c63264325832904b628e418e81d70c8903ce00280e30f8e0d442358156802f0014071864b002d03c6002824101c6215c1438033131e17140c281d481c300141da80e3004e0bd40f18783095501de28e800480e71f9c54d405b836608e46bc401789ee0ccc152401185ae0432004c4e3000b016c00288090626005c00881370f3a069c3eb80091aa62e4c2d6883c8013016c00281370f3a202400b8009032a20b44f388410c9201da02dc34f002d0016002805b103a192400483f3028a005a02dc18f01e1001600881a7028600143248009002e004407883f3032a016c2668523104606743f4405b802e00240ca83f30286001432480dd002203c4250805b0fd203843f083f7088e13540c681670fb60cf421d83cd02f601fc1ad8bfb00e6335c43b40e18286) (ReplayFast.packedGroup 6 0xa4a05cc395028600340a282b7003f0b1c00f80c28097012c059c75b0019012e006804b077e02cc05bc2af06e502ce02a800c81630f1c12085fe813b0e7c0114095828a01de35b805b82ae336a025c05b0096089c03b800907aa062a03bc19510f901ae004847f08e2131202dc143001a084402d404b8286003409b805b009601541bb404b873204dc0a1844508e211fc42f804a80b705140ab847f05f211c4035400d80b601dc00683350fd6068c1ca846f08aa083c04a8383013902be0608796813b0c741bd400d80ee089c43f805b001a10c400483350fd622cc634812b096a13f442081a31a3602441dc807f113502460a1809080ef016c1ca81430cfe15e412d405b801a04840068077028603043ce879700b618343d78091842209a203bc137028619fc2bc819c801b003408840398326008409c80390c0e190431781b2801b01dc0064021832600841e480e7007101de04883350fd6068c03b409180ee068c03d89e90fd101ee10881350286114c1678333118a189c1be40778286114c1ca862708e6023c07e403982720f2416b894105fa00e200ac193002901ce09586f2805b0024298819b036e024c4598c69193a13f41d086cd005a05845f981d480d718cc029405b8346016633f867b0fae1e5c05e81da801b002400680590f621fac0db8a5f044e21fa02cc00d00b2089c03581b080b300340a1813500b2023c135405981d601644f382d708e6023c0f5868f023a0e4202cc0eb044e279c239808f00b204741d78391063a016c31b848080b704d402982ac80b300245198b71159d014e31c8641031a3692006c00d0c660d0a006c05300b601643d8843f044e003453d829d0ada08a202cc00900b6014c4f382270326250407284a902760b5c02c87ad053d01ae67482ba80b7079402989e7079201ca029c137026a0a641c082e50c6618e4320808f1b49011e3ed8bff0fd100fe029820c806b1ad40fb402785121ae4138839d14da1e14035401b8d72035a00bc6b9035200fc45540038626000c18881ab19a21b84389401582f205b42698158801b0ddc67982bb01b10026004875b002e006c1da8027002a0024334813500ee016c1a480ef008e01ec23f8091001a00d46d2409181c608cc083407b88e20022023c0270036002403b805b01de005c1a483b5002a038c1918251060a070c18e803506ad005e00b800901c6006c03b805b088e0fdc15981350cd224bc013801501de00d633a827b04fa20644d48770803700243ad801b004e0024023818b00ee069401a8415196a03ea023c0150012009c00b8335064600d4236830901f603bc238837504ee26a41a3401b80360022013c009002a009c1da804700df0efc3348135055e0b5c10588b508e232440d18ace808f005c0048045877e25ca013c0090eb6006c013818b03460052013c009002e25cc34083868037005c071844709aa0fdc03d82b30035005600482b706a2009c02d8015016611fc3ad88d510f611c407d815d0fb2266a013c015004d00d602e835e804f00241bf847f0eb611b423883bb06e90056004847f08e20adc334875b0c6a07dc01980e30706005c194831d003600540ca876e802b24dc34780150b7e134c17982f703e208240af809c8037005c071844709aa1e1c0b140098012011c00d8027006a01140d280ef00de068c3eb8196808b038c00b83b508a201ec09a842b05ae0b74151847706cd0026023801b00120114037c027006a094a022c02701de068c01a811f0fae1ef201ac941076a0c8c1778034804f25041da8017026a038c0f1802703fa0ad401a804507f20f3c03d81c708a6106c009403581c607f400b8135066a09443c0806f06910026023801b006a08ec1da82531136062409a800908760f340934035808e006c1da894105ae0a44039807701e205240d1803480e727a401140478036011c039801708a20ed4071807b012202560ee8239160101ce023801b0206226c42083b5128201cc3f5807710ae02bc40e84c90c1e025459d40af8206226c03b8857079a1aac0c483b5026a038c05780cf16020a8c0ee81a6815f250435582d70f4a04d41b2838f070615e405840478036011c4e0809181c6005c1da845100f604d406d407b826a0fe41b283cf05660e3a023c01b00ee011c08180ef076a01cc08f80f101e632d401ac7d7006a1f6a039c13501c60c8c128836d0c0a03b41b28318808f01dc09a80e312820b5c35587a5008e27041a4838300df36244974047808e250416b86ab0f4a27041da813501c60e0c0868365071d01b60478ace806b0f3400b80dd176e2e7c13c86d5069e1b743af831f006a01bc0488b34808f0ed400b813501c60a24191825104c603b40f381df07f20ec402381c50386191416c808b11de0e3c05c80b70846051a022c0e3004e0cea01fc07b0d720f9413a803e8037354c05d40178036005c420804500d9005e022801700db1d6c057805500da1e5c0d1803306621e6a036c3b5026a01b402d87a10f5e0f3429d812680db038c1918251064e0d8c19b877480b70f041af4033877e07da00bc04500361ec4043881d0066016c0d180170fd5016e00d87b1010e20740be842b05c20a3c16b81828067006c3d88045015e01dc42b8087103a0ed411d889b03120f340d787eb131e00cc58f805b00e6032c52f843d15150116036875b008a))) (q (q (ReplayFast.packedGroup 6 0x1e141ff830b03be01e418c813507ee15c40c8400b80121fa437180050d720034014800b009223943cb80f705560e7409a8563074a127c629400b8012004c00287e90eb600642978cdf00121b8c0c286b901ee0b7c1658615073a0c841e183e506ba00ac0f0834b0456072c103800b00cd0066006811a80271fa40028089002603ac00d401580f204d41d240138d7203dc132804e800b001400a800d002600cc00c89f7001200cc29483cd04420efc171804d055e19a40a2847104ee06e200cc0150026011400c4021829a0ee200cc01500260efc02a80b68027002400285f3002a0034171801301ba0064012802108761e2c02880470082010c01d404780121e2c29485f30c1a09e45cf8bb70cf6011c03f861f09360182028c009096a1fac2e6804c8083010400483cd134e0b8c026c04d0011010607582d712821e942398031072601b2010c0090a520034171885710421f6c0d1860d012631a445985cd02561bcc0468daf020a01942bc8641036500660068021005a00240b58021087600343c581cd01ba00ec16b81750512064c00c830280770024294858d04f22e7c5db83970daa01c436e873103f60b32016c00908761e2c1e68529044a09e45cf8bb70cf601fc25f861f029a1ba45f68b988043003442b89e904c619fc16b86ab0af200ec34240138012001400a800d05c629d43c58013051e00841e6805101820104016405180121e5c4d3804d836e31a4459878d00e500b6004800d0f16004c01082d700120f3400685290f161c1401687e1075a2504074822f0b7e17fc2098424804300343d0802d0fb5004e004800d0a521e2c1718021002607cc1e6822100821ec42c68279173e2edc1cb8123018a1ba2020c009001a14a43c583cd04420b8c25f800902a20584379886280430024294878b044a046c13c867b173e2edc03f87d90c3e0534030401384c603ac0108013009a0834020805f05b1013611c81ea80832504020401380120f340758263039a14a42f9800d05c6004c16c808d02f2017c106857903ba180410a8bff07ce1ff40568151025a2372009c009079a073429482e3128201042bc87fb014217ec2e28bff0912126c00987fd0c6e0234082404181d61e94131820d0216017c0318219063201940d3402185ae03ac131800d128200840ee82390073023c4cd40218f4a083408580630ea900160028015006605240028015077e051402d4005800a0054010804d0072010412980bf03461f5c4a6404d80120b8c3f4883d012631a4459819b017e04ac10d87ca8083005400283c900720614371801505ae1aac49f84a680730f24006828901ee09c4020880707f623ba010c04d029201341e480210272064c028860b0071013600480dd001a0b8c06f80230fd221540788c69012606dc21d88b3043604ac118891b0de5010600483c9001a0a2407b82710616201c1f58078800b001402081210097030405f879d129901060028149000a0054020813b04a501060d1813b00b100160068015008222141e486e3000a027c0574005830a04d407b82cb070218540d983e907f6001446c4041801a29d400a80410fd220f401687ae8083032414780f7009d00ee10281e911dd00be0c781b2802b002400a802f0076003402085f3004a00242e5800d0a56357403480090b9614ac049804b0fb5010600a802f00760514020807702910106004800d028a07dc35b887b004a0b9201dc289039a0034020804d01f6002429485cb01ba065405f8d5d0096067c0e7884d0d96097c36e86eb00760f4c123805702b6026a026c009056e03ec31a847f04c60d6c14d820500ce0d2c1b54041801a008c07b86b702ae0102025c0090b9615341e68b9d0bfe08842c7857f048e01343f1404184e211fc053800e805f002400a8041001a152453a802f012a0094442878b00d2012c05740698012172c0a282e500d5010600a802f0012010429485cb001a01a408d83cd1ab22e72034c0090a52172c0e6800d05c611fc131847100d20f343ec85ff070a0802034c48513350106157809c805f03ec00ac015005e002406e89e710821fac0ca803f836e02a2018cacf023a02ac3ac402f802a053c004800d14ea354c01788570f6212d43f5819b0ba622cc63481b707421a346898532805f0a3c0c98d53007e00bc12c86e30492119c18b402f801a29d4018802e807f0aec0d84031830a0024006854902820c0c16084d311660dc414089d3011a256c3ed85d30ba2140c4d88ab0802b00c401f8015004603dc0208271051200344f380d9088e1b1404281df065a022c0ec80a704560bec30d4041802a0024144802301ee09c4006802913ce03641fb844702ce1b1431b863103be0d2c4dc4031802a02042f98467032609940ba8289092e0c1c438826f014a04f4020803108e601a2040c0150326008c13880f702ea0a24201806f85820a040d681de802b01bc00a803f801200344f38224802b00242f98467001a02c40758263002a215c5ce8579007d005600480eb18420b0400a80808163002429485cb184a0a1c42b81ff173900561248015022622a2037c14f18a2354c01180f7009e04d415d83a501fd013e0048271001a03ac0c282df041a0744102805f0696013c0f0400d801a02ca025c0090b9602c2006c04b01720034019814308a60cd4313806e8173012c19a80b9044e) (ReplayFast.packedGroup 6 0xce0038bc9176e1fa403d80f7004e00cc6cc803b0071010639886df03f6008c668403b80120cfc2978b6511d61ef41888d5d12aa31ea01cc82d010500ce41087bc804f0024003807b004d00be012802f02ba232417684bf0132084c17584b8805f00944f3802300121fa40158135005e00cc297833f006a1f5c682803d0de900d6004833f0a5e061407b826705be0c840d9835509960f0c69a844880671fa404881350fb60b7c0eb83a5007100be3f48185026a20b43f080f705be183c01781d103660b043b78639057a042a015c009000e02440148185026a0eb41fb844705660ffc047840906320a8c1f583af03dd009600289e70fd220243ea80f7004a00340048005000e1f5419a880d101200ac409833f1a0a2532015c009000a001c3ea8335004f00a41d683f7088e0acc1ff808f04320cea012c007000a002419a880d0a5e03dc4048135030a0b7c1c082e5005e07440d98aab0ee2190422c867b0cfe196441f8283134220144d8402381ba001a00ac3ad11c5004e0e88b4507050046004867b0c3e19642248155036a31ea007c7ef0cf5001e009800700960052006c0bf1299001e0c38013001a008c003802502ba00444d187971356001400780ef01ee0f040ab847f199e0fac1cc816e804b008c07d800680470034009801502ba2bdc3ce89e904461e8411388a30cf62edc17684bf0cfe19641218114802b004c00881b1000a004400989e901de04d41d281ea802700940c38013001a00443ce814b000a0024008879d0026009400780ef043a08f400a87a1069a14bc3d3833f00461e5c33d8d1b15ba26c433f4025801a00941988006804b00340098af70f3a088c3d08143004a32d433f80af0af204dc0ce4025800a004c0068af70f3a088c3d080ef05aa1e5c13082270f4d004e07d800700260442011c2df14420b2a003c0070f61004e006801300221e7413c8bb7173e008c3cb824b0e89008e13c879d173e01c438886f9039a000600081aa8027001407780110f3a004c3cb801d8336006e1d98008802704d416f83a507550046043800d800a1e6c0608111000a1e6c0608005052a00143cd8013001a0042009c0050026006c07d85f309920014004880d0f3610fc00985290be62024007828d0e0a0aa44a082bd075a0074192841d08260bc412b8172803b0af407c8941047204cc063401b800a050c09b819d011e0bc2009c0050026006c3cd400b800a002c40d401b800a206c006800b1039004e0028495000a0a540028135103603dc1db82de802303ec003400f800a234c4f38007022e03ea006c00510120aea005c0050cd217cc1a3805d06c1001e0cc800580120014003800d0052004c00584d1085600343ad800910ae12d43f5887f0b8a06dc008400b800a001c005801305ae0a2400785f3030210ac0068985061621c421784510745003e004842b001a00a447b800f0262005e00481b701261714008801b03920eb4225831b0841004e00480050016001c00680170be6004c01289e9026a114423782e501da00661518b448027006416b8009051214a400940198512060421582630561005e007801703461fa416b8009001a15240d187d70fb610ac01484d108ee11bc3f08acf067e10d412683eb075e10cc0088437033e12240de825d0832332406640178012005c16d85bf058222cc3f48451047d005e006842b002e00240db80930b8a10cc13681c9085e0a5c00c8855002221f200cc91307ca0f6c0458019002228cc0c683af00390066259899b031a007200bc00f08561fa42378477159e0fac1a08432801f060421582890046003c4f04013830210ac0b8830a8023002414081550582188c570843280170014005823501820042005c009001614a40068005000e00a40088279173e134408d80c10f3a1e9c19f803d06010046003800500220a3c0bb400b800a001c00981cd051e068c215811900162212009c0130f2e0014003828f018205da009c7e904e20014003842b01ee0e7400980c1026a0e942378c52802b002401484d111c9003e215800d001d004e0fa87e8801f0b641f28169001d001e0048005000e00644f383d5034600d444d86e30d72060400488b30d562872005c6e309c9001e0048005001a002c00c80170b9614a400980070fb610d400a4007802e0034003843511ed001e0048529001a001c00485cb10ae005619f8c41002a2e3a009c0050016006400b8c250025005e3f4875b13ce1fac07b8271051201bc5364013830200d40098033001214a42e5800d0cae009c3ed8435067e296c620801584fe142a009c7e90302102c22880168017001400585f3002a060400987e100560954003887e8027004c612875b0fd60a2422583f7056604d40c088e108de102441282a30eb603540c681c10f3d004e0c08035002600ce3f5802b8d5606fa009c02b0fae004a015c181004d004e00486570b960dc45658bb7173e09e400940278012308416086ab0d09006e3ad887e802b002c0028015022230940d04015802a001401a814e8017001400580190fd21d6c0888cdf01ee009a00cc015000a1d6c0a74015800a0442009c12f0931002e00480050fd21ae40c286e30016060400987e101ee0a2430a80150615004e0c087e90d721d6c22580130fd6195c35581a9057205fa009c0090dc60614006802901ee0b7c15582890c2a)) (q (ReplayFast.packedGroup 5 0x72000c001004a00540ae89ab0042005401280010062007c3ed843b0fae00aa00fc007056e04d40a18395003d00c60048007000a009400a800102ba0bb41178021066a00a4018842d086210ec410884d14ca0eb424283fd08fe266a018c00700120cd43c5802b8046002405f815d0a520bb412782e904262d9419c8479037600f4380828501a2104425c4021800e0024012800100221fac19a8224802b00940008033002a0024002843b017e14a41e682211012067c36687d900fe008200ac007001200143ea83350052004440e866900660f3421d85f3068e09cc46a846d096e0e6c2448321080e00541534025800a000409a80ef004a002c0ae802b0cd2055c02e847108fe1a1c01887d7159e06342af832f0fb60bb4174843b048612fc1c683c50b8a0fac2a6885c8063001c0ae833501ee05bc30e843b133632fc1f5402b80020094005801110820b444cf400b800a0044005881c804b0014077813510460024003800501de02440148011054204d43f5885701ee0aac16f843b0366075c029803510fe111c1fe400181f600240038025005600041228529002221043f5833505da215c0a9816508760f344f685ff0442163c2bf880f0772010415f8650800300ac0128023016a042437c8711000100ae00280ef002204d407d87eb01ee0b4c53d4025800a004407d881c8023002400885290cea0094013802b005b06dc0e9402b8012008c5768153016a2edc13c8b9f049601c437486df0b9a06d459d8036804f001424940258012004401284310876009c0198821020204fa012c01113d20044012802b02ba19fc161899e80570024015800702860cd422988c5011e07b423982bd006100ae3c580d2804f001c11383350fc1009600280070cea1f540198335005a00140118809173e09e45db86510df61c540004011800a0044216802501de10c400d837b044e084403e401b8012008c21d8431104200fa008c0250346001400480250a6203bc0488027007200440ae867b05d235fc33f84b90656187c32c845f025e2b5410140118012009401c853100360cfc4df89e7001219ec008862109221dda00dc00500460094077819b13ce00ac416801a807300140778091004e20840cd88750046208400d4027800a0024298880907de20344f3867b1a3619fc5db8add0ea20f144d8832b096e0cfc1644025804a1fa4218843b0066009c3ed82270fc1009e0048007000a10ec218842d0cea04d407b83350052208442683f714ca10241d6802703ae0ff40874033800a001c3ea8335101900be002843b10190096012802f006627cc4cf4033804a00bc4f38bb7179200cc3eb8d990dc9) (q (ReplayFast.packedGroup 4 0x49400388411a361d241dc85cd134e1e3c48083531aed001e004853100020444016860c800b001400380090006000400680ef043a00a4088800b108223dc40a823d002d002e0038005000203bc07a8003026a11bc22889e7034619ec32a82a508120a8c0c683eb012d000e000875b001a003c00187eb0fae052c0054003800e0024011833500520034007852900020404001884110ae299430784d1058a21fc21a833f007a341436586f51aea11a2001c0070012008c006800f0a520cd401480010222279c4f4814b09a2208441684350005003e00887eb000a0024006800101de08743ed87d70052299430784d1001e1f82006c0010eb60014000800d101220741b7800501de0014000821d001a073414580f50012001c0e6800108a231a400980a2801b0034000875a801b0014005881d00661f544048011173e09e45db83bd0dfe1c440048023001a06ac05f81bb00e9004600280ef01ee001c000813508de11441d280190675002e08880018002068c00a800b000232d40048005002a002c0008809004e007c017880d079a269c3ec807f029a08b2005c00103460014004800b01de0004298801101220a8400a815d05da0ba411b801b003a01741c484b9071a04bc2e28d5d105d00760ae801110822d9441740158046000400880fb1082) (ReplayFast.packedGroup 0 0x21d6c00480030a6200340008005049604446ba82ed05ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469963 : (runProg 6 (evenMask 217) (s2469963,get4 s2469963 0) p2469963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h3 h26 h27 h28 h30 h58 h60 h64 h90 h93 h106 h110 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2469963 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4012,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1112,(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z327 71),Z4146,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u110 (R u106 Z2373 106) 110),(R u110 Z3198 110)⟩,⟨(R (R Z625 u5 5) u29 29),Z1652,Z2606,Z3427⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z2758,Z3916⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4079,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u71 Z1165 71),Z2217,(R u57 Z2924 57)⟩,⟨(R u71 Z364 71),(R u93 Z1495 93),Z2411,Z3260⟩,⟨Z705,Z1712,Z2648,Z3550⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1932 101),Z2784,Z3948⟩⟩,⟨⟨⟨Z181,Z4099,Z181,Z181⟩,Z1195,(R u60 Z2243 60),(R u121 Z2943 121)⟩,⟨(R u26 (R u10 Z452 10) 26),Z1553,(R u110 Z2463 110),(R Z3313 u124 124)⟩,⟨(R u71 Z748 71),(R Z1787 u3 3),(R u60 Z2667 60),Z3666⟩,⟨Z944,(R u101 (R u71 Z2000 71) 101),Z2804,Z3969⟩⟩,⟨⟨⟨Z289,Z4119,Z289,Z289⟩,Z1217,(R u110 (R u101 Z2304 101) 110),(R Z3129 u29 29)⟩,⟨(R u10 Z548 10),(R Z1604 u91 91),Z2537,Z3357⟩,⟨Z776,Z1852,(R u37 Z2703 37),Z3821⟩,⟨(R Z1019 u82 82),Z2055,Z2839,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1126,(R u106 (R Z2167 u74 74) 106),Z2890⟩,⟨⟨(R u71 Z332 71),Z4151,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1437,Z2382,Z3211⟩,⟨(R u93 Z637 93),Z1656,(R (R Z2618 u59 59) u179 179),Z3446⟩,⟨Z811,(R u101 Z1892 101),Z2766,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2221,(R u121 Z2931 121)⟩,⟨(R u71 Z368 71),(R u93 Z1499 93),Z2420,Z3292⟩,⟨(R u7 Z716 7),(R u106 Z1749 106),(R u60 Z2652 60),Z3611⟩,⟨(R u26 (R u18 Z882 18) 26),(R u101 Z1938 101),Z2791,Z3953⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1199,Z2254,(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u27 Z499 27),Z1562,Z2486,Z3318⟩,⟨Z758,Z1813,Z2679,Z3691⟩,⟨(R Z968 u91 91),Z2026,Z2808,Z3974⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R u101 Z2313 101),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u18 Z2560 18),Z3382⟩,⟨Z780,Z1865,(R u101 Z2729 101),Z3854⟩,⟨(R u93 Z1051 93),Z2059,Z2850,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2188,Z2904⟩,⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1474 93),Z2389,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u37 (R u1 Z1666 1) 37),Z2639,Z3491⟩,⟨(R u65 Z851 65),(R u101 Z1899 101),Z2770,Z3936⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,Z1183,(R u60 Z2229 60),(R u121 Z2935 121)⟩,⟨(R u10 (R u1 Z389 1) 10),(R u93 Z1534 93),Z2432,Z3299⟩,⟨(R Z728 u143 143),Z1754,(R u60 Z2656 60),Z3635⟩,⟨Z921,Z1958,Z2795,Z3958⟩⟩,⟨⟨⟨Z190,Z4108,Z190,Z190⟩,Z1203,(R u106 Z2262 106),(R u121 Z3039 121)⟩,⟨(R Z515 u3 3),(R Z1577 u29 29),(R u57 Z2503 57),Z3323⟩,⟨Z765,Z1819,Z2686,Z3753⟩,⟨(R u18 Z973 18),Z2030,Z2817,Z3979⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4129,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1226,(R u110 (R u106 Z2361 106) 110),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z592,Z1638,Z2588,Z3388⟩,⟨Z794,Z1869,(R u101 Z2740 101),Z3871⟩,⟨(R u93 Z1058 93),(R u57 Z2076 57),Z2858,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),(R (R Z2195 u59 59) u171 171),Z2909⟩,⟨⟨(R u7 Z344 7),Z4161,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1489 93),Z2404,Z3251⟩,⟨(R u110 Z688 110),(R u101 (R u65 Z1692 65) 101),Z2644,Z3501⟩,⟨(R u18 Z865 18),(R u37 Z1906 37),Z2778,Z3941⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4093,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1189,(R u60 Z2233 60),(R u121 Z2939 121)⟩,⟨(R u65 Z430 65),Z1541,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3306⟩,⟨(R u71 Z740 71),(R u106 Z1758 106),(R u60 Z2662 60),Z3651⟩,⟨(R u27 Z928 27),(R u37 (R u7 Z1974 7) 37),Z2799,Z3965⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4113,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1210,Z2276,(R u57 Z3110 57)⟩,⟨(R Z540 u91 91),Z1588,(R u121 Z2523 121),Z3328⟩,⟨Z772,(R Z1842 u164 164),(R Z2697 u124 124),Z3811⟩,⟨Z1004,Z2049,Z2832,Z3986⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4141,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1233,(R u110 (R u106 Z2367 106) 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z596 u74 74),Z1644,(R Z2592 u82 82),Z3415⟩,⟨Z798,(R u37 Z1879 37),Z2753,Z3902⟩,⟨(R Z1072 u69 69),(R u121 (R u106 Z2096 106) 121),Z2875,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4013,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1123 u82 82),(R u110 (R u106 Z2144 106) 110),Z2886⟩,⟨⟨(R u71 Z328 71),Z4147,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R u110 (R u106 Z2374 106) 110),(R u110 Z3200 110)⟩,⟨(R u93 Z628 93),Z1653,Z2613,Z3430⟩,⟨Z804,(R u101 Z1889 101),Z2762,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2218,(R u57 Z2926 57)⟩,⟨(R u71 Z365 71),(R u93 Z1496 93),Z2414,Z3261⟩,⟨(R u7 Z710 7),Z1724,(R u60 Z2649 60),Z3551⟩,⟨(R u26 (R u18 Z875 18) 26),(R u110 (R u101 Z1933 101) 110),Z2786,Z3949⟩⟩,⟨⟨⟨Z182,Z4100,Z182,Z182⟩,Z1196,(R u106 Z2250 106),(R u121 Z2944 121)⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),(R u27 Z1558 27),Z2471,(R Z3315 u124 124)⟩,⟨(R u71 Z749 71),(R Z1788 u3 3),Z2674,Z3668⟩,⟨Z947,Z2011,Z2805,Z3970⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,Z1219,(R u110 (R u101 Z2307 101) 110),(R u121 Z3132 121)⟩,⟨(R u10 Z550 10),Z1606,Z2541,Z3359⟩,⟨Z777,Z1856,(R u37 Z2708 37),Z3823⟩,⟨(R Z1020 u82 82),Z2056,Z2841,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1127 u82 82),Z2170,Z2892⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4152,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1442 u90 90) u91 91) u124 124),Z2383,Z3226⟩,⟨(R u93 Z644 93),Z1657,(R (R Z2619 u59 59) u179 179),Z3469⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 Z1895 101),Z2767,Z3928⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u71 Z1174 71),Z2222,(R u121 Z2932 121)⟩,⟨(R u71 Z370 71),(R u93 Z1528 93),Z2424,Z3293⟩,⟨(R u7 Z722 7),Z1750,Z2653,Z3613⟩,⟨(R u18 (R Z887 u2 2) 18),(R u110 (R u101 Z1939 101) 110),Z2792,Z3954⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,Z1200,Z2256,(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u27 Z503 27),Z1563,Z2488,Z3319⟩,⟨Z761,Z1814,Z2680,Z3696⟩,⟨(R Z969 u91 91),Z2027,Z2811,Z3975⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1223,(R u101 Z2316 101),(R u121 Z3142 121)⟩,⟨Z579,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3384⟩,⟨Z785,Z1866,(R u101 Z2732 101),Z3866⟩,⟨Z1053,Z2060,Z2855,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R (R Z2191 u59 59) u171 171),Z2906⟩,⟨⟨(R u7 Z341 7),Z4157,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u93 Z1475 93),Z2392,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z680,(R u37 (R u1 Z1672 1) 37),Z2641,Z3495⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),Z2771,Z3938⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,Z1184,Z2230,(R u121 Z2936 121)⟩,⟨(R u10 (R u1 Z396 1) 10),(R u93 Z1535 93),Z2434,Z3300⟩,⟨(R u71 Z733 71),(R u106 Z1755 106),Z2657,Z3641⟩,⟨(R u27 Z922 27),(R u37 (R u7 Z1962 7) 37),Z2796,Z3959⟩⟩,⟨⟨⟨Z192,Z4109,Z192,Z192⟩,Z1205,(R u106 Z2264 106),(R (R Z3050 u91 91) u124 124)⟩,⟨Z520,(R u93 Z1581 93),Z2511,Z3324⟩,⟨Z768,Z1825,Z2689,Z3754⟩,⟨(R u18 Z982 18),Z2031,Z2824,Z3980⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4130,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1227,(R u110 (R u106 Z2362 106) 110),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z593 u74 74),Z1639,(R Z2589 u82 82),Z3390⟩,⟨Z795,Z1870,(R u101 Z2742 101),Z3896⟩,⟨(R u93 Z1060 93),(R u57 Z2080 57),Z2859,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4075,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1149 7),Z2201,Z2910⟩,⟨⟨(R Z360 u136 136),Z4163,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u93 Z1490 93),Z2406,Z3257⟩,⟨(R u110 Z693 110),(R u101 (R u65 Z1698 65) 101),Z2645,Z3505⟩,⟨(R u26 (R u18 Z866 18) 26),(R u37 Z1908 37),Z2780,Z3945⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4094,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1191,(R u60 Z2240 60),(R u121 Z2940 121)⟩,⟨(R Z436 u74 74),Z1542,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3310⟩,⟨(R u71 Z742 71),Z1761,(R u60 Z2664 60),Z3661⟩,⟨(R u27 Z932 27),(R u101 (R u71 Z1988 71) 101),Z2800,Z3966⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1212,(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨(R Z545 u91 91),Z1589,(R u121 Z2525 121),Z3351⟩,⟨Z773,(R Z1843 u164 164),(R Z2698 u124 124),Z3813⟩,⟨Z1015,Z2051,Z2833,Z3987⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u93 Z1279 93) 121),(R u110 (R u106 Z2368 106) 110),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z597,Z1648,(R Z2593 u82 82),Z3420⟩,⟨Z800,(R u37 Z1880 37),Z2754,Z3910⟩,⟨Z1076,(R u121 (R u106 Z2100 106) 121),(R (R Z2880 u64 64) u184 184),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4015,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1124 u82 82),(R u110 (R u106 Z2148 106) 110),Z2887⟩,⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R u110 Z2375 110),(R u110 Z3204 110)⟩,⟨(R u93 Z631 93),Z1654,(R (R Z2615 u59 59) u179 179),Z3443⟩,⟨Z806,(R u101 Z1890 101),Z2764,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4081,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2219,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z366 71),(R u93 Z1497 93),Z2415,Z3262⟩,⟨(R u7 Z713 7),(R (R Z1734 u2 2) u42 42),Z2650,Z3609⟩,⟨(R u18 Z877 18),(R u101 Z1934 101),Z2788,Z3950⟩⟩,⟨⟨⟨Z183,Z4101,Z183,Z183⟩,Z1197,(R u106 Z2251 106),(R u121 Z2945 121)⟩,⟨Z493,(R u27 Z1559 27),(R u110 Z2473 110),(R Z3316 u124 124)⟩,⟨(R u71 Z751 71),(R Z1791 u3 3),Z2676,Z3670⟩,⟨Z950,Z2022,Z2806,Z3972⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,Z1220,(R u110 (R u101 Z2310 101) 110),(R u121 Z3136 121)⟩,⟨Z553,Z1614,(R u18 Z2548 18),Z3372⟩,⟨Z778,Z1859,(R u37 Z2712 37),Z3824⟩,⟨Z1021,Z2057,Z2843,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1128 u82 82),Z2183,Z2893⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,(R (R (R Z1443 u90 90) u91 91) u124 124),Z2385,Z3231⟩,⟨(R Z647 u69 69),Z1658,(R (R Z2620 u59 59) u179 179),Z3488⟩,⟨(R u18 (R u1 Z821 1) 18),(R u101 Z1896 101),Z2768,Z3930⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,(R u71 Z1175 71),Z2223,(R u121 Z2933 121)⟩,⟨Z386,(R u93 Z1529 93),Z2427,Z3294⟩,⟨(R u7 Z723 7),(R u106 Z1752 106),Z2654,Z3632⟩,⟨Z917,(R u110 (R u101 Z1940 101) 110),Z2793,Z3955⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,Z1201,Z2258,(R u121 Z3036 121)⟩,⟨(R u27 Z509 27),(R u27 Z1571 27),(R u57 Z2490 57),Z3321⟩,⟨Z762,Z1817,Z2683,Z3703⟩,⟨Z970,Z2028,Z2813,Z3976⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4125,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1224,(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨Z580,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2573,Z3385⟩,⟨Z787,Z1867,(R u101 Z2734 101),Z3867⟩,⟨(R u93 Z1054 93),Z2061,Z2856,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R (R Z2193 u59 59) u171 171),Z2907⟩,⟨⟨(R u7 Z342 7),Z4158,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u93 Z1479 93),Z2394,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z682 110),(R u37 (R u1 Z1677 1) 37),Z2642,Z3496⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),Z2773,Z3939⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4091,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1186,(R u60 Z2231 60),(R u121 Z2937 121)⟩,⟨(R u65 Z424 65),(R u93 Z1536 93),Z2435,Z3304⟩,⟨(R u71 Z736 71),(R u106 Z1756 106),(R u60 Z2658 60),Z3644⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z2797,Z3960⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,Z1206,Z2267,Z3105⟩,⟨Z523,(R u93 Z1582 93),(R u121 Z2516 121),Z3325⟩,⟨Z770,(R Z1839 u164 164),Z2692,Z3756⟩,⟨(R (R Z995 u28 28) u148 148),Z2033,Z2829,Z3984⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4131,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1228,(R u110 Z2365 110),Z3158⟩,⟨(R Z594 u74 74),Z1641,(R Z2590 u82 82),Z3412⟩,⟨Z796,(R u37 Z1873 37),(R u101 Z2745 101),Z3898⟩,⟨(R u93 Z1064 93),(R Z2086 u42 42),Z2862,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),Z2203,Z2911⟩,⟨⟨(R u71 Z361 71),Z4164,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u93 Z1493 93),Z2408,Z3258⟩,⟨(R u110 Z694 110),(R u101 (R u65 Z1703 65) 101),Z2646,Z3506⟩,⟨(R u18 Z868 18),(R u37 Z1909 37),Z2781,Z3946⟩⟩,⟨⟨⟨Z178,Z4095,Z178,Z178⟩,Z1193,Z2241,(R u121 Z2941 121)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1546,(R (R Z2460 u64 64) u176 176),(R Z3311 u124 124)⟩,⟨(R u71 Z745 71),Z1765,(R u60 Z2665 60),Z3663⟩,⟨(R u27 Z935 27),(R u101 (R u71 Z1997 71) 101),Z2801,Z3967⟩⟩,⟨⟨⟨Z285,Z4117,Z285,Z285⟩,Z1213,(R u37 Z2290 37),(R u57 Z3116 57)⟩,⟨Z546,(R u93 Z1594 93),(R u121 Z2529 121),Z3352⟩,⟨Z774,(R Z1844 u164 164),(R Z2699 u124 124),Z3816⟩,⟨(R Z1017 u82 82),Z2053,Z2834,Z3988⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4143,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u93 Z1280 93) 121),(R u110 Z2371 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R Z598 u74 74),Z1649,Z2594,Z3424⟩,⟨Z801,(R u37 Z1882 37),Z2755,Z3913⟩,⟨(R u18 Z1088 18),(R u121 Z2102 121),(R (R Z2881 u64 64) u184 184),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1125 u82 82),(R u110 (R u106 Z2154 106) 110),Z2889⟩,⟨⟨(R u71 Z331 71),Z4149,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u110 Z2379 110),Z3206⟩,⟨(R u93 Z635 93),Z1655,(R (R Z2616 u59 59) u179 179),Z3445⟩,⟨Z808,(R u101 Z1891 101),Z2765,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2220,(R u121 Z2930 121)⟩,⟨(R u71 Z367 71),(R u93 Z1498 93),Z2418,Z3263⟩,⟨(R u7 Z714 7),(R (R Z1737 u2 2) u42 42),Z2651,Z3610⟩,⟨(R u26 (R u18 Z879 18) 26),(R u110 (R u101 Z1936 101) 110),Z2790,Z3952⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1198,(R u106 Z2253 106),(R u121 Z2977 121)⟩,⟨(R u27 Z496 27),(R u27 Z1560 27),(R u110 Z2475 110),Z3317⟩,⟨Z754,Z1799,Z2677,Z3689⟩,⟨(R Z964 u91 91),Z2025,Z2807,Z3973⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4122,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1221,(R u110 (R u101 Z2311 101) 110),(R u121 Z3137 121)⟩,⟨(R u10 Z557 10),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u18 Z2554 18),Z3373⟩,⟨Z779,Z1864,(R u37 Z2714 37),Z3825⟩,⟨(R Z1022 u82 82),Z2058,Z2847,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2185,Z2897⟩,⟨⟨(R u7 Z339 7),Z4154,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2388,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z652,Z1659,Z2625,Z3489⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z2769,Z3932⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1182,Z2228,(R u121 Z2934 121)⟩,⟨Z387,(R u93 Z1530 93),Z2430,Z3298⟩,⟨(R u7 Z725 7),(R u106 Z1753 106),(R u60 Z2655 60),Z3633⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),Z2794,Z3956⟩⟩,⟨⟨⟨Z189,Z4107,Z189,Z189⟩,Z1202,(R u106 Z2260 106),(R u121 Z3037 121)⟩,⟨(R u27 Z512 27),(R u27 Z1572 27),(R u57 Z2499 57),Z3322⟩,⟨Z764,Z1818,Z2685,Z3752⟩,⟨(R u18 Z971 18),Z2029,Z2815,Z3978⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4128,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1225,(R u110 (R u106 Z2356 106) 110),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z581,Z1637,Z2579,Z3386⟩,⟨Z790,Z1868,(R u101 Z2736 101),Z3868⟩,⟨Z1056,Z2064,Z2857,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4073,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R (R Z2194 u59 59) u171 171),Z2908⟩,⟨⟨(R u7 Z343 7),Z4160,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1485 93),Z2401,Z3244⟩,⟨(R u110 Z687 110),(R u37 (R u1 Z1678 1) 37),Z2643,Z3500⟩,⟨(R Z859 u82 82),Z1905,Z2776,Z3940⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4092,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1187,Z2232,(R u121 Z2938 121)⟩,⟨(R u65 Z427 65),Z1540,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3305⟩,⟨(R u71 Z739 71),Z1757,(R u60 Z2661 60),Z3645⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1973 7) 37),Z2798,Z3961⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,Z1209,(R Z2274 u124 124),(R u57 Z3106 57)⟩,⟨Z526,(R u93 Z1583 93),(R u121 Z2519 121),Z3327⟩,⟨Z771,(R Z1840 u164 164),(R Z2694 u124 124),Z3774⟩,⟨Z1003,Z2034,Z2830,Z3985⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4140,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1231,(R u110 (R u106 Z2366 106) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z595 u74 74),Z1642,(R Z2591 u82 82),Z3413⟩,⟨Z797,(R u37 Z1876 37),Z2748,Z3900⟩,⟨(R u93 Z1067 93),(R u121 (R u106 Z2093 106) 121),Z2863,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1163 71),Z2214,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z363 71),Z4167,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u93 Z1494 93),Z2409,Z3259⟩,⟨(R Z699 u74 74),(R u101 (R u65 Z1704 65) 101),Z2647,Z3545⟩,⟨(R u26 (R u18 Z869 18) 26),(R u37 Z1911 37),Z2783,Z3947⟩⟩,⟨⟨⟨Z179,Z4096,Z179,Z179⟩,Z1194,(R u60 Z2242 60),(R u121 Z2942 121)⟩,⟨(R u26 (R u10 Z446 10) 26),(R Z1552 u90 90),(R (R (R Z2461 u46 46) u64 64) u176 176),(R Z3312 u124 124)⟩,⟨(R u71 Z746 71),Z1773,Z2666,Z3665⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z1999 71) 101),Z2803,Z3968⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,Z1215,(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨(R u10 Z547 10),(R u93 Z1595 93),(R u121 Z2532 121),Z3353⟩,⟨Z775,Z1848,Z2700,Z3820⟩,⟨(R Z1018 u82 82),Z2054,Z2837,Z3989⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4145,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u27 Z1358 27),(R u110 (R u106 Z2372 106) 110),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z599,Z1650,Z2600,Z3425⟩,⟨Z802,(R u37 Z1883 37),Z2757,Z3914⟩,⟨(R u18 Z1089 18),(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184),Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469963 ok2469963)
