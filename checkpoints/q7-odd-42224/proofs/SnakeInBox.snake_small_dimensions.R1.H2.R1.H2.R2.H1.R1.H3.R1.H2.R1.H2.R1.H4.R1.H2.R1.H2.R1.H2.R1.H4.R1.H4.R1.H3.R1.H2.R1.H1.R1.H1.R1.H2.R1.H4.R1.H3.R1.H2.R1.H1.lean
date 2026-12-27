import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2477524 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 98530627489893313900199942) (lf 55531914428452)) (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 26391030841380) (lf 1712335) (lf 139104127639781)) (node (node (lf 10182981044251920580612) (lf 15302393956) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 62125695639569) (lf 4353854988144777773078) (lf 811091)) (node (node (lf 7969822190145161576584) (lf 16913186902) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953575583) (lf 1567305453124878412) (lf 141304359002305))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 396360752573218824) (lf 61029808136231)) (node (node (lf 1433735) (lf 1597596) (lf 1433735) (lf 1433735)) (lf 128104447385737) (lf 114912724066449) (lf 69826438324327)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 48934106603593) (lf 16980549845)) (node (node (lf 720662262378037388) (lf 17047715966) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691389089) (lf 140202833862815) (lf 3285391))) (node (node (node (lf 319495) (lf 1572871) (lf 319495) (lf 319495)) (lf 125905424130181) (lf 876635) (lf 132506789404873)) (node (node (lf 10805715085) (lf 11274936360) (lf 10805715085) (lf 10805715085)) (lf 401451) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 531458844581478422) (lf 53332287234073) (lf 16577781975)) (node (lf 10805829787) (lf 581699) (lf 436899747296051232) (lf 3178773))) (node (node (node (lf 79791760533807327459983364) (lf 15033491552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196643) (lf 6241755205) (lf 16040960235)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 414379549934518292) (lf 141303419347177)) (node (node (lf 88520954929301) (lf 16107823216) (lf 88520954929301) (lf 88520954929301)) (lf 101717040758936) (lf 1008925627905540248) (lf 572024230805094494)) (node (lf 1297089471455625232) (lf 97926090784102505085681668) (lf 6778806307) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 7896134315035445444742) (lf 130307497681093)) (node (node (lf 112160656171140) (lf 116558433779736) (lf 112160656171140) (lf 112160656171140)) (lf 26391030824968) (lf 1712209) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 17047224446) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 122610110881991) (lf 2023669)) (node (node (lf 155037179559963) (lf 131956428636256) (lf 155037179559963) (lf 155037179559963)) (lf 140200686117047) (lf 69825498701911) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 303139) (lf 128107132035269) (lf 531485236082032678)) (node (node (lf 927837191354318982) (lf 14228357204) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123428) (lf 123709085524113) (lf 132507192090855)) (node (node (lf 47830836371475) (lf 15436636262) (lf 47830836371475) (lf 47830836371475)) (lf 417813) (lf 6510288983) (lf 974951)) (node (lf 87971467526284) (lf 106115288670369) (lf 9371954918371161194702) (lf 3178761))) (node (node (node (lf 1368199) (lf 1597575) (lf 1368199) (lf 1368199)) (lf 125355601207428) (lf 1794253) (lf 132506789388457)) (node (node (lf 11879456905) (lf 123156577386536) (lf 11879456905) (lf 11879456905)) (lf 892977) (lf 14698602707) (lf 508967238280806448)) (node (node (lf 7895918115861830975622) (lf 139651399532616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 119311441764553) (lf 8523833451)) (node (lf 10671579287) (lf 1630403) (lf 141302345441489) (lf 3326231))) (node (node (node (lf 110510650499205) (lf 15436144742) (lf 110510650499205) (lf 110510650499205)) (lf 127005338443943) (lf 6241755149) (lf 15772442795)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 119311307415701) (lf 9445818464107210014928)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 12013887643) (lf 6241869907) (lf 572022031244836926)) (node (lf 106113677910169) (lf 112713432342661) (lf 15504023779) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 44535120453701) (lf 9003074085041039229124)) (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 128104447402149) (lf 53331750395921) (lf 1135039063399416012)) (node (node (lf 702645114753925252) (lf 1695811) (lf 702645114753925252) (lf 702645114753925252)) (lf 1080961229026295952) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 120407060603027) (lf 131956697071716) (lf 120407060603027) (lf 120407060603027)) (lf 12819292319) (lf 69825364418591) (lf 1157564759124345056))) (node (node (node (lf 11074117765) (lf 10200743943) (lf 11074117765) (lf 11074117765)) (lf 6778331173) (lf 7969930299079227113608) (lf 9076870068535266394278)) (node (node (lf 2214731785) (lf 15436316774) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034107016) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 84023517438318590189256710) (lf 2064579) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307680295) (lf 5973401625) (lf 8523800663)) (node (lf 4228128799) (lf 869299194036617376) (lf 9371950412022486253726) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 1695751) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 1794243) (lf 1080992019110461608)) (node (node (lf 14027202705) (lf 16912810024) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 1744981) (lf 132507192107241)) (node (node (lf 18143619768341) (lf 14362992726) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651925142) (lf 119311441666201) (lf 140754468897004)) (node (lf 14966579351) (lf 46734412161093) (lf 1013431976446263456) (lf 3244321))) (node (node (node (lf 92919001391241) (lf 2064519) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 13758931085) (lf 7584194667)) (node (node (lf 1220629) (lf 1572931) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 9002984002601856041108) (lf 9445818463007429755056)) (node (node (lf 119307280490633) (lf 126458065109076) (lf 119307280490633) (lf 119307280490633)) (lf 11946770586) (lf 14967070931) (lf 141304358887615)) (node (lf 106113677893785) (lf 125908377247941) (lf 15504007331) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3293535) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013854883) (lf 48933166948361) (lf 9003074083391570215076)) (node (node (lf 1302673) (lf 11275567144) (lf 1302673) (lf 1302673)) (lf 128105521160359) (lf 62128917192721) (lf 69826572574827)) (node (node (lf 954848893111279748) (lf 14228676692) (lf 954848893111279748) (lf 954848893111279748)) (lf 417811) (lf 9076798002144061472918) (lf 1859763)) (node (node (lf 14698111123) (lf 16913317990) (lf 14698111123) (lf 14698111123)) (lf 140200551833775) (lf 140202833862875) (lf 3219847))) (node (node (node (lf 13221798021) (lf 11274616839) (lf 13221798021) (lf 13221798021)) (lf 303109) (lf 8560262142083443753096) (lf 9076870067985174806694)) (node (node (lf 5436088337) (lf 100066832859176) (lf 5436088337) (lf 5436088337)) (lf 11745452195) (lf 6107603027) (lf 9372026984762366017742)) (node (node (lf 118207768879251) (lf 13893173320) (lf 118207768879251) (lf 118207768879251)) (lf 279253416822489110) (lf 5973385289) (lf 7986667575)) (node (lf 4228112407) (lf 9445602264933327044768) (lf 53332689952801) (lf 3244303))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 1679437) (lf 7449976939)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 414379549934633028) (lf 141303419363561)) (node (node (lf 396334361072549908) (lf 15302516836) (lf 396334361072549908) (lf 396334361072549908)) (lf 106115288719529) (lf 123709622395033) (lf 2089087)) (node (lf 53328528793625) (lf 55530236715013) (lf 1153045214162190496) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 663631) (lf 7584194637)) (node (node (lf 1677893637) (lf 1695936) (lf 1677893637) (lf 1677893637)) (lf 62125695688745) (lf 52232641470535) (lf 974899)) (node (node (lf 6789122479188201341064) (lf 123159664394326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1432179319744348190) (lf 53332555817045) (lf 1153061708313116862)) (node (lf 123708011454621) (lf 8412634141899923931268) (lf 55531981545509) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (lf 8264866511433774596240) (lf 98531217785703672605851654) (lf 486444291670442020)) (node (node (lf 112710479126669) (lf 109961363914776) (lf 112710479126669) (lf 112710479126669)) (lf 216195324652584968) (lf 1695943) (lf 139104396091621)) (node (node (lf 86321931657363) (lf 15436611686) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 4353827965996922093590) (lf 811059)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17114341567) (lf 1826911) (lf 141304358904033))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 2751766563) (lf 114912455614661) (lf 531485236082262086)) (node (node (lf 1433759) (lf 13423050824) (lf 1433759) (lf 1433759)) (lf 128104984289417) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 5973401685) (lf 16443547861)) (node (lf 87971467575444) (lf 141300197744825) (lf 140202699612375) (lf 3293443))) (node (node (node (lf 581639) (lf 1572999) (lf 581639) (lf 581639)) (lf 92370051022980) (lf 12175328519692063703106) (lf 132506789404841)) (node (node (lf 11879456909) (lf 13892911144) (lf 11879456909) (lf 11879456909)) (lf 352293) (lf 14430150867) (lf 62129722499121)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091763) (lf 6510288921) (lf 16577781943)) (node (lf 10805829783) (lf 680003) (lf 141302345490649) (lf 3211543))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 7315497029) (lf 15906726115)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 119311307530437) (lf 132507057856721)) (node (node (lf 101715094462613) (lf 2064463) (lf 101715094462613) (lf 101715094462613)) (lf 105565532782744) (lf 1008925627771322520) (lf 572024230805094462)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 7181492323) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 8486430125394151096454) (lf 130307766132933)) (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 97318121824421) (lf 53331750395977) (lf 9298240007368016167116)) (node (node (lf 117108525703317) (lf 13422362691) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 135804653084887) (lf 2007267)) (node (node (lf 10671595675) (lf 16913268832) (lf 10671595675) (lf 10671595675)) (lf 140200686117039) (lf 53332690001951) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 6778298403) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 1187857) (lf 14362574934) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 132505178546321) (lf 140203907735787)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 303125) (lf 53332287348761) (lf 974935)) (node (lf 1302559) (lf 141300197695665) (lf 8265145767599913156766) (lf 3211529))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 1925325) (lf 128108474212521)) (node (node (lf 14026940553) (lf 125355600674856) (lf 14026940553) (lf 14026940553)) (lf 303117) (lf 14430134419) (lf 508967238280806448)) (node (node (lf 7896026202252887867526) (lf 14227767375) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 135802505322663) (lf 119311441764505) (lf 8523833435)) (node (lf 12819095707) (lf 1728707) (lf 123709622460577) (lf 3195163))) (node (node (node (lf 92919001325701) (lf 16107044871) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 14027432133) (lf 1071986469458690218)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 1098997070630109380) (lf 9445818464107210014896)) (node (node (lf 119307280507017) (lf 117661971955796) (lf 119307280507017) (lf 119307280507017)) (lf 12752142506) (lf 6376087635) (lf 4686022498755334094910)) (node (lf 123705863954585) (lf 125908377215173) (lf 15772459235) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 40136939708425) (lf 9003074085041039229092)) (node (node (lf 647215) (lf 131951596797976) (lf 647215) (lf 647215)) (lf 97318121824393) (lf 62128917192777) (lf 1135039063399366860)) (node (node (lf 954848893111279762) (lf 1597519) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 14698127515) (lf 16913301604) (lf 14698127515) (lf 14698127515)) (lf 17114325175) (lf 105784551419033653416149022) (lf 1157564758318907584))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 2751766533) (lf 8560226109437932765320) (lf 8781695141208057757862)) (node (node (lf 3288473609) (lf 16107405424) (lf 3288473609) (lf 3288473609)) (lf 1400875) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 84023517546408279781031942) (lf 17046683715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307680279) (lf 53332287332425) (lf 8523800631)) (node (lf 6375612447) (lf 1153027620231119024) (lf 1843297) (lf 3244301))) (node (node (node (lf 40133852209157) (lf 1105999) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 1925315) (lf 1080992019110232232)) (node (node (lf 7674638256168252833928) (lf 139649252048936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 51132995625029) (lf 141303419363565)) (node (node (lf 13745439023113) (lf 15033172047) (lf 13745439023113) (lf 13745439023113)) (lf 9076626847213796245654) (lf 123709622493385) (lf 17181942004)) (node (lf 14966841503) (lf 55530505183301) (lf 1153045214564909216) (lf 3277089))) (node (node (node (lf 110511187435657) (lf 17046683655) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 15906480269) (lf 7315742821)) (node (node (lf 1677893651) (lf 1597632) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 1098995421161226388) (lf 1007735)) (node (node (lf 119309428007061) (lf 131955623329876) (lf 119309428007061) (lf 119309428007061)) (lf 1564735) (lf 14967070875) (lf 1153061708850118878)) (node (lf 123705863938201) (lf 117111747289221) (lf 15772442787) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 15235080355) (lf 396360752573235268) (lf 9003074085041038983332)) (node (node (lf 1433745) (lf 12215091254) (lf 1433745) (lf 1433745)) (lf 128104447402121) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 9076798001593970114710) (lf 1728691)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833759) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 827429) (lf 647245) (lf 132506789404901)) (node (node (lf 5436219409) (lf 12886278184) (lf 5436219409) (lf 5436219409)) (lf 15772016811) (lf 5704933395) (lf 8855513644349823500462)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 531458844581576742) (lf 48933972287513) (lf 17114783975)) (node (lf 6375596055) (lf 1153027619828400288) (lf 436900847076180048) (lf 3260687))) (node (node (node (lf 40134926016521) (lf 14362001415) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 5436448837) (lf 7449960547)) (node (node (lf 3422740499) (lf 109963377180726) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 414379549934632980) (lf 132507192074417)) (node (node (lf 396330512580509704) (lf 15435874383) (lf 396330512580509704) (lf 396330512580509704)) (lf 106115288719513) (lf 1008925627905638600) (lf 69827243663423)) (node (lf 53328528744465) (lf 55531042086981) (lf 1859683) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 647239) (lf 7315693645)) (node (node (lf 46730922074117) (lf 14228652116) (lf 46730922074117) (lf 46730922074117)) (lf 3288670225) (lf 47834326425623) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 125358687682646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1432213954964602910) (lf 53332555767885) (lf 1148553160883421374)) (node (lf 106113677861009) (lf 8412670172895966150788) (lf 59930162274341) (lf 3195211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624741008) (lf 98531217821735768159698950) (lf 59380406452260)) (node (node (lf 112710479093893) (lf 10201194520) (lf 112710479093893) (lf 112710479093893)) (lf 22542538801160) (lf 1827023) (lf 132507057823949)) (node (node (lf 117108257235091) (lf 16107700336) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 4353854988144777674774) (lf 679987)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 106115691372719) (lf 53332690034775) (lf 141304358904001))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 2751766563) (lf 128107668906183) (lf 531485236082262054)) (node (node (lf 1695903) (lf 1278031) (lf 1695903) (lf 1695903)) (lf 128105521160329) (lf 123709085556881) (lf 110620845065368920025317422)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 1466531) (lf 48934106603545) (lf 2023543)) (node (lf 87971467575436) (lf 141300197744817) (lf 122610245099679) (lf 3326211))) (node (node (node (lf 1122439) (lf 1597447) (lf 1122439) (lf 1122439)) (lf 125355601207458) (lf 1695949) (lf 128108608430249)) (node (node (lf 14026940557) (lf 116559507521576) (lf 14026940557) (lf 14026940557)) (lf 892971) (lf 14698586323) (lf 62129789829200)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 135802505339063) (lf 5973286937) (lf 16577650871)) (node (lf 12819112095) (lf 811075) (lf 123710025179297) (lf 3227927))) (node (node (node (lf 84122371432581) (lf 15301927012) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 5167947789) (lf 15906726059)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 119311307530389) (lf 132507057856689)) (node (node (lf 119307280507029) (lf 2064591) (lf 119307280507029) (lf 119307280507029)) (lf 12819259547) (lf 1794139) (lf 572024230804963390)) (node (lf 106113677910173) (lf 117111747322053) (lf 6913024035) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (lf 3615787041520735256611) (lf 8486466157489704943750) (lf 128108474179749)) (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (lf 101716168335525) (lf 62127843418185) (lf 1135039063399416036)) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (lf 132503030800529) (lf 122610110881943) (lf 2007251)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117023) (lf 69825498701855) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 335909) (lf 128107668906121) (lf 131407143297191)) (node (node (lf 1140957193) (lf 15033663584) (lf 1140957193) (lf 1140957193)) (lf 8560118005452542083208) (lf 132506252353681) (lf 132507192090799)) (node (node (lf 47832447049751) (lf 16107724912) (lf 47832447049751) (lf 47832447049751)) (lf 3355738132) (lf 5973401673) (lf 974903)) (node (lf 2214846491) (lf 141300197695649) (lf 9371954918371161129118) (lf 3227913))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 1794255) (lf 132506789159081)) (node (node (lf 11879587985) (lf 126455112319016) (lf 11879587985) (lf 11879587985)) (lf 892965) (lf 14698569875) (lf 62129789599792)) (node (node (lf 7896026205551422750854) (lf 14228774996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7010591510958326464662) (lf 123709622509769) (lf 1702429936633856090)) (node (lf 14966579355) (lf 1859779) (lf 141302345441441) (lf 3326235))) (node (node (node (lf 110511187370117) (lf 16107233392) (lf 110511187370117) (lf 110511187370117)) (lf 127005338427555) (lf 15906513101) (lf 1941613)) (node (node (lf 14161240211) (lf 16912924726) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 972894631594852500) (lf 8892402629997261095088)) (node (node (lf 119307817394325) (lf 123159530176596) (lf 119307817394325) (lf 119307817394325)) (lf 12752142490) (lf 8255168603) (lf 141304358953183)) (node (lf 123708011454623) (lf 117111478853765) (lf 15369789603) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (lf 15235063971) (lf 44535120453641) (lf 8707908163813707907236)) (node (node (lf 9961593105864873607174) (lf 16912678936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104984289447) (lf 53331750363153) (lf 1957999)) (node (node (lf 954846693886673028) (lf 1695939) (lf 954846693886673028) (lf 954846693886673028)) (lf 450611) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 10671579283) (lf 139653278580836) (lf 10671579283) (lf 10671579283)) (lf 17114325167) (lf 105785658223678075989245982) (lf 3162371))) (node (node (node (lf 11074183301) (lf 1277959) (lf 11074183301) (lf 11074183301)) (lf 6778331173) (lf 8560262138234951729288) (lf 9076843046387410583718)) (node (node (lf 5435957257) (lf 2064540) (lf 5435957257) (lf 5435957257)) (lf 3154468899) (lf 1728595) (lf 140203773485287)) (node (node (lf 87421443301523) (lf 17047249022) (lf 87421443301523) (lf 87421443301523)) (lf 30239992635415) (lf 6510288981) (lf 7986798679)) (node (lf 2080595991) (lf 1153027620231119008) (lf 53332690051153) (lf 3162383))) (node (node (node (lf 40134925950981) (lf 1695879) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 1925339) (lf 1080992018976014504)) (node (node (lf 1543675923) (lf 12886392886) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 46734814781461) (lf 132507192107217)) (node (node (lf 18143619768329) (lf 15034081376) (lf 18143619768329) (lf 18143619768329)) (lf 9076653869361651826838) (lf 123709622493337) (lf 17181941996)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 1153045214564843680) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 17046757502) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 1062963875027648652) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 13423345736) (lf 46730922074131) (lf 46730922074131)) (lf 3288719401) (lf 1098997070629994644) (lf 974947)) (node (node (lf 119309428072601) (lf 16913170516) (lf 119309428072601) (lf 119309428072601)) (lf 69823216672815) (lf 14698569883) (lf 1153061708850118846)) (node (lf 106113677893777) (lf 125908377182341) (lf 8634112179769926238370) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (lf 15235113123) (lf 396356904081195016) (lf 1892455)) (node (node (lf 1695889) (lf 1573020) (lf 1695889) (lf 1695889)) (lf 97318121808009) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 17044108140563) (lf 14362894422) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 1777753) (lf 1108019663920054450)) (node (node (lf 88521223397525) (lf 16913399920) (lf 88521223397525) (lf 88521223397525)) (lf 9371810785588483047582) (lf 140202833862871) (lf 3252619))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 6778298373) (lf 876621) (lf 128108608659657)) (node (node (lf 2951695242168969035784) (lf 13087604776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 15771984035) (lf 6107619411) (lf 9372026984762365821102)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 531458844581576726) (lf 5973385241) (lf 17114783959)) (node (lf 6375858207) (lf 1597507) (lf 436900847076180000) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 6241787981) (lf 7449960491)) (node (node (lf 3025491222364862709779) (lf 12214460470) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702699) (lf 396363501956268052) (lf 141303419363537)) (node (node (lf 396334361072549896) (lf 15436734566) (lf 396334361072549896) (lf 396334361072549896)) (lf 101717107875993) (lf 1008925627905638552) (lf 69827243532351)) (node (lf 1297054836638023696) (lf 46734412128261) (lf 6913040483) (lf 3244331))) (node (node (node (lf 7379454313395251101828) (lf 12886147096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 778319) (lf 132507057873125)) (node (node (lf 5704458261) (lf 14362869846) (lf 5704458261) (lf 5704458261)) (lf 7583703081) (lf 52232641372183) (lf 1007699)) (node (node (lf 7969822190145161576596) (lf 126458199326806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953575607) (lf 1567305453124927564) (lf 141304359002353)) (node (lf 123705863905425) (lf 1630279) (lf 59380406698052) (lf 3244363))))) (node (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 127008023060679) (lf 130307766132963)) (node (node (lf 112159850864772) (lf 13892780056) (lf 112159850864772) (lf 112159850864772)) (lf 26391030841352) (lf 1958095) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 2064576) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 119311441748167) (lf 549504032302579762)) (node (node (lf 155033153003538) (lf 126458870415456) (lf 155033153003538) (lf 155033153003538)) (lf 106115691372703) (lf 69825498701915) (lf 141304358772929))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 128106595147913) (lf 531481387455791142)) (node (node (lf 1695919) (lf 1695900) (lf 1695919) (lf 1695919)) (lf 6789194545579406164104) (lf 132506252353737) (lf 110621361574202983892762670)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 1466515) (lf 53332287348809) (lf 1040503)) (node (lf 86321998758028) (lf 141300197744801) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 1237127) (lf 1105987) (lf 1237127) (lf 1237127)) (lf 125355399856260) (lf 1679555) (lf 132506789388489)) (node (node (lf 10805715081) (lf 117659019165736) (lf 10805715081) (lf 10805715081)) (lf 401445) (lf 14295916691) (lf 62129789829168)) (node (node (lf 6715326495144419672198) (lf 16913072200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617327796375) (lf 123709622509781) (lf 1144050110474928310)) (node (lf 14966595743) (lf 1614019) (lf 141302345490593) (lf 3277079))) (node (node (node (lf 92918464454789) (lf 15435874311) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 7315628109) (lf 16040943787)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 134704738771141) (lf 132507057660081)) (node (node (lf 88520954929289) (lf 17046683727) (lf 88520954929289) (lf 88520954929289)) (lf 12819194011) (lf 6376104027) (lf 572024230268092478)) (node (lf 123705863954589) (lf 125907840344261) (lf 106993846205060452603936802) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 1646665) (lf 130307497435301)) (node (node (lf 385055) (lf 125354526933016) (lf 385055) (lf 385055)) (lf 92919941079177) (lf 62128917192781) (lf 1080994218402152652)) (node (node (lf 117108525670533) (lf 647235) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 118211661586583) (lf 2007219)) (node (node (lf 10537361555) (lf 126459138850916) (lf 10537361555) (lf 10537361555)) (lf 12819292335) (lf 69825364451415) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3277179) (lf 10000375941) (lf 10000375941)) (lf 2751766533) (lf 8560262142083443769540) (lf 9076870068535266394310)) (node (node (lf 5435957261) (lf 15302099044) (lf 5435957261) (lf 5435957261)) (lf 8560118009301034123400) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 84022336846697872777953286) (lf 2064451) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 48934106505241) (lf 8523800679)) (node (lf 2214846487) (lf 141300197630113) (lf 9371954918370892693662) (lf 3326217))) (node (node (node (lf 22541129293829) (lf 647175) (lf 22541129293829) (lf 22541129293829)) (lf 56627600613411) (lf 1925327) (lf 1080992019110461640)) (node (node (lf 14027071633) (lf 131952670539816) (lf 14027071633) (lf 14027071633)) (lf 486415150853947404) (lf 8043744303020015894674) (lf 62129655382064)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 9076653869361651925158) (lf 123709622509721) (lf 140754468897004)) (node (lf 12819095703) (lf 1613893) (lf 1153045214564909264) (lf 3178785))) (node (node (node (lf 110512261111941) (lf 2064391) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 15906480325) (lf 62129722712165)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 1098997070630109332) (lf 9445818464106941382832)) (node (node (lf 101715094446217) (lf 125358553464916) (lf 101715094446217) (lf 101715094446217)) (lf 12752076954) (lf 4501428942933745877018) (lf 141304358887647)) (node (lf 88521223381137) (lf 125907571875973) (lf 15772475619) (lf 3293509)))) (node (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 44535120437257) (lf 9003056068993060733092)) (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (lf 101716168335497) (lf 62127843385361) (lf 62129856929895)) (node (node (lf 954848892909928580) (lf 14227767363) (lf 954848892909928580) (lf 954848892909928580)) (lf 417827) (lf 9076770979996205891734) (lf 1859795)) (node (node (lf 14698143899) (lf 131956831289446) (lf 14698143899) (lf 14698143899)) (lf 17114325151) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 13221666949) (lf 1278087) (lf 13221666949) (lf 13221666949)) (lf 55528088969221) (lf 8560262142083443769480) (lf 9076870068535266164902)) (node (node (lf 3288604689) (lf 17046929534) (lf 3288604689) (lf 3288604689)) (lf 1342130966160039970) (lf 5839167571) (lf 140203773452463)) (node (node (lf 100615582834835) (lf 13422420040) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 53332287332377) (lf 7986798647)) (node (lf 6375596059) (lf 1153027620231053472) (lf 53332690051105) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 14227767303) (lf 22541666230281) (lf 22541666230281)) (lf 30239724199971) (lf 1053962173398220994) (lf 1925227)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 51132995510293) (lf 132507192107185)) (node (node (lf 18143619751945) (lf 15301640271) (lf 18143619751945) (lf 18143619751945)) (lf 9076653868811560468630) (lf 119311307448473) (lf 16980541676)) (node (lf 1318945) (lf 46734143692805) (lf 9445746397715736690848) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 10470227992) (lf 110512261243017) (lf 110512261243017)) (lf 8486322021408760414342) (lf 1695823) (lf 7584194661)) (node (node (lf 5704425491) (lf 1572943) (lf 5704425491) (lf 5704425491)) (lf 7583703087) (lf 1761367) (lf 974931)) (node (node (lf 119309428007049) (lf 139652204838996) (lf 119309428007049) (lf 119309428007049)) (lf 69823216672799) (lf 122060489244826) (lf 1153061708849987774)) (node (lf 123705863938193) (lf 7822338331541218279556) (lf 1876069) (lf 3293511)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 396360752573235208) (lf 61029808365639)) (node (node (lf 1302663) (lf 1278019) (lf 1302663) (lf 1302663)) (lf 128104984289445) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 1499315) (lf 53332287348821) (lf 16980549861)) (node (node (lf 86322065875085) (lf 139654083887216) (lf 86322065875085) (lf 86322065875085)) (lf 106115691389105) (lf 123710025162911) (lf 3260675))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 125905424130211) (lf 745551) (lf 128108608659625)) (node (node (lf 9731940489) (lf 109962437656616) (lf 9731940489) (lf 9731940489)) (lf 128654538793122) (lf 5839151123) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 531454995955236886) (lf 6510288969) (lf 17114783927)) (node (lf 3468267126628559306774) (lf 565315) (lf 436900846807679008) (lf 3326223))) (node (node (node (lf 79790579942186610048679940) (lf 15033171975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811120685952352403462) (lf 7315529805) (lf 4501501009324950700074)) (node (node (lf 10134659219) (lf 13893025846) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 414377900465750036) (lf 132507191877809)) (node (node (lf 396334361072533512) (lf 16107044943) (lf 396334361072533512) (lf 396334361072533512)) (lf 106115288604825) (lf 977398781112287384) (lf 69826438225983)) (node (lf 1297089471455674384) (lf 55531042021381) (lf 7181475939) (lf 3211583))) (node (node (node (lf 1207006482650996740) (lf 10201096216) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 26940786647049) (lf 909391) (lf 139104396091627)) (node (node (lf 5704425477) (lf 15033958496) (lf 5704425477) (lf 5704425477)) (lf 7583703057) (lf 4353854988144777773126) (lf 1007667)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953575599) (lf 1567303803656110156) (lf 141304359002337)) (node (lf 123708011454617) (lf 56630687899719) (lf 59380406698020) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2477524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da608d85830a292d9e33382be96cb1c2438582690d6218c25b1c075055d2ade384870b156d2d8625e858509fd1e56415879500091fb641487ec96bf0dcc19d4b5d85a21b1a5adc0fd03b92d6603b82ae96af047c0ad47ad90521eb25aac73b0d5e18ba5a9c73b0be21c725a8c70d0ea52d3e343874e945b0d645164b4d8a2e146426485ac96971c845a4c4f309da130c2b048019002110a5a3c23505112d16336875696870c5419f4b418e2613aa59fc721167b130c2a484ee9677125420f4a2f86a60d441758a2e96731c5c31c44f581fa057a276c4ed0e1a13d259bc3d509b92cd603b843496671bf426d4b318246047c3ce4b2f846a272258bc3d5162d2cb6196870509b52cae093873906792c762a08b1c8f6f1edc04a4b298bba188a593c311076d2c96135834e964712dc26d4b2186e60ed258fc63b0c252c7624985c09637050c1a94b198e5a23ba3fec7fd08852c5e2ee85fc962b04fc28b4b138b6e0562588c3d50c092c3e1258280961b180438084dc961714cc1ea84e0961304fc1a84b078a7601740af4b0583e206a2581c72913352c0609f835d06a12bfe31f861295fb03f426e4afb81fa0cb257cc2f307612bde0f8875515eb11cc0d44af386161bc2578c167054d2bbe32686f095db098c1a747ff845e0a223d0c4430f421ffa575c05d0a8a056a574c3ef0c2d2b9e37d85fe95cb2b2412082ad0c26185c237802d07ed2b8e249841e95c304fc1a94adf8bd21d04203863d0c69274e39b89d295bb18fc1544adb807e010419f4ad984aa0a0256bc2550509092618f837d06d90916122800b04912b560fd830906be0ee23f1c7bb10461f8a569c24105592b460e387c1819a02a2080c00502021e5441587c0959f0fc42754acd898a13ca565c5e907d618f430b4ac98e4609041fa8616958f0e0c3ba4ac58cfe1ba2561c6a90bde18ba560c5970992144255fc13b01512af618a833c9577091c1554305860a02a24d1c72313452ae633e85eb0c212ade1358634956b04342784ab380da0fb421a4ab1861e0c1c0544aaf895602a2556c0cd05c602a2555c13f080e145a554c69b0b121bca553c5dd0bfd2a964168796954712643674aa1881a19142044a9f8cc21af417782e906d52a7632c865b0bf92a6e0e685730b592a6625b85008ed3107405a841a8ecf1c1426e46f38ed21bcc3b34a978df21bfc3b241f383e207cc47f4a9586060ec4549c2eb055d2a461f58610951f1a6c3624a8d8f021d42545c4070a352a263fd8442950f19144814a85831607524dcc39513712a0e480868312092a062ce873d0eed29fe0858a7d8e42130c2774a7b863e29e60c5839106d928d61bf8a3494ef16243b24a5b86da0dc40e28a5a94eb1c243a94a7387260d42538c267071e0d32537c557021605ea536c71709dd29ae25385590bb129a63bf8a1a94cf0e2c1c680a894cb0abc10782b094c70df41a84a6184ce02a252fc70f0ea1297618282ae94b70b9c0544a59847e0ab252bc5e90c212956237874e94a709ac1564a518d5e1dd2527c36d149b1c3c3a94a4b880e1d0428b4a498c5a1dea523c3bb038a0eca522c72307d6185a521c26306420d4a520c3890e7e1dd251fc387076128f600c8a3b878e0f2421a4a398e5a28de18a833a946b0e040544a2d84ce28b41c28a338e2a0d52518c26306420d32170c2e1145f07140544a2d870a0d32515c30304ce0aba514c3030151289e33b86ce944b0ac4157820f048d288e1c1836c94430e0c3bb4a1f898a13ba50ec437086a11ac1fd4a1b8e421d4a50cc01f0659282639187170bda28242784a178e7a145250ac4070c691f2e41687ca942719dc3024a118aae04140bf491992320062507c5dd0c01283642c894d0151282e25385d89413041400c4a07896e148c26e4a058efe23fa501c90103fe2612500c55903fe06024ffc30b0ddd27f60e6819a93f71a7434b89f9812a110c3db882d0ff527de1a78353039e0522271c71709c6185a4fac4c30a2d27ce2f4863f0c6127c60e480e7028d27be34d86c693db16242de49eb8b061d824f4c1cb0aed279e336875093cb095431249e38a6224f24f0c4c30a21277e08284c709dd277604a80630f6a20ac3d449db83160db24ecc7370c4a1c0c19f47bf8ff21e9e04a87a70f7d1e663cc894693af085c13c49d583da080405449d384aa0cea4e5c3cf09b926ce39b89b2936f0c3403882ae8f331d4c38487770f320e4c46d47998ea61c243bb871f128226dc35789430e520dcc386884d1272243420586b3062a1e6449e89cb0a351e6618a87290bba0dcc19e833b025604b412d82590f32274633687548f33213449c89371216212c2ff823d000a1e5c3cc87b7012a02ac4dc44cd899a1c724e7c5dd139b08c42ff479d800a02543cb882d0f6d1e6e002879d0f35272e08d833c93930c5419649c78d061d3a4dbc773128e1cec4a189b70cda1a0c4a089c58bba270e11d85fe93830014221879b10521ff24dbc7730e1226da4dfc1fb077526f6256830d0ddd1e9600287a70f4926ee0c9837093730e5c05449b78ea2251a4dac64304d60aba229c453003126ce12a86250e060cea4d8c739024e14ac28149af84b61a7431249ad8a021c1419e49ab935614a429f893c935725e4296893e935314a42a1888a934f25ac294896c934b1474294853f127a25ac4d1c3eb09d5) (ReplayFast.packedGroup 6 0x306e19384ed01c20db260cc8810a6220ba60bc9a912f214c44464c158a5225424f1cc1513c6220a60ac52d0a8a222a609c5430a7e220a602c327064a11425cac19304912a8618b83190f352a2623884f293af11bc279493592320db2069c31f07260daa033c06701a524c638a836c925b161c2c488010f421ee43d289298bc21c1a492c18302f2152c0a649218e1e1c6c279491d913208d445746338c661c4431b49198332114248ac015106d244e387871b064a24361e384f291e71e145ca48d98e72301200cc86d003122f643088d8914321c445e48819066220242cc83f114121164218844906f216448c482f90ba20ba416c869105920ae41b882a90532194414482390ea208a40ec83b1039206e426881a90ab120c550445790aa115a406c85310191f9e01d87e68793012c1e443bd908e0ef23b8c2ef0ee1212602489d6881b120c206440989061022205c4830815206642a8818880b11ec202440388f6100a200c47b080110161e0840488070f0420144018782100222bc84908ad005e00b8456801b003422b4015802a115a00cc92d003123664908018917b24c400c488191020062450c8d9003121164798018905f247400c482d92520062415c8a1003120a64928018904724d400c481d917a006240dc90d0031206648a8018901b244c00c47e7908a0062228c45100310f261e48018877b0ef400c43cb87960062223c44700310f1e1e38018879b0f3400c47e58fce1f923edc7e70fb51f363f387cc8f931f9c3e447af8fce1eba04ac81b0129001640d80048fdf206c3f74809903620623fbc81b0fed1e7e411879e8bcf20a42f344c1905213023ebc8290fad1f1641487c48feb20a43fa4807905a2a223cbc82d0f2d1fae416880c8f7b20b43f547b590561ed23a6c82f0e99179e40e85e68983201c26047b99012130204ac7bd01291ed63da80948f471ee404a40058f4600123cfc79f00091dc63b886610da61af25dac527176929861ae8a60966300fc5984c11863e0daa572c00d15c9110e23f8442953f148c5914a3b890e2a7a504c3cd1411287651d8a1c93bb00f44ee49a58a6a2692602c525180913d629e84f4935f1cdc4d74c0383fe300a559c55715652a861e48aa094e30c7c5384a2b86b228aa12fc04104bd04be01f812e84bb010412e44c1878613022f3c3c50bcd0f8e1df83e28d4b11fc35246a788fe1a9a2cac47d0b29164e23e859287c30efc1f04063807a018a030c03d00c1017e01e805e880b010c20244038086100a200c0430801126e23c849a826700fc0994131807e04c25b2c64316c92e661c98c00955b121c5564acb8e462b2a568c48515a12b363908acc87ef0f1c1fb407d808a01f203cc04500f101ee022807a8963120425844b3890212ca257c481095d05260238148829b011c0a64147808e051a4ebc2e513ad09d602482748d77121c35d4273809209ca13cc04904f1269e5cc89a68b5b12142d644cf8796133a1fcc3c707f11ae624386b88d7b121c35e45f5879a17d22d8c4850b6116ae24285aa8b5f12142d745a9890a16a2206c3c9081910261e484088d7f121c35f4277809209da205c3c90815052e023814a96cf0ba45b34a9b890a2a6a4f8c04713e1303e24486cc981b0e243c283b898171a6c604c5dd0c49301e3a084070c5d301625b81270a012cd62038b348f771eec04a4aa5800a2a943e14c038f1e29aa600c73f0ef52ff63b186c705f22ff25ffc4bb0e0d2ff63b086c7037a0c043f1c7e306f12fee093833e97f31c4438486188f2f1e5c0024bf780ce0a9a5fac69b0ec52fce1e2870697e31b143678699060227e25f7c0f113912fb638789da97d70f5420d42e182e6174a066c0cd05c12fa638185fe97cf050c1a84a4994920d5a5f2c90117c717fc5f0c70306592f7e0c7836c97bb046c125833e8ff7160c3b2444388861a943fd882d103d2f6e26b89c897b3148c29e888a97af1d140a28350979314f45e44bd5808e012443a873f06ad2f4e1be83b097a304fc2894bcf863e011c024834c979b01dc0c14bcb90f208d44474bc981fa2cb25e3c23513212f16084806b02f12ee63308665178a1dd25cacbb917292f1638a836a9787066c1b64bc187061de25d1cba305112efe2c8858f13f12ef638486389777135426c4bb987060c1c3c28ab103160dbc1b68715064a2d9c3ba4bb78d2a1b123e7c7cf01292ed62dd841109fd2ece2f487410c712ec604a81dd0f9f1ed441587ce975f1d044f94bad87062eae39d86b50ee9146624284810bad144e28987130a312ea63a084070a312e9e07e84da974b046c5d1c04d02f52e861bd87e38fc602523ddc8230f752e7e24c83010d992c663938b18973b14d429e888c97370c544e94b998a6a148c4bc4b978e561cb447143fb878e0fea5cac383076d2e4e32086af0ddd2e460eb83b6971f0d7c1dd4b8d809a10da5c5c4b70a4613625c4c37306d5135638084d50c012d7e1258b5e970f1a543774b8582362a62530c351069e04ec5304b8384ce0d3a5c0c137020605e208bc035022d2c0e3938b0293d71a544f54b7f8212060a5bec387070a02a25bdc23b045a232a514c30914512de639f877696ef0e641cd80a896eb04fc0c04b7380e2034a5b8c48709021bba30dc2950761185630d870b0c292dbe25b850296db124c3674b6b8c8e1842569c06f15a5)) (q (ReplayFast.packedGroup 6 0x13b26dcc0d50f2d36de2c5858513f136d608783f89b67071c3bb4d4d87aa35326d8c2350c0936be11a82809b5b1a7c34c89f89b5700a401a82ac9b53124c5474da7849618a26d2c48b13f1368e1e8841a9b4303540974d9f87fe107a6cec72f0d362ca26cdc7170e222c526ccc3210e8609bc1ab4d978ea61b843ab4d958bda185c309868907ed364e24985be9b23145c28881d11b1f037c0a34d8d97ea1bec3114d8b845a0a226c4c5130a2e2d3438d81d317ad361e1ff86288f631ed43d8807e9b031d246c04c8b896e13fa337c66f1915361626184ea9b071a6c5fa86f30e9231326c0c74b13f135fe550832c9afb046c2894d7b8e02188a6bcc10d09e200b40bf4d778e961d826bac3ed156930f624c8c3c9ae7049c2958b2b0e0a14026b8c3fd0a09319e2bc857b18cd35be1ff86229adb0f8c3f8c7a50fe135ae24986cc9ad319dc36341198dfa34c2089c113001204626b3c1f506120eea6b2c2fd1891353607e8d4c9ac726bc5984d618bd218d26afc71b09dd183e279860f0ead35762ab84f09ab70cfc19d879f03721f1c0984d598f2e355e3f9840088eb127c23a4d5385ca354a6aac23d0659354e10b82be860b0c341824a63863e298a6a6c23517c235326a8c4011a9f1fd43fe4d4d846a18023dfc6250c46094c3df84009a97042c2774d4989d613bc6a3c03707f1351625185d89a871bfc3b14abf86b62df41a7835104e22afa68fc6731a3d350625e84bf138134fe3a2813f13e934f615e821e9a770c8419183c69a730494090879c9a6f08c417e8ad886370c6c18e87968833106401085430a6a01841f087bd0f5534d609383409a671c8c1f586170e161c5c2784d318e6216243b04c718e6213fc63887609a5f14cc2708c8107a227e2696c2ed04e534ae2fe870109b134a60a184cb14952c8e2928b229a4f196c38349fb8d9e1b1c24c848f13f5349638686109a4724fc20389789a4312ec26e4d1f8bbe273268ec1af037616f268dc2d905aa0a022fcc5f90e0d2c1e57581af160d346638086269a2f1ff42f0879a9a2b20d444f89f89923201c6698c9113f1344e3a185f104de18c2688c3df046e2c32687c0b702bd343617986c69a17151449d4d098d321d8a683c05d083d341605c86ce9a07054c1424d0187860efc26c4cb5996a0f8a67fcadb107933f623c847f0d89089e2f0822699f717a431e861299f303c44e54cf787122a02545c741151533d665789c099e733c43cd87ff80a21ffa678c223049a0a02677c33b18620cf2676c5ed0c3133ae0288237051133a61448209050d323e6418c8f0cea201a08ec53d01ea04740ac4ce78cea19bc2fd88010f4a12ec07a84dc99cb259400b800d002a228248ac94d1229271e38f89c6988b337c6224ce385f60a22670cc410d0e241266fc6830d1233764b08017001a005400c4c45932225643438017001a311266dc72b153133664598683115d335e17983b699ab08d41964cd386ee0dd43db4cd1846a2f8a113c2270bfd333e0ec8ccd83720562665c79b0fba0ada62dc6cf18b612643db44db9936136c664ccaf1959331e140801f050d331602e8284998715e42de4cc18bca189a13bc27705e132fe3c0878d131928165028908997b11e423f86cc9977117422d84e099730f2c1e6871c996f11e423e85be996b014401382889967259c3c088f69963123c2bd85ba995f136c23084dc995b1e84408857c9017326c3da87bb1016205c2c984b7140e136c230857c99571e343c589889953326c2c94ca787860efc26e4c698e8218f46344ca585e60a02651c9530f12257a650cc9f12121df44824c9f8f021e2c4cf4c9d8e3e1d5a64dc4b90ace136a552c4b90af2161c2b74133954a04ca64cc7b50f6e1fa43cb84bb09b6137423083e2992f06c40d987648f9f1f3c0ef4c9588fe11f43b04bf387862fca649c6990ec1316e36786c7091e316a648c69f0ec5323e641860507b6201a646c42b0c252076461881c991719d43fe481d801a005c00a881c99131c6c28d4c8780160452642c69b0e5e1d82641c66f0bbe17fa640c4b90af2136a63fc6990cde1b1a5b5c3e716d531f61f3863d0c2131ee2ff82810bb6092c3184c798d021d5a48ac00d122931de0ec815898eb092c08d8356988323e46204c35801a30d2639c03f007a056a638c3fd0d2a18ba637c8df002e003400a885898db18bc31a82ed0d7931ae1e7860098d3101c2f48adf0c5e0bb435e82730cc2083c3094c6781ee03fc4e04c6585fa19dc5b64c6385c61aea630c3d50c01317e2bc857b1001317634a86c698b71a644034c598bd21b3c366866d0d2a184431783cf18af0ff420d4a778e6229da5fac72f17e931563d187f50805314e39b82550bba189a628c3d51619313e0e581d30aed31362c3858d13f1312e02b81db02bd312602e828896732ce428d4c478976047c06e4c45802a20a2621c4bb09b5310600b8015001a211261fc677162130f624789f89877160c1fe851298731c5c2884c3780ba2b8a61ac017002a20aa619c05d0a822b8a48ac017122930c6128824d166130be1268223050930b623d87bf080930ae33685fe9853185c309846f07ed309e04c8310984b1cec35a862e98470724073814c82df0aac0b782a898430ef4406879c94db1c2c5364c1f92aa150c4434bdf864e2f7a60acc1512a9307649c853f12a9) (ReplayFast.packedGroup 6 0x3a14558832513b53a663c588ec9d2f064c6374e958cfe1d52749c76505b61d82748c37f05760daa747c67d0c253a360c9836c9d1719941b54e8983ea3a1e04081a89d0b1e2c343867f18de064c3a9870f1ccf399c1b64e838cfe31ba740c05d02b939fe11982250f3539f6342867d19c939ee2c484ff1ba2100c03087af0ff139e61ad83509cef2a5c4e94e45862a1cdc12a833e9c0b064c0d34dcb832615da692c7171a492fce1af807102f124b65f9892c99231ccc6484ca780ae372a26dcca709b5150602c85409aa30f046a84d418e16391269ec71f1a812aae3a28aaa988f03d46234199801e0662697c4c31c0917ce2f98d3c997b012402586328d27120c24386328d1b1a342258692925b11f44964bfd992a2ff264ccca71931324664a8c9097e333f45f844df89be34ba405c47d101527ae3a089ea93f732f44fd44db88fa136a72fc31515f5371601e8dc48a83150459d4e41877e39026d6c47f1b5930f623c8c3c9b6f11f46db49ad8e7226b23cec0410f3935ce39c8d729a6b1ce469a4d39807e34e2307c71f0c1d286607f8a18977f11f45df4ccf8a86333a610c7e71841313623e8c4c9cab0e9473b4d7b8e6a35ea714c2411c511c461ac87109aa311f46a84e458e2e3952711c3591c45050600781409b2b0d6472f47e9877e1fa26a0c00b1b2929463be8a509a2b0f0c6a04ae5914a3452517ce35145d2b4e5698ae4955715445554c358c7e30d2015c35900552e4e31e8b92988f0c746234913864e244a5d6c78117590d1e38a83469c5b192c7164e058e42381270dc7851c3538ce39f8e329bab1cf46ea4b158e8a2c5258fc5e9163d34f61928d3c954b1d2c5524c7d8bd231f25b5c68516d5336e2918cda985b010c6164b1b8e8a2c6a6f0c7451c8937763208ddc99bf1a0c6f04c798e3e31e265fc68119bd281665f8a04984b17bc612485580962152206c04b0819102e025840a9cd325a40068e689cef0eac16e834d1ceb085c13a4dc580ae01446e24e738bba3182738c0c700f913c61f584f09cdf124c20d4e6d87fe2522735c3d9047a1802734c969002e0054411493583a615c42d642e786fe0dc410882be8333066419380130012115449a82e706e1399e1b8837f057d39961ff8d7a8d9702e405b86ca9af735ec2814e298c960fbc7168e290c29398e13587431ac139761848e0a97ef0c245fb4e1f86fa0c7c1a74a158e8a3822388c6450e8609ac20387110c6a0c241818e5c8e2309ac3228711142935462c485871aa12b4e3258ad28e231c64388826b0c8a387a730c6450c61397e7268d6716f9358631f8d609397176c38089cb0c2d17ee11585fa868f1c6c1a3851a9cbb1c6472d402b9456099c1818e5d00560aa2729c37d1ca527de71a89f68813012c2044e5d813601ec5154e5b96fa2f5c0544e59819201ec1564e57863e099c1c7834e9cab13ac277803701be0f32729c31f049238241a84e518e361442727c677154d39361d983b506063762725c69b1a91392600580291b5600dc158861705be17a413c4e478be209943184e458996050c28d4e43892a1082720c3d307b2270271fc353039e0d3a71ec1d30a3538ee08d8b6e9c7319dc4e24e378646052271ac04700920d4a719c26707320d3a718c2a900560aba576c32115d938be68c85029c5b01bc1f784329c13039c7044e1f9c3e0d3c157807516f9388e18f837d06a20d3c1338e23061202a40e4824893d7101c60389eb0a2138ae12082b09c5311b42594e2788de0fea712c6950c65388e6ec83b09c43101c21a42e785ce0afa70fc04500920aba70ec37d0765386e1c586b30ee938663998cd30f6e16343b24e178e5e302a0a0c32316fa05040544e15890e12143b94e138cc21afa708c1190a01383e29288fc828305041a84e0d80ee0ac226fc3c3077e137a705c075056138260e48148884b18c421286389c0f042c2ab84ec9c0b151c2774e038b321dda700c32104de0d4a6ffc17d005206026fec00b04e900b601683fa9bf70c841e440c9855203241564b1b86462c6a61ac5e9048208fc1e486349467229c61a434d94660d326a4c3ff0e62162431186fb0ec11f0626185470e4235220e0c1c10f8118de3a08645080e18da6fcc22d1171282e2a98a0a9b93372419f4df7846a0c64079832c99cf137438085fc8bf717ec67384b909b91ee63fe87b90e921c1a6fac4930b75345e2ef8d1686ab0d7c184830316fa02a409d83549be704dc5084df1827e1d142a589f49bdf1cec6f74c2b985637a255fc743157d29466e9873b14a22ac41c58aae97c313ac27783cf01e22f8430047e98f2a1fa41f04def8d6e0e2c3ba4a5386ba294a6f6c35d027606026f5c7d70f4537a6390874e9bcf1df46f2c73b14a1378e115879a9bc318ec2f48ddf8e3e18426ecc1f51bb1377635485ef180d376e35485ef0c6104d609a81789bb307940544b938bd22b7c6968c06955f2e4c6e98aae9baf02cc05a86ce9b670e2439f83b5076636cc5564d3f880e34fa6eac59d0f061dca548c7231521374e357873b0ee6074c3ba4dd1816a02c42df4dcf862a2caa6e6c3ff0a09372e0ed815c8f3b0944126879c9b9309f40ad4dc783a2051a6e1c2210c2d14be39b81270a5e0ffc6e14dc586361eda6e1c33f0e0a140a6e0c15b01ea03ec3cb4dbf86360cfa6dec7330c6a092c51b4dbb8216))) (q (q (ReplayFast.packedGroup 6 0x146646183591e1625744b28c0112d23c444a8858907fe255449c878d0ab21462788c483090a04fc1a38e789e1f230c786c3591c3d3c2e4618483090e09ac1a787190c713c2607980f90f493c1e4618483090e17a431f862e9b1f144c6c784ee961f0dcc49848c3961e230a782c3ff09fd3bfe27e86289db700cc2794c0b879e18125dec485090e0e0c3bd4b99890a121c393872d173225a2173c2e706d92ce62418485090e2ce2587c96518161c7c47c8bbd0f1a255458788df12c20bf41168281049609544ae86930c7a24e42498b450d9d302e4b288f9177a1e344aa8b0f11be258424384851d9625a4396848312b208d45978c0b12ba0bf433b8daf168e3b6c6d885ff0d9e092c00e85db0e02124c24c848f0c7210643a08e7b12a1302e12a8c0a9db72cbc5a3801d1b5e0c54396891108ee3b6c6fb805706ee1e725decb0f11be258447c83150e5a09ec36080a7013a2ef444383611db60dcc18883b2977b2c3c46f8bbd1dfe3c0e11689c8977b113c222896512c2121c360848312b208d417e8e390cee1a3c6d7895d0bfe1d4412585db17793bfe4b28a1b129a03dc07f8eff12aa053c58788df12c22444428871f0ea219b417e822d1e0333c436782890f2a124c24c87a900c13bfe47c8efd890212140ff85d49ddf07fc1da4b0f865e23e44b2896104f61b04488885108ee113405380a5013a113c2408485090e3b2c1be831f12d20db41b582b306220afc17e822d0026081c140828903363b3c4aa8bc11df6221c02b8b0f1dde3be44ae869b04a61b1c33c8d829ddf25843a287431dde254250ac34f142a0d3277dc35b03e20ec2587c961045a0bf414082d70512259448888510ffe015c5878ccf0b1a076407e80f30b7e25343cd848f0e421ecc03f87570cda0b3a77cc483090e087410b86389bd737ac12f4c01890a121c6004ef781e22cba77ac6fd19093bce2f0820c9de3085c1394eef9552257276dcedb16562542776c11b0a093bae37d86249dd304fc1ab4b098e8a2c2260fc7210ead1eb603087ad0f452f065e08c1e987330e431c4ee784aa0ce2772c70b17793b8e24184850e121c3428d44fb89f6189a770ce6b02013b7611682809db7120c242848713a60cec19e895d0496046c59c4b0f90a211dc3f1496191f22c3c4b089651daf1e2c3aa4ed38906121428e85310a7a3b6a740c7090ea130761ad874517a304fc5314bc18906121428e8bd096e30df41da4b0f889a3b8447c895912c22c3c3708b710cda11342278481090a11144b28bc11dae25a44e7895d0c8230747678a32983b08c449c8727162225343a1891110a2120c2438955183a347c4e686050bb61c041e9863904960a0414282f505f601742098c4d110e13fc6f889509783256411888df178225a476e8ee31d0224e43208ed29d0325645888e8112993b8e3968231090612142438955154e257432089cd0c0a24e460e85db0e061bec38083d50c723b8c4a6824b12a20cfc261811b0a353b764b488df0e5a08c476e86410e8224e44a8852d139a181437d870107aa253474089551dc7162453b850109fe0cdc20982849dbb08c47694e81890212142e785d50a8e155428e81d712a23a044434ed7890a121c76e4b0f96e2258477188f91dae25643368481090e1bbc1798231161e3b944ae4b0f92b208c45874ee5954e2562587cb0f0d253b8e2268ee1997e25925e8cbd1182914660ff85189dbf08d41424edd87121de276dc951129a1d144f04ed981aa0cfa5b8c8c312c22dc447c8ed78f1625925b8c9610902121c47c830b16e21bbc4ac86431da2257276ac75907392e665cc88de9da72a9c4ae4ed18cda27125b8c64906162dc25e0c485090e2f02766c31d023e0cfa59cc74116713b1e38b851a9d8b121c24288f912ba38543848ecb12d21a6c7628487090a3b2c4b484811d9e3b343848b451d8d3b3e3c681f90ba93b3671c89589d970e0c764c7810ef1385647c8e1512d21a6c71c89590e3e3b1438f8e1512d21d5c3a9866d0f1a3b1e4aa823f0d3624444288477064a1b1c36282f305fe0bdc24784931b0624e41b9864b06d6085c1544ec580160d6446f8753075a1d5c33686c7013a111404381a901e23b0e16389c89c2b1e0470a4e4d8496387a6b3cd67146a3932760ce3f1cae02a275fc8d3119a27bc4674ebd92de03f444743418016004c0b1811486730d0437c83389d771d0c1378d9902c60d3a75cc1f303513ade25b81270a053ad638186f506752da65b487649a03340407b8796978f2f1c4674e81824e3a02759c3e509d52cee02d8b3a9d6309541ff87390a5a274c31386290e021d7c27f4eaf8346069c06080868bf703f46aa85fb06593ab618082f918993aae63c87570d1231ba754c05d18920a145538605044e0be41ec8ea78f2e3a963ea825e9d330e0c1b54e9786fe0dba742c8df1d0a07d441f8a351d0a237c41f81e515623a647428e9703ea0eb441f88df14b61c3c3a988ec9d471bbc23686ea9d2f3a5c7428ea3075a1d544764ea39d0a20fc46f81e515623a6674c83b29d3f1c8c2798b490c8e349274bc1931d2e31bc34388ec9d2f19fc4764e859d0a3a7c0d48083034623b43c58e951d2d3a7e74f88ec9d430f5429c8ce69d3f1e2c3aa868311ce08ec3368e9d81e22f8a742c83f11be28d474288ec9d37064c0d24e85907e237c3c58755076e) (ReplayFast.packedGroup 6 0x3aa26e3c77d0ea5370e2f4872d0e561c8439288fd11aa36d62618db3863e1c726cac77d138d36266c488ba9b1f1a1c24f86e89b13359c2a484c30d261c8448082350f85359e39588fc9ac71c9c4844d47808e012c28b4d41946a1ddc3ba85a70d6602a260acdb3148130060c585aa97f3198422b4bc5837205725e0c1bd1b252ef608d8b9984962df61b9834c8a77083c139414d8a7605325bbc32711792d366e385108d27130c349407b80f6359a59cc07b1d811c4603d8710945301ec51441c180f607021aac07b06a92c0603d8e22828301ec0a04abf80f6396a558c07b1b292abe03d8aae94cf01ec6c44a6180f63762528c07b14a1296e03d8abe860b01ec182400d80f6003200ac07b0029005e03d801694ab01ec5be40cd80f6033251ac07b16ed26e603d89b8945f01ec53348f380f623ca4eac07b14c125a603d8a2e92cb01ec5a6496180f62ac24aec07b13a9256603d8a5a92ab01ec51a40a980f602a24a8c06f07d23882250c8d50e6e240a034c06907d2128421c43f3821e0fcc276494d879e13b249ccc3515b924463228407156d230e31f88c291f313ac01b84ee91bf13ac2778a551a8d230e2f48c3515a63962453c5e918f231b2443cb450bf9214617486bc9033038c19288588f871be427780f106591a4e2a489a28a331be466a44878992372a242c11b14c5120e063807889031904253842e88ef0fac276444f8b7a11742df4445823610b618f8352868f17c438b85491496011c6a041718dee1be407e8afd065a0f3c6e1414d87aa2bf203dcb9900f5039e1ff8e6e80f701ec47c40a78e8a0c7c58040a58d32197a04ec0b50d9901ee4b28485090e01ec765896880f70294053895112c20dcc4b2848309021214222837d11be2af451b811b04962ce42898ee312ba1a6c5fa825b04b21bcc37d856d0e9206ec073814d02e201ec11089c9013a221c07e88a7129a3b3c26185491696183c01c83f8813b03544a884850906046c289891110a2053c2a58131129a1f0c07f879680f7258408d8b3912ba1a6c24284830a26147477186c1118624444288445054e0aa4216864f00f6153c2a5806b12aa0fdc61e8a8f0cda18645fc8ec680f724e402689611222214423b809d110e01ec08f801b1ac61e9424b88010d8a118c210417182e225920a6c37d11be259407889c9044205340b8c3a30ea50536461809d054e0aa4014842d02e201ea073c96512c20bcc1d289e70d8d029e05280a706fa237a053c0a5014e0dcc0738887024e2af2073c9650f1a3bf2053c4f712c202941b989651186120c2438955182a29dc2c48aa90df61bf43a4874b12ba0df428088df025628dc12586930c7e19144ac8939014e19b47728756814f214423b85ff0bfa08ac72040a592ca230c07387090e2605344b480a7110e0d1c3c680a512a2113c46f8747024e0c5419f824b0d2618fc3228db4889f05344b488c306b21d0c227895c814b029c44380e70e8a237c4b0814d12d21d044ae869b12ca0d1c3c689550e261c243ab866d0d8e2a3c2498939014a253407e8ec2814b120c05284850a92363a1a3c7090ea62592053c14d12d2039c4b288c306be029c3a2874312a22574227878d068d113e4b0869b12aa2f042c48d310df61bf43128501089b092c08d834c868f230c1af8eee829b259424284871d91029e07388c306be1c544b28961089a029c052844f090212141b5836d1aa60afc009819b1d9e07c476283b10d2619143a082a3029a05e40c0810b0ab5039e053844f068e14645de89691802039c70a88c306be11340528e2906d60c94193819b103207c45e24e29814e113c7148ef9057d38a64b288c312c2113405380a5089e0afc0098ec50335039e461835f12ca258422680a7014a113c24084851c52308c073819b1d9e07c44aa83b105e6394c1b582bf1df23b12729c9610906121424387190e3618e4288895d0aa21a6c6b589389c53029c2278e1586da0dbc19282be98030d1c0528c0113e2051c074836c98030d1c46f8bbd12d2259428c88c30906121c600895d1e0e2ce434986390c8a1c2c38b8db51c231e343a94db592a2221c22289550ac2162446c894d09de13ac6da88a698030d1c28c8bbd12d23b4c46f888712c21a6c4ec8259180225442988e1512aa16247084e1592ca12042428ecf114d300644388df12ca258436088c312222144241844d014a027424284f71ca6144c28d81851802132c261840f0a9a066c4a68e15188e206400d8e290f4a25643fc84011b393b4e44388df12ca258436088c312222144241844d014a02742428127023e254472985130a362ce460084cb12ba103c2a6819b0d36385440c801b1c5225646ce8c090802096430dc7a50ff114661a38519089e354c461835f0906113405380a5090e0dbc1b58719064a0c9c13c819b0c5e07c430d45198496237c443851912a2049c5a145199186120c24284870a32394c4f88c010a36191438b8c069ca7120c052848506da1c6c19381470a3530064b28483089a0294240848513e2144c28d84cb0986066c76785628a33029c13c884904320daa1a3c96112ca30044b488c306b23c2c4ae869b15da120c24084851e1e092c60486250c5225642ed86fb0e021c7c6428519110e3b4c7298de1068e20641a8871d1c5a046c2618939129a03f457e841302b5394e46183591ca5)) (q (ReplayFast.packedGroup 6 0x16ec0eb86c317451f0e39588fd09861c843e140699ace23fc58c8d630e5a235403488f5120e3c863938f1f120a32844e34f1f8e3e34a62498757184b19b417e86ce80d304fc2038aab1a5218f456f8ba9184a1324024827104de169c1e580a900d200326f5c0411bd5019608480651e3b07bc0bd4ab58e462ad26b1c14d10f92c666b18727029a225c3958983163204fc392835b14c53c6e1ae826b19ee358454083529e330d74135834c956b0fd455a4f1784d60d5278ac5a701513c4e18786f09e2309ac1aa82ae9e1f07ec0f480a8975b08d45d64f0d8a9629fa783c01511013be60be8183027a01c40544eef8dee1bd426e832b0c013b160068015002e20a2760c6a7000a20924dac30513693ace06886ea9c6f09bc31a4e319c6a28d44ea4a5984c62962714c0650305342e0398d0a9c4b01cc0544d0b83de060a67bc06b06ba09ac1a683531bce36ac066817898c318fc5694c3b80d637fc0bf80cd006a0a9a5d6c6f518c12c0e12583fd1c490d1e081884482e3168c3bb414d8e4a05340b887290e5a2c0c3c38347122223a42ce8bac868f05c40a68b03068e053c61d87871e1d30ee3c3872518762e5a635c35904d62c6c388863f118630d401580c90e1e2afa61dc26b07120d645d6834d069e168471b4bad87121dda42ac53d1a151dbe31c88550c6105c60b8872d11a905c6483814d068e1c9c0a789090efe38a467b414d868e1c9458187290e5a05340b888e907120d64576876f133225463c08c148edf003c003882c82e3053439683470e4a25444768725068e2c0c0a6895107061e046f7872d107e2e5c39287770b4e28a405483b703ea226a0a6c8ff0e52240c483872d11aa2c0c0a7834719ee1dbc47d8bad068e150c37b88f5029a240431f85e902e12eb61a3826b16061c9432284070c6e309431a86b70be20afc06948df823630ea3b7cb030ede237c3948ea913312c061ac8b010092387a55dc6810c312446394872b12f9237e3b7872d11be23941a3872512a1237e396876f1606237c75488ec91bf1c941a38b030ede2aec3968bad04d60e241ac834d069e046c0238145145231aa286c35904d60e241a6834f0e1e244426187810eee143446f4de78e3209ac31a8e31150131ae2a186f507660ec43c081d713260564078832b18d624825d6c4c30c7e17a43918ac91bce23b441f8781175a3b1438e8c0518dd379e135838906b237ec1a74abb8ede0d1c3928b9712a309ac786491184d6130c2a489111a52101c3228d470a2218d461285a30e3217c465c895100191dbe396872b0e522c0c1a38725120623f446a8907098609ac3908d410ede241432186af1bb632f46898aba8edf0d1c581890711fe1c9439489030e5a235439588fd09861c846a0890104d61bd43b788f509261d5c33686cf058e17fa6a0c63f0bd22b246fd871c8edf1c842618549080e18dc288876f0ea52aee3be8d410ee60c342d186ef1d46032c0068aba955f190c3578cbd0e562e5c4c0826b0efa379c3198dd3073210241828aae99ef1cac3948cf69c070e4c18f83569bf709ac5408d6099ef1c945cb897d04d60e4c18f8cf706d9362613380a89a9b3b8c30b4cf79c120d5a581c3470e4a2c64581826b1e1a358a615c4c30a923aca0b8c71f02e12a061918dfa94d3101420d4347868e1c9c4698d890df223445348ea9118a03f477c4a69868e362439388d31dde23424aec08303510d1e1a38d891c063b043c3872b0e5a33dc3968787185616745348a8107120e341c588e711c220fc6a6895d0152236c254854d0bad30ae39586f912f608d46158afb12d530ae3c386f518553b066c483471c061c9c37c89a1132a1cac11a89831d822bec4bb4ec18e42130c2a387c29c073c1c3c3872d0e5633dc3c38ec11c063c3e1c18a809c071e1c39587290e4a2e5c4be83891482380c35a8f0a9d831c7c7604cf791da33dc4c04f0b801a005400b882e9e0f1c9c4d0878d1c453bf600a800d002e22f277ccb7b065938861168d64868f38841a34c37801a090a1a3c347186e362437a8ef912de08d42ff89750cda1e043aa4ef99b1225d4777c7811c453b9674288ea9dc70fd41f884571d8f005400b83c69b6b25342104c37868e1cb43948d891b6a3b1c4c588ed13323b3c61b899c9d9f1e143578a40986f264c11a872b1302130c2a1872913321bd439286c10a3203c430083cf1d9e251c32a805d186e0a141fe824b0c6a3b4e38584f29d9f0f3c2a484ec9d93005400b800d10593b1e6c48ea98e4237626dac3470e5a1cac39487250e463aa447689991b6a2602754cea91b113b163918ec18d121d3a754c7810e461d4a72dc6b5148137663c08752868f1c9c4bb87271b1226843938721068e327c3a943478e4e396c4ca82350e4a2c64581872b13060d1c4a48721126621cc3968dd89cb71c9c3928b1916061cac4c187211b690d1e39084c3068e152438e8d29064223e44114e598bda1c72729c77f1c5129ce18f8a729c530e4c5404dd58d5e3752711c71f0ea527de13789f69b13362447d88bb1c4303f437c822d065936266c4890696ab19045aa4e1587da13b26dac5e91b69370e00b881a9b1322ec6c48729120536266b18d891b861cac39087270e4a240447e88f51c2a328448286af0ee6168c3a78ce1920a19fc6704e15846a2104478872d0e42376628c80f3168a) (ReplayFast.packedGroup 6 0x24d40bd83571bfa01f2000c00112110d1e25f80d50a050bae4cf8e391329000647f8b3b06ba000442183470b06162447e8745027e1544521840b0a36378438d83cb05d622721a3c001120614741a3811b027e23f455788fb0aae373447a4aaf99b623f21a3c347113929c627f86fd0e021d945cc8626868f210c59d8347155e23ea1a3c00112062cec1ae84d1068e23f42ad8077144a0dcc518834d04ce210c6fd884502063622512c07710860d743798aa90d2a24144838a710c9a37ec53d83050152289425586830dd937ee03581091b1329240bc81e301510d1e000855108162cec44e835d0e8a0c7c71a8a71014e0e440548a4314920bac1a34aaf86ba042c5248a71155e0e440544aaf86ba292453d87fa921b0f2c4864a4980e207bc0bc42eb82120baa3fdcbcf1b120d321a9c4b50dfa1fec28d42eb827e1d141ae8e3506a20d4c5578a4904c60bac0bc806b00e20f2c71e80a89b4b0ffc62a4da1863e0dac1a78d9b85ca39d259dcb3b120d35e605c8bb09acf3744144491b87820f0c48d858909fd2cee44e88ff121222ec28e80011206210447888f7029e359c47e858903ba23ec2ab810b0e4223d41ff8d490a0a2d8427f8b3b0d421a8c25a86fd09e629dc1e781b91b4a106a0eec8ff1212162445d8903065e336c0ee87c591fe15e42bd884111e223dc1168ce91202347c50787fd07be135c6bf41dd953e16f42dd8d1d1b4202e43e287d103b9359e47f88bb108223c447b851d0a9615446b1c8fb19ef23d45d6890119d31c7c3ab87530d061e4a66ac173035109d63fb827498d700fc021850497ab0e3c1a682e506d52e8e0228e2492bb1a0c3238612902702fc0d447f786ae085c1b544459536068a13ac35706d60b9413a41758b12336a000c001113905ae47e858904d61d0c0ba86fd088a1402000c8ff1212000440988fd0b120d741358743063e10b471a8e3f023605ac4da87930fee155c66d88fa90270d741358743027e152c2a88b1b1e320d4c5e888fb11ea21144e18007021201ac67b890102f2190c0668905054e088461f47f78ab6286c48347e581aa04020bac58904d61d0c53b876106e61a541a787190edd000644e800102ea23ea283c813104e15fc22086a482eb1d0c18f850702d205d2283c10b120e04be3908a1b03461e4c3ab819301bb1b04670400191fe242445d851d11e223dc30e832f00020374207855111fa162462a8cdb08061fcc3fc8c670fca1d2453b8e9303720de206ec51d11fe22ec47a88f1108223dc5d6890109a2156c4838743027e0c7c0ba85e90e3e1c74265850701ba012413783cb02122e8a06ec71f0bd22ecc4ae863481b7062406e400191fe242428e861d065e053c3fb840f0aa223f42c484b718aa336c20181af0fe61fe43de87c91b4204bc6578a070002036c66a83e28fef134447f851d0c3a0cbc2ad88f509ee2f5404680b700b62cec67487f7050d2f5628e88ff11ea2424478884111ee2eb448085e909a2156c3a1831f18d616340d886f30d2a241c38f871d0a0e18bc31d879317aa2412635c51d11e2210447b8bad120207743e987bb120e17a438f871d045a0bd428382811a36092c6b586350c7624123fbc25f080a1fdc3ec4c678b7a113c2bc880698ab16246454c2588f6315260ac03f00862dbc42d4bd58ea2124c6124bd18e8638025ddc24b1949257631d879312b92eb611a83d50c022c2c62885df0bc2319a585c3d517762c2a5d1c31f000e3a1c58c4aaf82d22aba5cbc103021220ba5aac4c51b952c6658c8a7901512c663a18271071e0d5a0bac175155f07bc4b44a498996050c0778a9b1bc127de2f88e3692bb28ec3a8414d802627da034c06912221ca439688e9029a22443928aaf0e5201a44814171831e03ba034c72d00d205c4476450d827e2252034c0690a1a257409f8a491e3125760b8895c80d305c403488d0955f0d6c5e84769883a1da402f450d8e5626040b8c72d02e21c9458c8b97029a21ec03488b9107e23543c08def06be3c3c286838d14520eea286cad51e2a1dda0b8cb1902e214642864a4987262c6250bc13f0a9637c46bc83c893871c3c38c826b18c237ea286cb19072605c4286813f00d23c6445d450d82e201a458c872b118e2abc4bf83930e5601a4463826b06ba1bd43928f19069e2bb409b87190e1e20bc630897b0cee270a0b8cb1900d21cac0a68725111621e443e83891d9e0d644498bcf18d61c44447850d110619dc11d8b11111101a60b8872d11da285c395806902e20d6c4c0872517a1285e0b8895d829a22520b8cb1900d21e0439686f502e2146471188e70d8708d44e885fe8a330e241ad8bcf12a105c63618b1900d21e046f7872d0e4e0534392887b0712396c3bb81710b4e1f0c3a9870f0e3e2f5444780a90a3203c443b8a6112b91f0e00680171e0d1b0e58c80690f021cac0a68b9711160e241ad8bcf182901a658c872d029a01a46b386c30a9e21ec72988948d87241c6b38069029a21f42a888f50a9623ec3618bad12011b0e6b38069029a21f42a888f51e4223fa034cb190e5a1cac3928d6300d223f446a859d027e285c289871b07262922034c90700d2240411a88ff0f8623ec29a86c311ea0f5477746c391fe14d40348901046a358c39588fd0e5a235409f8b190dea101c5d48d9b0b062d54482851901e23bbc2ff84d70b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x46c5814b0b8a6a310c47e8315108223c4783823b150e23d458587a50f2e1fe43ea840116520972585c2590416240c3838741080e12d42884b038a262ea41fe8b2912052a1e29a8b0a926b14d442088f111ee289413d814f146e2af449a858918aa29dc09686f3150e2c0c310874905b223d44818d790c7e317c48087db19ee394e104825c926b23f429a8abd023628dc18a884111e223dc0a78e5319d223d4480823b1e0e272407b8ef504b224d44814f0781fe3552690c0f71a413bd63d2879f0f2e1f1c098808f0116347470c874918bd353e23f847d0de5180e47d8e01062a1474512814f11ee23c44208ef50ab623f4207858918aa2a64096812b1cea240411d832d01fe2a1c1ba8d790af615e426b8d17141e180c20186731a9d2a1e2c48a370de62c0c3108a869607162451b86f3160618844814ef58a3a210447888f70aa223d4674890104760f544e48b110c022c2c07f80f70cf615e468b4e5391e223dc512827b19d2240411d83d51ca5352e1208d4a9c03000446a4d4b847e2162512ca2511fd2da65b48abc944b22745128e01120e1c846a58eef898a3bb639087530eae03743c94ebb86d63aec1b84ee18be2124619287c4888730f43528443104e12443d34ecf87de1852063c69b018d2c0e28f8b02988703dc6214ebb8396066a266c32709992eb62998bac9cef19fc48a47e5849a1f926bec69b0de52c0e51b8c5516061bca6b1c2550c5227641fe8d7c944b23ec00088bb0a6a235442088f111ee38040a78a2506ee0dd473a89011ac635e42c3875d1c79302612a8c089c7b0c5411a8b2f01ee03fc26a84d90e0e0f6c68b4d63908223c447b857b0af208d459780f701fe135c61ccd170c01289647d80010a6a2354420814f1cea24046b185830b1223f45128903187238f447a4d6391f614d442088f111ee1d9454b86fb0e920cec19e823704a209346b1812b025a1e9462f8d789ac723ec29a8907152e0cf408d8e77120623f449a8d629d0f350c19d4a258bba0954773811b0a260ff43134a1d943a00e421a4237846e2892634c287198e018261cc4071752046c61c495d8e3e257261cc74106720cf412586ff152e1d8c2c18695187124d65d48a4b15361c6c49a495d880e1d0431e85e918d234b44ae4e518e2a39420b8c10302e13806700889c9cf700fc02083389c0323fc48380011c0222ec28e855711ea152c47e88d50216053c3908589108223c447b84d119d224045978e7b06ee0dd409781d70eae16fc2278d93092a338468f856513f139ee2c489ad14ee28dc09586fb049a3b8272dc03307f1380647f8e011175394e5078cf69c03380400088d506ea0ddc28e88fb108223dc0a78e53081e154447e858919b60cdc6bc8e5b120239d667489069cb712dc11a8b2f1dbe03fc26b8a0f1cf535e62de8d790b7505c6193813902e1380628e800111ee23c446a88fb1736394c207855111fa315420187f30fea20847004e538a3a241c6b1c8f111ee21046b1461b8c36100a71ec23507aa2cbc585860101ee03fc2bd85790df60f1464a8d1697170f6c5c58e3788ce1812712c193034534b631a862f041e34b2278c0b709e138062c48a77152e1bcc3a4874b0676201c1288cb10d4933de1ea86051616180423385790df6177c2f08eb50ffa1d8c16c87d704b92e1619d833d02561e7258cc695049618ca512c3df0c012846383875b0c491fee31086f282e3132c0b8400180022422213c427081505ae7398994818f189437d8c848003000447f407d9dea1402000c001120d0196508810d07910006032835d0002210c063807d11fa14a40b540c780ca000448180c711fa22741ae85890a52299c47a8b190e121c4c6a588fb170a0d742c4852914ce23d403b818103de078c3fd837314492c6603b8b190236336c28088fb096a30ee3908d4a96330d7458c8a4302fe042442240c780021d14063889c94a709ac3a1863f186a294a03ec26b0e860d7409f807d16363c645218c3b0791031e1ae80c7020633da6fec0771b9b0fac325843499ef0d7409f80c700fa290c08483c8963304dc081817e94cf0ffc5334aab9c96206a538c58306e61d92533ceed14e11b86255843680fb04fc533406591fe01f403286e11139204e0dc85008dc3240c000890702160c7c3a188430e4236ec097875714f21d4c27781ef08de02a43c984c5188209c43708dda80cb019447d41dd9ba20a1a032c907113a0c7c421807d1206000455588fd0b12336c08d8b1900ca204c0788103108a3aec1b981dd14ed204e0f78cdb0236204c0bd4aab8a6a22ec42088f111ee2aac67b44cf8aea133a555c13f063e2aac5d48a9b126b24d41b6407d80fa23fa6c4c2fb1acd031e3a2813f14ce031c0bf8d89081536961f58647085d36260368a80818f1d1409f817f02fa031c4b44cc3821622725ccc5890a0101f648388bb00fa23ec390875719d219b44e7890088c7118c3f447c58e421c72278c0bb0b7d0e3e39184f080fb01f445d853501e208b459687c5120d077637f832d19d22dea03ec07d023604fc0ba88fc80fb18740a7807d0a6a0e3c47e81dd120d0e3e3a2827480fb14d444e88430c3a00041c7807d11ea369447e4275863e09d21c7c391071e02a45d18f1c9677161c6614b158e362a0458a4aaf8e3e185a03ec13f0e8a102c58a89650a261c6c051809903c6) (ReplayFast.packedGroup 6 0x43c08388448a670f542998b0d01ee03fc4058a869eef240411888ba9eeb070c0a44f7383762af2370c6470dc13dc60fe8f0f00013dbe39583ff0c4d2f160d88bc4817b016405e4f6d898a3c8a5f3c32317cd3cde7718f369ed708fc1544f6982362af27b3c71309e50f061e083bf1cde242a6f1c23d1bc508ae1158b029ecb007c031480b8af615e426b880a9ec71c34384804b0a362172060c1a70182068a4edc9db01513d862b885b095df12ac5774f5f927e339c4c24f3b8992168c79d4f5d9dfa19fc4c44f5b997e311433f89909eb301d42194f578b06336a7aac393069d3d4e34286470dd13d467458d529e9f2bd43ab4f4d8cce0ba435d4f2388ae00547914c438af6310a7a5c1cd0ae616aa666c1b119990f761ee87069e931cac64549fd8ae627f27a3c6671aa50f7637a820b067d03ee07d83dc90170f14300426184c2087a238c7630eca0b6440543f788e20fda79cc3e71e713d164e88ce787aa14e4588832b19cd3d0e4e88b109103003c003888093db0cec19e825b04b22cc2295c52b13d935ce2c48d7281b303cc06c81589e8319941b84f3f864e0f2279ecd5306ad3cee28d89f10aed3ce634286149e6f1a143084f358bc6188a799c06902653cc6021803d083d3cbe083810f11793cb672d84ec9a8713bc27588f9020e0f1a58cc1271a862c6419c4e8f8bd63a3a51bc3eb0c96291451b8d329c2b043470a4f2b8d36188a794c039078d3c9e11489c0944b01545124e838d0e3a0a714c10d1c513c9602180410c4d209e3ed88268a1b14344c045f58cd208742fa4d438e66350c59544cf81da133a791c00d002e32e2790c20913913c6e0d78c970dfe0cf21eec3dd09c106de34f82511d0d06d60db81b5152e0cf2788c0f11c4938f60348e3c9ac71cdc6b14d0181fe340268bc7431a2d35063918d409c6b1d0c71a4b39863e2ce2604c7371811315628f8c549c631cfc718414d8e86053259ac64516693326236875498cf1cac6644ba9807a2ea25b4c06916d12e1639c8b84888711fc22146f7996e319a066c35d01990d4e37b83529a2f0d6478840c78e5e031a49ac72f12691fde19087f6878b0f1468b4d418e86350250bc4c3142d38d631f8f1a967338d459c4e658e6a3992755c71f1d5539261208e489bf7001c6fd4c558e6231525eac31f17a938c61ae8e309e2f1d0c78b414d864205326f3c7151bcd2cd62a88b3498c317a46304f1d80d22d0a53fc5e914fd148639a8520984b010c6124d758aae35d269fc5491a7d138e39184e293871c544e14bf383f62fca55ec069157914563a28514953316cc54c46038e3e180a701c73f1c0529ce39f8a7293ef1d0c4fb4819863e206273ec6831cf9396e2388e5a9de30b947784f1980e20a9a71bc71f1c6d3c5636386cd08be126a77ac743069d14de3a4874b0dfa14da63acc7502b92b863a28ae09013202412e4eef80c2201424d4dc3802a00346e14eed8cf2270273ac3bf078a17f2705c05d050d2dfe0368b7e860b19341828e0b0151033678c80cd03013806038818288bb11746564cc98c720ff42814be587b613625e1c3c1078a188a290c4b70a423c12599c75f1af52c966a9845517852a0e1188e4e94f31d0c592428380c20a0a1fbc03307ed145626581430a29202640487d88cbf19dc4c2453799922cca15ac2b5059d0ace3438754826704cc483423785ae1892099ce0102660dcc47d8be5046e22ec482800111fe21f429b80fd1086210447888f7179215ec2bc889d065a272418986ff0e061c1446a8afd1cea0dac1b68a7912020acc0c9830507be0f546708aa111ea1ff432686570ce6310432f849f0d2a1bb211bc00111fe23ec43e80fd108223c447b8bc90af615e473a8901065a37dc5418703062e08dc3cd86730ff92f9647d86c1000221f407e87930eaa19b473a8be49c6f1a243ab41339c0204ca402c7af100938066748d8d84762402099c8fb000221f409988fe9af30f7c55041338a6e03f442088f117920cb44e486ff0e0a0c5c18c8a9714ee2bf42c685b709ea056401081329a3337440ae44c1954213043834cf7849601341554c4387b6138261cc57b091e17025d4c01f01fa08d402b805d044a3262581c7970f56018a568c74b0b0e1d921e1c3c3077e245c57e887e9577118471b4a998a862e744444a83846a2f8c30285ff004a345c6fb80f7111128de0868a08944b016c3ce40018002242250fc7f3080524d634d8d8c8003000447f46038bd62aea000c9070c06330c0008eed025f1c8450f4001953224d43018557081223d400088d511fa14a42c487211086210447888f7144a04bc0eb8d93089e16fc4828489092a13cc1e78a3706ee0dd458187a71b02240c4138d310c861a9434a8a9d0cae18cc4808a831dc6099413483f50dda24645688576946f162451b8abd14ee1bcc09682d91b0104be097860296070ffc28284ff066e3462097c12f11392a66777860294ff18fc55749358c06152c53f889c8c07241c47d85351c020c5442088f111ee180c0a7893506ee0dd45818589153204ac6bc857b0af239d44808f070476345c4e484d70c012c0e700860316052c2e350865e960724d418a884111e223dc512827b029e33a44808f070476272458180f709ae15ec2bc8c38960708ec47e837506ee14d418a884111ee35e42c1875f0eba2c2c543833f11ea)) (q (ReplayFast.packedGroup 6 0x6fa0a0c9990282224448180fd04ee265c4ad892710ce1c7c3ab8e230cda1e0408e899a8283240c04684d1116216cc43481f106be137c0bc8141023623a455e837303460ec40e48a2889bf22c40f8808d00d601c40d489991c6e021a0a0c14103e221a40bc81830276156c514864b170105064348745027e2fcc5218a2d1e1e05040bc806b1059044e4ad892710ce320c58687fd07be35fa047cde31905023635689710a6a09dc4cb80f100d2256c49388670226320448189990f02266c7d584df023a2244046858d1962023c40387491925023e04787f30faa100c62a897d183a23a44e48377045a08a412e8a38811b219c493895b04ee265c08e889109be14d40348c81011a28642c4897d183a23a44e48ccf047608a411c869f1931047629a8069190204740468a19199e1a7c6d68c5b0af62cb2667c6c50d8e16d4596c2c7165928666588a18811b02347514a199b5a3de4363411d8a6a01a464081d90b1a333c61c815f023a1d9454b8749065a286479344df8a6a09dc4cb8c8112b6249c43384930d9e1b1470d82f705fe224426f81d90b1a364a7d5c66d0cee1d5c38f898e9c3709dc4cb84930a6a01a4640895b124e219c36786c505e60bf417b82ff119a0d7c26f858d1b26075c0d883b106fa3c6c47444df8d32137c2bd8dac822703c44818113119a08b44cc87530eaa1c7c3368e1a82271ab407888691f4a044c03d835911d2272411d89991c46263a7d2c86906be01ec4584ea385fe316a5bac55116e9384e3c08a408d5b2664356889101e201a439089030eae19b4458810f020e20b41928ea311d20c544e48e1304760cf44c7837318f21a247468ec89d470c94336837d172a2bbc7458ec9119a1a241168e1b97c6263a709c277132e272409382c7047625f44c7869316da250a577c32506fa3e9412446ad821622c213bc9031c2609da183c2bb03ea29844aa8faa85770ed475183ba84ef240c4588aef10d23ee47e089551c360c1c7e18e910d5a0aec18f832504ed3f0e481886915de22c47dc8fc112aa386c18383b311622bbc4818361172a3b2415989989c37240c458886915de3ee47e089550152062c5308e1b07693f0618781f507763efe1db8fbd86fa0d827dcc90311622bbc4668fb910d207c44cc8fbd06b623a459780f115ee389474a8ec893b725544ed4fbd98020ed4751c30f12a9386e124836095df22c443489031c360c2c7de894300f63a8c1db88f315de25527dec8691206386c7dc830b12b6219c7d888911f7a25c407e8533059a3a827deca1b13313ec61af8c009d47240c1af864d0b660e847de8fb11206386c1858999149a3a341b58e9105d23a8c7644fbd90d2240c53088b09c37240c709c78b13312bbe255809b0c9a1bbc7098aee981b0d641858c0d0e7e386c7874fb99f72263a5c0cf6b056209045c0882c9f770df477d4e2b80d638aa7b5c2631ed53ee6481846513313ede261854b09dd130603484c082ef10cc0bb842e9f6b1df43a74fb385fa1ffa0dbc375036d3ec604d80a3040506ce0918159199a06cc4d64faf880630943f982511b7d3eb639e87749f570c1c1d94fa985ba0afa7d3c3bb076a0e1c5144fa586b2098c50a4fa387d6381a7d0cc7907ea2b340064f9f821606a230dc527092a16ea090c50109fe048430d4f9d85920b346244f9b87ca381a7ccc0770c8a0ab257fc5e915fd019603b854b06ba1d1409f8df1148601940bf4ac180d213242888ac10b4600020b1c17302c6145a767c64b1d9d3b1e26581390a2d30061dd83b303f62552511c78107061d4c387870914463a3460087769bfb0cfc19d81b902612d063848b4087db0fb41f28ec6946f28dc3258dfd159208fc1e44f97849628e27cac23b0c093e4e2d98a0514353e4622b8017001a00541e383cb09d53e3e12f8f8d87c21fbc3ec4e5384fa394a03ec73100f93e2e34e82530c513d8602d8f5586020a1a76ec2fd1db91426284840888c7049c298872d046a2cbc07980f9067e093412a87970fe6100c28187010bfe118c3004dc1824e12dc28188d9067e2cac126825504a206f4612840300ae37043f94f358eb61c1a6e2c2551dce302419f82db1b893cce79989088fdb1fb44014ef586d63d343ba4e6189561bba505c4a70f12282c2e781c71ec136e62c48504981f0c7c77a47b3942a24c23d8c73f1ea91a5e607843288cb1e2c4e340af8d2e3cd203fc9c9004a0c54034807f05fe0bdc057825d14720cfc6dc8cd2815f1f543ec8797012a03541bb8abc80ff0b3c36386cf08ca1a7c057807f0f621ecc1bb87d704ba3ad2661c9551d1526ee39d8e60848f0af41b5411182221c84483414d9942286a088ccc31376053401a8247002608441098111120e1d5c1b8819319c12cce59985049f1313144d149bb829a241448383638d061d5a0a6c14d13763e2411f8cc306c53e2601a8845020e22724ddc221120219dc74e414d937600d40788221120e22740858107143621143ab823f041e084410a82130cda24041b5877113922a9c46a89030e8618e40a68bd10a1e1c724ddc035048a241c63c875704861a241088213188226ec44e4f87889211543474f8585ae2e827c1c5471b093e0629184b71efe163c3fe89c10fea04ac20185029eff148c25b8cdb09fe04ac30d4f7d8a0213fc0968c249ef70bf46d74f798ec21bcc1698d80950f) (ReplayFast.packedGroup 6 0x217428985830b7a075c415852b0e7a1112295c04b0022001c023800f13ea145c41b84b5174d036e04b80a1013e16dc506801110662204000812704061cb42408007001e22f418a8dcf067e0b5c208852b011a096406d84bf0fc206f40ec85bc8fc3211c429803b17420dec0ed87e102b2057400e879a81b700040938315067e095441d82591b9e0b5c0258045136214041ff858b0b0a213406d8dcd10ca25c607c8d548a57210c0088007001e22f441988810406104441184f7012e028404f85b7141a00046e783730e7614ac2d58777119b1e04438452b825e21c2208c0010e5a12046e78127062a0cfc16b8847007616246dc83770a5616ec28081db0dfa12f469886950c4221a42218c25197a1a642088a9d10da18ec43245b7802220cc440820301fa2c8a101c01110662204466820310ba08166e7800084070044003800f117a20cc4408481119a21744b885b701e2025c1018871040a06a43ab898f88e6021a102c011000e003c415420380021cb4008883311021204466809f000e003c45e885d12e2049c04b81d7040a080c0ae885d0022001c00788bd000221c4511875310ea1e2c2c48db906ee0dd44368dd100fa364c6124971890216dc050809f012e03f4506872110e123360258047119a1c243868516919b012c02385130b06210c43889711a8e1cf43a98a9b0f1621b458788cc930f012c02385130b0627d46c2873d079e21d454d8b0f119a1d94438886d0df61d5c33686830bfa21922dbc0010e5a0044003800f024e06cc0ad8159016216dc28089ad0e0a12fc19f82d71392007c1048c2092e3027c02580470e2637644b2494391b2049c5894887824631da419c011000e003c0008045008e20cc0bd818101e22724430835f10892186116883a906700440078007105607c4422448190e2147400080450022001c023800f090220dc29a85390a7a21844268833108628040ff835f02f620ec0788b2f1c221c7c43244818022001c0078481109a14b42a2885d10663c3441544819286221c2408864910f1474025804507d6268c21884c5093a31e422b448192861c8428e8011000e003c4438c1912e221a43ab87210022001c007866d09020f3c1f285fd0bb6261c61d882a930f012c0248713098a2fe431c4481809601240228b4109d61204218871710da12245db863892e314744438f930eb21c8402580450bba1d5c33685fd079e13ac2188a0b09122a3c43648878e42011c2618f8314960f3c443808c92871c8428e8011000e011c00788bd0a5214fc42e884d0986292c0468d850d260f3c43288878bba221a474cde310c920fe2628456800320fc0248047063e00041ab837d1085000641f8011000e003c000837d108900063848001124e384443847258142004460f836b1d160afa000c83f179e1c9402380491c0623a4419835b0001249e0088007001e2112474c011000e003c45e884511d221b4438870912071e2c3a948e9907e1d1442e80470092380c43a85890a521d0c0468725108e214c01d807d018e2aa4474812505ae1d243a587e3187a076c2df48e9809601240238c850eca1d8443483730d2a1d0c31c871906ad23363a0873d011a35f443a40db808e01240088007001e208c701883f108e00ec1bd87e10fbe1e6c3e580f3023e036a448c78d0ea902364cc88e9011a261c448890303fe01a4434878d192623342ec85d30ea61d5424485830e421c7c336822d12e2263c6678943180612a44cb85ff0d9e1bec17983b706e628bc3b2899a91d3224404689870ab215544a1897111d223344938ccf93321d4c3aa871f0cda08b4588898e91d3240c046898711d2324e4488fa5120530461af8c01076a0c244aa4b7186b62dc2413c8270d4d2e663ba8777165a2d9c1b58b8186de0c9c4fe4b2d80260c944fe836c94fb0dcc7b4495b86160eda448c89112b625c2448c999011a261c481878d1c4602344c3889112061e3407e8b2d131d25f64e88be292b726643908903011a38444c34927920602344c388e98f1a2662458c077027e2dd45168f0e90cf1cfc1c487810eed05062948b9882671e041c18bb90f020e0c546870f0e123bd2089c37d1821023604681130a3a14a429a897d12e229f44cc411382822664089813312e10506089897113321c844ad8069028222c44c7808d0b66249c4338b810c0a17fc1e780250df61c042f0892109e61c4c2618c1f12fa240c511899b14ee16241b9850106d63a2c08d80d51aa604041ab812711d12e06195895b9332044c4b88141131e09de50c81338cda307a089c141131e04cc08981410476263a089c277132e320458683db022504ce13b89970282263c4cc88b109a22e0403485b30eb204cc046895b10ce03f407b80ff112207c40d18185154a0cac26a880b09b20f6c1e28c5b8cee17fa5c0cb811122266c13b814111620234481878115ee1d4c3aa870f0d1e0e0c7454b818282263c4cc899b120603f43c08b2d8eaa19b450cc23b17c5023e3d1808f13f105060a0899882d33c3c0b48a2c828322c40a08971011a31e471b8ec9105b3e84356c1931d5d05064818277132e01a40a088cd116202344ad892710ce266438f8c791c6e1d5c7118ec90cda1e0417e822d0aca38945ca819313361b3c363828103ae07c44748eaf0932123c34f86991b5a0934448801b166231341bb84df836a))) (q (q (ReplayFast.packedGroup 6 0x47c4328d1f1716202c0d98cdb0b7a36240968bb10f3a0bd414041b38002211c429803b0b1216143d0874d1c79047e38f8e3708ae180c2f58681191904764388927003e0044003800f1056025c00381f11f3e263c60f401f80020c540d9885d00021cb424080111102036c003800f117a047410288370ac6103c07e84f502b2272408f801f045610ac20e85830002211c42980470b822e9c05a84b50e022a2c04689ed0ebe0cdc312441d8002120420784f501fa27240ac811f0856007c64088430af61d6411080a1108e214c01d82cd045a08a441d89c1088a195c43686bd083910ae00f8847007637441168229160508ae000848109ea03f44e4801f02b2047c421884700760044003800f104610ac2c18dd110e21e043a9871f10ca2cbc115442b808e3d8c4388011000e003c6ec8822883b0124423803b0b6a1b143678a8f0d323ab443486371075104639e8781144108160d9885d01b6152442684c3023a00042408011000e003c45e8871183e19b4102886d0cfe1a1c341845710ca0fe411d8bef1599081602580471b26160c28d87410e7a02346d488748407017456b41558e7a3cea08ec0111102080c0aa8151000e003c45e882b108607640ed81d703662174000872d01b60124022884710a600ec4e48221040a20dc2b18115082228e4215883b088a21b427382ad05560e7c20e8875059a0472273c001108e214c322864b011a219478389ec888b0124022864d06160aaa208c0010022220408f833706e600043968481139206cc42e8049108e214c01d8445083a21d4208837510d21e8c56f88e8888b0004197883b06c22be4143441d919a0edc7d682f306161a5443682cd0d8d104620782210002211c429803b008e21d422283751ec61e9c3d187f91cfe378c200883b10ca189c32589ca840b0004396848100222204101815113920554003800f117a06cc42e80db0096011c2618549109a081428d87410e7a023443a841d06e6104220ec1db0002211c4298a3913da009c210841d0b721fea102c1b310ba036c2a4884d00021cb424080111102080c0a889c90442055408f8007001e22f4415884303b2076c0eb8049008a142c1028a39085620ec27382ab0b6f0bcc185886d092613e616686ce89cf000451c8209108e214c01d84e710ca35544f687a510d21fe4321840515c621b2273c0010096012442388531ac202344f6802708421924249886c885700044238853046630c2102c0010022210c003800f040a0dd44118ea910e1081604f8097000e081454d85ad0892021c0d24203800e003c00888bd110207640ed81b310ba000439680db0142027c0258047067a0cfc1b982d70406158c26182050822146c54d85ad06de115415f44118e2a1c94438420590a600ec3ac8ba084070044003800f117a22040ed81d905ae06cc42e848101b6103c2a4883710a600ec3da87a90f761f4c0008b5b02b627245d48f648367000439684810022220406d8007001e22f4429803b09ee049c2b08203040a03c40d9815903b60c546e78f85067d08160088007001e00043968481117a220406d84f70ac2080c2ae812708221404215815d03b6162c00081270e5a081427385b7067d139e18a80008857004400088811b9e0044003800f117a000439684811102049c06d84f70ac2157420885010b0a162c2c189b10406208c268840f108e00ec1b9842b10d2100c39d87f30fea1dec3de86950d5e21b4273883b194e01447d744e7881e012c024884710a619146b0863510ca176c33787e10bfa1b1422d83e088570044003800f117a000439684811102049c06d84f70ac2157420885010b16160c4d882031046211c429842b10ca37143f08b43107617741b9840f10a60b5c31089dd016602d4366886d0c9a13e41e784e70bfa19b47da887089f3012c022843309f21c247b344f98eee1b743bd442b80222204000872d0902049c06d84f70ac21574003800f117a10444d885010b16103c025804510a61c8c1f5842b05ae188412a883b0fc2192c4ee843301661a5c4368e9f09e619f424f883e88573c74000441180021cb42408011000e003c45e82031046049c25a870516560cfc1b9842b0b06162c27c85b703b605640ae801d016602d42e08411011a096438084b510a600ec6bd86950ef61c2427983cf07d6219454e85fd08ce3452208c0db08221a5435786cd10d916de42982d700762e82215c0010e5a12043828b2b024e0cfc16b84bd097e1c0425a8011000e003c45e82031046103c282842b04aa096429585b718421f8407c815a8fc3000400e801f139116de423803b199a2f1400e8b028a57076c68c442b85ae103c24080db0022001c00788bd00960124423885310d2100c39d87f90fea1f6c20886af10da10ac41d825d1ac20824432866f0bfd10ae3fa87f905ae000442388530076329c12687a30f4a01445e244118e76012465e842508563b4a101c40f0002049c2c48d731b7214041ba83770e0a1bf419f8d310c421a544348c25197a329c322883a81b7036c078820300021cb4240801110662204003800f10a600ec08a831508221d64295885d024e06cc6e7833f02b6056416b80b1174114ae39e852a8823080c000872d090200444198881000e003c45e8875082221742958709130d036e1018481002220cc4408007001e22f4025804701b6) (ReplayFast.packedGroup 6 0x28a60008a28838300040e0435580020d52530c001157d29560008ab0947b000453046af80021aba51ac0011a751a5e0008696945f000465c491980022462511c0011809244e0008912878f00041e343cd80020f32228c00108a128260008a3c88a7000422943cb80020f2a223c001088d27560008a549373000451a4961800226e24acc001145d23ce00088f292ab00044ea47b180022ab2346c00112c118f600089588b8b00044aa441180022822054c00101510da60c98368833b0b7c139416382c624141c18bb9033a3a641b7870f0e2a1c6c19283270eee00644fe857306d3043c1a0c9d719b906764828383033a1de43bb82e994a217ba0cec001120a0e0c1a0816305d22ee42b981cd19ba11bc1b48c1b09da27f40ce810b08210da6000890507060d040b182e9039a0da42aa85c508230ed420883b686d324141c1816305d20da43ac8f4b0e7a130c00f8a0d16ce053431e87230d190ba61c1893106da1dd41928b6682c724141c1834111662674000838317be25cc33687811772388c3a987b113221a3c38787090e1a007c11d84731d3228345b38b1105d2002c4a28a61080e0ed40d4816302291ec600083830f022ee47118a230d1e07e42398cc9076a0edc0d485d90baa05cc2d0841194520d821a0c905133a000412480d3063e3a2c6a98e030f62382439f8e1f0f021044506877517323aa42d1874716ce298466e834115e91ec618f835b0f623a2c6a980d295c72c5409f835b1bfd2b7e3908f8295bb10046604acb920a2e544594ac38892002c35688b2956f099420e4a9d91aa3b9444d4a9b8b1a325c2de4a8b8a92144253fc2fd0d8d29e632684ab1eb129ae1ff869b1cca046c5be893494b716e4285826b0815295e5a685168c3b1acc1c58778826718740994a538c3a318a2fac61d0be9294630e8f4c811b303c0464a4b95fe0232506c61d1de926ee4dd808c94173e640464a01975e02324fbcac301190336066808c93e72c6404649eb9c8e02324e1cc67011926d653c808c9347398c046499b94fe02324cccee10119109e30e8426932f18746d0498f94a6023213ac61d04e9261e696808c92bb257404649399a7e0232493cbd10119244678b808c91d3187448848cd93e60232461c9c30119229e6f3808c910326d4046487597560232438ca57011921b66a0808c90d3375404644a18c3a1282432c9f70119218659a808c90bb345c04648539c6a0232426cc6101191dbe3b7808c909318746cd48478c3a3afa421c939011920fe453808c9077230c04647118e220232419c61d1ca91fee545808c8fc327ac0464425884a02323e9cd6101191d3661a808c8e8f37bc04647439b7a02323a0cc0701191cee6f2808c8e4b31b404646dd9b32023235fcb9301191aee6ee808c8d73376c04646b7963e023235accdf01191ac66e9808c8d5f294404646a998e2023234bca5b011919be691808c8ca731f4046465199f60232327cd130119191663d808c8c873164046464196ca023231fcbb3011918f65a9808c8c772adc04646399596023231bcadd011918d656f808c8c67292c046426d84da0232138c271011909a6134808c8c5b18b4046462b8c560232132c265011909be137808c880f101c04646318d620232317c6b70119180e35a808c8bfb1aa404645f18be20232135c26b011917be39d808c8bd31d0404645b98c8602322dbc63f011916d6322808c8a171d0c04644e78c7a0232240c6410119115e30e8848888b187435d42798c3a09e2215c63901191076319808c881b18c4046440b8c6a0232170c62f011908ae30e86b8840b1abc046411f8bde023208ec5e90119036e30e840c8143187435f409f8c3a194204bc61d0c9d012e30e840a809318ec04640478c3a194a01dc61d0e8d007e1c18fac802303f4007c23b1391001e33e86e880030044003800f1056210c00f80a1013e025c0008a0d10e21c84708400180021cb4240801f0b66011c0788853108e047443a85370092036c4e484d1001e001c08a884303f200ec0258373157a28e43b282090b06326c2e9854f0ab2217442684b7140e04ac1eb8cf48097000400f804701e2036c4e484d1001e001c08a884303f2012a08ec0db0002011c07889c909a2003c0038115003e210c0fc811c8093036c000804701e22724268800f000e045400f884303f200440248823023b0e0c025c3b506be2182024c01f01b613440078007008e0454078884303f2000439684810b66012c024884710a614dc08e86950d421a6432c886910da18cc535863b109a339c432411d8ec61d841b9858305c20ed206dc84301b6007a023c01f1086011c06dc78d10e1011e00f884303f2025c00388710eaa263c0d440458e1e357a00fc871124e001c00780111056047c42e801f01b615444268011001e001c08e8837108e214c01d8001117a01141af883b175a2194025804908ca21b411682fd050235ac12a8695176621a2022c01f01b61544426800103e20044003800f117a0124022804702f203c44e48221040a16dc1534205800203c443089c883670a040598284823f000408e80db09ee156c00f8049008a047c078817313920884430823b055a192c432411f8002120408e80db09ee156c003800f002220ac00f81f1106e053c45e8045108e214c01d804702f20d7c41d8243045a272471280ff01ee)) (q (ReplayFast.packedGroup 6 0x9f4028832d15421bfc3e88c9703bd05c64c588ff195628144b688c902e2086447288ff06b222340348b9d01fa262c22e815903ae0df4124831f076228544da828b052a092c14c445d80d2046c1ac837d063e298c1a689b50e8a092c34d80c71dfe25e210cc8c902e22234034896d173a03f44c588ff1956281418a89c9043201340ad84f50246049c315880906ea2b4c07e80690c56272442f895308ba1d8465488170f760b34365445d8d2a25e42f480fd139208ec166898508ba16dc08e866f05c120265fa87630eca0cec34f8ca904122022315c91f12a614da14cc69b1c2e18944c2871f139508664648171111a01a418a832f131623fc6558a050432092c19d833f06e6046c093897905321a6c22b80c70c520dac2c183fd0e2a322214cc171111a0c54034896d173a092c19f812712f2046c19d837301fa27244c588ff19561e0450282990c560b3422e462b92f217a407e89c90f161e04337883f0bf708ec4c2445d81fa2724110898b123e254c673898513360f3c16383ab15fa138436786990972117214cc5e905320a542da862b0762158c28981c712c908664b6888d01fa2e744e48221062a232447f8cab140a217c48f895304320aac56985b70b6a261449f85fb1d412b4e4b6888d01fa29f64e484db8d360eae16682c70d8d086611082f307560ab411d82cd130a1b1c34d85b682e3262c47f8cab140a05c426d88e504322b4c47f835f14fa01c42e283b103e222b210cc06911ca0c5412584571c2e0cec4c2837304320daa569ccab06120c0c71c89850432276c4564a7d91fe0d7c1538221139203c445681f3076229f40bc44db91fe262c5028cab02e20d7c4b68069183a25e44d384fd127e01dc26d88a7055e192c488ce391309229e1af83a51452217609d834c89b701a41af8c1d12f213f449f8077096e1a6c12582670c4a031c55886fb0bc62fd41b984db06be03c40bc88ad027628a477d44fd8d360ffc6d38a6a84331c6c38a83130d3601a41928327117a086412580c7067e18a42c184fd02360ff428d897884330904035870f0e320d7c56982a70c960bcc1d78a290d8e19b430c803702f2060c09e855a82e323fc1af896d00d205c438c870f10ba239448885b704322b4c45342198b6e1c3c38c835f049608641348ab116b601dc147806b18512d6e472870f06260cfc08d832702f2392445e4911862623fc1af8069130a2444125826906760cfc558837302360ec4149817916a719dc5a5c23b1d3924464c287150e3223fc1af8b5300ee16d4157840d05e61a546b448a7864a2dda42ec35f1186244445385b516a505c647f835f02e2092c135826911ca2ac451c837307620db4514818b115905c60b888ff06be25b442e88e51696282c5a9c9850cee3d7a5a5c8ff06be08844e480f1115a07cc59a811b02f22fcc14e85c507612cd655e8373160b0ec41b68acb831628a242ec35f109b142c70f417191fe0d7c38f811d0b6e2174565884d185208fc45e88ad031e05c41b8840916ce1072565c71f06be092c135826911ca2ac451c837307620dac1458d530d02292a42ec5b711fe0d7c03b885d11ca22b40f98a9513b60c241d882af06e63e5a561c35d04d6282a48ccdfb0f5b04ec05443419a4203fc1e242618bee2f1c72f85f7178e27242fb8bc71ce603fc46785f7178e257c435821d84aa0c54034833f173606e456c8edf05a602cc3d6421b864a0ae4130421586122dca0b1c99d01c324140b18369166a2b0c56587170e421d4c345866d042a399c00c891901c20d0210ac5f7042a086c10e85f106d62a9c2e283a507462f1c15482a700ea025a565c9911eb617b40cc80189587058c4cf890506d22cd43458b051eb6066400c8acb133e1c9c59185b3158622cc7468b55070216ba561c8eb062a1c844af892b163e2b0c11c88b31d1a0dcc2e280ab1e1a27b44494ac3939203c45614b05960a2d2a5a6c5890b6635cc093837506ee1414280852b184a12d4207856109d52d2e34587211646224c2a185f70e4e19b4347823b08de2a9c58f897f0b122d2c475837d0492044c2858e091e792d2e4e4812701e2140425a84f29687142c1ab4b058cda2c14475837d02260d6c6a9823b154e0232582c5f704761a3c4e4847301e22c144594b358d16267c33684550cc63a2c1b9899d0e423d6c591823b154e2c7c4bf8ae714ed2c7e26185e90e391a2e192832700310da648283690d162c7c4594b238e4232ac3a94b1f821e0fca345c455133a3d6c33683cf1f290fce4908e8915fd0da61f9890506d22c8c58f868b12420daa1b4c3691647171458f8e8911652c7e08788b286d31c841b5836f0e360da445943f3920a2674332800b0cda2c7c224847308de3d6c6a98b6711661c843a9878d021e0fcc0d484f303e21c5c3898b4b138a109258fc6650e42337426288b3021e3b6c702468b87ea11bc3454163920a058c58cc781133900060008fa6962b000460848b1800222c20b4c00102d10c1e00083068577000415d49db8002276a589c0011f612c3e0008c0c960700047b84aff8002330a1f6c00107d92be60008f28946f000451b4af58002300255fc0011a85033600080cc860b0004182490d800224324a8c00112a124460008910956300047874aad80023be2440c00111012176000885c90a70004429407b800201ea388c0010e21) (q (ReplayFast.packedGroup 6 0x217e41686d30bba255c23f84790d8a19b44b1871f19661d3a416c0690da61bec64a46d380d21b4a404c30b07d9200e2a28d068fff14b478246d388f611fc311464f8c9e241c79987210eae1d4c3c986c10d0e22746708acd0d5a00cc702464f920e3ccc67489010e4203c43ab87530cda1e4c11d8aa71b2e1b4c4e4889d11aa193c54340bd892a02f23f6c7ed141d10461f5855708211fb656b841318a51f46558826715e228b231ec5e9080e3642060c0c10c7a068a375c64d1c191b2e679828700ae1e8a24dc45b07c21fb424d466f8d2a10aa32fc64b15d116460fd8e0089c72c9408942bd857a114a26fc3b11596068a231c5ed07990fb61af8b58868f1c8c1f58d3309c613ca14cc11d0e3909f613e81cf83d21a320e4c4071d8d05c6102877282cb1524319406b931605c403587210eae23fc59186c1098a115422487210d1e1d4c4568a050f022e545aa88e5062a01fc0788f2f065a17b4192849107563a3434d83810bd216ba03fc449105901ae0b8898b00d60724472807f119208b40b281cf023e0a6417e8347130a1a041f684e715210fb64468c49127d0d1e464872106aa0f3c1a34299931605c459188fe839f01fc464822d11ca23fc3908efd053226141a383cf06aa073c4c44347862a2234268885f123e0d1c207846312f215246c243479dee2d2214cc88d0e420fc434486b50ca626246b2893e80ff239447f872114362814655807f1dfa11641a3898507e20a6434483ed1e5e22b21f6c4f31692192c6924347911a1c84268885f04760d5433b89c9079e009407880f3169217fc20781618bc21fa203fc27b11ca0c54446872110be247c4a9865702c2137c1a3898504760d5433b8971065a06ec2ff80f30bc2332c03f43478d0216dc43841c991fe07241a388c883830d6470e837d04920ed418181c0868f0d6418f837d0492044c60f8f511429072618f88ff1646286c17e88ff06fa08b4446885f123e254c5028c49127e3b7414487ff0496015c12481c90a161d1412782530d3625e460b86c71a7201f433c8671177d072639083571c12130c2a484eb0f8a307c33183ec82db092c76e406b91fe262c0b88347164601ac4648a1b11fe0d6c0348a051dba092c60e837d04920d3404681c9026e38e40b6819b1f4626121a3c98b02e201ac464822d029e23fc268806910be247c47289c9143603c465588ad05fa3c340f98c1f0b2225e40d18efd18460a246788681009a00744c2817b14de04041aa851d127e104c1a3462b823e17f4335416591fe262c0b882551dba2c8a035c8ff00d60f3c0b28efd1dc611bc235898504760d544c48cab06161bc450785b882cb01ac0b284df91fe032c4c483cf06aa26143408c1e86ab08ec509416d92f224fc4d584fc82cb112c47f87210c56058660f86811221032e2dc878b061619fc2fe86ea80d723fc39080690b223bf431586c106aa23940b287170e26131c0358557146e38544c288bd019638e42da406b8e421b040b284c70e260d7c257806b09da36ec08688bd02da0584521406b898626ac36084af127e131c389871b09ca05a40358b0102d901ae4bc835f00d605e409d8a290b56219c4c684fd0d2e09ac033803117ed05b61af8089117a08544ea8aec82cb0d7c27584f30aae05b4082810d021605942578089117a28c410a89d486ab1c841aa84de8c5732ac7ae874e8bf7155c51b43558e3623fc1af87210eae22b457f81f3166a042c08d8a4881970d7c1318aed06aa0e144ea8a65156202fc0658b728b231c843ab88ad08e6042c75c45199562060226fc4f3021622b214cc689047e33b20e7c78b169d06ee1ba869f16ba28e2032c065009637c20b8c8ff02e223940dd896d01fa137c4e44171853223240dd896d01fa05c44c584df065a1d5418981ce89bf0a6411688c8839f19b466889850d021a2477e88ad06fa3a320e1c147039e070c1db448d9aa60dc222ec5c506d90a660dd817112da262c14c88e501fa272471185fa853305c452a88ac837705c444681bb11920a565898a2903d22c5213ec21907660e1455841df93aa0ee20ddc171131606ec0ef898884330d6c0f0c3b507760c3c4ea41df938e26144b681df10be247c4a987550cda19fc34382270c0a17fc5f18efd004a0f6c2ef80f70aca27020efc23508ca26120ddc22d02e2262c0dd898d111a1b041c1851911ca272407888ad03e62bdc7128efd026621d20ddc88d037625b20b8c98b140a05c447f8cab12da077c446822d0377086444688ad03e603dc07f88ff04fa2394034885f123e254c17e8edd051233c412582550f2e1eac0f08979052a1e746698061157a06ec3b287490e96270433c848d0d9d0a5617e805b016a24fc36786350cbd078648f885f0f361f443cb825505fa254c0f0805b016a3dfc36686cf0b1e1a6477641e190be247c4a9879d19a607842c8812d09bd09f645680f102263eec53d82dd0152030c0d4421992da01a442f891f13920cb4472835b06fa044c60e8979134e0bf476e8a07051222b412580211f7629ec0468aa105ba02a434d84fd100602ac78a41df82e225b407e8f0312da23fc4c58a0502e232ac47281df045a1a6c29e80fd00d22f2419686ff0e061c145fa8c850c4a32bc66682d719360de43ef87eb0af9077e18f88ff06fa14f407e806910be247c76e824b1686046c0ac815b00ae) (ReplayFast.packedGroup 6 0x289229bc0910a6d27760488d80878b02441e249bd81222e123f1c0910fc526ae0488bb08f7302443dc49a7812239024ccc09118bd26360488e18931702446c1479d81221e724c4c091174126160488d388f7f02443df47cf81221f3a4bcc09119dd25b60488c9892cf02446694965812227e24b1c091191d1e8604887a0900f02444034801812220023d3c0910f4d1eee04887ba8f6f02443db4095812202523dac0910f691ff604887fc8f4702443d1495f81222cc24abc09113b9254e2a785b0929f002400982429297268c1358b1b081124fe13588cc926f275473c491f8c9e1d52488c4930d3636a416486cc91ef028c61348f38876271a460c37317e90cd63368da884fb005c61b421984fa08620cfc703066a189a08ac4a90861038e0cf802f08e6045407181991e8200522b8c5710e3915d62ba871c915b1a7417b86cc812302444b148a5880e153421747c18aa2167c0548ba3095210da369c1ff02f91abe25689588b9f139c08e8a9088ff101c54540cf8ba6033c2e740918da602420a9c4a70de102460488153126d024604888f688fb10dc21a846b001911e62ce8772812311fc23c87c1118202443c5895f08f70bf43664091812211f423f88f312be1abc4b3847b0a6a22b4452868d0de61d4c1b98bec88f71204253847b121f173c2ec81c704021ac6054868d0c621bba23dc47d08f614742a686b091ff15640ff85d891e711fc23c89d10d89239639c8f7e91bb1cdc4f648c98e5e299a27ec72f09f922f639c8f7c916306c45d8453382a614ca448c1b11e351ffe39a87fe8d5b112435641b78e6606da446c4491e6d06d639981b48fa30d7c3e8427d86b609f2442c7351e0921c60f88f9e8e631cc46dc486d8cee339a427c72f1e55202632688088b230d7c2c841c98aa2072210ac1fb042920361ad88b080030d640004793893e3d4a30ec7850c391e4604d8b028f1f155c70a443b8f1610ea2d9c5b30f21156e2d9855a8ac716cc2b1455d8b6615722b0c5b30ac1175e2d98792896316cc25844b38b6612ca257c5b3095d16b62d985ac8b5716cc2d545af8b6616ba2d4c5b30b5101ae2eb806a8ba3174403545d58baa01aa2e9c5d300d5173e2e7806a8bb3176403541fd83fa01aa100c20100d5079e0f3806a83d707ac03541ed83da01aa2cbc59700d507fe0ff806a8a8f151c03545cd8b9a01aa2a7c54f00d515362a6806a8ab3156403545cb8b9601aa252c4a500d512b6256806a8b93172403544a9895201aa253c4a700d5167e2cf806a8b8f171c03545a18b4201aa2cdc59b00d516662cc806a8b3b167403544a3894601aa24ec49d00d51e0e3c1806a83ef07dc03545c38b8601aa3c6c78f00d515562aa806a8f131e24035477f8efe01aa3c3c78700d507e60fc806a8c9f1e3403545538aa601aa21fc5fd158902464a5809111ed10ee3be87890c9d024e3408a9081231c843a987c11182243c21f843b0126024442784790f1632cc4af8b4517e11f060a989370da61f043298c79101a21c44a5863907d613141108acd10da03c44e488dc90e323dc3698153126e1f0463c871f023a16d443888759c2201aa438c47d08f614d47a4894f0bd2101c3a987810f161c92329c71f0d12194a406c017002a0034406485f81fa08ec19647c191ee255c23f847910ea22143e082f306161b344af47c18f8201ac2a18153126e1b4c42f895708fe11e4438487588fe11e4434895f10e319dc36248698f1621961858b1290bf257c35788ad12cd1f0647b87c102a624dc23e847b10be15342a9894f1e92252a42fc153126e217c0fc88a490bf1e3423f84790bb21d5425388748f831b4c0a989370b6a1f0447b878d03fe2c523e0c51d110a14f4298894b129e1c842f48407098634bc4fa88f90c7a037c432880c8d6b17a4203840a8d633d244a741538d6219b467e81528d6323dc35a806b1122258a0a9c6b500d6217c460840f0da6257c2dc815312ce08143c189bd10d2102420e82690d6202a20a9c95f0d6a01ac20781530a3a15142968539110a253c4a588f70f1e07fc6a28963138e1f020a9c95f0d6a258c65180690d6a01ac4b1847d08f611e44e38957083e106c1e783d5129621c456f8885129e13fc282823b0e0a054c19646b590be23042d9853f0d6a1d64327888d12be0c2c456c9631a9e32dc3c583731721223629f847b08f233f4336896308361d5c38f872112ae0f544a546b58a7e11ec23c86b5079e106a35ac6b5129611fc23c888d12be1b143368c1f12c5223629f8cb703ae259c45288f311ed1ad629f847b08f21ad45f589568d6b217c46086d30b6e258c08e847f08f21ad46ef887592be19b4362485f8da611ec23c8803110a217c20d83cf10ea252c1ea8957111a258c23f84790e3e1ad44af86c51966279a446c06908f211ec401888510be107c20d83cf10ea252c1ea8957111a01ac369847d08fe258c35a8c950b76257c37f84d71ad609fc196488d8da611fc23c89630e3e1ad44af88f70d8a1e344f34875879e01a423e847b10ea253c27f84b512c61c8444684f290eb21d44b1488d8216229243ac54b0e423612438c47d08f601a44b18c950dfa13fc4528f0d129d217e23c847b10062214369851d0a5a14e44a7894b0bd2130c4b1872113be23e44cc880c905b15fc2dd46d392c61b4c2ee895710be257c4168d9512cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ac5d7844306ea0ddc5e88967012a1fac4128bcf067e0a14095865d184a22f46458b610dfa34c4352843d178d19762c48c6b012a209427b891b00aa1e5c5f684ff0dfa1c04698820d0cba1a925f6c58918d62fae20a89ab0b7d2f3e001837506ee14a42c4872d18d62f4404a882509ee246c5d78443066e336c28085050dfa12fc25e8d31184a1a9421e8bce97a316242948bab1acd2f3e001837506ee162429489e705122eac4b387eb178f26ac2bf85bc975f000c1bb85890a5213dc396812712362ec4280852b067e12fc5d78b9d0f392ebe2c481270e5a14a428283fd00062ec419f824b0886140437e8d310d2a10741ba837718d614ac04a88250fb2309425e870109ee246c12e8209178e364c5d7815713912f1e35286590bfe2f1c46585b913212f1e2db8049119d110e00185890a521cb4221812717621404282833f0dfa1884698444380061624294872d08862ef612a8a1109f62ec638283330a0113ee27d833e942316243808bb109fd13ee27d8a108887110c25b80030b121cb466d8c5506660cdc5d88a1097730ec4084868b167d2ede5bb8905138e24025d8c6fb0c3e34c254bc0030b1214a454b4443800616242948443152f01f419b80c68887110c46288bb119e26b639089028887110c390888911f621a44b944438eb226b42218903112526b65bb8752888721a44b983d782c61d5a02fc0770aae060a001cd730b1214a427b872d1cf6246c4d68a770de62a5c096812b0dfa1d2c3a4833b09fe0b6431084430b760f5c3da8095117a27743d487d908c210844f3805f000609721ebc5890e5a14a453b874b1cf613dc48d86f30e9226b40968a9706760b6437e84ff0c42110c2dd812b1762374421084610f421ff4408857f09ae0f5c790879a976702e42dd4bb18116162429484f7123629dc3798bab0dfa1d2c3a484ff0886100c2dd87f30fea201c41084670d9e1a925d7c4931bea36b4230842083bb16245d581dc975b1e340ff83b8975716242784ba98aaa13ba578c3590c9e000457881ed14520eca5d2c35906162e943c683b2974b1e3457846cb82b21b2c0ad4ba186b209ac4264b9d846603e44e44add824e048c3d1895f0fea2b720cac32708ba06540544b9387b627025c8c0571ea92e1618a8edf174a0cfa1d0c43b1d2a0e825c1c4a716fb07cc2ac85d8874310ec5be88d307420acc7344b7d938e26543a987550e1e19b43438e69018203c466843a194361d4c0c9875512121c3c1b68869060e03041d080e31d352dde21d85d696cb19040544b5d86fa092477d8a1496b71b3416486c4948b192c5224b5998f239a25a7c74513aa2e0c53041df8f1a077a5a4c64114792cfe5148309031611724b4cb75027e1e444b44a5d84d2297259ac1090206208a598c69b1af624d45de8628964b0474624893b09ce263e140824b0819013e180804f0511214e4298137131d07de0fb80a888d7184423586e8963b17141b54b038b3205c2580c0ab11b92326296858911911fbe12583fd08550f8669b82fd046219dc24d86cf0d8e0a2468d8d1f0c0a124c24780210d4e0f843f788248f7b0bf41188677093606dc3678289139a1814249848f0932008437d83e10f7a2632578c9d50402000224dc67704620bf414486050d9e375c010841709352ba620482e095bf167428842e98eee0dac174877895af14a44b54ad383da08040544acb8d0e39da562cc791c6e2452548c77f0ea52a2e33689ce80d712b40354a8984aa01741018e0b185e08bc17a82fb12bd0af61b98e8d17be0dac15e891494e307e41db41df895a172c0ef4a6f83f217520a9c64d02a529a639e859d0eed01d603a82aa927f142c49f4a4990421a9251bc679100d03060c980c0929f1e244e347c188761d4a335c11d0bfa3a3c55c867d0cd6253c1088af884e3156409f8635080e144c13887c0946304fc1ad81ff03022b8c03989d5161121662b985ac8d631e3410081ed0d6111fe3918e8f1a99001e2fe800682e317bc0b844699d5e2a240d343a598f238dc00a409381e2235403f889b1436043c0838ea910b223bc63c8e370bda31bc2628a37012637e40c9881904360dc41b6845d147a085c1d283a31d3602fc153409380d20cb418986ff1b9629c4746407f9462239c2a1809300fe2f8a15ac5e9098611fa049c23b11cd01fe0a780f1107a235c46a8ea911de01fc11d822911ce3c2471b8c790ff2307c637866d159a04bc1e783eb11b615842498da909ee29a203fc89b01e2024c71c88e71c6e31e403f8c6e8127235475488ef00d203c415a84f70b1211a446d809311ce28c45248a67929a1812234c14f01e2103c2498d930ac2055c6da42b591aa3aa447784d101e603e439080f1107a235c47184c3167e13cc46d83cf0926106c210840500b2055c3f98b1d1b261fac3cb85670b1a15fc616846908ce0bdc15a4a49829e14744738a31107a235c27b8561081e23b411d80f911aa17fc75487010bc223bc2c481208127047431c83eb09ce194c0498c6f159a03c451bc22111aa0cb418982e70326226a518c67711cd140e1ff84931b3e140c2828053097e162c3cd87a2944b1a5417046cb81621f3a048c0910d950d060488340843b024410e408f8122023a509c0911bd527e60488f809163024445849ed812232b2405c0911015270604889c091bb024446e49e78122) (ReplayFast.packedGroup 6 0x5a41be865a966b012c6f88baa8dd70d7459a830b0dd52cd6406807702d20c7c1ae8bb514520c0c18488a7027638c4125826302f22cd45cb88aa966b04ec5d0835d166a2ebc2c48dfb0206031c00c4bb582d20d745e94b35966a22da5d9c97f1306385c4bd4baf8b12031c4594bab820a20bc40d88c910452d864ce89a1128e13f44c04b3192ea04344504b1580d20ffc2968b3095fb0d741d84adf823e198458f876e952f151c261873d15bd0d1e325834694db15944e041eb83fa07ac0544a11898e0f2a4abcf4f1e4521d64b087768f9f092c78e443d8be2099435a44138baa174c253855e8417154c25385d88173112425185d503a616c2058c095089e21dc0938abd113a0ddc1ba80b1115202e43c68a1b116902e62278877024e14c405c815d012a2af41bb883506ea1b2c07980f9082621d444c8f1d04960dcc44f84f70e5a22cc21e89570f46082c207879b115e102410382590b6e1f4c20e87150f432d9c1b5443d816602d402c86cd11461a543af869b0b6a10f2105c7a30f36082c62d40b9812a113c43b81270a62227455e8377106a0dd436580f301f2104c43a88991e3a0dcc39681d70f9e02dc05c895b11661b3c36686950ebe1a6c21e85b70f41256e3c6895a90eb21dc78e889f0f3a015c0ae80b70511104e2278877012a20d40938531157a0ddc1ba832b0d9502c618a8531024e1cb425b8afd01fa2dbc4e4815b02b2009c6e484130162255a416c58f0a011b962ac8bcc889f22d42278899012a227430fc1ff09f7193c58a444f862a227c04a872d089e13ec29188b5105a2af409686e511661d8c44e853701fe26f4180861e8dcb20b445a84fb089e025444e843b157a04b413d8315113e07fc71188af123a3c1c4de80ab0b8a1b941db482d916a113c13d809506e622740ff864f076e0bcc30f88b30cbe1b961798e230ea61d5445787090cda1b5c3728c090c89187e32789d10d8d13ee04a882d1151113e18a809509ee1cb422780db0d3609544e988b30ebe13ec75887010c3e177445184ff115e156425385231b4a22a2227c27b062a20d444f80950e5a113c457891d113a20b44548523096e3c1c45a864f10ea29b45088abb17c929b612685e11e6a0cea508c72d1e8627e243ac7491a4d20b644e88b5104b1c8443a444f812a113c45a457f832e0dba25fce7f0f45113e44e82338c9e388a095c4bf025614020eec35f0cb616cc1da4095812a0464483852b03e222d204ac11903ba025445a41dd8232000c48382330a550256345852b021614a42c480030e5a0cbc18a8cff029e06a408c890709a224bc1b984f7012a02ac6e8844f0812251c24a81dd04960cdc28084b50dfa34c434a8421079e13cc3858b6083bb14a43ac81dc889f3e6c3c78086812b16241bb83750c36259c04a89ab0fd62094227857f13ba110425e8d31117a364c352468b8a560cbc18a872d0a5233fc08c800306ea0ddc2c4890712ea336c45a833703e21a2c4168529096e28442c48f49125e0dcc3ac857b0af218844b281dd94da267432d81dd11a129b63608f610b6623441af83b494231d246938d308c4318842018d310fe61d24403468b8a5604640018907116a07c4119c373152e08cc4ce88d10cb70d7c23346218eb61c1c508865a8a570cbc18a872d0a5233fc08c800306ea0ddc2c484f7112a049c46c852b1e3a14042828975012a092c25a86fd07fa1f6469886950d161884207856114da03c44e48e5302b529b62778a6d16c31c24215465b8cb6100c5a4c7f50ff91a2e2c481270a5614142c48bb106ea0ddc6128a110c4213ea233c30b0761110e1818ab08467000c2c485290e5a2ef208cc44300060dcc5d782330232119c34588bb119e1e2c32f89c901e2226457b81f11c4a3a5440e468b8b12000c221811906ea1d6434585290e5a31ac5bb8bb70476272450d88fb01fe03dc405882c8d17000c1b98443175e08cc08c868b08cd20b632c84b709b22ed445e468b90d21a2c459481192e60f5e39083d68d170d7c0f883b114522cfc0c5868b0f6b068c01781a488cf21f443c88930f160c2c1db887716921d4a08cc5290e5a2ebc221800306ea0ddc1b9858909ee1d64360811901562eac24c86cd0b7e1b3c34a81d70cda204423387b510ee1d5c385870f0e120dac4ed82e50edd119e00185290b121cb41bb837508862ebc08c865909322eac367866d08ce1b343ad8bb118d608cc60f8757118a1c7c25b8cdb0af2232c783870702560f12408c5d70ea91ed6336835f0eae0ec4387871f167e1e8633b88ae8e630994228465f88ca2dea32ec2410cbd19665d985bc8c3716f42dd80b9135510f612583371ae2107213fc11d0c2508ce396852909ee246c5d7844300060dd41bb8589046604640ee830109320cdc36685bb0d9e336c280865908ce12f43d08811105904662c48c6b09ee246c13f8c25117a2d8408c8dad1356113a13fc58918d626ac6c942338cba14a42c4872d18d613dc48d8baf0886000c1ba827f03ba374419b824d19b6140428286fd097e34c411987f3103e100c352861b1c8610f428380270f4908ce119879684ff162463584f712360dd41bb89670e621ed428084ff02560cdc13f8beb050d1ed63d184bf1cfd1cc61bb83750f6a1ea44b38589184a22f439884bf066e31a413fc27f045e30bc3cb465d8e5a14a42c480031762)) (q (ReplayFast.packedGroup 6 0x2ffa1c2c96712f10d4e4a18a9e86a31a341db434f97462dd2178c78d076a0bc41d94065896e156404d807300ca33e40c1434983fe15641da83bb13aa03442ec42f183da1a32172c113063e0ebc51e82e516b901ae13585b500d5054e3c6815282d7130c2a4816a85633824124429f8642396214ec69b0eae1d4c336864f151e1b1c4d28589155234c405d848f05a601f414cc1b913b90a4e3c2861d15a61752148c5471b0908ae528836a842b16d421e42138bda29120fec5870e962cec7498659153626aa0efc71f053105ae203863313c207442d64169896e147c2c486a882cf155436941158f0e045208bc78d022b2b4c1dc40a78e361c4c26384c31eea0d4204bc54713e902262cd85d480d70d641c389d514522d8a033c3cf141d01960548ba303fa04540c083fd1c75017e02f8745027e00bc1ae8069063e029c5398e57085a0e441b98909049609ac054806500e21e4447d896902f2060402588f501e21474033890506a62cdc48088f3120d017e01788fc80730d7448c402f805e00e414e835d16c2059c1584039805e2e841ae805f021a00e4406813f0e8a2b8458d804b172e02241a68a430e36146c01a854f071211442d6403980be0d740868a29007200bc0358089023604dc0b48117012e00d4228882f02ea208c450878116f1025e08b806b011204dc1ae802f030607c404b82411055025e035835d030607c401c81690112046c02f8ba1005e088404b8809161e05ac455409780d616441ae818303e200bc0448137022e2be40b48ba101b6017c0868a29055e025c21884b30892066c18f845c822f05a40358ba101b6017c1ae810d14520abc01c84d1005e002c1088213047e077c3268117095e16441c28e3305e208ac22583fb096610c208bc05f06ba0434514802f007201ac0448137022d077e017823f042200e40b4853500d6022408d805f06ba043451482af17421ca41108097161e077c36c8215030603c41488b6f02ea39b2148c97b18a224f210acab1074e0bc20efc05f06ba043451482af005e08fc5d08219012d05ae0ef88c902d5077e0ba894882d30d7402f810d145200bc03581ff0306022409b8039022f13447dd811680d705a402f835d021a28a45e9405f86fa017a033c729169d017e1ae802f04ce2ac414583b080730d7402f8a2b156208540358039106e04dc1be834d005e0a2c57e403980be01ac5158ab1005e2e841ae8241007200d40188b97095e04ec09f8a290152036c157806706922b542e4855b14f2077a035c21514562ac4017835d00d600d45cb813b14520a4c1574215805e0d741078a65145204361c3885c80d704342aa806b17562e84032802f08a620bc10a830b0516294c00c88a714822aaa10ac06b021a15545158ab106ba0abc1258a3f17562e84032882f08a2114c40d835d0b56181c08d8b97166a2c3c1c4873f088a1dea086c06b17562e840328a2b15620d740448ded023628a453282af103620bc125860680d72e8403280db175628ac558835d0aae2acc6f68a091452299202fcba1005e0d7414f829100d62034326864b01b6077c3c785571be6017c218810d042a0df40fd8afc842b2754259844716822bb2086cba1101a036c2ab843106ba37cc254849d13aa2d04576834f08a611443878f9081130d7428c405f86ba37cc017829f15f228d421483e50422017c0fd89d506d5017e1ae805f0216022410a810c8f1f01ac326864b12e61e3c4b74a2d8b6217423c7c02f0442393c5d041df8f1e25cc05cce3912dd01ae0178291053e2e841ae8a2d00d629ac05c8241006a00c404b8b97161e04fc4bb896b119207fc5d6818313aa077c5b940b9805e0a4414f8ba106ba20dc109823f15c2025c4b58b0f12ee23240ff8bad0f1a275452a84ad01720852535c35d026e0df41a6406b805e0a441ae8bab176a01ac53588230e7e387a5bcc38906ba2de41dc85ab03fd29ae5d0802f047e025c3608b0f177901ae5da8bab1742012c6f88a2d005e01ac417823f012e21a44c0406b8eb22eac5d0804b1be200bc148829f06ba14b45db81ff0aaa37b45e384510b6201ac535801880d707fc5d6878d00d627525e3c1ff005e0a7c5d0835d047e025c5d6878d13aa12b42ec4bb797420d744644bb5945a00bc1ae8035172e2ed45d0802f0482025c58786c1176e2ef610c8c9f13412ede5d0802f0482025c1ae814f119221a42864bb583fe15540c14a2d805e24ec5d58bb5103609045164bb5805e08fc5164bab826e04145cb4a2d9742025c43489468a3328b428c4b9786ba28b4558817887a30f444b24b61805e0d74147807113aa0d3205cc0b901112d3e34d8eeb17e9110e03b8559030100be017844300012aae55588228fa31624063444388861f42375c3090761181e29683ff06971ca4717429386920ec2017c02f0696099c558835d0c0e060403882930219181e1a5826715620d7409d834914520ec2257cab106ba16443d6817c86970d7445387d1054e0ac6038810d93aa0ec2072c5290b1201f2017c02f0c9e15643c687870a9e14745d0835d16c100be0b4831f17420d74375802f14520c24453813b1c622d3c131829302f2156c0868b34805f2e5c5d086eb02d20c7c1ae83b113aa0e2403885b3054e0ac413183490696025c0bc871f005e28bc072871d0c0e3272017c02f00ce12bc2368c9c972f) (ReplayFast.packedGroup 6 0x847c740bb8b6a1e044bb864f0cee245c11d8f950bfe0f3c2ed87030bc20b9419688e1004a04640dd896b0e821ad443086950496222436286c71e3a02ec4af424791f61b0449d8247057a192c3c089770c9e0da44b585e9080e20fa15ec78112ee1a6c71b871f0e4e193c49d8857122e0da417288e109d6096c27c89350c460dcc2ed8bdf0cba20dc19282bc89f31a6c20087f90fea13e454786c70176123c3d38377131513e633886791aa235dc3fe44eb8d36031c51c86250c52161c2c683750bc630f46a8839d8cf21b121b4c68b05ca2382123c8fb0f0225dc393864f10ae245c46282fd048e0da41ce8edd0d8e1b34125825504a619c433c849911c231344c58249063e0df43b087e3142a2c2437e81b9028225aa1cecedd049618d4426896b0d1623821b4c6950d36139c08e874112d61a2c470850b02da1032123c8c505fa1e044bb864f048e1a5434d84e7023a1d044b5868b11c20d6c2858889045a2c92123c8c505fa1b1c38f8b4481c3095476e40c181c223ec06088c5073a0da438f82471c450da6462896f06d21e2c3278c6512e5124617e8a2686d323144b783690e12105c4b9849115161d52248c9d1118a0da4387823110ae245c5f18f95044e0f6423c814f189237dc662836105ea1e5c1978ea488f303c442b8917111204040f8821915ee035471288e1157a24541b98e91076e0c3c4ed44178462103c36082fd0cee38e432a8b471f2a105c322439d81c203041ce88fa88d31024337439d918a08b420783690e161c2438f896f073a25cc32a82fd0cee273c140824b081a2d1c7ca84178d2a105c364439d8f160c1a1b4c753048f1e2c3278d2912e5030647d80c111c22bc452a835912a21e2c4bb824712e50b961ac82e506fa0c7c582424792222e82060c857122e03043c0878b0c9e25dc4b98119092625ac0c8896f06d2091c4888b5b147a16dc08e85e90d2a09a4206436986560bde76184f8848f245c42b819112de27240788e2515890646249853f00d208ec33b8be319063e542ff8ae703761b3c1e983d90bc20bfc4c68c4d0f2e1d946c980f31161030603d835f11120c5442b89170eaa388c336896f04761d4c387832d12e23e5455385ff167e03c407983d30df61c042f085df01821e6c3cb89a71596203c41089730322124c5ad86cf05fe0bdc4c686a6832307e453885810352068c2e28185018a15bc2c185d4822313cc12384ec81c3064408880e1183e103c1ce836918f20fe67d083a50d5a3b8a14fc745053d0e967d08c790e422b3427983a5002e0f2a1cec72108de11cc4eb84ed10e2091a1b4c40f14361e2c390868f06d213cc27684c3098e158443881f107e6114c0438099018602fc7dd81ad074624921b4c665081e286c3c58ea9079e396c1fc81a9034e21c451e85911d22044c1b487150e3601144f884930a3a158462b851a81c3041c087810b01e2064475481110e42103c07083cb10460f3455f85610f82307c00c866d092636a43678b1f1d862062070c10b03223aa40888c1f143619b43c580e1092603c420786cf0d8a0bf434a8ec301260c8413b8da90be209bc285842b0812130c3e2427795de234a049c09310f50646088819101e22a1c13182771201098e71183450bda13145bb8dcb0eda12420c8c1110e420e741e784eb09de147460f8a1b0cda11bc21d890516ee124c20d84210d9e1b141fe804d05e60bf434a88bb1f2a240463c8ee31f42183c305860908d20aac23c819107fe211447e82630a960552275c3cf098a307c1a2866d1f2a24021cec06911e22104390840f159a13cc27687170e26130c28e8c1f11fa19b467084930ac2053c36786c505fa0bfc17b869511760d14480823b154e2f8c30285ff19061dbc1e983d90bc209ac6db8101025623521a2ce3718f23102088c721104a307c5488a1b0f1224140888c791202126c45d866d047627142ff86050e060f3c19680f109e624843898e8b1e822b7c0e5826b04d20e72088ca1b183e19b40888e370b9a2d2c480411194361c845488789120a307c3478c41098a170c0978c3b157e13ac088887d0bda182c71088bb064a12446e5819304363a342cd85c7034a02a41ce80c3068a3daa2e1c5c316a9289624b86ce8b9b11bc23984ed0b9a06a23e6c64f14e1161607e8ea0848f130c2b041ad864a091a0c4c58511c903664e08801188e1f3406c81ad031127d64e08801188e1f340c448df86fe0db22e4c69b0b91214634d872d17ea1bfc49a833d11be1bca333c36b06da16444fa866710a127d62f485111ca21c5c21589d59de20daa2e4c2550b911e460ec83770f2126962ac81ff030525a669a8bb1067d05ae261863d025e05aa4acc573039a16aa0b5c5e902d50e163cb83849287130c2a384ee9233154c7c448bd8496354c51c88a786e60dba40fc9cf044e36c459786a709ae340440f485d8f4e266242ccdb71179203634a8d0c8f23048c0da858d037d1e3e1b98dce8db338940848a228da73da40bc461d854e186603885c48c0f256459345c9818e160c6b14591839a21622adc5ed064a1c7228fc11d0c2e186402486908a33288c38e44af8cda182c3048a250d8911e62f782e0888b160c3ff443d8e7a11e2011c01d00460a1218ec31d1db110b62d08a84855b192c03b844317ba0ab2214c1271e3902de05b8d04875f1cb44f24387863a))) (q (q (ReplayFast.packedGroup 6 0x166c34688770f9a3ef41dd456b8f121d522b4c7091b8d13ae1ff84ea88d70124342846a8ac31e0c2ce81708a5f12043a0452b8a722222281c4d100061c8444d88ab0232376445b42d58d9e0b5436244eb8e522ca2063c69b09261264247824709d6031c379876104a61bec37e874913ba188c40383e51aad13ae34d84930932123c2c4858d0f7e178c6268d511f1513961c0857e89c716341bb8d1d036a22440df416b8a9205aa26dc1270a4a056a25dc4a711fd12c63a887090d7111e635c85fd0bd2102420e4459802e003400a83c8886317c41e643f994ca09e2151cc3d0d8904563c3811505461dda1f9c8c313690f962c58812877b162469882470de61bfc37e862109fd0e9e74986590f6d0e964a5826b10750d16399837712ce1e746df432184aa1cdc4f289d90bca257a12dc3ff0a821cd4297812704b2096c28142a593721dda151c5a114510a863fa87a2853b0d7c14e8ab107160c0c1d940d381a6235214ec3b507760e3451441c186b200bc18f837d0226092450a81c118f2354a0e0c02f06b20df418f8249142a092c0e082e512a22e843c58af1053a2ecc5d782ea853b00bc1ac837d063e092450a81c105ca1d145eb8be709c504961ff88850a0a12f409289648537151c4f042778ce619ec4034237846e1702131c56b0ad216ea123c5871aed08de2b385be83ef0b241638aa683cf2344463887911323c34462417f89b212ec25c89c0829b0b6c11b410183ce07da069c909012a23f2060ceb3096102e60be8e7102fd019e3de83e0800702e4060800311ea3aa44a4882500ce31e471b83f9121603c4085810f020e220c40d8207002e0c945ca819316aa3a3446d845d0b060dcc4e480ab14722af43798239014f0b644af406780ce2502049c8db00ff00bc45f40679d52252450d878b128a2d4c11d867710961c845538247117e3e541e782e509e6236c26180951279000e05c8a1b000602e43908067104a1e2460f890500fe2404347866d0aa608ec533823b0cda03c454389c911aa126c55383211176142c1378ade80ff209448c834480cf000c05c806708762ddc03f83eb074a098c543407f8eb2241405c8003183e19b403488f110821c84480868f0476198c330866500fe38e41f089c90bde22ec07885b513762cf4170824b11fa3e542ff83fd063a009438085e11362040203fc0d311a9019e00180b90f16019c0538093183e1a3c0b18c1f0cca053438d811306d62bfc03f887b0746155c685421385fe2a8a0a6c72109de155c089807f10f5024e053878b02160f5c049878b183e1a3c3328112814f1e2c60f816307d60e940878fa318f21e2c7548093014e1c8428584e7023a1c945408f6d03bd029e7d183eb074a024c083810f01e21a4c0348c791d521c84053832d0e063c945ca8f91002e3c2c73484e5077a0a7205dc23f0425029e7d18093020e043c754822d09b609dc41140678f1602e4754800300ce0fac1d28c1f01e2043c083866d02c62724110822d058e18e41d588470d36084c4114067865e1e2c05c8ea900061c8405380bb132225fc11d85491e1a3614033816a817702e47548003014e05343c58721053625ec05d823b0cee38e44e485b501e23e541e78c1f09e624843478713098e28ec1f989eb145d0a6e19787210a922cf4786816b01e229f20b0c3ab139105361978721029a260c4ca8e390a922cf42618f0d0c79029e3c58ea909ee02540a68995047619dc4e480f1183e3e5434783cf0cca381c490836b0f1e029a05dc0bb012a25ec463885b0f7902ee4ca83e111a5029e44b803b8a56222a001c0b901823e6c001887d1082116460f8e370cda240450c823b1f2a03cc07c81610bfd000e7cd87211856209475483e514361e2c05d80a7021e041c2238c1f054238dc0b1803b01260dcc71c8995000625ea01dc72118563e6c1f288251436029c083810f088e3aa4192829b00750a867548c1f15de38dc33681631c72265446582fd13dd00ee01d87c506d638dc2fa429b8e4230ac7cd83e5104a286c0538107021e111c06d878b0e2e1c6c2728c1f1c6e11b42178431013e0a8c14d82a1054a0ec410f82b91479029e3c58ea90896112439084f312421c4c4ab8c1f1c6e0eb41d380a702c638e44ca897b0a56239a05dca1b0f16209475483e51f361c84615844b0892194c05d84ed09e6248438b871312ae307c1d38a3b06d6354c21240bb8f1603c4087810700d2111c4d48ea90e42307c33681631432223c4ca897b169a01fc285824906fa38243fb40b991f6030405c89730f16271c4b7823b01760c1e3aa866d154d0af64e889c481771e2c4e880bb11c21e2c5ca80cb95961d5205dc32f0f16271c4b7823b10ae272430285ff01e200942f083070f821c3c23c814f01e60d843f480cb0c82116448a8a3d1c4902e647d80c110ae245c05d8e2312de08ec33b80b9057a09ec52a88e109d627240dd86050bfe00942f0807b06be222407987970fd21f5422d825d0d9e28e417f896689d7388c4b7867712ee17bc3a38a3d07061dd41b4c80d076d0af6711896f118a0af44bb82fd0cee0f8447086c70d2a290215ec96f10ae091e17e86770f7a126c7bd8b47044e36c436382bd0d9d02e671180b8817723ec123896f1c721e044bb864f0cee24ec42b80bb118a0bf411887bd1ef6089c36386cf0512181415ec69f091e) (ReplayFast.packedGroup 6 0x241458c807a81b3267406c890507460eb426f88930b9225cc07e835911d60c54196823b132231e471b8cdd03263a343da8a2281b3267448284df112617244b980fd06b223ac18a832d1c4608ec4c8402781fa1bf43a484dd195e009c06c44718a6e11c2216c42d145117260b18c1f1339137e26f835f1209137e26f8905005e23ac18a80f1065a08842e483731472092c30e89050b9b0e0451445c989be24140f88bb889bf24140f884df005e23ac2e3c3730c321b4a2e1c35f014607a4556459f864a0ae458e429d8f020a7216cc2d905b628e22c3c1bd1ee512fe18a806915b6095425f8b2e875f17a40e4840700ee16d410a8ab314110e9e02f8c1d118d061e46a805f1175035e2c3874b0e4e2a9454d83a719021f2c06b818686031a6c02141818e923422023c877024e22aa021c0e100860354023854f0e5a26cc1b983af1ac61bec2c1859d0b3e1d844cf890903fe1e341a840df8302037c0c14047808e095418082fd050d0c0602380d50086053c12a872d060218a404e86cd082a31a44028f1486030bf4023409d86020272208c7230e2e35d4208450f970623d2023c0d500860954396804713022674483878d1b0e12ec4a34047808e035413d89050c9e2c8c4b982611c462642023c0d50086095413d872d0f12170c5cd8373008e143c47e893d0ea2197c38f872112f639cc4b540478f1209ec6c388f503fe011a2e1c0d50b86253c60489008b87035402187890975163652f836c8a1f19b434189cf12f512fe11a8023043910864c089470d2625d2199cf5b0ead0c864b7897b13263c3445740d5875e1c0c4d9825513b206e401f872d0086053c116828103660b4c3dd87c7064202546fe80d51d850c864d98255045a0a0416981b313b206e401f898885f319b453f42a188761d52023c65f194a0eda021c25513b2143c3968bc30542010c2a186291d9a0ebc2f2804713650a8612a812713b1011e12a803f0b860b4c0918a8908021fcc3fc87970f4e01440118d0e80871084023892f10de143c12a8b910e5a010c76689d91c16080c09182f9097d011e287825517221b04199827b0e5a1c7c2c6804317860ebc2078e0b0406176c02382f9044230a400d8320808709545c8872d1d9a2f0c1d7862913b2179402185c30802048c17c82a08b1b16342e38693104a23f22e3c04b127a2a5c2a385c91291163612a82fd1c15108612a850f04f61cb41978421125e21bc4ce8907075e1e342f28ecd136618a41b985c305e622d40fc8361077110861998421129e143c12a89451256171a210c3330e3e17dc4a7897f0a9a24143278d630b2e3d6c3a843338a1e1734210825513b226cc199827b065e0d842c645cd8a8609543968ecd136627645e183af0c5200fc09381230bca170c16985e30b9a10022f1c7f30ff21e5c3d380231895173612a85c795122762210c2550e5a171c2a18ecd13b22f0c1d78629172200fc09381230bca170c17c87a306421fd40288401050a124c01384208b8f30244c98901075e095439686290bca1c0c431892304aa1cb4766833f024e170c12a8eb506e60bcc3e688ae8b87382c6638d588b1b274c604837312020bc44c8450f912a3024447825510fa388c3c58edd11250cd620385e908161d0412586951d0d0b9e2ee87331b3a26bc27c418590fa070443c822d05ce224c43c8335022a2a640c282fd0e3e21f4034883110fe3b74125837d063e09241ab8e090a1e35ac36686c7110619b431a8a8d018e225a287c2e7112621f434a8e13112e1a6c0ef850f0c7d061643e82e7112621e44478185112e1e0452085818d2a0a0e17e8d68830b21f408a833505ce224c1248185111e222443c832f10fe2a944b187ab0faa2a0c24882fd187e19dc24c86c70c0a089c34f83df04be0a0a1f9c0ff1a210b9e19a83f3111e0b9c5e58879111220c443f85810cda19fc34386050bfe089c66887c307be0f6c2ef80f714d9160676b887c8adf07f45c984d887e7119443e433589a2000c43b432b866a1d5a173c1c110f9045608a864f10f904561738893106221fc3a987210e3e2224447811510f60c541f988970ade16044458bd90eaa19b42c6832b0b770c54783806919062e2c55385ff0bc227e22c6c4b700d20cb429b85f9140d16062b788830a9a0b9c3a9871f10fa1c3c43b81f90bb21d5466484a915fe1a3a2b7c7530e3e223c3908f4511110fce43e87530e12288418a87530e42222438f888f1e0e0b9c449883110fe160c2ce888b0cee08ec71c886d0bfe1784472411590fa1d4c384870f07e6225c1c4856f06b238cc08a456f8ea61c8444483f3112e15bc44588670b060e24709871f111e1c24387887919b6046c1ab824b05da36bc5698cd687e70b9c44987530e3e223c384870f0e162bc443c8bcb07e6220c43b875903f21d5451d837d19ae19b43678aa71b5e122412584250bb10fce3a9871f111e1c847a1888880d701ac1f944a5894a17622bfc2ff144915be2ce8866891b129c24086b085cf1e243aa8e230cda223c11d8a1b11120b9c2538b1111050b9e3c487551c46223c11d866d154e1e243aa86870ea6286c444870f10fa388c447823b1d2a1f0c336856f0b720c2c32086b1076e17540e98b110ae602a444182e700eb123403a456f8f121d543438a1b111221f4711888f04763a543e1866d1622220c24086b10baa)) (q (ReplayFast.packedGroup 6 0x22cc44e801f115220d40588899123a0bf47bd86771c722d1c1258f95139a089c05988b50042176c38084170e423aa441288a3116e29fc0b587bd0922375c34a869f1156123c5098419138604a43f4416b898615245f040b1916a22740b58877005e226c01a88af003e22a4390829d116e02c445584c30a9608ec5f0416b829e0594459889d006a22bc00f88a9113e20d471c8ba1116a226c7548825116e140c0c8816b1145066e16c86c705a20b4c51c4165913a22d43c5801f143622a20a2c95906d904c63268e6082470f3c62b84ae806b22d400f88a90e4617dc44e8ea9104a1d5c1b188b70cda336401a88990382226c05888ab0d26228c29f8da9024500d600f88a9026222d4391889d0eae1a2451984c50bee33643368ea9116e209417e8a7f0d9e1a6c24980b303be228c5118639006a3e82098cc79116904662498b5a81f7193c6f440ed8f1a080417840b38a1608cc44d40ad89860592052c5b500ee08540e48a08803f22d400f80a51136142c18f889d174202b4459878b04322d4443b81df01fa22bc48e897c815b029444d801f113a0924089837d063e142c26880ad023a1c7c0ef8575099e03b40cd814518f2354c5a140ad814a226c00f850b113a2e8444c80ad10ee03f4457867719a102b61ad8e4d1db9029600f823301f622cc08c82db116e22743c582c311562d44052872d113e20d418a8b2f1e0e08d407e80f710ee113c1b9837506ee02cc78e8345049a1e6c3ee8d1f05f60adc5a389e7015a228c167840703921544336851113fa1632059c235066e04c476f82810f8e02cc3dd444f94722af412682510f361e7c41087c70262347c2c386a50ed61bec3a589cd0cf6270216dc2c31156007c11980fb1166029408c889f106a1df439d856106e6258429a80ab062a2cbc783823514722af407b880b1a3a1e72161c01f046603ec4598119014a227c05888b70efa1cec0b8837312c2160c0558cdb025a0c5478389bc846717bc2f488b7016222aa07dc0a502322cbc07e8877046622ac22780fb116d06260c489c08467029408c823504f60cbc00f883505b608cc29982c311461c5c38d84c90996101c75d8ef10b0210aa16dc0a502322cbc07e8877046a007c5a882c305b63d0c45142db8a9e2d4418a872d080e07243198511023627f419e8373149d0b0e59780fd10ee03dc11a83151e0e1cb400f88350a6a14cc40588a3080e154431985110236160c78e833d0b7a196412888b08467193c44e4119915e046447988b2823322bc08c80a504f60cbc00f88b7016222ac4ae88a3113a3c7c1194119803e17bc07dc89d0f020e0c5cc40a59132007c44f8835113a0c540528869052a0a74459864f116e14d408c88ab01f60cb407f80f7024622bc29982db11460f3c43041238bd2048c120823f10560c9c26581de824716dc38f811d0bd222cc4cd8a4b079e1a0439283fd080e39bc45140fb803e17a444c82950c9e14d4434829d029e227c41a8221047208a411d88af023a1c7c2db899b14960f3c3408d210e4a1e541fe84070f521da445140a5913a0c5443b80fd065a048c44e831510ee03f4196853d113203ec110801f113e20d438f85b71396266c11c8229059a0b0c1e78d2109c213743d286fd1c461e0432788b7014a2662091c8b308ca03ee11d88ae814f2af4091853d14720824396818108e22b440138c910ec615ec07d80a6803f007c44e44f984b20832032c06501510cae04c8064808f1e3425d401f916a011c711801f1132011c38f843b0f0222cc45b82e78d3606ee17c8756803f011c23288b30382226c394889f106a007c3c0864f116e1a6c12382e70162327433681bb151e13e424c848f126a02bc1bb8ae485cf011c23288b30e3e0caa00fc1c111360c54023846511660a5443b801f07562bea023c8af008e22cc3c582e7052a070443b82bb10bd0b9e02388b30f1622bc48e8306808f22bc54188af008e1e0445b864f113e20d444c81c1113604641738677162d011e15e88ae803f1a5434d88b7003e3b2c45580471ead145e17781ea8a272e0450643818a2e144c38d84c90b220db41c085ac8a4b1c3c1b644df8bb217542cb855e890f26841d088b6822f0c2c32483590056045a15dc315153908062e282010575109e0c2889487f3073c57a830f0b89073e1da81cf15e90f5e1fc82ae875b12ac5c3437b906220f4420802f10710ce603d88ce85b7320c3028b0d0c0219d440585e102fd0aa61fe840718aa23f2117c40711f9088e292858f0d51015e02b8ce281230df44cb40518e5a095476680430a7a0aa404882850366346c0288add1dce0cfc18d837a81230954766822f04461e5c3f980911d6a0ce431381270801024611182551d9a08bc3cb82db06f60cfc091895f05f602421bdc2db0fbe1fcc3818627080223643af81bd06f50aa612a805d04062a247058c2f045e3b9c17d82f50f362f143d140f581ea2d5a03dc07b11650a9e1b98b010b89051e2ee8d6e81b3153c2e9407b920a03644ce81470c9e01ea0a3c99d09be224c0e088eb062a0f5c4b980fd065a08844ce83ad133e0704475811912fe137c44985430e4e0364495886b000608ec11484d11902009c4c8871f0666051c24385a51451051e38f8c79066606640c98487099222f42c185a5054e0aa431b8765028e192c21383730ac624c428b43ad81b2) (q (ReplayFast.packedGroup 6 0x6412c81f90eaa022425385d50ae6068c07181a483272fa457d40898f12040400c81f90006096422484df095a064c21e400382021e2400c89c70d8207fc25d844f0a9e102400f80030eaa1d4c10c8a9d011219b4385870906be05cc0d18573031a29bc34686e30daa0edc170837308fa2e6c465447d939e2c5c45f44718b3627a2044c01902021e243aa83bb0d1a1b9c044444f8f12040400c81ff089217642e984ad0ae6007c21ec1a50f6a021a20cc9010b0a23d2209c57707df064c00f43cd8cda05c200cc0cf0f12271c3608a1b12020f3400c8114879b1e244e387550cda05c44804019803223ea1d1c9eb156e17a420443a183d6153c55643639eb61d52080c36302010e062ef86730bfd0406080856a852707fc5c741018d823114080811505260a94741814784760c540a342a58d0e003400b801507920f343608c450cda296c40e823102a90a4e3608ed11889040634381011596005c0068015078e0f243608c450cda08ec5888aa71b86129c2408559085d04062aa87211f21033e3c486c106c6033c2b5866d0d0e04042cc8c45047605c408a84bb1b86072e588816482e308ec0aacbe9028f2bec0b24101819e1e2414986af0741033e2b580cf0476051c3368aa7019f1a1c341810106c61e247628599019e0e020a3c7890d8205c42cc8ce082031b04080859919c215aa080c3630f1205c408084a3095a129c4e382a502aa153c3cc88e9074215a43b986950daa1acc7da80a90e1a072c2bb8f0b028e3b121d0c7770ef21c2436a874e854b1cfc15241558f1204042e581550d2a10f41d041558f1204044e38171094e012c25183631202310447a84a10bba35bc0aa88fc8743286c209410182021e242b4877682031e244b0809b0baa040400f438f943623ea1c0c56910e90d8e3c48e94868b0d7c18183b08683260404a88ec829b0d0436640d589c603540a6875f17350d06249894685ef362c468414d99fe186c74986a30df6053437942f185fa241205cc13701710b962618549071d0b7e3468bac85b706bc19e42598f12286a0eecb03016105fe04a88c68073218447140198032241400f80390a6a14e428740398162210400c823b00d2053c0ee80390e061c04783832d01ee202c0fe84d901a70f6c1e24039816200640ee817f11ea2414483884111e208ec034814f0d8622ec01c832f062a27240698f0701ee02945078aa710160f6c33982c503fa270412c8ef2814b154403b864d0d7617a420380a5158211f201cc8d5003e241445d81870c9a0d7403b84f705b6036c285826b14ba22044db8039150238fa16dc35d003e05d4300811b079e2f5453d8a790151077600f8905120e2e0c7a288f482ff0f5442088f1047601a46908e731f2a2c3430086730cf603fc1a086fb0bc205fc2b3879b0ec204a67498a488033007c00c843b120e02c400c812903e21e3421d823b10de2344172853303ba3a144a383731f2e2022094c43b0476053c68f886f125e241c3c6853505b604a40348e8505762cbc78380f7101613542b742db8476089c164828119e2092c1278e8506b6213200cc905003e07c419c801f10d608ec0588905133a193c299894500f600641ad83a311d602541308b2f12fe101c2f480f10aa20e043338e25027a16b4728401990d608ec19c8905133a193c2998945003201cc16d897f0aa230740c18ef711d50b6e03d84d10d1605d4475811b1f76044c53188330a15006603d85c507622f7c18882db05be0b8c16e859f1c3e0dac00c88eb0e322dfc130842485d701a42c388911b2507ce0f9801e85b71c5422e8b1d03160b7405442d1928e392c4c0419189da042e085801e82d7007c5088abe816302c418a8191112e0b4442f816a85a728143a942d1932a0b444d08a051c450b460c888970162121c2a1899f062a21cc168832d110e268411d822902ca0bdc16682390932124c0cd896c85a3064444b80fd02d50b3e112824d1392340c78e41c990421e8c3538b9e8323268416789951c4626840c88977003e0b3c4ca8e370392234c1d0899f05fa24240f8822d029e02c44998873140a272407880ff01ee0a04712824d04aa094473482890f361e5c32b88210f561a9c04e8d6b00c10b3e4d0801f0742267c0e488d3045a06444bb80b110e619dc1678a050a6a29fc0cd8c83103d0b3e00f890903e226840e488d301622cbc0788e25045a06444bb83a1133e19dc588894905fa21cc57b8e690cae0b3c29a828104a2207c53f42cf803e07c42ac87530bb21d5438784a915fd0b0e2688164839307244d042b787de218214ec72307d617ec08284c71ab907260e48909140a0a52119c551014b17a405242018b8e0ec20e4c9a10392265400f890918f226840e489951c6e07c47348f11134207244ca8e371cd207c41af80b1139208840c986d9117a117459f8f18839309ec2438339032225dc0e4886d129107260c8897701620c5413d848706723c1c2fb893310e6103c11d82eb0cee3e541968c830bfe0f3c1ed80f70bc221840c48982832313440b5c9a102cb000c00f40b1934202c446988ef03822422038c1eb030605f403887ac816323bc48489a1003e0e844cf80b1132a38dc5ca8b5882533eec53d868c81cf149c07340b383f2007a058c2fd0cee08c455386c7006b19dc1188f7b1a36347c113882704bd007e01a88af02ca) (ReplayFast.packedGroup 6 0x32e2f8800f09021e2c0658a7505c1032e3c585fd00f30acc00b400d935a003c3c5848100f2032c0ce81cb0bde00320e5c67f096106763c5819d093e3a54006419d8902000c3c5843f001a1a1c1f483630de21ba40ce862d0432157421740cb801e1e2c35d82b3001901e6007878b09020f2c229843107920f1c22380790bd214bc35a8631019609cc53c830b046602a40e1851b03a6071c1db40cb8f1608643e182a50ea901e64d6800f0902000c3c58f0b012a31bc10c8a5b0aba10bc21a84ab00f102b605685b30569003e161878b138e032c00781cb1dae19b40b2878b0ea6339c38788cb06161904589820988aa0fbc0cc845d06e207d415f8c870345072e00780cb0f16271c76b827b0cda2dec10480f1039617d475e42098cda09ec5bd89c917c60cd4473400f8f16271c4a085f9001e22fc0e2c23512f9003e3c589c7019625042fc800f0616000c10483b3038a1e2c0fa8b650ea5003e1ac800f11b5082649d85351216212c2b28001076e0eec46d837306be02544418563127a13242f48b691472272410480268bf324ec06580f101fa220c2fac1f10b61032e3c58e9501950d8e2dc8af281971e2c06582b31b85032e3c580cb0f161b041b180030bde005c00a800d0fce08ec29945ef8f160aca208c4811cc10e5e1c18907140a286c1cb8395015228141c1839311aa104471183831b1910464e480f10eaa388c0d4866d1202031420845e78aa2036a2f1c7670659175e2aa810b09dd172e0858fb68b930e541c982728b7f0e4c2c0422b872608ac0e845bd92b216120e8c393016104be26180ad056a18f40e8812f0b3d16ce0e8859e899f133c38e45b187de068a267c4cf06d901b603681090305087642088d5062a3c1c10e45af92be2af4666850e88e315dc2388ed5088116b62038e0f07fa101c75b88fc8b530424081884487230e442d3c18b03a913ae2b08580834b1a542758204803f069400f41a18342007a0d3c1a7003d068e0d1801e83c7078c00f41e583ca007a040c081003d0426084801e821f043c00f41f583ea007a0f7c1ef003d07c60f8801e8207040c00f4107820e007a041c083003d0216042801e831b063400f418b8316007a0c7c18f003d168e3ac85d68b431d642d9459f8eb216b22cec7590b5116663ac85ae81431d6405045918eb21af22c7c7590b6102c63bd80b08b1b1dcc05845858eee02c22c0c775016115e63bc80b08aeb168405845718f0e02c22b7c60301610e561ca80b0872f0e5c058438d871a02c21c5c38b01610e661cc80b087370e6c058456d8b4602c22b5c5a7016115a631780b087070e0c0584389871202c22b0c6b30161157e35580b0840b08140584393872602c22a2c7850161149e3be80b08a2b1e0405845138bde02c2288c73d0161105e39f80b083d709ec20b412598d60492032c1eb00c9088e3a58222843b08d410e412198d60482287cc730d95140e39c8dc0818f1cbc063444b8e72112a257c4af0bb111f6191847c89f71c9c3b040b9801202e208bc02f022d0e9602f83a489c71c2c3a944df809219aa26ec543110d132e399889080e30d74038446b823a11aa199c5f706650d261ad834882831cac0a0427189ce09c20cfc6f9033d098603d8260861b00bc57741b586ee06d2098c30d026101ae1ac806a82a70c2c0a9412b8e7204aa263c5591461001e0248006805700bc015444f8bee113a25dc6471e7104361ad810c897319fc315445f84823b3a099c5450265116e1088fa8889714c40938968882305c447d823b022a2c4447a8b7d003d0a76208829c80bf017c4d184f7081102e608280b88883166405844258e46112c446403f807e010478e883c875f32041968b0d1af21ff2047c069011e11043db89650f2e12e42b68928870f116c22f860485271fa430042858f0602c2080c7231232154c1f584a70c8e369455c8459111a1c5c080415d8a92130c24082b5080e18cc2c1811b0b7e05742448b8c807b00f4020828483f3167405841b78aae0eba067c993140613ea044c30b0f1a0a4a027c9011326000c13d832f0c9e013c1c18747019e1f34569860701120ed406180d119aa1762027c99309a2000c4c880b112020c0417e8727036e013c00f41b79326193c37f87550cda1b3c36384890d2a1d6c19d824b003e193c0fc85d90baa1d4c385870908561094284404f816224044b782fd19e206dc4c9827b10c6248c25d866d0cf219c4166891f016206dc18087270a6a035c3fe88070bce26341c3804f0f3512ee058890112de1c9c43189230d9e1b1c2448699097614d424c848f131a201c06bc57901ad12ee360832f016207e432785d90baa1d542c18f870eca0dcc3e683b511ee254c1b044af8efe28b2060c0c10dd1128e2628ba889433a3400f41778daa1b440bb41a98352007a1d6c3730b8a0e7c1d68762891b12b4378448789563c4a23ec143098615d42b880ef09d21452227cf5b1cfa267221ec905085b000c4834335972a007a174c48d0f1a082a12cc70b066a1ad41b989d4829713146d941498006251a099c8f5128e21542a1882482031c8c56740e381e2250a067c0cf0706038c569874714ea2b1c3bb8a510a25038e1c180cf076e2e6438a85ef05d20dac0998b2d1f5102265348a7117be0ed40a5842d06c1004e00981490db900662cb80d88007007c00181010f12))))) (q (q (q (ReplayFast.packedGroup 6 0x1d043a18f47171100a6007864f0a2a013c0b280fd13922dec3c882cd12461e2c4c885431902218c16389fb019e16d404a897b080e0854100868f08e611bc2368433009a13d40eb81a9003e00a424142018cc619843a0404f911e003c3c585150c9e0254190804f014e02544bd899101e204244e482c7059a1b1c067869b0465029e1af81f10346062c5148200809f14d44c8892310c6232c5bd8edd049a272406b80ff01ee16643d286710cf22002007c00f072e0d4c14a804f012a25ec053888f0f220c542a1800f0eaa248c07e8c81139208e4163843713223d6c03c83ef054e293a21bc66d1246218c36089fb019e138c20385e90b6a102c17082690cc2164214ac00f06a60a541cbc1c111cd0d4e50d896e852b1d541a986c11eb60a543a94353814e223c07e804f0eaa19b44c8835312f614444e4802d058e31721a9c0fd0a860d4a14ac38307de1492067c99116da2502053c295001d013e3aa80031f0e003c0678af111ce223c4c8866d1246218c0b280b301fa14f43a9870f009e272429b823904520b1c1cb80a70d1e11cc236801f0bb217540c5854d0b1d029e07e89c915fe3a2c0558373014d0e5e4c88069124625040cd86cf02b2125c4af404f872e127c21b83b6801f232c3aa892310c605945bd800f01fa14f457d8705062a0c5c18c85e3195e239c19a8f5b05fa31247d987f11969003e5bd816511961d54336892310c6223c0f88b7111ce140c027800f01e203dc07f85990b623d6a2ccc2fd1e01013e001854f009e26442e9830103f1140e465816512f62dec3aa8503012a0e0c1db82f30502095403c85131f0e23dc2d585848a07000c02780e11321136e07e83150a06017426d455d8882032a28dc96d12be2baa287c68d137d13962048986897315142bc857505bd12c634a8043040912ae0c580b306a1127e2bc836b0b0a294428944958af216042888958890f09344e041598a1e325c0ac4483831e20a2240c45d031602a222fc72d17f5100610286ef095a110a1c8c1f501510c7618481c2863704ec1c8402384aa0c74011831b0802189c38185e51ab50c6e3f987f906361f246fe44538712105c2c044438a26070c1ee443f8a9e260221bc575145110d60fc8584886308142c0442f85c20a6c204442980ba2d1a209c02f11a20cbc1fdc03505050fb618f869687d30f742c083b90ad20c421eec2050a8a1602198c02f11a20d6c17e822d0502092c70f884d183a105c58a8980826b23444a389930c960fa419883ed0c9604d2198c11d11a2251c32586b513021cac44a853107f625d448384b700d623b40938f1d11b22dbc1fe840308161fe428987db13e60dd43ae825d06620f721fdc11d0c9602ec56488a1120e01ac1b188ed16560f2e1b983ca87d323444a383e9130209ac476826504d2092c1fd826b11da092c214889487d3264c32586c1056e0fa21f6c3c7120d0ade15b8232878f01dc42988ed0ab20d7c0ff89a50886037c08d87cf141636ac11f88a0826b047435a898100ee214c47683c7012a241c289835f15620fb45058a290e9a040c09a43fb80ee241c1af8ab11e3a046c0bc8109020622821f4c89504d623b413282690496047478e8a390236049c1b989810e82101c1e588a10cba117c716870d0cc211b43fd85910ada33921e5c327031e0db21e3c11d04d21ad44c080950a2615a4466430387960c0c5148ab1078d0f2e085897484cf0c7c13387b31cad0f261b9837d1b9e23b21c5c02f06be23b44e480f103e20e2c1d88a29078f062c0d1438b805e23b44e480f106be171a0c1c02f11da2724078835f00ee269404a89810aa207c40c14363862a025e5d088ec80b303c418a85dd081e01a427b809712ce016419e81db092a390c11b8362867b151c0598f2d0351025e27b83150bba39ac207804b00d2237419e805902360e2c04b870901c50e2e0348ad11c860d8e1e987b8836f0d8c0c8412f8a9206dc09743639cb606a2182c8a1031e068a159c35b021a0b7a152c4170732160214dc1f90a22163214bc1f90a220a6a147c4170b7d09ce4e78992842f215429c888283bb144c2c041cb91a2010c47641c3871a0e2c05441778c9a129c3c689fe81470a140ee85130145032e20b83890b09028e22c82e080f31e2c00482050a2600b61c18580802f0f541188b0c801f2dec4e440098f162934004400d9aa62d9c206400b88aa028c15f84e4801300340048099032e1172004c003001e00242038599001a1e2c3a9870d082500263c58a75001a11244d6800f0f16271c24089030e161c3c0ce82e10c6200b4004801706be3bc4139800b07f605dc2438b1c802f00243c583f8801300b4007848112061c2c1708631033a00344d6878b00f20c2c0048297051e291c1824009935a000c00784810f16271c006844912061c2c1708ed70daa005c2ae819d08aa354c386802d00f20c2c38784331c4e00240e1851b0ae60dc203cc63108921e2c4e3848104e60d8400583fb0eaa1b5c36a83bb090610ca016c00f0902240c0ce800d08aa354c0894017885e00b421b40158a6a2b5a006c00f09021e2c00b800d00f2032c1598014833b1c2c384840a819719fc74089f680f3003c240878b00f218b46c78e9508b101e600b800d001e12043c581cb0bde005200bc00f0f1612040658017039601e200bc481042e18b425c8d8f002d) (ReplayFast.packedGroup 6 0xce42a281d390ca23420b8c21d006a01e428a800f047601a400984e31436074c54c83c302e2062433b83fb06aa2fa45f183e115b6009407b81150b310626449811512e505c6007823b043a00d403c83390cee004c2ff85e10e060d5464185150a262f8c0b28ce7004a2bec1ed888310f205c441885b510f60624016826111163d1c35a41d3806a07c40e9800f006a0874289851500f209cc0e280f1070600a41db82838622030c0d44273867219dc1c183690059073e2a281ce84c300d428a8383149a0daa0e8c5ab1e8e0742118ca831339087601a8013001e08c410e423d8706105c1ac832084670c2c115421d9c722674115830b0d1a08740c58248845715141c1822b076e1c5449881f506d6125424082b916cd08c601a800f0a2a0af20e3c383005a16141da83b3038e1ec2115c5450706108c1db8585038e0e420e7c22b039d08be299816484570e3428781c2843b08ec55382c911a22b6447641d383e20d7c28a83b5063a2c4a0aac4390bce10ca098ca9307ad00d600981d310fa241c01a800f047604c4482867702a904c6293838f0a4e08ec420853311ea087446a8307040a05cc09882a507350876008887c83a7241c161800f047600d44788841002623ec0e989050cee30fc47a80771c720d5464185ff0a2616d41e783db07be176c2f0886111fa062446a835d04d60abc406840c8313272407b818883a723ec0078907006a004c293823b108214cc47a821d0a2608140b981310b1a074c1ca80a8843b149c15e41ed831e1c741b68371072a19a415f414591aa105c18f8393028a08aa0f1c3df047a283a0eec1ef03c602a20dbc3db1a5503ee18a819b135606c416d40359176241c009800f01f600d40b28ca1022b03f40e2403584620bf4541867710821b1c08a8034834b150c11a8bc901fa320c2bd83ae82e7144c2184171882e0612090c393094103ee4838013001e3ddc07d411580ce19dc29a8491150630fc4e683870a26176c38088f51a3e23c44208f7b09220a0c125825109321a5442c822f085503ee0b2887d01f6105c1c9831f06da04545418275194204fc2de4115865e0fec4828ca1040a0a3a07dc53507e6210429988d5043a2cbc07b84d5101613641ed80fb0cda19dc650875481f7347c47a88f11082273411385990bb6062448288fd096214ba065c05d18ea3312014c56903b9004e0098121005206dc2b881a514ea1602009c029002604841af8115001e000c0b8807a802700a407d835b024200a42b8838908a607ac0658575000602cc3aa8753076e19843878a5300261e8207dc0290ae206dc0f58361024206dc0148571001e03ec0b9858481f7000c28980fb1c7223aa07dc00303da38e407d8a8b067105ce01481b70ae216042208575005206dc090800303fe15c41db82e30622034406181a902e612ba0f6c00303da38e44b941ed800638e41304121805204840db812a83d7144421a412b83d628a42ba812a83d715c41a841a5876a0ecc0f687b0825715c411985850e2a127a090c0290ae20484065857107710486014800f03d62344497858303f22604090899d10de04ac4768389082e11042ba82310ae20a3c21183dd0abe06940548273141e33944a380830cda0f3c23a41218a6208c417e86771f6610a42ff8701024104ae39585311a3e08c4093812b08961414280824d04aa1c0425e89cd0c0209dc4d38a1e87730e0c2bc869503960f320ebc36103ad07ae0148571001e07ac21b88ed03fe0e241ad83b908e611bc4ce44739c72104a237c2df097215d436f85d486a302cc1db41eb886e00a40ff88d10ae20e0c0f5899d096215e42ba835083d7003c01488d10ae20e0c69b851307d210b40f58946885b07fc2b8855911fe174c24e844119c90fa6289856f0b010f362898584873312a447f41b7870600a2038c57103fe0d6c1c483b4808b144c0e183e8805311bc022802910fa003c48383cd1bd10116014887d085a003c47d8907000601ec33b823b032500a621680290aaa06dc20b810b00e2026c1cc804512a906de216802908e606dc27b80770aaa07cc085829782f6308c0d141b788e600a447e81f9052e15540f981b7032111ce01481f3009d11be5028906805323ec483842d000601ec007823b005111b60f985a903450e6e1cd80a8853728140fc829b0ba6145c2c2442d801e10b443e8907000624140b8c67702e110de08a889482431cac5538227024110b645d842d001e08c4483846d120a23ec33b843688db003c11889050053003c33b8b11005223d221bc55518160642211c39509d510062a284110885003e0078992872f0e4c046435386b62eb2190c31f1cae12040fa86ea852b105c2b880b307120d641dc8a290aea161210ac30b0b720852119c0b30706256a10ac5710801075e059857107060ed20dbc4230ba1039607881a2809f155408581b6805328143a9870f0eaa07cc00185590ba617642ba8cc909521a3c05483951d15003e480802911ce0704007864f0a2a1e2c01488e7009e223c4c8892310c6232c5bd8d651f660594067c54301fa2bec5e485e3062e0c642bd8d6c809f2644017835b11963b74125837d183a21341a6897b02360392014c00f0c9e145402787910a8602544bd878b1322248c431816501fa27246408b7b058e0b344fd80cf0b6a00a43ab819d880e17a4385870f033a)) (q (ReplayFast.packedGroup 6 0x1ad4176859080b3046c0ba850c80ab0eec1d981f50b89005e0ed80bc802315ec33d81b68013003c0088009087a005c02a899d0c9e1d540b1818880ab10dc059827b0476000c3c6804f12ea082c4a3842905e63efc076404f8f1a10dc57d82bb06fa12ac12440178022002421e8017133a193c3aa804f104a25ca027c66d0c9e003c11d8b11128a23fc1cc849d0d1e1d4c3878afe802f07cc13d8245001e000c0238947002e013c4ba40178f1a000c11d853907aa005c58880f1059206a40d182810c0212ac1b3818f06ca092c2ed85c5043e02044504009801e08ec68f805500122674435892b1126150c06888108013015404f805900261c9c007823b001221bc49788950a8637dc02b80ad153a142c18f837d01a6312466280cb05ea076450987e30f6e089c568827681a7003c11d80130e4e347c02a809f00b20024437892f112a150c0688df700ae02b454e80d301f20ca408a82f50592089c57380dd0f2e2aec54d87b6822b21bc44a85430476347c49780d101a6251c4ba837d063e0a045a3824b02ae2d0c0ae82b081bb004c0078727139a2b9c09440d3847637dc668832d0cf60b24381831719d60a4a068c0fd18860782056c727062a0b3c5ce8384813f003c482890710fa059421d811480ab0164007823b013e07c402a899d015a2a741ad837d109a2eec1d840ad925621ac0a7800f00261c9c68f823b012a27240b2897f01e214d429983f301ee135440580d11289015604f81f1029e016400780130e4e347c11d810d00120aec54e803f125e0cb404a80f11302034c4ba854b170a094405689470a7e037433d82c9168e016c02a8c4d034a0ddc30d89dd0f4e141c27d40dd8026027c02c800903e2003c11d810d05760cb40788a9d012a260468f803f01a625d42a5894d1b6102b6056821d0569034e0098095130203c4497814f0e4e003c29a853307e603dc26a880b128e03460fe84d90aa20f6c2438b84813f003c4828907108210ec0b287550a6a07141f9866d01ba03dc4e68db10aca034a02cc00f00261c9c68f823b0bba273c5078f250cf60efc02c809f01a208c4449854303c20592068c00f0476004c5078727139e074c0b288951f3a37dc4e7867b0bba3c9411d81f7050233ac12787e8813f060c4824059801e08ec0098a0f079e09ec0a7817100b207c454e835b021a027c60e837d022609244bf83b10316232416e80a9128a2e8c0688154821b0d6c0f8837d07620bcc346828104960432052c78b0431016600789cf0cda2414150890680230ce4052805903ce000c21b890711a200445d288ec8023003c001890706c602cc11d801112ea0ba44ad837313922cac078833d13010046008800e83cf016405283390026079c1068009153a08be5d088d0841b004c48388bb10fa235421d85b90eaa286c3a9866d11f618ec154841883cf004c19c800f04761c9c1978315012a051c004886f125e234444a8981061616e42a18791002227244b8897501e6078c4a3838103ce19b433d82c5041a1d2c12381290d2a1c1c376848904c50836007867b062a08ec00982770ffa27041e287f30982083420282570a8227720f3c00f002608ec3938ae70bfe3e541e9812883c7130c2f484070a9202b40cc8a56828f003c483814710f901660528339001e01640018437120e23440f18ba51539078e3c680b3000624bc11d831515f625d41058947141e0f64153895a80b3003c0528339002608ec393818300b22a740e9816511a20d641be8267011e119a0e9c5dd0476134429a8aa70cf619cc79283c303a622540f0c0fd075d074e3c5830680b3004c00785dd04760cbc18a8095154e2724507867b004a0efc01f82c503a6059444a898112ea150c07984f90fd21e5c3cf879b00b1074e18a800f04762bec0f14183801e241c21d8306814b0ce4052800303a6241a052c1e70672004c007823b014a07c40f08009153a234404a835f1302060c4ba810b0986152c556864109dd060e4378013001e14cc0c18946814b241c45d85b9014a2354135850b06ba26dc59c40a59082003c11d8013012a23f4052822f11e9079e19c82a503c22a740f382b98006074e3c681d283cf003c0a78013047602540f181e702ca0e2a0f0c1f1005e0d6c468878b03c1078e007823b00261c9c29a8a0f077e078c2ee8f25154e19cc33d8315139203dc26b82c503fa13e44e042a5920e10ec15e800e851f201c4b341298026003c2ef85e1078a24b43cd8129048d09ce1be826185e60d4211ac3b706da062c346421d8ae6068a0b8c23502e100b638a802c83cb2fa42ff86f519fe0f12045c95f02b633dc78e40638116018a08fc513023e15bc20641a594721f9455e41718fda12fa047c1e5072100d610288d1128e0c2c200401382e2003c10e8513006a004c047886f125e098444a838307ba26741fd81a507c10986497886f0476053c130899d0cee0fec4e483e101fe03dc2cc42618a261514102802c811f023c0b8800f0476087401a801304c20ce433b886f125e234444a8363047a2f8c4b885ff042623b407985e1033600144af87d904ba3c72130c23311a106ae102851307ba0e343468401128d023e01a81f1029e05c4007823b043a004c130867710de24bc468841306c60d7c4768383065a0d54109819b076200945148303035614d407b84d707b6023c30d4261806a) (ReplayFast.packedGroup 6 0xad40e682a5036e059c34886610746003c182421d8266251c08e8095092626042f480cb11a20ad4091c2a5024606da062c0c5009204741bd88ed043a04040768361051a07340c9847911420664672421d8442047409480951302130c2f480ad139203c458f833d064e2be407940c5809204a408e81b702be0c1c476838f01661e3451183ef0716087422e80c509d2243a10ec4c507de08742bb438f82be131408e8129012a26042f4851887170fbc00f42b7823a1332002c463000904d615b8004813f027c09a40cf813e033a1c3c09f0a350e161e38004870312ec002437b884a0012080c10100090a7e14f800486e3113c002405f80be0012091c12300090a7614e800486d3119400242e585ca001208bc117000901ae035800486cf11ac002436588420012199c33300090d561d28004868f23cc002433d8ab60012194c51f000902ee05d8004855b0ab400241df83be0012190c5cf00090c7649f800486232464002427184e20012183c47f0009001e003800485d30d1c002427f84fe0012171c4df00090b76429800485b7197400242c59c56001215fc94b00090af63298004856b16dc00242b194020012157c8cd00090aa64d18004854b292c002411d823a0012150c65100090a4e3e98004850f139c00242778c720012131c6bf0009097e23b800484bb18d400240498092001212bc99b0009093e35b8004848b1b8400242418f26001211fcd4b000908ee557800484632ad4002422f94b20012113cee30009087e71180048433210c002420d9d560012105ce7d00090806692800483fb327400241f79c5a00120fac74d0009079e69e800483cb31e400241e396d600120f0ccbf0009074e3218004839b2b2400241c58cfa00120e0c681000906de30b8004832708fc0024189848200120c1c647000905f604f83e282e31a24002416787e200120b1c60d0009057e1fa800482bb184400241598c2600120abc615000905562f68004829717ac00241498c9200120a3c71f000904e61f38004825f0fac002412b8c960012094c723000904560e6859e822315c42ae40f3800a1c8c08840dd800a1c8c0a540d3800a142c035835907490346002829d023a16dc56487230bae03343898a11081209943e940cd800a17a42a5835f021607c42e1817d155a28a409c82691085032e00282fd023a251c0a6805d18661a543f78286817b001408e863909ce08844c740b9800a04740248513040a1514221840d05c2163404d830f082214ec204856d08fd02de1c1812a815b1a4c002409f8bee001204bc02f06b6152c49c813f0172249c50b40938ea610ec2d14067838222fa029c1c1118d010618c80f7065900e60348707062e0c644e0869917f900960cd85af1bae02dc0af40218a7a1c9c29b8158802705244a24011820a04dc0b3400f820e043c450400990f214fc7988727012a1e44616800900a6107a004c7b70f461e5c3eb825d1d9900160028009001e08ec61f801118ca126a008c00f001208ec61f867700720044007800900261c9c11d8c3f081e19dc4e4831501e22b6c1aa85ff1906059438085e1120e23444ba838b067a10dc4f1898101e6049c41689a68023003c004823b187e19dc553801102ca241c04b88d080230024007823b0cee004c39385ff0e060d541e9849305aa084c6418e75154e14fc04a89c915b60bac6268c2d1b26107c0ab80fa800b0044004800f0cee08ec00282fd0936064c2488387168e0d546eb80211ddd00160088005004a003c11d80090cee00e601c8041154e0594117404182ca241a01cc16511d900960088005001e08ec0048677032610dc012809311e9009600780090cee08ec0c9843700720094020802f11a2193c1a44041801e08ec00486770082064c43e4041917616d413584d100261c9c0c38ac30ab201dc1ae8523143a0abc1fe8e3b019900e6007823b001219dc46a88b911da187c0c98436804b003c11d8e4f00110016007823b001227240788355079e00140b2894712ea154c2764005801e002411d867700261c9c2ff85e113920d54012819b1cea0c5456d8e3901fa03dc2dd80050f3e1f643e3825d1bf9004601c800f0012004c54182fd0cee29fc248869f091e36bc5a382271cea0d54020802119a20044753825f01ee3e32008c00905fa003c6d780410022019a01cc09f015a00e44a388bf0382236a01cc0ad013e0024009800f0cee08ec5538039017a032c0b288d10e222602065c8b911da238409788e2817b003c0048677002608ec55387270b1214a457384fb0d3e29dc2ff82130e0213fc1f28c248073003c004867704762a9c73a85ff19061c0c01c80bd0a162bec21340bd8a6a20f4068887a8073003c004823b0cee004c29a8355079e39d4553814f06f6035c4b187f3080631541d38039117102b6056894700220592056c09f002202b40098095065e0024007867704762a9c0b288d113020e2c0f140ad82ca25d2008c00f001219dc009853500220cbc11d8315139200fc78380f701ae079204fc01300121b040078677120e168c478884111ea027c45d82fd02ca14d400883f301ae071463f822701ee270204fc00f001219dc11d8aa7120e16d404f88d50a1609ac0b280090026003c33b8ae70bfe176c0b486b511f9027e00780090cee004c11d8aa7012a051c47e8861079e0d52040c7410402))) (q (q (ReplayFast.packedGroup 6 0x93407f89c0806f078419c822d139203c42d8400d812a053c0e081710cda1c9c29a8079028e047415a807b007e003448d8f0b0aca00dc49e849305d6084c0cd86c51356045201bc1f106be0b6c03b8a95006639740c98199105d00ce04380a9031a007a006c07900f602540a78535028e17a4006849305d6084c0cd8105135630b411085c117b6106a006c5e9026a0d7c0a38dc3056e03ac51480e8801300c404181c102e200440b2800910f631bc07e83ef017e0c4c511832d044237e40068256801300c404181c102e200440b28095001200ec78580fd1392088411688c707de02fc12b8a23001b00dc01981a6801300c4041866d0022059429a807901a2003401f83c3062a009c109819b001208b40208afb0173272407f859880130c5429a8011078621e445f8afb092608a4004402791260ce41168afa801b00c403c808301a202540e081710cda1c9c00881650a6a0ad403d803f0786003424982eb01ae066c10986c5185a368c6d6400d80220f0c08e85e9028e220c6e180fd0aca13241f789c9067a15dc1148027001a160c4538764810707f4018c907068202e4018866d0e4e0044041814f12ea21bc49788ed04160dc429a80d1128e035c24982eb042604da041c66d002225d444a88ed04160dc407e80d1128e124c4e482c70d9d00c606e85e901720044393897511da14d40f8813b11a208b44e4804101e205044a38083133a0124018408391a224bc17e8edd05d6048a018c1f10352004408e83f702ba055c38780310486083c10886b9163a020c6724141850e098c04b832504b104ee15a835f01ca168457a85cd076903961af865b06e6171451c824b136d03760088a990bd225d44378895125e23b407e80cd1392320415a8221045208e416382cb054a055c013870d079e06746908563128e1e5c5b4801712cd02e622484550172037434883410bd223b40f8819907de04ec468822d01ca272209dc35f061603a209bc6c501f6045661c8dac81bb02e41a0845509920374476831503e20452091c9e705ed04561f780110716068c1fb80f1065a08841168157056a2342075c4c9189e07a409e85a5032e0752074c2b5058a1cc410c40dd823a15441438741080e097431982ed027a16445d18245015102e600880cd12ea22541b180fd065a088422a84490022047405f83ef0e1e288c19482db0171034608e8287010103364ba8895018b23b446880fd1e0502fe10483ef11bd02e61fb8037034d025e2f4811d050e101c4c382a080b71d5c0f281711e45015607580e9034205e405f8086808b05c40e08c4080230b0c008401982fe22e2008c907003200440228071002200641c48129008a025c1ad8513023a0c7c06e839714c604ec0e8836a803b09a41574019803a0044483801900b6047402285130aaa0454094857103fe0e0c1f485850052089c2ba8055094a02a200ec01d120d016e2898129023a0ad40e6805b018a15bc0c98a110e3a288c1938227088e1a440ae40198a260114094811d040a0124170840d00b60064262833d022a17242ab85090161016e08e82e1008a04a414e81cd13d60344204401d802223b405c892f133a21bc2898045029e13441c180cd11a208b476e82fd1392094414480f1003a069409189470a7e016c4c488b11781048e022855704bd02e602280b906be073a066c2b5008a0d7c14e811d03e203341d8840905260b8414580c4822b04a426284cd067a08c422840d19e7e2c7a00cc129023a01241bd80d08023241c022801906b6142c1f681fb022a15540088e29114209bc70f4115808a04a404b898106b6142c2688e1f14c609bc08d81371662050445084b502be13ca071ce21128d015613e8328808b0b0c44a890700aa01142858129023a034c46889471c422674024837b01ba0346171827d060d02f619184c3017a050c6f0811501dd03060af810f01e502f60948451020e11f40794055808a0c8433680550a16047446880dd017a0dc202ac06b120d011616180d1112a241c02a8045128e03044ce8e21016e2342060c21501710116483840f06420c441b8809f04f60d840224055912a241c06885130252047402a80e3128e030424980cb11a20ad40e6810503262844450832703d9041615a811d02450306289811d133a1514102804906ce03042c682e106e215b420440e38a26103c190866d01c6027c05ec2fd18ba02f2071c9070356267201dc03b10f503461618018815b052403d40458aa615c405985d90952011202ac51d1352304c261863d05c90066483805511da038c08580190aaa047409480d10bae06442e5871304be058c2724019821600644ce81ff0aaa04a405682b511a20bf417b804d0b960a5a056c129094609dc08e827f036e089c330811d0252175c2e5871315d1006613b81ff0aaa047409484d100921e3412783070946243c4ef80190ba612b436a80ad1661038e04a8981098617a409484d101c6041419e8b3081c704a47db40c5856a047409482a5036e19840b38690815b166c20480a904da107202ac8ed018a2254094821d0442272407880550166038c0d481a3130200c40c783c912262284108836a80ab267409485a1012a150c4c085e9015a032c4a388d109260ad45ad81d30d2a0bcc158828d00a908764ce8895025209dc4a3821d01660c141c7ce2111a10c1613b811d0252) (ReplayFast.packedGroup 6 0xec00340318b46087a015c0070012051c2858029863e0cd402d4007800e241a010c05f00ee0b72003c00700120084014802b0062251a015c3890a160f72014c021000e002401483ed128e0264015803186622672015c35b06fa0b7a014c00700120d6c0a7850b002225d402c8a628043001c004835b005e00841c4805511a2267417e822d0502092c0464021800e07c4004835b00221c9c4ba83ed013602641a789810a46019400889750a1616242428cda800f241c0088975112a14f400480070712008408880330ae20a54059899d07d2234467280e300662674034801112ea142c08e82870272127445285d51302160c64583fd02da102a010c895004200a4468894700ba142c06582f7133a0bcc1154021802225d444a892f10de103c02a806b133a234400fcfb3045a033a003c90700420024003801e8053142c014401f8a16004418f837d174225d410b8437128e234407e805d0112056a003c021001200c419a806b11a208b421b80fd0a7a24bc43782870a160cbc08e8bc90bc60cb429b83cf08c2134c38180070cda082c1b880d113023ecc1118038800f0df403588d1063e0a1c393850b023a055c0ae8201000e149400f899d1c1205b41ab402984d60ad415480d300560d64204870f14c20afc0144021920e0084004850b063e0df45d08031112a251c46880fd15d6022608d8357049608b4662402983ea0322010c009120e01ac143850b023a00c444a88d101fa08b419686ff02d226043a0825d1e8e044a004c00900520084030ca05043d01260a381710e9d008600880090052051c02488fb11aa0c5401088bb045a272457d80f1086e1d5c0f9804d8b620112010c0110006235447d8905056a013447a806111e2051c3ab866d008a15fc0cd83ef004211b421b40618326079a010c31501fa2bec01082390452257a026c147023a0b6c15e82b503ca1d4c3ab8c4103320fbc511845106da064c10d877108e21c4c4f54049801200a4020c64f043d001e076878d094e0eb400384ab06a2116c1b74033823a0814024828500c2129c1208007014500a64838041006600242b880b30112013447688d1045a27241c1835101e200a41414089802225d447688d1062a08b457d88950ae210b41cc81c307d1013602480608083241c0448033002200244ba88ed11a20c541168afb139203c4468822d008222544a3892f016602a44ce82fd1dba0bdc4f3804d0b0e0ddc26581b5037e046c096843f02f502a605980490f1a03b40d184ab07de0e7c2e2820b09190226483840f006600440348009016602242ac897510de24bc47688d1045a011c4ce82fd139203c407f80f719e23b7417b87a5049601343fc825d02f6100c4c0811b0a462dba044c033001200444ba80c5086d00ce019890680c3144c08e8205050a10ba019c009016e241c004803300c2022403d88ed014e0ad407881030212272445083ab0d2a0e8a04fc37f0689020e16689c880c30024019801100d225d4497843711da085c01ac0fd0166272429b82cd047208a401a895b004a01ea01ac3730b8a2af43b180ab05b2257a019c907001202cc15a83850066103c13d808280670ad44ad878d094e243c2a68981079210da00fc11d0a9a1f8200ec5e90992077a004c035001202e4008884111e2235447d801d11760d1c482801f11ea124c11682f11dba2d6c4e4804119e21b3c12880ff013d007e45d8011068e241442088f111aa23ec29a840f00c223f426d822d05e23b744e4804119e2094407f879b11ca16642c38671039100760a380111082235403488fb0a6a144c08e82b5003a0d1c47a89050926074c1648b5b01521a54574401d803a01a42898147023a0b6c15e88d5017e21f40ee81e5188200cc15a8147023a13341f78a23145e007c0d1819304ca030c0b740bf802223ec2d682930496099451c83cb108902e64838035801200d404bc515043d01861438147023a1d0404b869505f100d6476803500220024289831512ea21bc49788d100c2251c116804113922bec07f838307ba267424982fd1dba16645ad8cf104a2027e3388ec080c32344497886f002225d418a8513023a103c1438055133a08b417e8edd0082272457d82f719e2092c07f8795081a1ea434a809d00c101561028401061e110a01ac8ed001200c402a82b50a26047401a840f08120b8434a8205023201ea01ac27b006a020e04f807a803b144c2b4801c80ab09ec034803f062a015403d809f0926020c054c3150336084c36286950562092c19d833f012706e44c4408380f22254040c1f106be0e0c1d88a29027a15ac2d34079862a0b3457d4055840a15141588b5f02e500c6008897480130024018803b828e024a00cc5a30ea5003629a83150e4e03f43c88b9d1392312c112838706ea25e2004c03100f2059429a80830cda05c40e08009029e003441e88d711d631bc2b281f10076238c06888db09261b3c17e88b906be006201dc5350e4e162462a8175196200ec2498d9304260b540d789aa80770ef42018699169100660a385e9026a132446d81df092604140c4823f02060152006c14f0cda1c9c0b2853500f20474006803f03e200dc01d82870102246c00c822d008202e201dc0950cda1c9c29a8213033603ec59d8c390076124c17586c5185a36b41df841a807722fc48582f9045a3b7434c80411392)) (q (ReplayFast.packedGroup 6 0x1d14261812900960304079890d02ce28d405e81431bc200442b980ee804b002c011c02f0001006e003869b008622fc00cc0070e5e1a6c12384931b521b3445686790ce20bfc147898a80170594005801912e9002e0058007000a304c497894711da22540e588d1059e2e743518b9b1c8a09544af875f09e2382a005c9750016006609485cb0681002e0058005002f001c48889468017225454e800518260aec497807b015a0c2c4a3800b002b001c4e48221047208a416582c7002e23741ba808a8017001c00280c101e203e40798913054e059c1b5836d08ae063c1f788a119ca064c2f94005800a010400280970036002c00c800700920d6c0178729000a07c402c80151236059460a8029118e16243e8807d06fa113200dc00b0032001404b8049000e0d6c0178005014a07c44b9805912fe162466d811b06fa044c424834c8033002c00c8005012e001c00d869b0e5200140f88023004a14d401f8bc3005222e40b080f1028e1d5c0f281a302e20fbc40e4029800e1a6c0144023800e0d7c03b812b03e2001454a83d705e6006c34d8147168a1b1a00dc14f000e1ca42078a9d0036025419c892b10d608b401189c8801b32ec1ce400b800a01040028097001a00640058007065e00143978a9900661a6c48d8247007216243e88c6b155234c403e82d703720de43a482a3146e1f7a01cc005081e25ac445885b003e014a019c147066a0cca014c0c708f500360058745000a051c014400b80320034003803f0e5e1a6c5e1800b004a00cc43c830110f500ce20780fd003e058445c4025800e231418088e080170014012800b028e1d5c0f281710f85009600380050d36059407e816100160832010c3ab1791003600c801b12e60ce444988eb125621ac006401b86d2001200cc2c30009002602b8006800b001400480190ae2011c4ce801b0692001c46880e111d900660038005001200644ba892f10de1ca4059801b11a200844ce82fd06021a6c476835b098e260476e82f70d8e148c1258253013a19e4338832b0b8a0d345df811b00f9008600280470011006e0038729000a00242ac80b3005e04ac1af807711da01b406f83151412064c15640198ab200e2004c005081e21bc497889500122344012899d045a006429e80fd15f61c1418b83190bc63ecc657801a8033103c44a800911a200644768975025204bc2a982911682008200cc007125e21bc0288018804b002446886c1020225d4116804e8013001c44a892f0e5202cc019899d001225d429e80fd004a23b414a83590d3614dc3b18373063e099c1d883090901009607e853d125e0c5457d8229047201e40124033800e129c3c6815302ee082c0e285d508820284177895a80430df4010402b805a08ac01585610dae0c3c0ca87190e1e0c940ac8af902b90016003800503e200cc017835b11a208b40868b710b42015e20b80908067001c0028057125e21bc29a814f11da0c5401988d1039608b412a869505020bd417e82fb133a274c016875f11621a8437b89668067001c00281f102560d7c03b803300be027c1eb8a2906120e340c581950902149438c832505b6228202fc007133a23b400281f1068216842a88b2110a100ce0f8803280b30d6c3a2813f16ea15440398ae3126d00b60e78545005a00aa02bc04912e901561ad81cf03e230741be83350b3a0ec418d868c8093155c01cc10b04bd00ce003818306be01dc32d830b026100ae1158545070600761d4823480371fc40be4005800a103c29a801d066a0004437892f112a234407e822d15f61c1418b83190bc632bc64083cf0036007c4ce8371070211d408980850422090a00dc92f10de0cd41be8ce50492195c0d6818f1382006c450400186fa08f41ac8267011e000423385a0803b0014003801d10de24bc44a88ed00a2234200ec01d0442225472f88ec803b001c005812b04f614d4207886f125e225447680fd003a33944e48c8107020b1c166807b09ba27ea00ec0070cae052c18a80fd139232041148239054e007427083cf02ae06dc3878e8a803b15ec4cc89c113ea1ebc03180f480170664005819303121142005c00707de066422a812b003a002c2288a2900de0aac13c8d531d2d00761f784550256055410d832509020c2403a400592ea001c094840f00120074437892f112a23442a1822d00ae0df419a802b01e2043c0078107065a001410381ad19ca078c1b2899d1dba3ecc1298aa1130a31dc3d1402b825e0b941be812909e61c4c010c0070492382413a401d800e0024207889511da234400cc31504aa117c1b240118e32052c79140098176003c05d812f02520ba427981891421001e008802b001200cc0108007068e24140a3850b023a22ec11682f105021d5c125804505f20c7c00e846880230a1c015800900660084003801904e2004400181470a16047445d822d05e20a043a9875704960c7c267877108190066003802b0012051c1a38019007100ee1e7823a806700ac004850b000e06140a3803b11ea0d1c48280331c4222ec135831d056a0aa41aa811f0d2a102408c8a0503d601241a1801d08b100ee0038009006600e614381470a16004408e831f0726133c1b587411e8e0972019c069002223ec07e853d11e2001c0a380090a160474019843d063e077c02d84b50aca13245d38caf099e27b41b981808067) (q (ReplayFast.packedGroup 6 0x3b74144825300c20004003800b0d820bc434d809d0d8e19e43388bbf190a336c14c86f280130004001800d001e22ec00280090a9e004c003814705cd003600780050006000400388bb0d82004427b800d1dba09540a24011800e000400488bb11fa3b74006824b04aa144446a831f07263ba2007c00f000600140a382d3000e0024000827b002a07cc00888d506ba2c5447a812b00ee1b9411785a8802b000400481f311fa061c2a780110027144414d4011800e00040a3869b02c21d5c078804c801f000c002800d000e002400081470d821d5c0f2866d02e2084c620856507de004406d88fd001e23d40098015032616a2007c0010016001c25b884111e21ca400740158012000400581470eae05c4095801301e216a450381550075004e00481a3034e07bc25981f7010d00462b684c90aed003e1ff87ff0926039c057858b115a0f42006c0010d8200c2005c1650005002600080090016018448340098002002447d887d000a002c000884111e2241c0a3800d11aa105c18f812100b50036003854301fa320404189c909ba0b1c4fd400580020014482400b801600140038001120a000c0a3869b037622ea005c001000e001403d869b10fa000c004814711f614f447880fd02c21d4c46a87570b460c7c022853711821282004c2c3000500161a38003920e00060008009000601c4000800303fe00242b8800d001600140fc80d8801700040048571043e23b2002c571000a01040038947039623444c0869504aa002a006c001001202da005c0070e520ffc296834b033e0cec7b783730e0211142bc4003801200040028437001e000c14a804101c62342001c00f00120004005833900060034468400f8012000405b81d6801b00141c481168013001c0008009001a003c34d830105fa08b476e803d05121b343638253016a19b40088415126a213c3f186fb037a3212008c005123e251a007c00f00822672007c78d000608b400788ed06fa0d4c5dd82b2801f001c116825517360a041b98260801b001c0048001000a10dc005869b05fa1b1c336891f01c5002e0008437000a004c02e827b008226743c680ed05ee09cc1b04009800e1ca4000800500120034005869b002222fc29683ff1cca003c49a401180160014008852d0a46251c412893a8023001c0178729000a187c003869b128e23b41ff8e65126a0cdc314400f8c520cdc45c835b09f900360048001001a003c02088d0801f001c00284f713c61a6c21b800f0082001c002894711da0d6427e400f800e00140938e650082251a006c00900020ce400188d1000e0004001800509ee278c3948ba5086e004c476812707fe0c545998b2a80130004004800d001e231c30f8980801f001c0ff869b00822344017835f11da058404f80f107410036000800d00822602006c00900020014020800d00222342006c0070d361ca40078bc3112a25d407e8537001a008427d8bf50ace06f42c9857d0fd62052008c00700821a6c0948547098613bc47c80f10072058418688ec801f04cc10b888880130004004800b85720ce2004c0010672000c4c080010672000c46880b30f1a02b40048003000a251c00581330a55002e00380030e520f0c44a8975174a00d454e40098252151c26188f90ba600e42cb815503260c1a000c001012e003c000801100160d6c004400b80160044012838f11290046011800f8002025c0058001001e005401f8025000e23b40e588d10d3a00440034015804a0e0c00381f106be001404083b113020bcc51483030a4205340c585830d2a24c4058400f801600040028c13001d004612a8e4517363d84049400f800a251c44a803f11da0e0c00380050782096c4c08511092622b40078d93046e160c2c385950162205c34a87bb05fe0532007c007062a07640ed8989157a23740a882391391002e0058001012d002e0058001133a1514016822b07f21b6c015400b8002002c4ce8545082e0e24115831f003a071a005c99d000e00144a38001112a23b411988d1045a080a000c00700161cbc0028535001e1a6c5e18001002a212c008802900fd0056003872f0d36091c2498da91e621b3445686790ce20bfc4c58965189a06c46c94011800e1cbc34d8bc3000a212c46d8161003603c40534001800e002c000800f0e5e1a6c5e180050022244400288831096007c0334011800e1a6c488888311b603f40b0400f8002003c00880a5000e0d6c0028945119230744bf4011828e087c0f88a9d0f1600dc3ab400f800200cc0058001043e0aec3c580268003001c39780050002003c34d8bc310de251c198801911d9003e000800b133a0154003872f133a24bc437814f0a6a23b418a81f1001e072c46886a30d4208b412a8b9b01aa06cc1bb885c801f02b40724001800e003c005853509a200144a383c310de225407e80011902234402e822d160e312c17b8afb17920bd47ce82c10dfe1c0c2bd8b0b12c9003e0028017001614d42688005078603344a388ed112a267415d80ad061603f400a400b82ca25d40058011001e001c002804b1be20b42008c00b001e0044012c005128d00460038005009637c41ad88c900aa25fa007c007004a1cbc0028c13128e003c48d889511a2260411683ff0b1235245e888030d461a842458124801f002c261800502520a7c0078010807304a40b54011800e) (ReplayFast.packedGroup 0 0x1000e001436088f11082003c45d800d0006002447e82f1045a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477524 : (runProg 6 (evenMask 217) (s2477524,get4 s2477524 0) p2477524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h30 h52 h58 h60 h64 h90 h93 h110 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u30 (R u26 (R u22 Z1511 22) 26) 30)
  have u14 := (R u30 (R u26 (R u22 Z1517 22) 26) 30)
  have u62 := (R u30 (R u26 (R u22 Z1518 22) 26) 30)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477524 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1787,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z284,Z3947,Z284,Z284⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z2784⟩,⟨⟨(R Z462 u14 14),(R Z4073 u32 32),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1201,(R Z2193 u171 171),(R u57 Z2926 57)⟩,⟨⟨Z597,(R Z4145 u62 62),Z597,Z597⟩,(R u93 Z1582 93),(R (R Z2355 u14 14) u62 62),Z3294⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,(R (R Z1844 u52 52) u164 164),Z2613⟩,⟨⟨(R u71 Z328 71),(R Z3967 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1012,Z2050,Z2817⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,(R u121 Z1276 121),Z2225,(R u121 Z2978 121)⟩,⟨⟨(R Z700 u110 110),(R Z4167 u62 62),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1638,Z2418,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3909 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z906,(R u37 Z1885 37),Z2679⟩,⟨⟨(R u71 Z362 71),Z3988,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 (R u22 Z1078 22) 30),Z2086,Z2859⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,(R (R Z1366 u28 28) u155 155),Z2241,(R u121 Z3039 121)⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2461 u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨Z163,Z3926,Z163,Z163⟩,Z944,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z418 65),Z4041,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),(R (R Z2143 u58 58) u170 170),Z2896⟩,⟨⟨Z573,Z4125,Z573,Z573⟩,(R (R Z1444 u90 90) u124 124),(R Z2274 u124 124),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z784 u14 14) u32 32),Z1734,(R u57 Z2497 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),Z1813,Z2573⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3951,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2011,Z2796⟩,⟨⟨Z477,(R Z4078 u32 32),Z477,Z477⟩,Z1225,Z2201,(R u121 Z2930 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4149,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,Z1586,Z2388,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 (R u22 Z869 22) 26),Z1856,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3971 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1018,Z2055,Z2833⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,(R u30 (R u26 Z1294 26) 30),(R u60 Z2229 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z704 u94 94) u110 110),Z1649,Z2429,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3914,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z916 u86 86) u90 90),(R u101 Z1891 101),Z2686⟩,⟨⟨(R u71 Z366 71),Z3992,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 (R u22 Z1091 22) 30),(R u121 Z2102 121),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z541,Z4113,Z541,Z541⟩,Z1384,Z2251,(R u57 Z3116 57)⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2478,Z3430⟩⟩,⟨⟨⟨Z180,Z3930,Z180,Z180⟩,Z950,(R u37 Z1914 37),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z427 65),Z4045,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1171 71),Z2158,Z2906⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R u93 Z1490 93),(R u37 Z2281 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z790,Z1751,(R u121 Z2516 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1819,Z2588⟩,⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1000,Z2026,(R Z2803 u86 86)⟩,⟨⟨(R Z487 u90 90),Z4082,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1231 u86 86),Z2217,(R u121 Z2936 121)⟩,⟨⟨Z632,Z4154,Z632,Z632⟩,(R u93 Z1591 93),Z2401,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u22 Z877 22),Z1866,Z2642⟩,⟨⟨(R u7 Z339 7),(R Z3975 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1022,Z2059,Z2839⟩,⟨⟨Z515,(R Z4100 u62 62),Z515,Z515⟩,Z1352,(R u60 Z2233 60),(R u57 Z3011 57)⟩,⟨(R u7 Z713 7),(R Z1653 u94 94),Z2434,Z3372⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,Z922,(R u101 Z1898 101),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z3997 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),Z2117,Z2886⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,Z1390,Z2258,(R (R Z3206 u94 94) u125 125)⟩,⟨(R u71 Z749 71),Z1723,(R Z2483 u110 110),Z3471⟩⟩,⟨⟨⟨Z184,(R Z3936 u62 62),Z184,Z184⟩,Z961,(R u101 Z1938 101),(R u22 Z2757 22)⟩,⟨⟨Z440,(R Z4065 u32 32),Z440,Z440⟩,Z1177,Z2167,Z2911⟩,⟨⟨Z587,Z4135,Z587,Z587⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u101 Z2313 101),Z3246⟩,⟨Z796,Z1755,(R u121 Z2529 121),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3755,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z851 65),Z1833,Z2592⟩,⟨⟨(R u71 Z320 71),(R Z3960 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1005,Z2031,Z2808⟩,⟨⟨(R Z492 u90 90),Z4086,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1245 26) 57),Z2221,(R u121 Z2943 121)⟩,⟨⟨(R u93 Z644 93),(R Z4160 u62 62),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1597,Z2411,Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 (R u22 Z881 22) 26),Z1870,Z2646⟩,⟨⟨(R u7 Z343 7),Z3982,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1060 93),(R u57 Z2070 57),Z2853⟩,⟨⟨Z523,Z4104,Z523,Z523⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2237 60),(R u57 Z3015 57)⟩,⟨(R u7 Z722 7),Z1657,Z2444,Z3385⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z932,Z1905,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z398 1),Z4037,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1148 7),(R (R Z2138 u58 58) u170 170),Z2890⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4121,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1425,Z2267,Z3211⟩,⟨Z765,Z1728,(R Z2487 u110 110),Z3505⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u22 Z2769 22)⟩,⟨⟨(R u26 Z454 26),(R Z4069 u32 32),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1189,Z2181,(R u57 Z2922 57)⟩,⟨⟨Z593,Z4140,Z593,Z593⟩,(R (R Z1574 u29 29) u32 32),Z2330,(R Z3261 u125 125)⟩,⟨Z800,Z1761,Z2551,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,Z806,Z1788,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,(R (R Z993 u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z2790⟩,⟨⟨Z467,(R Z4074 u32 32),Z467,Z467⟩,Z1213,(R Z2194 u171 171),(R u57 Z2927 57)⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,(R u93 Z1583 93),Z2382,Z3298⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z865 22),Z1845,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R u71 Z330 71),(R Z3968 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1015,Z2051,Z2824⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,(R u121 Z1277 121),(R u60 Z2226 60),(R u121 Z2980 121)⟩,⟨(R (R Z701 u94 94) u110 110),Z1639,Z2420,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3910 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z911 u86 86) u90 90),(R u37 (R Z1888 u5 5) 37),Z2680⟩,⟨⟨(R u71 Z363 71),Z3989,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 (R u22 Z1081 22) 30),(R u121 Z2093 121),Z2875⟩,⟨⟨Z535,Z4109,Z535,Z535⟩,Z1368,(R u60 Z2242 60),(R u121 Z3040 121)⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z2467,Z3424⟩⟩,⟨⟨⟨Z164,Z3927,Z164,Z164⟩,Z945,(R u37 Z1911 37),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z421 65),Z4042,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1165 71),Z2145,Z2897⟩,⟨⟨Z575,(R Z4128 u62 62),Z575,Z575⟩,(R (R Z1446 u90 90) u124 124),(R Z2275 u124 124),(R (R Z3233 u64 64) u191 191)⟩,⟨Z785,Z1735,(R u57 Z2499 57),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),Z1814,Z2579⟩,⟨⟨(R u7 Z304 7),Z3952,(R u7 Z304 7),(R u7 Z304 7)⟩,Z997,Z2022,Z2800⟩,⟨⟨Z479,Z4079,Z479,Z479⟩,Z1226,Z2202,(R u121 Z2932 121)⟩,⟨⟨(R u93 Z628 93),(R Z4151 u62 62),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1588,Z2389,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z873 26),Z1858,Z2630⟩,⟨⟨Z334,(R Z3972 u14 14),Z334,Z334⟩,Z1019,Z2056,Z2834⟩,⟨⟨Z509,Z4095,Z509,Z509⟩,(R u30 (R u26 Z1305 26) 30),Z2230,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z705,Z1650,Z2430,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,(R u101 Z1892 101),Z2689⟩,⟨⟨(R u71 Z367 71),Z3993,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 (R u22 Z1093 22) 30),(R u121 Z2106 121),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z543,Z4114,Z543,Z543⟩,Z1385,Z2253,(R u57 Z3117 57)⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2479,Z3443⟩⟩,⟨⟨⟨Z181,Z3931,Z181,Z181⟩,Z952,(R u101 Z1932 101),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z430 65),Z4046,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1172 71),(R Z2164 u110 110),Z2907⟩,⟨⟨Z581,Z4132,Z581,Z581⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u37 Z2287 37),(R Z3237 u191 191)⟩,⟨Z791,Z1752,(R u121 Z2519 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),Z1822,Z2589⟩,⟨⟨(R u7 Z316 7),Z3956,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1002,Z2028,(R Z2805 u86 86)⟩,⟨⟨(R Z489 u90 90),Z4083,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1235,Z2218,(R u121 Z2937 121)⟩,⟨⟨(R u93 Z635 93),(R Z4156 u62 62),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u93 Z1592 93),Z2404,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z878 26),Z1867,Z2643⟩,⟨⟨(R u7 Z340 7),(R Z3976 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1023,Z2061,Z2841⟩,⟨⟨Z519,Z4101,Z519,Z519⟩,Z1353,Z2234,(R u57 Z3012 57)⟩,⟨(R u7 Z714 7),(R Z1654 u94 94),Z2435,Z3375⟩⟩,⟨⟨⟨Z156,Z3919,Z156,Z156⟩,Z924,(R u101 Z1899 101),(R Z2698 u124 124)⟩,⟨⟨Z386,Z3998,Z386,Z386⟩,(R u7 Z1137 7),Z2122,Z2887⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,Z1391,Z2260,(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨(R u71 Z751 71),Z1724,(R Z2484 u110 110),Z3472⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,Z964,(R u101 Z1941 101),(R u22 Z2760 22)⟩,⟨⟨(R u26 Z443 26),(R Z4066 u32 32),(R u26 Z443 26),(R u26 Z443 26)⟩,Z1182,(R Z2168 u110 110),(R u57 Z2919 57)⟩,⟨⟨Z588,Z4136,Z588,Z588⟩,Z1553,(R u101 Z2317 101),(R Z3258 u125 125)⟩,⟨Z797,Z1756,(R u121 Z2532 121),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,(R u65 Z853 65),(R (R Z1839 u52 52) u164 164),Z2593⟩,⟨⟨(R u71 Z321 71),(R Z3963 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1006,Z2033,Z2811⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u57 Z1250 57),Z2222,(R u121 Z2944 121)⟩,⟨⟨(R Z647 u69 69),Z4161,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1598,Z2412,Z3321⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R u26 (R u22 Z882 22) 26),(R u37 Z1873 37),Z2674⟩,⟨⟨(R u7 Z344 7),(R Z3984 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1064 93),(R u57 Z2074 57),Z2855⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,(R (R Z1363 u28 28) u155 155),Z2238,(R u121 Z3036 121)⟩,⟨(R u7 Z723 7),(R Z1658 u94 94),(R (R Z2456 u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨Z160,Z3923,Z160,Z160⟩,Z935,(R u37 Z1906 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z401 1),Z4038,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1149 7),(R (R Z2140 u58 58) u170 170),Z2892⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4122,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1426,(R Z2270 u124 124),Z3226⟩,⟨Z776,Z1729,Z2488,Z3506⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u22 Z2772 22)⟩,⟨⟨Z455,(R Z4070 u32 32),Z455,Z455⟩,(R u22 Z1194 22),Z2185,(R u57 Z2923 57)⟩,⟨⟨Z594,Z4141,Z594,Z594⟩,(R (R Z1577 u29 29) u32 32),Z2340,(R Z3263 u125 125)⟩,⟨Z801,Z1763,Z2560,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,Z1791,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z291,Z3949,Z291,Z291⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z2791⟩,⟨⟨Z470,(R Z4075 u32 32),Z470,Z470⟩,Z1215,(R Z2195 u171 171),(R u57 Z2928 57)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1584,Z2383,Z3299⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z866 26),Z1852,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R u71 Z331 71),(R Z3969 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1016,Z2052,Z2829⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,(R u121 (R u93 Z1279 93) 121),Z2227,Z2999⟩,⟨(R (R Z702 u94 94) u110 110),Z1641,Z2421,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3912,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z912 u86 86) u90 90),(R u101 Z1889 101),Z2683⟩,⟨⟨(R u71 Z364 71),Z3990,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 (R u22 Z1085 22) 30),(R u121 Z2096 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z538,Z4110,Z538,Z538⟩,Z1374,(R u60 Z2243 60),(R u121 Z3041 121)⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),Z2468,Z3425⟩⟩,⟨⟨⟨Z178,Z3928,Z178,Z178⟩,Z947,(R u37 Z1912 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z422 65),Z4043,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1167 71),Z2147,Z2898⟩,⟨⟨Z576,(R Z4129 u62 62),Z576,Z576⟩,(R u93 Z1485 93),Z2276,(R (R Z3234 u64 64) u191 191)⟩,⟨Z787,Z1749,(R u57 Z2503 57),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z833 u145 145),Z1817,Z2583⟩,⟨⟨(R u7 Z305 7),Z3953,(R u7 Z305 7),(R u7 Z305 7)⟩,Z998,Z2023,(R Z2801 u86 86)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,Z1227,Z2203,(R u121 Z2933 121)⟩,⟨⟨Z629,Z4152,Z629,Z629⟩,Z1589,Z2392,Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 (R u22 Z875 22) 26),Z1864,Z2639⟩,⟨⟨(R u7 Z335 7),(R Z3973 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1020,Z2057,Z2836⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u60 Z2231 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z707 7),Z1651,Z2432,Z3353⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,Z919,(R u101 Z1895 101),Z2692⟩,⟨⟨(R u71 Z368 71),Z3994,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 (R u22 Z1094 22) 30),(R u121 Z2109 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,Z1388,Z2254,(R (R Z3129 u29 29) u62 62)⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),Z2480,Z3449⟩⟩,⟨⟨⟨Z182,Z3932,Z182,Z182⟩,Z956,(R u101 Z1934 101),Z2753⟩,⟨⟨(R u65 Z431 65),(R Z4048 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),(R Z2165 u110 110),Z2908⟩,⟨⟨Z585,Z4133,Z585,Z585⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u37 Z2290 37),Z3243⟩,⟨Z794,Z1753,(R u121 Z2523 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z847 65),Z1825,Z2590⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3958 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1003,Z2029,Z2806⟩,⟨⟨(R Z490 u90 90),Z4084,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),Z2219,(R u121 Z2938 121)⟩,⟨⟨(R u93 Z637 93),Z4157,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u93 Z1594 93),Z2408,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3897 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z879 26),Z1868,Z2644⟩,⟨⟨(R u7 Z341 7),(R (R Z3978 u14 14) u62 62),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u22 Z1024 22),Z2064,Z2843⟩,⟨⟨Z520,Z4102,Z520,Z520⟩,Z1355,(R u60 Z2235 60),(R u57 Z3013 57)⟩,⟨(R u7 Z716 7),(R Z1655 u94 94),Z2437,Z3382⟩⟩,⟨⟨⟨Z157,Z3920,Z157,Z157⟩,Z926,(R u101 Z1901 101),(R Z2699 u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z4035 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),Z2126,Z2888⟩,⟨⟨Z551,Z4119,Z551,Z551⟩,Z1392,Z2262,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨Z754,Z1726,(R Z2485 u110 110),Z3500⟩⟩,⟨⟨⟨Z186,Z3938,Z186,Z186⟩,Z966,(R Z1957 u110 110),Z2765⟩,⟨⟨Z444,(R Z4067 u32 32),Z444,Z444⟩,(R u22 Z1183 22),(R Z2169 u110 110),(R u57 Z2920 57)⟩,⟨⟨Z591,(R Z4138 u62 62),Z591,Z591⟩,Z1571,(R u101 Z2320 101),(R Z3259 u125 125)⟩,⟨Z798,Z1758,Z2537,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z856 65),(R (R Z1842 u52 52) u164 164),Z2594⟩,⟨⟨(R u71 Z322 71),(R (R Z3965 u14 14) u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1008,Z2048,Z2813⟩,⟨⟨Z494,Z4088,Z494,Z494⟩,(R u57 Z1251 57),Z2223,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z679,(R Z4163 u62 62),Z679,Z679⟩,Z1604,Z2414,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u26 Z884 26),(R u37 Z1876 37),Z2676⟩,⟨⟨(R Z360 u136 136),Z3986,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u93 Z1067 93),(R u57 Z2076 57),Z2856⟩,⟨⟨Z526,Z4106,Z526,Z526⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2239 60),(R u121 Z3037 121)⟩,⟨(R u7 Z725 7),Z1659,(R (R Z2458 u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,Z940,(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨⟨(R Z410 u137 137),Z4039,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1158 71),(R (R Z2141 u58 58) u170 170),Z2893⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4123,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1428,(R Z2272 u124 124),Z3227⟩,⟨(R (R Z779 u14 14) u32 32),Z1730,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨Z190,(R Z3945 u32 32),Z190,Z190⟩,Z973,(R u37 (R u7 Z1973 7) 37),Z2780⟩,⟨⟨(R u26 Z456 26),(R Z4071 u32 32),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u22 Z1195 22),Z2188,(R u57 Z2924 57)⟩,⟨⟨Z595,Z4142,Z595,Z595⟩,(R u93 Z1580 93),(R (R Z2353 u14 14) u62 62),Z3292⟩,⟨Z802,Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1799,Z2568⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3950,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z2793⟩,⟨⟨Z473,(R (R Z4077 u32 32) u62 62),Z473,Z473⟩,Z1217,Z2198,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z4148,(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,Z1585,Z2385,Z3300⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,Z1854,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R u71 Z332 71),(R Z3970 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1017,Z2054,Z2832⟩,⟨⟨Z503,Z4093,Z503,Z503⟩,(R u121 (R u93 Z1280 93) 121),Z2228,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z703 u94 94) u110 110),Z1642,Z2427,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3913,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z915 u86 86) u90 90),(R u101 Z1890 101),Z2685⟩,⟨⟨(R u71 Z365 71),Z3991,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 (R u22 Z1087 22) 30),(R u121 Z2100 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z540,(R Z4112 u62 62),Z540,Z540⟩,Z1381,Z2250,(R Z3050 u124 124)⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z2471,Z3427⟩⟩,⟨⟨⟨Z179,Z3929,Z179,Z179⟩,Z948,(R u37 Z1913 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),Z4044,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),Z2157,Z2901⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R u93 Z1487 93),(R u37 Z2278 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z788,Z1750,Z2511,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),Z1818,Z2586⟩,⟨⟨(R u7 Z314 7),Z3954,(R u7 Z314 7),(R u7 Z314 7)⟩,Z999,Z2025,(R Z2802 u86 86)⟩,⟨⟨Z484,Z4081,Z484,Z484⟩,Z1228,Z2211,(R u121 Z2934 121)⟩,⟨⟨(R u93 Z631 93),Z4153,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u93 Z1590 93),Z2394,Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3870,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u22 Z876 22),Z1865,Z2641⟩,⟨⟨(R u7 Z338 7),(R Z3974 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1021,Z2058,Z2837⟩,⟨⟨Z514,(R Z4099 u62 62),Z514,Z514⟩,Z1341,Z2232,(R u57 Z3010 57)⟩,⟨(R u7 Z710 7),Z1652,Z2433,Z3359⟩⟩,⟨⟨⟨Z153,Z3917,Z153,Z153⟩,Z921,(R u101 Z1896 101),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z369 71),Z3995,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u22 Z1099 22) u150 150),Z2112,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1389,Z2256,(R (R Z3205 u110 110) u125 125)⟩,⟨(R u71 Z748 71),Z1712,(R Z2482 u110 110),Z3469⟩⟩,⟨⟨⟨Z183,(R Z3935 u62 62),Z183,Z183⟩,Z958,(R u101 Z1937 101),Z2754⟩,⟨⟨Z436,Z4049,Z436,Z436⟩,(R u71 Z1175 71),(R Z2166 u110 110),Z2910⟩,⟨⟨Z586,Z4134,Z586,Z586⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2299 u173 173),Z3245⟩,⟨Z795,Z1754,(R u121 Z2525 121),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),Z1831,Z2591⟩,⟨⟨(R u71 Z319 71),Z3959,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1004,Z2030,Z2807⟩,⟨⟨(R Z491 u90 90),Z4085,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),Z2220,(R u121 Z2942 121)⟩,⟨⟨(R u93 Z641 93),Z4158,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u93 Z1595 93),Z2409,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3898 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,Z880,Z1869,Z2645⟩,⟨⟨(R u7 Z342 7),(R Z3979 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1049 u5 5) u29 29),(R u57 Z2067 57),Z2850⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,Z1358,Z2236,(R u57 Z3014 57)⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),Z2439,Z3384⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,Z928,(R u101 (R Z1904 u69 69) 101),Z2700⟩,⟨⟨(R u1 Z392 1),Z4036,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1146 7),Z2135,Z2889⟩,⟨⟨Z557,Z4120,Z557,Z557⟩,Z1393,Z2264,(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨Z758,Z1727,Z2486,Z3501⟩⟩,⟨⟨⟨Z187,(R Z3939 u14 14),Z187,Z187⟩,Z967,Z1958,(R u22 Z2766 22)⟩,⟨⟨(R u26 Z450 26),(R Z4068 u32 32),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u22 Z1186 22),Z2170,(R u57 Z2921 57)⟩,⟨⟨Z592,Z4139,Z592,Z592⟩,Z1572,(R (R Z2325 u110 110) u125 125),(R Z3260 u125 125)⟩,⟨Z799,Z1760,Z2541,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,(R (R Z1843 u52 52) u164 164),Z2606⟩,⟨⟨(R u71 Z327 71),(R Z3966 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1009,Z2049,Z2815⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R u121 (R u93 Z1274 93) 121),Z2224,(R u121 Z2977 121)⟩,⟨⟨Z683,Z4164,Z683,Z683⟩,Z1637,Z2415,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z894,(R u37 Z1879 37),Z2677⟩,⟨⟨(R u71 Z361 71),Z3987,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1072 u69 69) u86 86),(R u57 Z2080 57),Z2858⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,(R (R Z1365 u28 28) u155 155),(R u60 Z2240 60),(R u121 Z3038 121)⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1666 1) 37),(R (R Z2460 u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨Z162,Z3925,Z162,Z162⟩,Z943,(R u37 Z1908 37),(R Z2722 u181 181)⟩,⟨⟨(R u65 Z415 65),Z4040,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),(R (R Z2142 u58 58) u170 170),Z2895⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4124,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1437,(R Z2273 u124 124),Z3231⟩,⟨(R (R Z782 u14 14) u32 32),Z1732,(R u57 Z2493 57),Z3608⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3946,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z982,(R u37 (R u7 Z1974 7) 37),Z2781⟩,⟨⟨(R u26 Z460 26),(R Z4072 u32 32),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u22 Z1198 22),(R Z2191 u171 171),(R u57 Z2925 57)⟩,⟨⟨Z596,Z4143,Z596,Z596⟩,(R u93 Z1581 93),(R (R Z2354 u14 14) u62 62),Z3293⟩,⟨Z803,Z1773,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477524 ok2477524)
