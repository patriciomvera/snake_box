import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2463770 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557064724) (lf 15638257833) (lf 1409091)) (node (lf 1433759) (lf 1630279) (lf 8523800631) (lf 13893173320)) (node (lf 1302559) (lf 15101206673) (lf 3326231) (lf 1302559)) (node (lf 95668787273862) (lf 140202833862875) (lf 1105999) (lf 95668787273862))) (node (node (lf 13221568645) (lf 69823350956087) (lf 68726792429645) (lf 647220)) (node (lf 7674638256168252833928) (lf 3837319128084159954952) (lf 17181941996) (lf 17047347326)) (node (lf 1318945) (lf 122610110881991) (lf 3244351) (lf 1318945)) (node (lf 8560081976655523119240) (lf 7181475939) (lf 10200973336) (lf 8560081976655523119240))) (node (node (lf 22541666164741) (lf 35738356260913) (lf 69826438291503) (lf 15435874358)) (node (lf 30238247673875) (lf 1925315) (lf 141304359002305) (lf 30238247673875)) (node (lf 106113677893777) (lf 5973286937) (lf 3227987) (lf 106113677893777)) (node (lf 7449485359) (lf 129757741613220) (lf 1278004) (lf 7449485359))) (node (node (lf 7379382255801213173892) (lf 565315) (lf 1071986469257216176) (lf 647235)) (node (lf 396330512580509704) (lf 909391) (lf 3350935) (lf 396330512580509704)) (node (lf 10773348927598900822020) (lf 2072795) (lf 11274616839) (lf 10773348927598900822020)) (node (lf 106114751783085) (lf 127558852591782) (lf 11274731560) (lf 106114751783085)))) (node (node (node (lf 286739) (lf 64875347238934) (lf 128108474212521) (lf 1695916)) (node (lf 2214731785) (lf 98531217821735768159698950) (lf 8523849851) (lf 138551887888456)) (node (lf 2080595991) (lf 6107586579) (lf 3195173) (lf 2080595991)) (node (lf 26940786663461) (lf 140202699612375) (lf 15033171975) (lf 26940786663461))) (node (node (lf 13221798021) (lf 11732417495893667069982) (lf 15906726061) (lf 15301640244)) (node (lf 369309464572100627) (lf 8560262138234951729288) (lf 572024230805094494) (lf 138552827412566)) (node (lf 53328528744465) (lf 122060287959190) (lf 3195205) (lf 53328528744465)) (node (lf 11745468587) (lf 1876069) (lf 13087473688) (lf 11745468587))) (node (node (lf 40134926016521) (lf 35738289143856) (lf 17114718443) (lf 13087801408)) (node (lf 47832446984211) (lf 7315529805) (lf 17249050849) (lf 47832446984211)) (node (lf 8264866511433774596240) (lf 123709622509769) (lf 3309933) (lf 8264866511433774596240)) (node (lf 11879702695) (lf 61029808365639) (lf 1597596) (lf 11879702695))) (node (node (lf 112711552966797) (lf 1614019) (lf 1007735) (lf 14362001475)) (node (lf 7969714099905612644488) (lf 1958095) (lf 3326217) (lf 7969714099905612644488)) (node (lf 125905692565637) (lf 1843357) (lf 425991) (lf 125905692565637)) (node (lf 106114751766697) (lf 57731273498697) (lf 109962437656616) (lf 106114751766697)))) (node (node (node (lf 13020217476) (lf 12416516248) (lf 7449976939) (lf 15436447846)) (node (lf 5436088337) (lf 8486466157489704943750) (lf 8523833435) (lf 15033172047)) (node (lf 3468267126628559306774) (lf 1761367) (lf 3309863) (lf 3468267126628559306774)) (node (lf 468400752277372964) (lf 1843297) (lf 15436144742) (lf 468400752277372964))) (node (node (lf 188423) (lf 12953575583) (lf 15906676941) (lf 12885426230)) (node (lf 1243006692703223812) (lf 876623) (lf 572022031244836926) (lf 139653010145376)) (node (lf 10625756967207516225552) (lf 53332287348809) (lf 3342663) (lf 10625756967207516225552)) (node (lf 97318390292645) (lf 59930162274341) (lf 117657945423896) (lf 97318390292645))) (node (node (lf 79791760605864921497911300) (lf 141300197695649) (lf 140203773485287) (lf 117660629778496)) (node (lf 86871620378758) (lf 1679557) (lf 3162371) (lf 86871620378758)) (node (lf 29139809902627) (lf 15101272217) (lf 3342703) (lf 29139809902627)) (node (lf 16040583343) (lf 4353927054535982596134) (lf 14362574934) (lf 16040583343))) (node (node (lf 253959) (lf 55530236715013) (lf 811091) (lf 15301640259)) (node (lf 155037179559963) (lf 53331750363153) (lf 3260687) (lf 155037179559963)) (node (lf 30239321546787) (lf 2072733) (lf 12885426183) (lf 30239321546787)) (node (lf 12953460909) (lf 57731273269289) (lf 123156577386536) (lf 12953460909)))) (node (node (node (lf 2483200005) (lf 173727132655668) (lf 16040943787) (lf 12885426228)) (node (lf 14026940553) (lf 44535120453641) (lf 68727664902204) (lf 15436734566)) (node (lf 14966579355) (lf 4353854988144777773126) (lf 3326257) (lf 14966579355)) (node (lf 101716168335497) (lf 436900846807679008) (lf 17046757502) (lf 101716168335497))) (node (node (lf 1237127) (lf 17114325167) (lf 15906480301) (lf 1695798)) (node (lf 10268876933) (lf 1794253) (lf 1153061708313116862) (lf 139653412798566)) (node (lf 123708011454623) (lf 5973401625) (lf 3293515) (lf 123708011454623)) (node (lf 1062944631225090188) (lf 486445941139210276) (lf 138548666662936) (lf 1062944631225090188))) (node (node (lf 110511187435657) (lf 1153027620231053472) (lf 15906709713) (lf 138551351017536)) (node (lf 13745439023113) (lf 1695823) (lf 3260675) (lf 13745439023113)) (node (lf 55528894308389) (lf 1827035) (lf 10200743943) (lf 55528894308389)) (node (lf 35737416572945) (lf 131407143297191) (lf 16912711804) (lf 35737416572945))) (node (node (lf 9961593105864873607174) (lf 13490495621) (lf 974935) (lf 16913031292)) (node (lf 88521223397517) (lf 14027432081) (lf 3195157) (lf 88521223397517)) (node (lf 56628540203047) (lf 69825498701911) (lf 1597575) (lf 56628540203047)) (node (lf 12953460881) (lf 15638257893) (lf 139649252048936) (lf 12953460881))))) (node (node (node (node (lf 155653) (lf 34638307581975) (lf 128108608430249) (lf 1597612)) (node (lf 1695919) (lf 56630687899719) (lf 7986798679) (lf 117661166649416)) (node (lf 2214846487) (lf 8265082710607389065360) (lf 3195163) (lf 2214846487)) (node (lf 126455112851590) (lf 140202833862871) (lf 1695879) (lf 126455112851590))) (node (node (lf 11074117765) (lf 69823350956079) (lf 1639370194860933196) (lf 1695796)) (node (lf 1543675923) (lf 114912455614601) (lf 2089087) (lf 123159664394326)) (node (lf 53328528793625) (lf 122609976533143) (lf 3277119) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 6778806307) (lf 10200989720) (lf 8560118009301034123400))) (node (node (lf 40134925950981) (lf 35738356260897) (lf 13503516619794991923246) (lf 16912449590)) (node (lf 30238650343447) (lf 1925339) (lf 17249067233) (lf 30238650343447)) (node (lf 106113677861009) (lf 15101272279) (lf 3277139) (lf 106113677861009)) (node (lf 4228243495) (lf 1062977070777794724) (lf 1278006) (lf 4228243495))) (node (node (lf 95118293082253) (lf 581699) (lf 1153052362329948336) (lf 1695811)) (node (lf 396334361072549896) (lf 1712335) (lf 3178761) (lf 396334361072549896)) (node (lf 95119098552453) (lf 1794205) (lf 11275395112) (lf 95119098552453)) (node (lf 11879702701) (lf 130857387475110) (lf 105564391079976) (lf 11879702701)))) (node (node (node (lf 9518817198302440767492) (lf 64874877337622) (lf 15638012073) (lf 14362706006)) (node (lf 3288473609) (lf 127008023060679) (lf 8389615723) (lf 139651399532616)) (node (lf 4228112407) (lf 12470404365078690807826) (lf 3309861) (lf 4228112407)) (node (lf 22542605918217) (lf 140202699579551) (lf 15033491552) (lf 22542605918217))) (node (node (lf 7231862348606289805445) (lf 11732696719620923834398) (lf 130307900350637) (lf 15435874356)) (node (lf 1220629) (lf 8560262142083443769480) (lf 572024230805094462) (lf 125359358771296)) (node (lf 53330676293657) (lf 118761685827734) (lf 3342661) (lf 53330676293657)) (node (lf 15772000427) (lf 59930162520133) (lf 109961363914776) (lf 15772000427))) (node (node (lf 40134926082057) (lf 35738289143840) (lf 16040943791) (lf 109964048269376)) (node (lf 47832447049751) (lf 7315497029) (lf 17249050817) (lf 47832447049751)) (node (lf 2617548835) (lf 123709622509721) (lf 3211631) (lf 2617548835)) (node (lf 12819243183) (lf 61029808365607) (lf 13423050824) (lf 12819243183))) (node (node (lf 918828891648401540) (lf 1630403) (lf 974947) (lf 14362894422)) (node (lf 7969822190145161576596) (lf 1712209) (lf 3162383) (lf 7969822190145161576596)) (node (lf 125355601207428) (lf 16980385949) (lf 1105972) (lf 125355601207428)) (node (lf 97318390276241) (lf 57731273498665) (lf 11274936360) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 1400987) (lf 7449960547) (lf 16912842876)) (node (lf 5436219409) (lf 1646665) (lf 2072701) (lf 15034081376)) (node (lf 12819112095) (lf 52232641470487) (lf 3195179) (lf 12819112095)) (node (lf 468396903785332744) (lf 53332689952801) (lf 16912449543) (lf 468396903785332744))) (node (node (lf 319495) (lf 17114341567) (lf 15906676909) (lf 548918)) (node (lf 1243022085866012676) (lf 745539) (lf 140754603065566) (lf 138553766936676)) (node (lf 88521357631641) (lf 6510288983) (lf 3195211) (lf 88521357631641)) (node (lf 792728653582860428) (lf 486445941139456068) (lf 123155503644696) (lf 792728653582860428))) (node (node (lf 92918464454789) (lf 869299194036617376) (lf 140203773452463) (lf 123158187999296)) (node (lf 117658348609670) (lf 13758931085) (lf 3195139) (lf 117658348609670)) (node (lf 55528088969251) (lf 14564270233) (lf 3252619) (lf 55528088969251)) (node (lf 8781505959783715651750) (lf 4353900032388126785574) (lf 15033663584) (lf 8781505959783715651750))) (node (node (lf 385031) (lf 11953832472922519257092) (lf 67078128943186) (lf 15302418532)) (node (lf 10671595675) (lf 12396576851988690042896) (lf 3293455) (lf 10671595675)) (node (lf 30239724216359) (lf 1826911) (lf 12886007872) (lf 30239724216359)) (node (lf 11879686289) (lf 7047258185) (lf 125355600674856) (lf 11879686289)))) (node (node (node (lf 4630683653) (lf 1564735) (lf 130857723322538) (lf 548916)) (node (lf 11879587985) (lf 3837319128084159971396) (lf 8389607484) (lf 16912449615)) (node (lf 14966579351) (lf 4353854988144777773078) (lf 3195197) (lf 14966579351)) (node (lf 128105521160357) (lf 53332220182560) (lf 10470227992) (lf 128105521160357))) (node (node (lf 1368199) (lf 17114325151) (lf 130307497500845) (lf 14362001462)) (node (lf 10537312389) (lf 1925325) (lf 140203706269886) (lf 139654889193596)) (node (lf 88521223381137) (lf 6510288969) (lf 3342667) (lf 88521223381137)) (node (lf 1062946280693858444) (lf 129757943210180) (lf 139648178307096) (lf 1062946280693858444))) (node (node (lf 110512261177481) (lf 9445602264933327044768) (lf 15638077617) (lf 139650862661696)) (node (lf 18143619768329) (lf 663631) (lf 3285391) (lf 18143619768329)) (node (lf 55528088969221) (lf 1794203) (lf 10201653272) (lf 55528088969221)) (node (lf 1369121227842846736) (lf 130857454854342) (lf 17046929534) (lf 1369121227842846736))) (node (node (lf 1302673) (lf 15369609413) (lf 974903) (lf 17046683715)) (node (lf 10805813403) (lf 15101206729) (lf 3227925) (lf 10805813403)) (node (lf 88858040197222780681601030) (lf 53332690001951) (lf 13422878792) (lf 88858040197222780681601030)) (node (lf 33538661720085) (lf 128108608659657) (lf 1409076) (lf 33538661720085))))) (node (node (node (node (lf 155655) (lf 34088551759894) (lf 15638241481) (lf 13423181896)) (node (lf 927837191354318982) (lf 98530627489893313900199942) (lf 7986798647) (lf 123158724870216)) (node (lf 4228128799) (lf 6107619411) (lf 3178785) (lf 4228128799)) (node (lf 126455515504774) (lf 123710025162911) (lf 14362001415) (lf 126455515504774))) (node (node (lf 13221601413) (lf 69823216672815) (lf 15906726117) (lf 14362001460)) (node (lf 5570207763) (lf 8560262142083443769540) (lf 69827243663423) (lf 125358687682646)) (node (lf 53330676293663) (lf 122060287959238) (lf 3350935) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 7181492323) (lf 105563317338136) (lf 8560118009301034107016))) (node (node (lf 22541666230281) (lf 35738356162593) (lf 13503584176538449985582) (lf 17046683702)) (node (lf 47830836387863) (lf 1053962173398220994) (lf 17249067201) (lf 47830836387863)) (node (lf 123708011454617) (lf 14564384969) (lf 3277151) (lf 123708011454617)) (node (lf 7449468967) (lf 1892455) (lf 12886179904) (lf 7449468967))) (node (node (lf 112711552868493) (lf 680003) (lf 1153052362061512880) (lf 1597519)) (node (lf 396334361072533512) (lf 1695943) (lf 3211529) (lf 396334361072533512)) (node (lf 125905692598437) (lf 1843405) (lf 1409031) (lf 125905692598437)) (node (lf 11879702697) (lf 1908841) (lf 11274838056) (lf 11879702697)))) (node (node (node (lf 1106053) (lf 106115288604825) (lf 1049465172316979368) (lf 15033794656)) (node (lf 5435957257) (lf 7896134315035445444742) (lf 8389615707) (lf 14362001487)) (node (lf 6375596055) (lf 1777861) (lf 3211559) (lf 6375596055)) (node (lf 26940786663433) (lf 8265145767599913156766) (lf 15301640199) (lf 26940786663433))) (node (node (lf 1105927) (lf 11732696719070564040734) (lf 139104127639725) (lf 16912449588)) (node (lf 29138736029715) (lf 647245) (lf 572024230804963390) (lf 126458870415456)) (node (lf 53330676293649) (lf 122060220711062) (lf 3211591) (lf 53330676293649)) (node (lf 15772016811) (lf 59930162520101) (lf 10201194520) (lf 15772016811))) (node (node (lf 79790579942186610048679940) (lf 35738289045536) (lf 17114718439) (lf 12885549120)) (node (lf 84023517438318590189256710) (lf 14027432133) (lf 17248821441) (lf 84023517438318590189256710)) (node (lf 441375855776923683) (lf 119311441666201) (lf 3285391) (lf 441375855776923683)) (node (lf 11745452199) (lf 61029808136231) (lf 1278031) (lf 11745452199))) (node (node (lf 139271) (lf 1613893) (lf 1007715) (lf 15033172035)) (node (lf 7969822186296669536392) (lf 53331750395977) (lf 3211535) (lf 7969822186296669536392)) (node (lf 125355869642884) (lf 2072781) (lf 442375) (lf 125355869642884)) (node (lf 11879686313) (lf 7047274569) (lf 13892911144) (lf 11879686313)))) (node (node (node (lf 1409359877) (lf 12752076954) (lf 16040960235) (lf 17047060606)) (node (lf 11879456909) (lf 44535120453701) (lf 68727732019261) (lf 15301640271)) (node (lf 14966595743) (lf 47834326425623) (lf 3178801) (lf 14966595743)) (node (lf 468400752277372936) (lf 53332622901328) (lf 16912539772) (lf 468400752277372936))) (node (node (lf 581639) (lf 140200686117039) (lf 16980484301) (lf 1597494)) (node (lf 86321931657349) (lf 12175328519692063703106) (lf 140754603065534) (lf 139653278580836)) (node (lf 106113677910173) (lf 53332287348761) (lf 3244363) (lf 106113677910173)) (node (lf 1062946280693907620) (lf 486445941139456036) (lf 125354526933016) (lf 1062946280693907620))) (node (node (lf 92919001325701) (lf 1153027620231119024) (lf 16040960233) (lf 125357211287616)) (node (lf 1253401) (lf 1941709) (lf 3227907) (lf 1253401)) (node (lf 55528894275619) (lf 123709622395033) (lf 3187075) (lf 55528894275619)) (node (lf 1450033) (lf 4353927054535982366758) (lf 15302099044) (lf 1450033))) (node (node (lf 647199) (lf 11953940561512599404548) (lf 1040503) (lf 15436636262)) (node (lf 14698127515) (lf 12396644407632502292496) (lf 3326223) (lf 14698127515)) (node (lf 56628540153895) (lf 53332690034775) (lf 1597447) (lf 56628540153895)) (node (lf 12953460905) (lf 7047258153) (lf 126455112319016) (lf 12953460905)))) (node (node (node (lf 9463472261) (lf 35738356211759) (lf 1941613) (lf 1597492)) (node (lf 14027071633) (lf 3837319124235667931144) (lf 68727664902204) (lf 16913129596)) (node (lf 14966841503) (lf 4353827965996922093590) (lf 3277117) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 9445746397715736690848) (lf 92369177608216) (lf 6789194545579406164104))) (node (node (lf 1630343) (lf 1144019871287591070) (lf 1957999) (lf 15033172022)) (node (lf 85772108734596) (lf 1794255) (lf 17249067261) (lf 85772108734596)) (node (lf 106113677893785) (lf 53332287234073) (lf 3178833) (lf 106113677893785)) (node (lf 3288719399) (lf 129757943210148) (lf 11275567144) (lf 3288719399))) (node (node (lf 110512261243017) (lf 1153027619828400288) (lf 1153052362330144976) (lf 13422362691)) (node (lf 18143619751945) (lf 647239) (lf 3293443) (lf 18143619751945)) (node (lf 55528894275589) (lf 14967070875) (lf 1277959) (lf 55528894275589)) (node (lf 1369129474381430800) (lf 130857454854310) (lf 11544100904) (lf 1369129474381430800))) (node (node (lf 1433745) (lf 15369543813) (lf 8523800679) (lf 17047249022)) (node (lf 10805813389) (lf 123709085524113) (lf 3326229) (lf 10805813389)) (node (lf 88859811084653856798556166) (lf 69825498701855) (lf 647175) (lf 88859811084653856798556166)) (node (lf 4026966052) (lf 128108608659625) (lf 1409078) (lf 4026966052))))) (node (node (node (node (lf 286727) (lf 64875347238950) (lf 15638241449) (lf 1409103)) (node (lf 1187857) (lf 98531217785703672605851654) (lf 7986667575) (lf 126457259802696)) (node (lf 6375612447) (lf 5839151123) (lf 3178789) (lf 6375612447)) (node (lf 1384489) (lf 140202833862815) (lf 14362402902) (lf 1384489))) (node (node (lf 11074183301) (lf 69823216672799) (lf 16980484331) (lf 15033172020)) (node (lf 5570224147) (lf 7969930299079227113608) (lf 69826438225983) (lf 126458199326806)) (node (lf 35736342700049) (lf 999917878962077846) (lf 3178821) (lf 35736342700049)) (node (lf 163834346455083) (lf 6913024035) (lf 10201096216) (lf 163834346455083))) (node (node (lf 40133852274697) (lf 35738221944865) (lf 16040943847) (lf 12885450816)) (node (lf 47832447000599) (lf 5436448837) (lf 141304358772929) (lf 47832447000599)) (node (lf 123708011454609) (lf 14564384921) (lf 3318163) (lf 123708011454609)) (node (lf 7449600047) (lf 61029942616135) (lf 1278019) (lf 7449600047))) (node (node (lf 95118293049477) (lf 811075) (lf 1153051262549885104) (lf 1695939)) (node (lf 6789122479188201341064) (lf 1827023) (lf 3227913) (lf 6789122479188201341064)) (node (lf 125905424130181) (lf 2072801) (lf 1409159) (lf 125905424130181)) (node (lf 12953460911) (lf 7047274597) (lf 13087604776) (lf 12953460911)))) (node (node (node (lf 1597573) (lf 12886417576) (lf 1925227) (lf 15302230116)) (node (lf 3288604689) (lf 8486430125394151096454) (lf 8523833451) (lf 14362992726)) (node (lf 6375858207) (lf 14497120404) (lf 3227943) (lf 6375858207)) (node (lf 26940786647049) (lf 9371954918371161129118) (lf 15301927012) (lf 26940786647049))) (node (node (lf 73735) (lf 12953575599) (lf 16980484325) (lf 17046683700)) (node (lf 29138736029701) (lf 745551) (lf 572024230268092478) (lf 138553498501216)) (node (lf 10625612834976808763408) (lf 1777753) (lf 3227975) (lf 10625612834976808763408)) (node (lf 128654538801323) (lf 59930430971941) (lf 13892780056) (lf 128654538801323))) (node (node (lf 79791760533807327459983364) (lf 35738154827808) (lf 17114718383) (lf 13893107776)) (node (lf 118208171548823) (lf 15906513101) (lf 1157564759124213952) (lf 118208171548823)) (node (lf 1351717) (lf 15101272265) (lf 3309935) (lf 1351717)) (node (lf 16040452263) (lf 4353927054535982596166) (lf 1695900) (lf 16040452263))) (node (node (lf 647185) (lf 55530505183301) (lf 1007699) (lf 15033983072)) (node (lf 7969822190145161560200) (lf 53331750395921) (lf 3244303) (lf 7969822190145161560200)) (node (lf 1368103) (lf 1679517) (lf 1105974) (lf 1368103)) (node (lf 106114751766673) (lf 7047274537) (lf 117659019165736) (lf 106114751766673)))) (node (node (node (lf 2483101701) (lf 68723839311925) (lf 15906726059) (lf 442420)) (node (lf 10805715081) (lf 40136939708425) (lf 8389607532) (lf 15302516836)) (node (lf 10671579287) (lf 52232641372183) (lf 3309873) (lf 10671579287)) (node (lf 468400752277356552) (lf 53332622901280) (lf 17046683655) (lf 468400752277356552))) (node (node (lf 1122439) (lf 140200686117023) (lf 16980484269) (lf 647222)) (node (lf 10537345173) (lf 1695949) (lf 140754602934462) (lf 138553901154406)) (node (lf 106113677910169) (lf 5973401673) (lf 3260747) (lf 106113677910169)) (node (lf 1062946280693907596) (lf 468429893160960036) (lf 126454038577176) (lf 1062946280693907596))) (node (node (lf 92919001391241) (lf 1153027620231119008) (lf 17248919785) (lf 126456722931776)) (node (lf 18143619768341) (lf 1679501) (lf 3252619) (lf 18143619768341)) (node (lf 29139809902597) (lf 1008925627905540248) (lf 3219847) (lf 29139809902597)) (node (lf 35737416622121) (lf 4353927053985891008550) (lf 15436316774) (lf 35737416622121))) (node (node (lf 647215) (lf 15369576645) (lf 974951) (lf 16912449603)) (node (lf 119857371906203) (lf 14027432137) (lf 3178773) (lf 119857371906203)) (node (lf 56628540137507) (lf 69825498701915) (lf 1105987) (lf 56628540137507)) (node (lf 11879653521) (lf 7047028777) (lf 138549740404776) (lf 11879653521)))) (node (node (node (lf 11074084997) (lf 35738356211743) (lf 68726792478821) (lf 13422362676)) (node (lf 14027202705) (lf 3837319128084159971336) (lf 8389492796) (lf 17046683727)) (node (lf 8191210140627843104918) (lf 4353854988144777674774) (lf 3211583) (lf 8191210140627843104918)) (node (lf 8560118009301034123428) (lf 6913040483) (lf 11543969816) (lf 8560118009301034123428))) (node (node (lf 1122313) (lf 1581121) (lf 69826438324327) (lf 15301640246)) (node (lf 1237015) (lf 1925327) (lf 141304359002337) (lf 1237015)) (node (lf 123705863938201) (lf 6510288921) (lf 3342673) (lf 123705863938201)) (node (lf 4228259887) (lf 127558718357668) (lf 1409180) (lf 4228259887))) (node (node (lf 6198790635083801870468) (lf 1597507) (lf 1153052362330144944) (lf 13423370312)) (node (lf 396334361072549908) (lf 778319) (lf 3326211) (lf 396334361072549908)) (node (lf 10773348921001831055364) (lf 1843419) (lf 1278087) (lf 10773348921001831055364)) (node (lf 97318524526761) (lf 1071984270166769830) (lf 11274715176) (lf 97318524526761))) (node (node (lf 1302663) (lf 8412634141899923931268) (lf 8523800663) (lf 13422420040)) (node (lf 720662262378037388) (lf 14027399313) (lf 3277079) (lf 720662262378037388)) (node (lf 127005338443943) (lf 105785658223678075989245982) (lf 1695751) (lf 127005338443943)) (node (lf 4026966036) (lf 15638257865) (lf 12886310976) (lf 4026966036))))))
set_option maxRecDepth 524288 in
private def p2463770 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x34e08b80d28cfb19b4348858909ad06660b7820b017e03a40cc80ea8cf3097c29c84d68ceb07a410682528ce71a4c19f85ae8cdf1a0419d86928cd7156c19c85748b6316c436e85aa8b630cdc1a085b08ccf19942d983410d09199619f833b0b55028602980a083c307840f786488cbf0ddc1bc853b09b613bc26f83a308e51926378808501e6085231ac0ef01ce0d1c069461d8b7a05642ea415f89a2135428385350842057a301c1b7036610a4219800f02d5179e32781ab0b17003c2c141af898a06ba008c58b002116a62ca86348ab7156c2d445c98ade18722c1c5730c0515e62b585e68aeb161c2e4455f8b2215d22abc55f0aad15562c785548aa716642a9454d8ac615322a3c5670a8d150e2bd8542858b160c16245398b0214e2292c02d0a4909ae01e826a84bf15dc12f418580760612148c2e505210a36172828c851f0b9414745418b061502144c2dd05110a1e16e8286850b0b74142428984c60a22143c263050d0a161318284858b15e4162400f801e0b12008c66f002118d633c80108b5316a4008461d8c6a0042301c6490021179e30e80108b9319ac00845758cea00422abc5c90021155633980108aa719f4008454d8bce00422a3c6030021150e32f80108a83199c00845398cca0042292c575002109ae135801084bf097c008426984d2004226fc52509bd146629285188a03149428044fd8a4a13f2274c52509d10ad62a382b480f3151c03c400b8a8e002a26cc54d09b10c2e2a9830a8a1f154c28744fb8aa613ea297c5530a5d14a62ab870889a7155c269451b8aae14a227cc5570a3513ce2ab84f889d71554275430b8a820c2a277c54306150ad629c82b480f313cc03c44eb89d601e226ec4ef00f1002e26e800a89b3136400544df89be002a0d7c713035d114e229874e8e3f00c439e46c1890e1b02299c2e10a651b6e01786da8e2707c438f444587ce1c4a0bdc03302f505f6019817c86170994185444385c21112179c2db05e50dfe170844286070b7c1bf427584c209d2139c26104e501460178050809f00bc027404d805e0132144c03505110a1e01a8286850b00d414242f585b60bd2066c0310199017e01b805e80c300dc03041cd85c60c0a069c03901a5034601c80d0830b07340c24181807606023c1c03b03090e3e173838e84ff09a413f438d85ce0e32148c26b05210a36135828c830700ec0c1428f84d60a3a3c0c39f07a11dfe234849a8eb70a2c1ed473f85161cfa278c4f100f11c7e262875a84531c7c114477d818e082a269c4d300151dee0ba81928ef3099c23941cb86e612ea04dc09b0395078e0f981e3010914ce15a84430a66155c2a5475d81561d7216bc2d505ae06da3bbc44909691dd624484968ee710cc1e14415882a12d20d7c1af0eb51dc611984b88ecb1d9410441af8466079c262871501e608540d784b48edf0fe41dd476d898a113422f45058a0a01e23b5c43d07c51da62448472825f01e4097850589d615542824767886605941e145098aae14223b2c0bf01d51d8e05f803f01d11d86115871f8e3e01e2278c54d09e11d7e101831c8ebb053c100472d88ea1cb23a9c1590c1d18ee23c847b0c751d3e3a787528eb708cc12c475987fe11342324757824209623aac03f05551d4e232846705aa1054162475186b20c92343c68707ee0fb42fa474f84d209ac15246878d0e17a23a6c56307ee15ea229c2e905c611920bfc17f08a60f723a5c4890935106605f8373065106be20c81ae8e930c141ba83188e8f122425644d18aaa134400541a380ba068a273c55309cd1d1622683da8e87085c32d453b8a760ad23a0c2f1053d1cfe02e82a88e7b030c06084d68e7705641004739818e1cde24382088e6b0a0c1e9473383de078404244ed89da01e2398c39f079d1cbe1fc83bc8e5b11ec32245358a6a0ad2395c04b01c914de205846689b70ad426d853680d301a40dd472980960d040704727806200cc105472588fe1224382472387d605d40c8472182ea0fc40c9471f89e2153429144f7801602c4268855509ed0efe0b3827d077d1c7611984b48e3707940424719884a0eea38bc0b9061d1c560fc81e701091c4e1cf83b48e23122424c44138822104c1d944b1853a023414d44af896211a4257470f883a06da386c27707751c2e26084a08e1314cc15a470781e6047a364c2390d911bc611786f08e0b0de42564703846a08dc0424701842e16e237fc2170c251bf623b84790bea0a2c2f746fb844212aa37cc28b06551bde13b83be8deb0e7c1f383b68de70044134826b05511bc611880848397072c089808482db05b40d246ef828a03a2281c5570a051bb620581ed03411bae0f681f50bfd1ba60b284090341144e2ab85128dcf19540a286aa8dcb01e415a84ed0aae14ca371c379072d1b861b984a88dbf05d41e846dd86721a0a343c3ef0d0d1b6e03c805109d6155427146d9890a082a27ac53109c301e427084f48daf085c24d46d583e2096224ec41d09391b4e0a781fc8d8b121436246d182b207f2367c12b04951b3603181ba89af002c03c84d30aae13b226ac00b09ae1352365c00b056a13542a985348d9308ec04246c780f2076c27585550a290b0616080108d8b05d410346c3890e031c19a831c8d83032c10f82088d7f1afc199833b0d051afe35183370d091af6199833f0b61) (q (ReplayFast.packedGroup 6 0x76c350848908f6198c2bf817102ea1a641fc83ff0d2e1a0433786230e7620442d7888d0d1e1c141bc8203063611c4183827109ed223617282e710af0d1c19248118e7605cc0ba81710cc615fc16c804b105e02bc3df84df101a204429888570e81222617282e7041202fc196483182460e5a137c4cb04dd1c46266826f84de118a041c6091112193c0418457083a0af421b885310621a8444787108ff31fe41da4889857a0afc3a7841d0106115c446869c909710743ba426f83e21822041c08310961a5c20e82e511121a8413787450d31222620e82bd0c1210dc3ba8852909710cc304477182b2064a0edc4c50ee1020e2f68609057a10dc42980830c7210cc34b884b0d32107444481db111a193a0edc1ed05d20b8c0ed8464810718242f6888903da0ba417184650802020c3c148898c46107415e8609086e214c44484c510f2193a449c0a30415224610d84ba90971004425426f8f26188a0edc48507ca0e7c33182d905ce0ba40c3840b0d020ecc137888f09321c443d7848d0d4214ec25c85190436081c1258249037a023c0ed488f842e188a446c8890ee30b9c17487709117030410548898eea1a82443c21703fd22162358206883310642564883817e0822440c21708f6062243fc2170c6121f610d824890f706dc0d9841d029e0ed243cc217093d21d643a824c90ef085c124487582560924439c7010b41180e0db84390c0521c613c80bb061d21be16a84a08e8301243a0448787e205d41418487066e1b141e983d508e2129c18c4811909e038440884ec90db0d841b6879090d708bc10a42cf88ca0b3c22f486980ce06ea433c4ad038e12a2011c02301fd19262b7863910c6219c2fe81f1085206ac0db80630c91219e431844b0bfa06b4214841a90cb10941de486386de0d8c3c84861835206ca42fc15902bd217610b81fc90b7108424f485982ae054426a4857818e0a2242ac48502ea082a429c43908521eaa428c1ab0852111c20d40e7841a015c073465f8ef2197a427c045101d212602388488faf098c3eb484d807600f41ef484b85ca0ba41ef465f85be197a415c5051055212619e87408d970984365478d85be1e3241fc47f107d2036019880c8cf3149433c478785be1e1a3f7c4830fdd1f5e16f87d690430fe441047d584ca1f522a4c5cd0a9101a621c8068906b131441a44f5806a13d2412c3ff10491dbe217876e8e7b182439e4291807a0a42147c03d051d211e350800f0aa5211613b830e84e309c40ae83b68fdf1fbc18e47d786f20ddc3eb4843817615e2146c03d05191cd6178812d07350fa61f4839f0e69210617882a08d9709bc13886ca907f0de4382846f063120f624484a89077117c23282cf013a073241cc30f05a209fa0f5c1eb00a6058c0d2483788fa088c22084aa906b08d422784b4906712043d184ed06fa12b2418c2e905ce12ca3cac12b1061173e2e787949063012c19e80e4817b003c05e418b8316082a417c159015a08023d7c48b083e1262277c53509de123c23943a187421eba416c40b02de0682415c1bf07360e5c049810f09b907060e081bd07a120a60aa84d4904f05640ed48238282208a412c4470eb501a60f68068904704d404246fb89121bea410c43302ca0ef240fc3f90e8920761c184c30965047622684b3023a12d240dc08d01120e623e2c7c5063120661418318902f07b422f4815829607f2409c21d043e1b1a408c0af015a134a407c12901c520360b9817109ad062e0c580e08a2f145c071480b82ea20261108481040d06260c48248900f123424d4189840e06240fe48058492093c3ef821d025a1b92401c1d9025a093a400c4ed09a61ffe05681fe8ffb1fe41d943b982b20ee23fdc37306491fe623684968fef11b424d47f585060f523f9c48f09221b923f8c0bf064d1fbe23883ce8fdb02e4187802101d91fae24884a88fd309e438b479382b21e4a3f3c4df0a551f9621784a08fc705a416047e186a60c3a3efc21f024a092a3eec20b040e136408584ff01991f6e269852d05091f660ae82008e3712043ec41f783ee1c6a3ecc22104111f5e142852f0a691f5618283070d951f4e1c183248fa305d40ca47cf89121f36110848109591b3623f8379095107be0f786cc8f97040c08683968f93086c36a47c782c2064a3e2c47107a51f0e22484b28f5f14d41d184d48a9315742e386e48a2f080c0ca442389da01e4269851703ba1eba15ac423056a15223e0c08f01c9049e0ec8127049d1efe09180c301c51ef6025829e8f770b6c16f83948f7303640c947b78e4e15b23dac4eb0f6714540ee47b1840e1b74104402b80ce00aa3d7c197029606523d6c43d08351eae34e800f0b511ea613683c08e9f10dc3a747a7886e10bc30747a58256093a3d1c227044a13b23d0c10b01bd1e7e0c88017032900be018802f01c51e76095850585b60b7c1cc4107820a041c25641318a0a04c23cdc2e105be12a23bcc2650ef11e662f6800f0a991e5e17583988b17193c2c54795801e155a3c9c39f07d60ed2389c6230e251e4631c800f0b911e3e13683b68f1b0bc417687868e0b11fc382478b89ba14bc1434789890a05d41f5839f07a51e1e1bb837d0dc91e16022812901c91d3e30484350e7b003c2a34713801e15e2384c0790a9e0dfa36ec17302e21c7a27ac2dd09ea0a2208bc45107b5) (ReplayFast.packedGroup 6 0x1f2c27a829d05360634176824d0fe60e4c2564113822608f238ac08f0e291c263e684af091e1edc1708708894b11cc25283d090ef20e4014830e90db00640a584f6805705a4015483b8d5e18ec329478b80ba1db613b8409055103b601b80ec897f03cc25f475382b20ad23a1c277080a0a9239fc3710b791cb6202870c8e2b024c1cc470386661d2c35446ff86b20e3a37ec54b08851a8618380a306391a762e983710d5d1436269850d02f504ee141829c826704cc09d46998cb212242b8864d065e03541a3865106f219264338397072a041c048812e859f05fc167463b842e1d2a2fac26304ca19a41bc8318897f04cc07f44698506172a1a6c031006a0c7a02cc03700b103c605184f6815303c4054432185ba1e2a17bc263107e19a2167c74b0bed0b3617182bc834b1bfc2fd417f8bbe085c2fb416d824a0e5a04fc09f0e85045e0aa84d2813f1cb404f87150c75027e04f872d08f60bdc31d85a30bc215bc08b86fd041a05fc262844d03ea10043b682cf10761194168879104b6073404c8429046a06940b68321004e21fa0bfc47b0e5a0bdc2d1809f0bc21bf42b783fd02fe1dbc11986750bf90136273829d09620132155c88d096d045e1a6828b00ba100c39f811705560b343c88389064910d61b0836d06d5027e04f847b085f19242e1436b801e156a04fc47b0d32027c39684bf08f60dac1c184b308a221b21b5c47906d6174204fc09f08f610bc2d7846909361a82217c49310ed027e23d8631086a11ec34e847b0bea1cb422684bd085e027a34ec21705b110d6396847908ee1a743818753086a1aa234ec2170d3a1aa238bc27d0e2d223e17f8758911b0e2c0424889871212ea40bc27d02d20f023b7c143026e0212190c4b306420f6a22ec401102d0b461c484b2813f0fe43b7875b08ba117c168809f039900ae05a802a90ff03ac07780cf00ae021209dc13b010921f600785548017002c2a7405980b20212380c7010b49218e1c484b6903b0d7c40e43e388a20f8a3a1c47708f6190217bc47b0dfa0bdc2e185c90bfa07a40b18067036606ac43146fd88ee1bf43a1887788f60b62434c0f50f6920ce1b885d490470adc15e481d86ca0d0c007826b064902f605e830e9023003c2ba47b5801e00423d3c2eb08c50bde17b847b0b850bde23d864905ed0bce179839484f709f413d82c504d11e3e36a86108eff003c2af475387f610bc386473386e2176a1e1c27b08760f0a17bc2f70e660da42e247338e661d0e10b877e8e6711e423b82f70e5a0d9c35b86a90e2b113440e4703851a207c35346fd85d2195a364c2170da11a8636886b285ef0bdc23d86998b5e17d63bf8642893b053c1e0443588d20fec24e870c85ef0bdc23b86f085ef1c4439682f7086a11ae1b885c4886b0354333812b097a113434c84b285ef1cb406a86a10bc617c423b84790dfa0cfc09585f50bde0d141958325017e0e24364846b07ca045c3cc84bd089a10d417b845c8d4311dc35086f186e2175a350c47b0e5a1a841a280d505161be419280bf07121b2437886310e061c461b885d28e070cfc095846a8de30fd431f446b88d6037c0558371061e175430e878e8d930a2c1a2827707f60c3c1b68371022e02f2350c4790d3b0dc42e8469986e60e5a34bc039007a0caa349c6b106d6176a347c10b01c50f7622683dc8c071d4c2ee40498092180a05ec049017919ce024882283ef01240fb400f8092003a337c0490e65078602481e08137012404d466380921b22327c0490e0506be02481ae83c701240f1463980921c52311c0490de1021602480848c1310cc38645ed8d6e085c32b45af90fe190a2bfc6ff0bfd15062ec82170b89135e3a186ba88470dc415b81ab0b7d0c9e0aa815e85d317142ff836306de21442c542c385860d8415e42e78f4e10cc30942e38d6e214430942d98c860afe1b885c2857b17641b783630f550ade1b8836106da173a137c13d0ce905360a584d681070e8c0a6404980920af415f82b706d2173a024c6090092020c17182e908c21174137869d03aa07c432784cf0c4621dc17382e911210126024869d04df0afc15e82b706e2173a027c04f09ce1372024c0490c46085c3bf8217064e1a4c17382e903fe127c24d874b091a122c35081fd0c72224400c82170cc615fc16c8207041209bc0a580a302bd0c9e193874b0d410c9e04182e305ce0ba426184630972075443e42e5825a1382137c7df0cc615fc17282d904960924362812d03ae1a64372881f08421a5a024c0830c9e01242f681f50bda0af415f82b70c12173c2a081db82c621a2024c64f01060b8c17480490e221a4a024c64f01060b8c174804904de1a72024c63908f619bc02485af0416031c31c847b0d1e222402485af0c720f94327847b03b61a841c886730416030c2bf82d9044a0c9c0c98191008a1ed2193c3e50c9e076c350820b044a030c19384230252011428b868181260e6a211c0c101860f94331857f05b21c7c0a984230d2e012c2028680864f15fc16c80190f3e1e143da40498c720124347847b05ca0b9c10580bf068e0c9a024c64f03b61a8424483e508f61c1411286230416012434c84870d02101434b839f08e60c5618a83d2809303541f2847b07f20ffc34b8681091215fc16c873b0ee2082c0218049014620cc27980b08cdf193c31c839107ca))) (q (q (ReplayFast.packedGroup 6 0x4a4022839b0126065a04dc09b0c3103ee1fb847902ea0a0c198881d0e920f541bd83a7074a221410581c701921b2a04dc5ff0136195407d81690b0503ee1b7836308760cd204dc15907ea19642b985ff045a026c1b783630bce160c3fc8067083a03fc25681b681370fd42ff81590ae603f407d836f06c6179c10a87f901361c3a3eac0fb04290cd62f383350b051b2e3a086e509da0bb42698043053d050e12e82550286188a358c47304e20c1c18287d50d961ac2066c20b040e042c066427984f209a2407c5730ad6085c2ca443b887610ac2c547f3808e203a0e5c1cb063d108e1f884228fd317fc37587e90b051c0637581da85ef122c17b454586f20c7a27dc3710b35139e2d0859b09ce0dc43a585b889cf08fc1b88700860706ac0f081b6850f19cc0d4886a845b02ec2c140b382560cfc1cb810f0a0a00bc27885230a8a137427d84e70a5e0e6c18184790fe6085c11680c701be038c00a80b304160c1c3618299050e05d402847f389e2148c24f849b0592122c372822d018e1fca076c03901d90436086853e903b11e414183ed07a5008e01380228d1f041434747f384c6099418e47f187061f0c40e47ed86c21e623f4c16303b601a41b18429001d1f4e205816504ee1dca3e7c27b0f9d1ed61b783630f691f3640385348f8b0d0c3e9474f82ba20a20fbc1f703da00342a34537884e1d3a17fc2ff0a6d0d7626e87cd0d8d046608c835d071907ce17c81f30f891e8622684ba8f3704143d041a78d1a19a42c286e48107069c04146e38f5e183a29ec79b09121a6a1d5c4730756125a19ac06703710a96006855a8133081c104817902ee1c7a02fc3350dc5007e13b82a9054a026402f801f0ded0bd6275853d05e91f3e21883ba8f9b085c42e87ff10b11f1621c84668f0302ec008473f860a0c6a204c4090ded00a601482688e1302ec2ad4703806a00cc1e946b188420eca357c103041104260848208829b07ec0a64699890a1e02324c4850c9111fe26587e485e71eec1794419813e1062177c2e105dd0cc6241833085d3085c174427f88fe09fa1d0c267074119261f586488d2f027c1054321806a0c82304c3530fd10fa624183e88bdf0fe430440e78286039a29fc09f041110de04f820685cf0ea417342d3886e214a012c2d30049139621b84a0895b03cc0f1442d801e19e2211c04b0329104e24484aa87971074222436d84c6099c1e7431380960fdc0cb42f7883e125a179c4e10f0e14fc17942cf83860f4215fc81b01c508f626984e500a100ae24883770959004e009862f0026196c32282bf0d76135c01586b50d621a7c33d8597047a0cbc19d868b0fd2154a11ec1ff0fbe07f424d849f0f5e05342468421059d00ae11e85f90c2a176c2a9805504fa00aa0a6c0190412028c0a6423d847a1b4435a423d8d621a7c33d859703fe200c11e87df03fa087424f814f02a2055c26e841d09aa028c10581750e5e1ae2167c529100a0874122868109d90536124824b040e023c0de814c857f1ccc009c0130c4e004c211883a84ff1224110827f04120c4c3a3427f844211cc40483cb0955004e13f861900261a6432c8489057e1712161c3f30825004e009827f06c20db42c585ff0bce10b40f681b502c6160a13fc42305861a5c13f80d5059e1c0c17b42cf842e17bc19986a88587108c39f82cf08461cfc009827f058603540ff874b031a164c35742c3842e150405b85a900aa1c6c05f80e906520b0c384473f868e1a5c1a3832f01aa09fc17b85ef842e17bc3544709822a0e3a211c01306e216fc21182b7085a07b40da81630aad0bde110872703fe0bdc357c8090e3607f4051886c8bdf0de4110872705ee202435785ef0d8220fc257812d079a0714384473187ce1cc20b6c37d02d91c46096868104991abe17082df095d13d60b181a083bf077c43040138026189c00986530be218f427a87f10d5d13d6009871086630cc41f882830f89106620c82088027004c2e2801309ea0dc430c865909120afe32c80b7061e126c1b783630afe125c2f38583083a019c01481b8831b19dc24487788027004c15f818d0d2f185c31687cf0c4917be199837904421f34237848f0922081c3608319095e0e640e283cd05df0dfc299855105de138215fc2bf002613d4167c617044218b43a3837311060ca215fc0130bbe004c30b880b06e218ac2df836106da21443894013802606342f7827f0442202c3f886a906f20ccc43f418d8e7e0afc405818986e216fc2eb8851056d004e27a8697059e0c4413f81890fe2035433b85930d660564100871b101216a40518171002613da0c4c2211016063405b854103110636110830f04da09dc11e82210cee164c34d868906760fdc38d880902e6063234bc4f506e2170c10786970e360adc05f87ed05811fc6110823c8f0305d41f783d50db20a043f8464982ea1e022b8c1c5040d13d627a85d309ea17141a384f5065e170c2de888d0ba10b9609282e4840b00c4019820489eb13d431e85f10ca608841b886af047a189a27ac347065e035427a864d0ae219441bc83710cb2122432444f5868e0dc427a85ef8bc217bc2fb87cf86f21f3a27ac4f50fe60cbc446c22106f21b1443fc8090d8205cc384812d072d1fce11083470d5208f431244f58c2e09fe32185af0e950096012827e847b085c0c4418d8e6a) (ReplayFast.packedGroup 6 0x116a1f1c3e308b50ff62f7845a85d30ba422d43fb90a2116a1fcc82108b50f863ad845a87bf209422d43db8e5e116a08ec11d08b50f161e2868687b31d6422d437b8e8a116a1bac6f908b50d5e1ec845a85170a2c22d42f188a2116a162c44708b50b0e200845a854b0ff422d4291878a1032147c3fb08b506161ff845a83070f140c2413f878a1e0a081c3df08b503ee1f0845a81db0f6c22d40a9889a116a03fc3c5052100f61e2818280770f14147403987f2116a01bc25904ae07a4108402d8206092a006c00d06d217b200bc1910116064a006c00d002e140c2ca401781da15bc23d813f0152005c1a3858706a615ec006801100fe00f401d80370aee16040168557016e04f431a820d0ac603ec2c882a500720f8c2cc84890ed612a2152c03d007600341bc855307c600e2076c0170ade11ec009800d0b0604fc2b580a9068e161c1a9857b002200f401d85770b0200b4076856301f616441f182a5042e208a152c03d0da2207c2c740ed801a004409f856f0ad611ec0548017068e161c2c186c106a615ec06a85770b0200b40c3851f101e07fc0fe814d029e006410e80ed049e04b427684dd09e6143c058800901461a84105828302f903b60c3856f007600dc2c0802d03aa204c0d082f101160f9414f84010c2100e61b184f4802f03b400b8587027e0034008803d00720e5c1b9832c847b012c3bd40ed8ad6005c2c3803d00720cb42b7847b054a08f406b8201029e036c0068011025615cc0918129024200ec01b80ed086e0b0c2b182c5034207a42b342c58ade15dc2c084070b1e1f6404c84010b210b0e2b785770b02055c36e40ed8152005c2c383450ade15cc006821b040603b40df82250aa6151c16185630e9a0652161c1e9098a0962076c07f0dfe160401680ec847b003400882a50ade11ec104820b002e070c2c3812b024604a403f803d0b0200b401c832d0dfe03b62518760802f00342b7847b027e004415280a906220d5c16280c7047a0c6c00b80e302520dec2b780c708f60b0c076820a85871ce42b740178ade0a9439c800d002215bc23d813f054a031c054831106ae08f418d8373058a154c10d80170f42164200bc2a50ade11ec09f80c701520c441ab800d002208f418d837b0526160416181c302ea005c36d812901190b0e2b7847b041508f62b7847b027e003400882c50526031c1838739041608f41bd82c30252038c046c08d07350b0e0e1856f027e15dc2c0802d09d6138c07680df01c60054406805081db16040e1802d01d908f62b7847b027e1ce4063820b03860c1c0068011058a154c1498311058605d40bb82bf047a19e400b80e1015e15aa00bc015002e08042b5423d8aee00b43cd868f002a08f215fc129057d0b0e10d8591089a0b0a162c2930ade031c1bc87390a8a0c6c112822708de082c36683cd087a1644190884d109e100c2b14295879a082a076c12b0ec102a601e80390b6e15bc23d813f01da0a940068011018e02a4095805f01c60e5c1cd8375011a08242b7821d0166147c2ca40a981da0a942b780c708f604fc00680110ad61ce410581c3052a0b1422d817701520c1c315810f106118ae2bb8581005a1d8411581290a42037c071801509a902a62b780c7041605d42b181770e72070c01e80370d860c6c141837b06ea15ec054876d0b1e0e3605787d8858b003400880ed054a0a542a9803d00760f8c1c682c506de155a1c6c00d060b0d8c2ab42c380fe0e3425d42958ade11ec09f8739018e082c0e18577005a0de42a2822700be0e5418d812908de0c14366843d079a16441778321109a0a5416183f90b1d1846141845a8bdb00342ab45d7898a12da107c0c30246037a076c56b001a03b40ff8557006e00e405b820f01d103b601b800d007202ac07480ed0aae083e09e8371101d03b600685570ade04fc01b8039015603a409080ed001a00442c0802d027a160c107824f0496061c3408812871b0d641c6413f807a003401c832f0bae0cbc01e800d007204fc195866a827f17b41978037001a00e42b58611101e07fc05580e9027e155a308c32f006e003401c814501d202dc2ab45ed86ce0cbc01e800d0072175e00883330b6f0cac2c3451f801a140e1b8855689eb0dbc16240a98ade15dc016822b0a42147c26a8503015a0304054405380a613d22afc1f504b1116e2eb845b06d21ab220ac233082912b61a9878a822f080408b87a288b712b432b86110bae116c20e859106de0d8c2af877f00ce0c0a22dc4ad0cae116c26586b7098a1dd435c445b895a195c2db878f095a195c2c885d70b6e06bc35c862b013e086c320845b06e21adc29f87250e8e02fc3538373068e0ca222dc4ad0cae16442eb845b03cd16de2c884ad0cae175c0f3813d08b5079e19a81410ce6188c0f3433584ae0cd412e445b842212b422d85d68a6f12841b0853688b7116c30842ab8c9e0aaa0a1c20d0285116e2af8701087210a422d42878ce60a1c0d480f9036d10ee26281f1087512b6256823f0c561bc42f644ad8bae18ac36585b70f4a07f40ea814f0c221c3c1b184ac8d9718ac308870f0da61b2a387c61100ce157a365c0b70b220d8c25f81e3095b06ec21c84290efd116e1b1877e88770964339844f08be118c25c837305d6116c3ab8398866b08c431c41e783ce095205ec35f01790cc63a7885c845b)) (q (ReplayFast.packedGroup 6 0x2fc31b853f04360e0c261850282d30fdc0b440bd8fce09d2009c0bd0016004c0b3c67f02b70cec3dd401380260e7c0ad8694817b004c1cf8695017a056e1438606817b004c05e869f08e20b7c04f803b0cfe056c3e2868c817b004c23682df05c2027c2544013813e004c34a83e702a5004e0b685eb080e0b8416e809f02a60f5c1f6816f0cfe06c4251853d017a059c0d18012817b11fc05e800c8363101c0d88167017906c600581b10b5a0cfc0f0864d0d3e002c16f822385b60e6409081af0b99078619f879c836306c40edc1ed0c0d047e079838b019e047a0d8c05d0dd2181a0d1c1f50345059e203835502cd02f61b28277069e1c641b480bc82db027c1f7815282d30d043de415b866e20620a9c2dd05c20f3a09dc5c70c0210a40ed825e82330cfc0958505005e085c24f849b0736113424682c90569017e176839a804707b403481db0852211a006c00d004611ac32c402380be176c02f800b00460cfc0958505005e00342ec85bf056e05b41fd82d9101208840ba8179049a1c44363405f801a0dc404f801300461aec005833f0256111c1b1802f06de003c02f839b072e1aa408c8689068a21c208cc40f0cee027c3c682e3044620dc1f6887508da0702011c00d013e004c27d85b8801b027c009800d004618ec2dd4023813e124c011818d0cf502861b7800e8047003410b874b0046002c006812b067e00bc2828217049e1b3c0df868106b9008e005800d042e1f7c322401186de211a006c00d0926026c3f485e2801b124c2a0874b0bb5002e2e9860d00160fec3da400b8c4e174c005869d0926008c267813b0242003430687810022019c07f87b50232112415584ba804718340f880a10be2054c35587930ba610741e5802302d5054e0d885d28277003434e80a10be218343298217049e054c0ad814f02b21aac219872d0f5204ea0adc85d0d39054e10b818f03f9003600686850d3a02842f883ef08ee19b42c4863d02ea054c31384370416042c0ad85b30cce012c11e84230182055c0a881bf09a219f42938093011e0a84072827503f60b2c24f415b82a605a43554153814217c431e800d0d0a03140ac8626818b078437a400d814217c4348858905260a5c35580c501aa18f40068626818b02842f882970d560a4c18883ef08ee19b42c485b30c7a05d43c482850a5a146c06286f5088a064c165804104e503160ad81531116134a005c0a10be208ec06286a3058e0d1434280a10be20d1c2d9804b00160fbc0c9814f0c1a10cc18683c0858f02842f880c507de0b1c14084770d460cac05f820b0c790b1e00584770c1a10cc163872d0d090b1e05085f105260b1c2d9804b0c1a002c219866707aa108c14f843d03aa1e9a163c0c50d46002c0b4c3470e2e0042062c00b0c1a03140b48010818b02842f880c5047705d431e40c5818a120c0058311014217c41f782970d0a0a0c35f860d086620741ea8471087a0f0440c826d06e60a6c175846303e2078c009823b097103160058311014217c41f782970d0a0a0c35f860d08661a442c485b300960a7c14e82c704da1274175804b05060fbc189819303aa06f4049846305ea10f406287ee852f1834143c4330e59002e00586850d560e7c05085f107d6189c0ac83b70c7a078639082970f11002e355863d0016189c06a80a10be20a4c3488589001b05641f586f50402006c027400b814217c431e81750d561a7433685890c4e0034329880b001500360508211001a174a0d8c60d0f6a06ac215851f03c206d2013c1e10365008e30680270362019c143802308ba0bfa0d8c1b103c10f2e30681bb00ce004217fc60d01fe0c0c43442ab814217c410d86c50c79077e17f83cb080106e641a82aa8143174c050860d0ca607a4008816300ce06cc0d587b48143189c30680a102ca101c3b9827d002104ee34283ed0d461afc09d40a18d3a085c36980a0805b027c0fe81ff005a0822050c1b90b661a7410b860d03da110c0ff80ab0ba6004402a806703b6068425f81df08b2021409980a0888706e4355863d02de1a7404f82170cda16240fe81ff00320554078c0f10415002e10b809f07ce0e7c0fe81ff0032055421b820b07a21ebc10e80a30016110a0dcc1b90d561a74348866d0b12189c10b844c8373174c30681650c1a004403387b5035610ac0dc456b880a1bda281c325097200ec05441c983920602204c1c70885059e02e840902ce140a0d1c20d03450f7601c83dc8acf02a425a44b3815212ca0f3c2c3020505361a28374811706a4042402d805a0532027c175013e082c362810b0e461dc40df808b009d003600681e6866b003419a4143801a050a155c00d05550a1e00682868877003421d4303801a0c0a13cc00d04f104ce0068132805300340144563801a1dba2a2c00d0ce5147e00687e284d300341344503801a1bca160c00d0581078600681e089eb003433141af801a06ba0f1c00d03c513ce006863889c700343114085801a021222ec00d01e619bc10982d688b710bc318410786fa041c1cb4451868a0c92226c7af0ffe126c24f81fd071a12340aa885e864f003428185a90a72149412f82690af2085c0ff81fd0ffe126c24f80af029e122c246841d078215543688326888f140c2d4863b0af1103600682c11045100e227823509710f761ee845a8803223c22d43ff88ba) (ReplayFast.packedGroup 6 0xb1c3a140ed819603b4118c5d50da21cec055828f028a0fd406a855d0b8e11ec0d8836902e205a42ec84890b7e08c400d84f7014a0eaa118c4890772107411d82310da90a3e0b4854081f702ac10040ed819603ec188828d087a00e407640fb851e1c3420e81690eea1762065c0fb06660de40658221044e089423d87b701aa0a5604883848297083417740fb866603ec065847b06f2052a07dc47b06660de414a883d0f6e03ec0c680cb05da0c6215fc7090b350a5614a847b06661edc07d80cb044a089c1bc85b9018e0afc34b831b063e01e4237854f0d9a0f3415e840f06fd026e04d85c486330de406382bf063e0894113832106320f1c1e6831485df07d4129429581f618b430d8569052a187c24486cd05db032c112822704420de4199847b0eea0e5c0488395082204bc17680c70e7e088a14ac61b0ad203ec3168293052a18a40658225044e0de419982f70eea024421082f2852b0ea414980fb0c5a0a54147884b0e190a5607d862d09120de4199831108f601fc1a682ef018e0c7c14a86cc869b032c199847b070d065e208837e81f70ccc1bc847b01f6032c0a5c14b01230e54048839682970de41a68225044e08841bc83848207050c3d940fb81f6032c112822704420de4199831108f6031c2fa834d06360c7c15f820b08de0c1c1408321028605bc3668515087a040c1f2814b00960b143948019032d052e1bc80c708f60ccc18f82810196082c0b780fb063611bc366843d02060894113834d057e01e42a7851108e205f40a583e506fe10441da8039058617ca07dc379066611ec07d80c706360c7c105846f079a1b3207dc0cb066611ec07d838782ea0fbc18c8315862a082a18cc37908e20e1c18c4315862a12921c3c46d07921b3207dc0cb04420e1c07d85e30996128443784270fd903ee1c780fb099612842138434871f003427285fe870f032c11085df0b4203ec30c42ef8b42177c30f84ad0c51032e1bc8333062211ec10285f50e6e1c1425780cb08de12442478207063207141e682ef07290e16097839687070884016438183b21f42044c0df01120382181c6150022176a0cec157015e0802073c209040e03040b884d280af083402b853f086e02fc0b780e70eba0672008c0110aa6019c214830286d31dc43b1820a80230d8c0084367849a176a171c1db0df901663ef880300ee075c10e824880870b8c163829f00860c4c02c800a86bb102c0fa845285b70a7c1924231843608c427184ab05b610f41ae436582ea031c36c435f88ea1d1a1aec1e308c50d6609c81470109077616d800a839b01f40e6419783ba065a1a4c40b06910d5614f84b680b7016c0d0434f813e1d3c1d68473014a07fa014c86500521c62098c14703f20962044c0890261004e00987cc805b004c016404f8026013a1a5c01306b9045e00981168687004c3584099802602621a0c0130d8d0b96009875285c3004c1d042df80260b92114c013045104be009812e85b3004c27742c58026203215ac01310010ac60098804855f004c40942ad80261d82098c01302610aa600987b084f3004c3d1422380261b920f0c01309b5076e0098528839f004c29d4167802613820afc01309e1054e00984ec80f3004c03c4143802613aa05ec0130a6901de00984dc80eb004c0af406f80261c7a02cc1390109010e16c81470015004e009809f0c41004e021814300260cec13c867e8027010c0b380bd0b5a0d4c02182b1055e0ab403b807500de050c19981a700b2004c31040bd86861a7c02181e10c9a0b7c19f822280b3061405e83e105160dd40e782a9019e01620a1c7bb0087010c17082870d3d010e1a7869500860f941fa83f307ce17ac33f82c702860b140ed846482870d2c0a140438086050c1a0834f0d2a0b1c1a1869f056a054c1ec81e30c0d054e1cf8152869f050c1a78043808619fa1a7c277080a1c641a5c359069d0d0e1a5853c86830ac415782ad00ee01d4037847508f20d0c34f4143852e0b8434f82fd0f86050a021c0430c410b861a5869b05be0b84244834086a30a2c228434f852e050a1a5c2b1055e0ab403b807500de0dc42a44349858e119a1a1c29f034d0d0623a84a88133121404c4105820a1aba11ec3f104790cf6019850c85730ae43e7410989020422194c33d0fe5068e20581a286271314201430d880e1d9a006c4cb00190c061c884ce82930e440a441cd8722073217fc391071d002e1ce800a828f051c00541398272002a17ec35f001505160a2800a85f70d0c00542f58696002a171c34900150b761aa800a85b70c0400542d985fa002a163c2fb00150ade1c2800a856b0e1c00542ab8702002a14fc38300150a5e1b2800a850f130c005424d86d2002a11dc4cd001506c61a8800a835f131c005416d869e002a0adc1af106a1512006c4bd099200320a1c00f0a7103ee26581f5028502f614580fa8087056c00580430bd60a4c00982c3017a1a7c0b6828d06f505b626187f082d30d9c00540bd82b6002c04f81b080870a4c16e82db07ee05a42d6823b053e0a6c01f8043013e1984156857d05be0b74126869f0f76002c1a8816d06ce0c6418f869b060e02fc143815902a202f2143c1fd0402085c05586ef0c99093616f82db013e14f41b38395001508ee04f8293065e0cec19b800b02da1a7c0d8c3670a7905b634683830652)))) (q (q (ReplayFast.packedGroup 6 0x15c06b8103048a1caa02bc04b011e024c39582a1002a137c268852b0a0e05840fd805681d305a406d80e90d520a4c01d82fb02ea1b6405f832a81d305a4344840504ee0bf438c82970f55036e06d80e881d714b429884d302ce00543c240e98c9203aa06dc1f3044e05d41f7847b0c9219c42c6888b05521b1436c83d5074e031c06180d9048206fc105820f0252036c074420f867e20ac29784d5050a0054395420b8caa11ec0ba82a90db2031c352846d0476082c254837305f61a62105c17508f60e7c35a88850416086c06383550d490366211879f0fb5035e06c80d7002a145c0df806e83e7083c0f942278fee0aa2078c01501e1083e00c8433102e156a00fc405003d022644987dc8087010c01d808883e719242da41e9899614da0d5c1ab0031077e27385a480fb01f4040814880b7102c0ef814f00b5079621c801883c70a1c14f84b2839710cc00c411d88ee1cc2088c24d0ba90426054811d096607dc1b9879708c904161be82270f960424082811083870ff400c41b1801e09aa0b2c165003106be3838084834b08340a281af04b5065e141833708f611b4237875f103905ee187826d0ff905ce19f824d0b81054e433809102a5050e0f88018825b078c024412590861702091c1f30031047e048886705e5045e0f4801881d720cc35940d386ee1faa023c125025a054a01bc1c7059d00760e1817a803309d402380370c0a16fc1b783630e7a151c13e85fd003217fc00e859f084a1c641e084070072053c11e85dc808f184c16b85fb0b7e00642ff80370c0a00742cf80d30c1e011c18c861481d3050c3d98194806f03ac074860b006e034a077c1fb0ff103ae074860b003217fc2fe816901961854260870b10de0d8420a873c81d30d142df88710a8d0086091822700410396375840b08bd034e00c85ff01a60bb430a40d38e960b6a067c4d304ad00662fe86010aca034c00c8615044203aa00cc5bf01d20b4430282d70bf60cfc2cf83330c16039406980cf0c1e17f423d86010aca07fc0fe8019029e180c0aa840b00ba13dc449816f034207940fb8133023d039610d80e481d700b42fd40e984ea06942fe82750c2603a406786e30b7e183c30085650936127c246842105620932074c0e50b7e0914074809307360932074c5fd019e039410e821f0c1e15941a086d10bf503962fe82750c0215942fd81a50059033e06780d384ea0692067c2750c26127c20e80cf04fa151a067c3c1029e07f42fd4095843a15c2041c697086e042c0a980770a26134c3a7808280d7091c122802c8043030c084837d0221002e163800a803b00742fd820d0bba01ac05b813d01aa08fc2fe8371049a0d8c1b786130e7a008407480bf012a182c06780d3063621541ef860481a702fc04a860b0bfa14fc34b816f02e605d4069832507c60bfa069c21b0bfa103c300856505020a2c191860507ee1d0406986150eea089c02287870529034e17884ba812b17f423d83330196185429f8697043605bc0ba83e305e20a040e5402180d602dc18780210a8d007600e813d016e01ac07580cf017e17f42fd853f043613cc129401d827a02dc03580eb017e03bc06985fb0bfa14fc10d80ff04a60dbc04a801c80d706c41a385fd0c16032c0ad8614803b007403540478aca18042fe849307520b140c38117067611ec1c680cb09120bdc24b81070842197c0488395072e219c3a3883d02ce054c023855109a603940cb81770d2d045e19d847b001202b444580c1041e221c29f83290386059c03c82ad0a2212240be839f08e60c2406ec2f7092e10840e74047871a011c06e811681cb17f423d838d07e60c6c30085650182039406b833d09aa1364037819309360c6430a886706ee0b8416c433d8bfa11ec2b28155074607f41da8319083e125430a865f072d03962fe80c1071a11ec300856503fe0804072831902aa1d3c1c9861500de064c43342c58c1e17f41c683f3063618042b285dd0c061b440258771105e08f43df817109a60b142968849006e0a22190c50f00ed00de30985fd063216fc01b861486370cec16b42d1866e182c19d832f05260a7c192803b053e0a1c3e180a9052e0b4439e431989260c642df428d850e02a416184b906f60a7c1464319863217ea0c9c48b091a02f200ac0150032064a18cc15b0afd0aa623d83ef0dbd095e13c82a8827308ec12b8255027213ca18ac00d0a6d0bbe279825885db056c2df42db84ea184a16bc24d0b7d0b263ff8815067909d61b885be8463029c063830a82630bec195408985f60b6a022c2cb05920a6a01fc1bd068100de065824c8053032c2ae80290b36031c19c85c10e3614fc34b85c50436089c112816f011202b405780450b7a00dc071803f047607d4076813104aa04e404285bf0352074c225823108aa066c0da4231835206840b1830505ae173a076c23b0abd01162e0859b0a7e086c34b85c7030e0b14108804501c6048411d825680af12641658274806f032c014859b018e170429f871b0436171409085bf047600da014c5c10aba171c06580290b7a03b402b85c50a820e0a02bc1450b7e07a433a821b00ae138a076c0cb02d100a6065823101da0bb401c829700520bf42e742ed88f60fbc0ba83d507a21b642368317095103b6065831108f603b403f83ef02ea1b1418a8487073e172c2ea828f85ba) (q (ReplayFast.packedGroup 6 0x5dc1bf407d813e0cfc08381db0cbe054a029c0cd03ca173c03e8053060901f60e585d5083a04da029c0f7019a07942e7805306b202340e9405381ee02e403e80b90b3603dc09081cb0baa0e3411f845b083a171c04e81150292021c04c8052813b10742eb81d680a702e42cd80f702420cfc11f845b0286027c03d809d0216014c068825102de04fc2328697021210f41ab801f00d60cb424486e081330cfc04f83e5058603bc222839f0132037c0aa803700dd042e0a1825508ae042a09bc5bd07ea03bc39d40f78286076412c40b9828603dc09b825901720766262841d03af1dd40354137847e116c10d823300d6122401481370ba102e611f80f708b6050c12c84c500d600a42e883470aae009605c87170c120c3c43b802501ad04de1a3841881ef158c09b808d045e085407b8563011a08bc0e9c35b0429073624d849f09160b940fe41c5806a1e242c641b5839a1182008c367002204ac0da4011802218ba0e0c7330d7506d6181865a8023004403581b68023176c0da80110cb506d639986bb036a17e433d859703661ad40ddc40702ca072c1de41b586ce06d40dbc3150d7506d640383030cb6093c36781d703b202ca0d9c7ff0662064a0d7c4e3028e0cd20c9c49b10b6064a0d4c30b0179023e04f83e7073e092412581c1011e209a00ec409003a0f420cbc5cb0ba2170c1cf83e7013e1c0c0cb8342832b04a413c412d801e0c9c2ad4019825a0062008c0110031064640b80188047008c00c405380a600620b4c3fb0031058e1ff801882c30c3400c415f8fa60062098c3c3003104be1fc8018821f0b4c00c404980920062086c87b0031042e0f5801880d301a400c40eb8bce0062074c42b0031019e033801881b706dc00c406580ca006206cc1b50031035e0dd8018819b10a400c40c983da0062031c0630031030e1378018816308cc12a40a583a602360d48018811707140e384368037043c086401386760cfc00d81fb093e0f9c04f833b067e006c0fd87af02ba05540a78019001a1c9c1998421011613dc3a58013112614bc1a78179050a1234171811c811717942d3805f0cba01740b786ec8037027c1cf82010dea11140fe801b0596125413984730a56029427e80b0801b027c3938175001a1cea044c1b3003101fe0b1801880d7124c18184d680bf098c13383d2809f1b5400c401f8b36031c2e84015809e017c30c806b0006013c00a86c50436007c1aa862e803f007c001801505ea11ec154869908da1b82035c0030475017e027801f0006005417a86c5044218bc14f869880af05440fe404f803e000c00a82f5062203540ba83ef08f61b143db821b06da0aa434c846d074e0dcc14f82b700ae12a4027865b028a08ec177404f847e1a4c26b404183fe02ac4224015802a01fc001801f02ea0fbc23d804f051e0102027c0150c9218a200ac01500fe013c2c280190cd2000c00f80d502ea11ec36282a904360e9c02b82170ca2051411d86d480af07f40ff81570111013e00c804f003e000c23d83ef02ea1fd4061864b028a015c3e486c480af08ec143864b04fe1a2a027c003003e0b7416387430d8a0aa4324821b08da1b5c32a823b0006007c32a86e70da9005603f8003003e05d41f7847b002a1aa43fa868905ba0b1c32487430d65010631287f50c3d00560018168801b056400a804e800711ec001832f001a05d41f786d907aa02fc140832a801b05d41f786d900060ccc23d801f01aa0cec1ea82850a62140406680a30c921a9434186250402053c2b5400382ea0fbc23d86d906da0aa41ea86c50062042c1d3800d043a000c0648317008209141cb40418f3e065426a881b00ed000e1f786c5001a0aa41d381750db2042c018847b07aa19241b6801f01aa000c10e810b006205d41f7847b00ae01040af816709fe14c41cd80cd050a028c14c81ff0482065202bc47b00d6090c3cf805903fe224c26a4003843a05d40018245008e06443cf850902c1000e0ba804102be01e40b384ff0a1614c41cd80cd050a000c14c87c6808302341c0400d804e0fbc36281750db2042c0188057029e010423f87e5001a186202bc191002e06fc08140418032010401384330136015c40b855680af009c21981f1036a1b1410d81750db202fc00f847b027a07bc21d8303107a0dcc0d481ae8083009c21986c504360aa4236847b003e19640f881b500ae096426286bb019612a402086a880af06a42b140278c92015c32a83ef0d8a05d400f818701ae017c0438017029e18a430185d5016e155403384bf0116009a06bc2250d6a19540ad85d480bf015c15483a507de1b140ba86d9021600c423d83d506da007c06a816702be14c4291822b025e032c069828500be088a02bc64900ae1acc31480c3855211b436b40578c9220ca020c373068e1a6200fc1f306ca007c19f80db02ea0fbc23d888b0db20db415483d50d8a00c406183a701b206fc0758285009608f40a7804105ce015c3d4884080af06fc061803101ae1e54081404182ea0fbc36c81f308f60db41b2801f067e0f5444582a9074e1b1423680db0752010200fc1f301d2036c1d4817507de061c23d888b0db20db415483d50d8a02fc23683a705020104197801f026216c2020c3ef02ea00c406c81bf0186015c142852d0a62134c0b38041002a1f0202bc1bf018600c40ba83ef047a) (ReplayFast.packedGroup 6 0x105c16a887c806b002c00e83630256006412781d5003600d400585a903fa019c0a7810f01ad006600d800b047e085c02f85a900ce0af40d58019010201ec079821501fe13d40894019842e0af40d5800b0b52019c1b1801880d306ac044405f817616a2019c033002208844408098806700cc10b8098806700cc0fe815902a2055c338858d005a087c10e8803056a00dc2da4033830e00e401983dd015200e40e581c300f900ce15d82b8806300c401986970ad9011e3938207037a011a025c01d04ca098c0458217006a19c402f865d009601a202fc277080a010c38c80ab01e1012e04f833f042e04ac12781d50d9e086c01a867100960fdc1f6812f0bc9012e130826301aa0a7414d804b05d61794203805f1112118403ac425086204b202fc43d06da02a201ac217013e124c03a826304c20acc01a86cf02560cfc12781d5037e023c02f865d07e612c40c680b2811f0994131808b8cd21b0c319405f867e099c130809f068a022c1f386f506da017c1d986d1029e10f40b7841d0bca102c23081a105d60a8c3fd839881170d140c2835105160dd41b980bf0732038c175875480eb00d410b812b067e00bc0d94071813e1da201ac05b006901a63a58010806b00d410b80d503fa053c0ac800b0bca032409d806906c604b201ac2170f5e1ffc0fe838d093611b42378489091a004424f815502b2027c21083af00ea00c401a806d00e201cc38181e3063a069a041c0e9032101f60e481b5030101ae1b1800a80cb016c2d58037806e002a02dc33f0039014607a800a806f0934028805b0b0600dc2a6857904d2103410b86d103fa15540e5849c80b701442e48269016e0c3c1a385750196056c008403780a215e42e48269030e02dc3f0840d061e150c19783470aea032c00880370a4a097c13482170e6a201c24d81fd093e122c0a7841d0782155442d802d055e0ac201bc5830466030a001c105000600dc25386c480ab1b4c1e040378f6e0a54433844108da00dc257405180ce02d402880ff06b6084c25f8019803207dc03f808880a301441b180a080a7026c2f14051826606b402880cd0835014609981ad03a21f52027c4e30429010e1a288448083021c271402980aa09aa00fc0b70015004600f8010804705440b882010f721a5a00fc62f036e18bc00f85f900d61b4435a80230d160d4c02040238c5e007c2fc806b0c8a1b4435a81fd02a2053c06a809f0cf6165c1fb80e10139007e0e0862f001601ac0fe814f0aa60d8c011401d849a002a00dc3710015004600885ba8017170c005801b0b35002e00585db0b82034c244801d0172126a00dc01b0016176c06985c1010617541c68489003a08fc03e849a8037002c2ed80290ba2007c2de85c1003600740a180d30912020c11d82fb01da126c1ac8053011a0d2406c814f01f621da00dc00b0bb6034c23a801d09c603442e183730052174400d823b05f6051c0ee401b803a138c04385c30016176c069847501a2006c2ae8489043612ac0458167010617542e3804e803f007c021404f80560372021c00b0bb6020c2ea80d30926007411f808f0b821b44048859b033a01443ba401f81a6020c2ea801d003e170405c86d0803f061c108400b8b86170404185d5009e02a41f3843d0086174423c839f07a205bc08e8469089e002c199801d098a128c11f85c70aba19240bc81770b7a07d40d1859b003e1ce41c6805b010a0404156822b0252148406f80ad09a9013e00e84c50e39010e00e82330b82020c2ea801d098a159c25a843d023a0a043bb88630b9e06e417c81f9008616f430e87930dea1074136846705220d141538097009d010e00e81f5098a010c3bb80ef071206e42e780b103ca048c032819b01ad03be2eb801c808708cc00e400b803a08cc00e80ef0b7a07d42e1847b034a166c005837305560a7c2e8801f06720c7c02184690519010e262816d058e0d72005c01d098a020c2ea831309720d6421e80a9023a010c2e8846902da002a077c01d0286061c00e84c5046604e412c81450421034600e821b04661d1c2ed408f847606bc09c4083839606442ab401d81de1754068839f07ce11dc2e285c70aba1704069821701ee1ebc0418193100e216c28781cf03b614642a5874b03fa05640aa808f006e007416f82b100260e6c04982ae810717142e080d3042e127c2e080d3021203bc2ea85c5042e1ebc06885c7083a10840e7874b039a14642ed885d0b7a023c143815504360d5404181968213171410b880681a7034c2e040f7910e1712078c887104503be2e080ef0aba171c2e280d1037616f42e183ef08ee07fc0fe8175005a215410e815102ae03c4093806e81c307fc0ba80f081a70c542ec40d181a617042e280d110b9034e0c485d881a3170406985d90a8203442e140d3862a1702068c5c10b8a07fc06885bd029e027c2e3855d01a600b42ea821d02aa03840c940ef862a1502070c50f0e9e05f444940d3854a21941df8131060a173a068c14f0b82061c30e809d83960f6a04cc1691045024605c8540810703241a4407d892e014619f8421083e12542ae85c7013e041c03c80ad105e08041d683af076211cc1838309014e03740ed80df01c213a4296815302520e4c028854905360a242208037095501e604f833f020e01f4015837701a6071c0a9809100f2134c114854f0106))) (q (q (ReplayFast.packedGroup 6 0x36000804f000d002600080070022107400482e90e95002600080070022007405084750bbe058c21e86190df6185a003c01101761962002c02f0062001431840018036000433b80110912000400884750ef1000600d800d003a00440198475067e00042c986430c5a0e3400383f502b220bc009884f004e005a003c033000217dc08b8007073e0f9c061810d0356208a003c2cd000300040038569047e00340008007003a0cfc02a4007801a08fc018845b000b00140088489006611d400e839f08e60cfc026838d00421dd417b8009084203044458309065205e411140058066004400e838d004211d40028007001300cc008801d09121dd417b842100f1001e00e80110012030402382250a7d00160198011003a0e34244833f08ea1dd417b842100f2022c05680c103b6037c0ca853e800308fc22d8049001a007419f823f0002071402a4001847e00340248011003a008419f80af00d601540008005000e01b4039816908590126008800d006600741fa833f047e0564417803108b608b4009403f801602cc27984e3010a023401f80da801b006c024800d0b3a016c08b80cd0356036403f855a801b012402c800d0b41012602c801108fa0074058801f009610bc06580490bee1aa4106814b068e086c3b2404980221224019847d073e11cc0a18033003a004406580b1015e01ac3ba82f7083a1084024814b0436082401580a703510126024879880970164019801d0022003430b80cb0f120a0400e801100961892006c23f0066003422d404983560364024806702d5016602c816900b702bc035836a80b3016402d40558022122400e84750066126c3ba82f70432108428e84f900aa078202dc0af00220074035816903622044025c3470095016600e8011047e032c22d405586ee016a028c0b50b91013e3ba8010809b0044244803308ea0e7c239877505ee10840458055017a1f5c118811d094e0822025c75101320c92023c88b018205f41948320802711d4011819d019d00460088012807f02a410a401182860042016c075028600b2006c15907ea003201dc0b100ea050c04e400d818a003201ac00b00bd00b612a825d0166023a008c0750112013c12c8011022a017a014c5a3005e185a009c059012e003c04b8051003a00cc0098643019216e401d86770b26061c31680190052012c0ff802d029e05740aa803509ee1a24449805d105900a600c85b9007619dc2c982c303fe012c0a7815d02aa00a427b4013812e014400e803300260f9c01f80af00d605a4389403f803221e41d781fc8053224c0b7807b00520682009c0c9007e01f402381870b42169c210841f083a00640fe814f00260132023c03f00fa107403b8019019207f40a7804d00fa107403b809f003207f40a7801f0842107c0648187002619741a9805d0816035c0d080b70331004e04f80190e4e07f40aa815d03fe201c0c981db09ee00b4158850f11260874157804702fa024c009839a80fb21e42d08879010100fe051841d007e01de057806b0e2601f40d5841a807f0cec39a8421083e10740c38019093611b40fe8271029e0ec401f80c9009b035c03385c8807f0cec04f8019100e1f7c393803f043a088c03b82630099028e01b88790b41011e12280468103020430f4097815e01ac2c580eb019a01f420d4081803e0d4c0bd405180b20144007805280a3014c00e80510bee00cc2ce817f0bbe17842f28561010217a424d833b005a127c246848b043a087c210873504450206304854c80a3014c019803701721682016c0190059013e04b8080806718a40278111006618fa027c655015e01ac0a1887d0356033406d805100c6013a045c48906ee0152034c47b0ef9017e059808480b3017c29b405180a221f42aa81ab00ce036a019c0330be603442aa4033803207fc025858d0ce2016442c80a310aa00ca01fc019110210dc01f824880ab041c08f403b88f6190a01ac0350b7200bc316403587ce11dc1cf829300760cec33b859301aa01541f482830c86080c0bb8035063a18b4183827109ee07fa02ac0bb0d5217dc31688570096022c0a781f70b52019c0348822806b00643164027818e02fc33b820302ea015429686a9029a0a243a08688801f00bc0b9857901a2177c30b806b015e007401a800f02d203340d587ad004d0346033807f0192035c16a80cd00d6003a061c0670b5102ee00d85930cee18b400c83830c8502e600c86d0804b009441c409d81120962048c5f7002a190a047c091011e021203dc07b03cd0266195811b013902060408098801704d4005406380c6002a05bc0fd0015019e033800a816b02ec00540b38282002a058c13d001502be1b7800a815303e400540a189460c0204ec4a305fd004625b8010813312d4008409784720042048c2370021023e11a801081170e2c008408984660042040c44f002101f6224801080f702a40084075898a004202fc4bd0021016e083815280ab0814073404b803207f201ac0d500ea0642017c01b005e00d400c82e70b5209f402a402f806a072c01783e510ba053c1de402f90ba00643fb8019003a016c09587a50d02006400e809f00b604ac017804b03fe02bc01a814f013a1e9436781bf0696087c347818f059204641e8848b0822126201ac00b049a00d400580190256093c0ea83630aaa1b4c033808901ae) (ReplayFast.packedGroup 4 0x46002800d03ea005c00380190056035c00880d900c6060c03081a0802f007400b8353003e009a005c00d007a02cc005803509c613cc0524017804a005c019802f0086016a017c00d08ee00bc05580b500a2080412f854d02ae05440c586c50f0a00540e3806e805f00bc057806b0072010e00082c0807300343c8881106ca1e62019c00d0c2e16842ef81750066049401740338c2e01a43124025867e1af415f802e80270cec032400d804a001c006806b02d2004a000c083000100be0218000805705940004027908a0002012c039000100660b08000802f057c000401384f60002008c27d000100361dd800080130ef4000400783960002002c40700030044000800504ca099c32380bb00e2186a002c01b001a00cc0048001000a026c05c861710160042002c001000e10740048011003a028400281df003e004c3a580190b5e014c37580cb0ca20d1c00b82930049005e0198421083e10740088475003a192c072843d023a1f5c41e40138022000400380330842107c20e80090912007405084750bbe004c06486170ad20884209835f106e10f43c3845f0816187c19d8710800b00040038005001e004e00086188013004400080070eea0004004809b000e00cc36486170066108420f801108ea007411084130056025429940098012)) (q (ReplayFast.packedGroup 3 0x3c000c0010036014c001c005000e00ac0044001803a000401d8001005a0044108400183d2002c00c801701aa08fc22d801300d600340578017078a11f411f80030f3200042a6400b80320034108847d002e0f14332800b031a005434486430b7202442fb8023033a1104362885502ea01bc253871508450056108800b001a11f40c68031047e116c0a180170cca001c0068017078a11f401f82530436138c3628413086e1d1c04387750bd2110421f83cd008a1e1a005c00d002e08fc2b485df0c2e187c2d0801502ea008421e84410846050c00581030082094a00cc011000a08340fa800d000e00ac06c8183033d) (ReplayFast.packedGroup 1 0x37001a11dc000801b000a169c2ac85a110e6000c2ce83ef00ae00a4070800c800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463770 : (runProg 6 (evenMask 217) (s2463770,get4 s2463770 0) p2463770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h58 h60 h64 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2463770 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u120 Z2680 120),(R Z4003 u22 22)⟩,⟨(R u71 Z330 71),Z1765,(R u57 Z3012 57),Z4104⟩,⟨Z705,(R u120 Z2057 120),Z3430,Z705⟩,⟨(R (R Z964 u81 81) u91 91),Z2411,Z3919,(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1560,Z2770,(R Z4023 u90 90)⟩,⟨Z386,(R Z1844 u164 164),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4131⟩,⟨Z758,Z2201,Z3609,Z758⟩,⟨Z1019,(R u57 Z2493 57),(R Z3942 u90 90),Z1019⟩⟩,⟨⟨Z155,Z1608,Z2824,(R Z4045 u91 91)⟩,⟨Z496,(R u101 Z1899 101),Z3294,Z496⟩,⟨Z798,(R u60 Z2243 60),Z3701,Z798⟩,⟨(R u7 Z1139 7),(R (R Z2592 u113 113) u122 122),(R (R Z3962 u14 14) u90 90),(R u7 Z1139 7)⟩⟩,⟨⟨Z189,(R u37 (R u1 Z1666 1) 37),(R u120 Z2908 120),Z4081⟩,⟨(R (R Z570 u28 28) u140 140),(R u37 (R u7 Z1974 7) 37),Z3328,(R (R Z570 u28 28) u140 140)⟩,⟨(R Z889 u22 22),(R u110 (R u106 Z2361 106) 110),Z3899,(R Z889 u22 22)⟩,⟨Z1210,(R (R Z2644 u113 113) u123 123),(R Z3982 u91 91),Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2689,(R Z4007 u22 22)⟩,⟨(R u7 Z339 7),Z1791,(R u57 Z3106 57),Z4112⟩,⟨(R u7 Z716 7),(R u57 Z2083 57),Z3489,(R u7 Z716 7)⟩,⟨Z971,Z2420,Z3925,Z971⟩⟩,⟨⟨(R u65 Z71 65),(R Z1574 u29 29),(R u120 Z2783 120),(R Z4028 u90 90)⟩,⟨(R (R Z410 u25 25) u137 137),Z1868,(R (R Z3232 u64 64) u191 191),Z4145⟩,⟨Z776,(R (R Z2219 u105 105) u123 123),Z3633,Z776⟩,⟨(R u93 Z1051 93),Z2541,Z3947,(R u93 Z1051 93)⟩⟩,⟨⟨Z160,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2834 120),Z4066⟩,⟨Z509,(R u37 Z1908 37),(R u120 Z3304 120),Z509⟩,⟨Z806,Z2254,Z3816,Z806⟩,⟨(R u71 Z1161 71),Z2606,(R Z3967 u14 14),(R u71 Z1161 71)⟩⟩,⟨⟨Z293,(R u101 (R u65 Z1692 65) 101),(R u57 Z2919 57),Z4087⟩,⟨Z594,(R u101 (R u71 Z2000 71) 101),Z3359,Z594⟩,⟨Z909,(R u110 (R u106 Z2368 106) 110),(R Z3903 u90 90),Z909⟩,⟨Z1219,Z2650,Z3987,Z1219⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R Z1444 u90 90) u91 91) u124 124),(R u37 Z2703 37),(R Z4012 u22 22)⟩,⟨(R u7 Z343 7),Z1817,(R u57 Z3117 57),Z4118⟩,⟨(R Z728 u143 143),Z2170,Z3505,(R Z728 u143 143)⟩,⟨(R (R Z992 u28 28) u148 148),Z2435,Z3930,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u93 Z1582 93),(R u120 Z2791 120),(R Z4035 u91 91)⟩,⟨(R (R Z462 u14 14) u42 42),(R u37 Z1880 37),(R (R Z3236 u64 64) u191 191),Z4152⟩,⟨(R Z782 u14 14),Z2228,Z3651,(R Z782 u14 14)⟩,⟨Z1103,Z2560,Z3952,Z1103⟩⟩,⟨⟨Z164,Z1651,Z2843,Z4071⟩,⟨(R (R Z540 u73 73) u91 91),(R u110 (R u101 Z1936 101) 110),Z3317,(R (R Z540 u73 73) u91 91)⟩,⟨Z866,(R u106 Z2262 106),Z3825,Z866⟩,⟨(R u71 Z1175 71),(R Z2616 u179 179),(R Z3972 u14 14),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z311 7),Z1728,(R u57 Z2926 57),Z4091⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z2029,Z3386,(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨Z919,(R u110 (R u106 Z2374 106) 110),Z3909,Z919⟩,⟨(R u120 Z1223 120),Z2657,Z3992,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u101 Z2742 101),(R Z4019 u90 90)⟩,⟨(R u71 Z367 71),Z1825,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4123⟩,⟨(R u71 Z746 71),(R Z2191 u171 171),Z3551,(R u71 Z746 71)⟩,⟨Z1004,(R (R Z2460 u64 64) u176 176),Z3938,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u93 Z1594 93),(R u120 Z2795 120),(R Z4040 u91 91)⟩,⟨(R u106 Z481 106),(R u101 Z1891 101),(R Z3262 u123 123),Z4161⟩,⟨Z794,(R u60 Z2233 60),Z3668,Z794⟩,⟨(R Z1127 u94 94),(R (R Z2567 u58 58) u178 178),Z3958,(R Z1127 u94 94)⟩⟩,⟨⟨Z185,(R Z1656 u94 94),(R u120 Z2897 120),Z4077⟩,⟨Z548,Z1958,Z3323,Z548⟩,⟨Z879,(R u110 (R u101 Z2304 101) 110),Z3895,Z879⟩,⟨Z1199,Z2639,(R Z3978 u14 14),Z1199⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u106 Z1753 106),(R u60 (R u57 Z3002 57) 60),Z4100⟩,⟨Z680,(R u120 Z2053 120),Z3413,Z680⟩,⟨Z935,Z2388,Z3914,Z935⟩,⟨(R u120 Z1228 120),(R u120 Z2674 120),Z3998,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1358,Z2683,(R Z4004 u22 22)⟩,⟨(R u71 Z332 71),Z1773,(R u57 Z3013 57),Z4106⟩,⟨(R u7 Z710 7),Z2059,Z3443,(R u7 Z710 7)⟩,⟨(R (R Z967 u81 81) u91 91),Z2414,Z3920,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z67 65),Z1562,(R (R Z2776 u22 22) u56 56),(R Z4024 u90 90)⟩,⟨(R u1 Z389 1),Z1851,Z3211,Z4140⟩,⟨Z765,Z2214,Z3610,Z765⟩,⟨Z1021,(R u57 Z2497 57),(R Z3943 u91 91),Z1021⟩⟩,⟨⟨Z157,Z1609,(R Z2829 u56 56),(R Z4048 u91 91)⟩,⟨Z499,(R u101 Z1901 101),(R u120 Z3298 120),Z499⟩,⟨Z801,(R u106 Z2250 106),Z3703,Z801⟩,⟨(R u7 Z1146 7),(R Z2593 u122 122),(R (R Z3963 u14 14) u91 91),(R u7 Z1146 7)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1672 1) 37),(R u120 Z2909 120),Z4082⟩,⟨(R (R Z571 u28 28) u140 140),(R u101 (R u71 Z1988 71) 101),Z3351,(R (R Z571 u28 28) u140 140)⟩,⟨Z902,(R u110 (R u106 Z2362 106) 110),Z3900,Z902⟩,⟨(R u120 Z1212 120),(R (R Z2646 u113 113) u123 123),Z3984,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1365 u25 25) u28 28) u155 155),(R u120 Z2692 120),(R Z4009 u22 22)⟩,⟨(R u7 Z340 7),Z1799,(R u57 Z3110 57),Z4113⟩,⟨(R u7 Z722 7),(R Z2086 u42 42),Z3495,(R u7 Z722 7)⟩,⟨Z973,Z2427,Z3926,Z973⟩⟩,⟨⟨Z87,(R Z1577 u29 29),Z2786,(R Z4029 u90 90)⟩,⟨Z440,Z1869,(R (R Z3233 u64 64) u191 191),Z4147⟩,⟨Z777,(R (R Z2220 u105 105) u123 123),Z3641,Z777⟩,⟨(R u93 Z1058 93),Z2547,Z3948,(R u93 Z1058 93)⟩⟩,⟨⟨Z161,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2836 120),Z4067⟩,⟨Z512,(R u37 Z1911 37),(R u120 Z3305 120),Z512⟩,⟨(R u1 Z814 1),Z2256,Z3820,(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),Z2607,(R Z3968 u14 14),(R u71 Z1163 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1698 65) 101),(R u57 Z2920 57),Z4088⟩,⟨Z595,Z2011,Z3382,Z595⟩,⟨(R (R Z914 u81 81) u90 90),(R u110 Z2371 110),(R Z3904 u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z1220,Z2651,Z3988,Z1220⟩⟩⟩,⟨⟨⟨Z35,(R u93 (R u89 Z1490 89) 93),(R u37 Z2712 37),(R Z4015 u22 22)⟩,⟨(R u7 Z344 7),Z1818,Z3158,Z4119⟩,⟨(R u71 Z739 71),Z2183,Z3519,(R u71 Z739 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2444,Z3935,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u93 Z1583 93),(R u120 Z2792 120),(R Z4036 u91 91)⟩,⟨(R (R Z465 u14 14) u42 42),(R u37 Z1882 37),(R (R Z3258 u123 123) u125 125),Z4156⟩,⟨Z785,(R u60 Z2229 60),Z3663,Z785⟩,⟨(R Z1123 u94 94),(R (R Z2562 u58 58) u178 178),Z3953,(R Z1123 u94 94)⟩⟩,⟨⟨Z179,(R Z1653 u94 94),Z2850,Z4072⟩,⟨(R (R Z545 u73 73) u91 91),(R u101 Z1938 101),Z3319,(R (R Z545 u73 73) u91 91)⟩,⟨Z868,(R u106 Z2264 106),Z3854,Z868⟩,⟨Z1177,(R Z2618 u179 179),(R Z3973 u14 14),Z1177⟩⟩,⟨⟨(R u7 Z312 7),(R Z1734 u42 42),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4092⟩,⟨(R u93 Z628 93),(R Z2034 u56 56),Z3388,(R u93 Z628 93)⟩,⟨Z922,Z2382,Z3910,Z922⟩,⟨(R u120 Z1224 120),(R u60 Z2661 60),Z3993,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1553,(R (R Z2748 u113 113) u125 125),(R Z4020 u90 90)⟩,⟨(R u71 Z368 71),(R Z1839 u164 164),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4128⟩,⟨(R u71 Z749 71),(R Z2193 u171 171),Z3599,(R u71 Z749 71)⟩,⟨Z1011,(R (R (R Z2461 u46 46) u64 64) u176 176),(R Z3939 u14 14),Z1011⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u93 Z1595 93),Z2798,(R Z4042 u91 91)⟩,⟨(R u106 Z484 106),(R u101 Z1892 101),(R (R Z3263 u123 123) u125 125),Z4167⟩,⟨Z795,(R u60 Z2240 60),Z3670,Z795⟩,⟨(R Z1128 u94 94),(R (R Z2588 u113 113) u122 122),Z3959,(R Z1128 u94 94)⟩⟩,⟨⟨Z186,Z1657,(R u120 Z2904 120),Z4078⟩,⟨Z551,(R u37 (R u7 Z1962 7) 37),Z3324,Z551⟩,⟨Z880,(R u110 (R u101 Z2311 101) 110),Z3896,Z880⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z2641 u113 113) u123 123),(R Z3979 u14 14),(R (R Z1205 u22 22) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R u106 Z1755 106),(R u60 (R u57 Z3003 57) 60),Z4101⟩,⟨(R u110 Z682 110),(R u120 Z2054 120),Z3415,(R u110 Z682 110)⟩,⟨Z938,Z2389,Z3916,Z938⟩,⟨Z1305,Z2676,(R (R Z3999 u22 22) u90 90),Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1362 u25 25) u28 28) u155 155),(R u120 Z2685 120),(R Z4005 u22 22)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1787,(R u57 Z3014 57),Z4107⟩,⟨(R u7 Z713 7),(R u57 Z2076 57),Z3469,(R u7 Z713 7)⟩,⟨(R (R Z969 u81 81) u91 91),Z2415,Z3923,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1571,(R u120 Z2780 120),(R Z4026 u90 90)⟩,⟨(R u1 Z396 1),Z1865,Z3226,Z4141⟩,⟨Z768,(R (R Z2217 u105 105) u123 123),Z3613,Z768⟩,⟨Z1022,(R u57 Z2499 57),Z3945,Z1022⟩⟩,⟨⟨Z158,Z1614,(R Z2830 u56 56),(R Z4049 u91 91)⟩,⟨Z500,(R u101 (R Z1904 u69 69) 101),(R u120 Z3299 120),Z500⟩,⟨Z803,(R u106 Z2251 106),Z3754,Z803⟩,⟨(R u7 Z1148 7),Z2594,(R Z3965 u14 14),(R u7 Z1148 7)⟩⟩,⟨⟨Z289,(R u37 (R u1 Z1677 1) 37),(R u120 Z2910 120),Z4083⟩,⟨(R (R Z572 u28 28) u140 140),(R u101 (R u71 Z1997 71) 101),Z3352,(R (R Z572 u28 28) u140 140)⟩,⟨Z903,(R u110 (R u106 Z2366 106) 110),(R Z3901 u22 22),Z903⟩,⟨(R u120 Z1215 120),Z2647,Z3985,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1437,(R Z2697 u124 124),(R Z4010 u22 22)⟩,⟨(R u7 Z341 7),Z1813,(R u57 Z3111 57),Z4116⟩,⟨(R u7 Z723 7),(R u110 (R u106 Z2154 106) 110),Z3500,(R u7 Z723 7)⟩,⟨Z976,Z2430,Z3927,Z976⟩⟩,⟨⟨Z88,(R Z1579 u29 29),Z2788,(R Z4032 u90 90)⟩,⟨Z443,(R u37 Z1873 37),(R (R Z3234 u64 64) u191 191),Z4148⟩,⟨Z778,(R (R Z2222 u105 105) u123 123),Z3644,Z778⟩,⟨(R u93 Z1064 93),Z2548,Z3949,(R u93 Z1064 93)⟩⟩,⟨⟨Z162,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2837 120),Z4068⟩,⟨Z515,(R u101 Z1932 101),(R u120 Z3310 120),Z515⟩,⟨(R (R Z833 u25 25) u145 145),Z2258,Z3823,(R (R Z833 u25 25) u145 145)⟩,⟨(R u71 Z1167 71),Z2613,(R Z3969 u14 14),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z303 7),Z1712,(R u57 Z2923 57),Z4089⟩,⟨Z596,Z2022,Z3384,Z596⟩,⟨(R (R Z915 u81 81) u90 90),(R u110 (R u106 Z2372 106) 110),(R Z3905 u91 91),(R (R Z915 u81 81) u90 90)⟩,⟨(R u120 Z1221 120),(R u60 Z2655 60),Z3989,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u101 Z2729 101),(R Z4016 u22 22)⟩,⟨(R u71 Z363 71),Z1819,Z3167,Z4120⟩,⟨(R u71 Z740 71),Z2185,Z3545,(R u71 Z740 71)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3936,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1588,(R u120 Z2793 120),(R Z4037 u91 91)⟩,⟨Z477,(R u37 (R Z1888 u5 5) 37),(R (R Z3259 u123 123) u125 125),Z4157⟩,⟨Z787,Z2230,Z3665,Z787⟩,⟨(R Z1124 u94 94),(R (R Z2563 u58 58) u178 178),Z3954,(R Z1124 u94 94)⟩⟩,⟨⟨Z181,(R Z1654 u94 94),(R u120 Z2886 120),Z4073⟩,⟨Z546,(R u110 (R u101 Z1939 101) 110),Z3321,Z546⟩,⟨Z873,Z2267,Z3866,Z873⟩,⟨Z1182,(R Z2619 u179 179),(R Z3974 u14 14),Z1182⟩⟩,⟨⟨(R u7 Z315 7),(R Z1737 u42 42),(R u60 (R u57 Z3000 57) 60),Z4094⟩,⟨(R u93 Z635 93),(R Z2035 u56 56),Z3390,(R u93 Z635 93)⟩,⟨Z926,Z2383,Z3912,Z926⟩,⟨(R u120 Z1226 120),(R u60 Z2662 60),Z3994,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1558,Z2753,(R Z4021 u90 90)⟩,⟨(R u71 Z369 71),(R Z1842 u164 164),(R (R (R Z3183 u46 46) u58 58) u190 190),Z4129⟩,⟨(R u71 Z751 71),(R Z2194 u171 171),Z3602,(R u71 Z751 71)⟩,⟨Z1017,Z2486,Z3940,Z1017⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1604 u91 91),Z2806,(R Z4043 u91 91)⟩,⟨(R (R Z487 u73 73) u90 90),(R u101 Z1895 101),(R u120 Z3292 120),(R (R Z487 u73 73) u90 90)⟩,⟨Z796,Z2241,Z3689,Z796⟩,⟨(R u7 Z1135 7),(R (R Z2589 u113 113) u122 122),(R Z3960 u14 14),(R u7 Z1135 7)⟩⟩,⟨⟨Z187,(R Z1658 u94 94),(R u120 Z2906 120),Z4079⟩,⟨Z557,(R u37 (R u7 Z1971 7) 37),Z3325,Z557⟩,⟨Z884,(R u101 Z2317 101),(R Z3897 u14 14),Z884⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R Z2642 u113 113) u123 123),(R Z3980 u22 22),(R (R Z1206 u22 22) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u106 Z1758 106),(R u57 Z3010 57),Z4102⟩,⟨(R u110 Z693 110),Z2055,Z3420,(R u110 Z693 110)⟩,⟨Z940,Z2392,Z3917,Z940⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2677,(R (R Z4000 u22 22) u91 91),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1363 u25 25) u28 28) u155 155),(R u120 Z2686 120),(R Z4006 u22 22)⟩,⟨Z334,Z1788,(R u57 Z3015 57),Z4109⟩,⟨(R u7 Z714 7),(R u57 Z2080 57),Z3488,(R u7 Z714 7)⟩,⟨Z970,Z2418,Z3924,Z970⟩⟩,⟨⟨(R u65 Z69 65),Z1572,(R u120 Z2781 120),(R Z4027 u90 90)⟩,⟨(R u1 Z402 1),Z1866,Z3231,Z4142⟩,⟨Z775,(R Z2218 u105 105),Z3632,Z775⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R u57 Z2503 57),Z3946,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩,⟨⟨Z159,Z1620,(R u120 Z2833 120),Z4065⟩,⟨Z503,(R u37 Z1906 37),Z3300,Z503⟩,⟨Z804,(R u106 Z2253 106),Z3756,Z804⟩,⟨(R u7 Z1149 7),Z2600,(R Z3966 u14 14),(R u7 Z1149 7)⟩⟩,⟨⟨Z290,(R u37 (R u1 Z1678 1) 37),(R u120 Z2911 120),Z4084⟩,⟨Z593,(R u101 (R u71 Z1999 71) 101),Z3353,Z593⟩,⟨Z906,(R u110 (R u106 Z2367 106) 110),(R Z3902 u22 22),Z906⟩,⟨(R u120 Z1217 120),(R u60 Z2649 60),Z3986,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1442 u90 90) u91 91) u124 124),Z2700,(R Z4011 u22 22)⟩,⟨(R u7 Z342 7),Z1814,(R u57 Z3116 57),Z4117⟩,⟨(R u7 Z725 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3501,(R u7 Z725 7)⟩,⟨Z982,Z2432,Z3928,Z982⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1581 93),(R u120 Z2790 120),(R Z4033 u90 90)⟩,⟨Z454,(R u37 Z1879 37),(R (R Z3235 u64 64) u191 191),Z4151⟩,⟨(R Z779 u14 14),Z2223,Z3645,(R Z779 u14 14)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2554,Z3950,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z163,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2841 120),Z4069⟩,⟨Z526,(R u101 Z1934 101),(R Z3313 u124 124),Z526⟩,⟨Z864,(R u106 Z2260 106),Z3824,Z864⟩,⟨(R u71 Z1174 71),(R Z2615 u179 179),(R Z3970 u14 14),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1724,(R u57 Z2924 57),Z4090⟩,⟨Z598,Z2026,Z3385,Z598⟩,⟨Z917,(R u110 (R u106 Z2373 106) 110),(R Z3906 u91 91),Z917⟩,⟨Z1222,(R u60 Z2656 60),Z3991,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1513,(R u101 Z2736 101),(R (R Z4017 u90 90) u91 91)⟩,⟨(R u71 Z365 71),Z1822,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4121⟩,⟨(R u71 Z742 71),Z2188,Z3550,(R u71 Z742 71)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3937,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1589,(R u120 Z2794 120),(R Z4039 u91 91)⟩,⟨(R u106 Z479 106),(R u101 Z1889 101),(R (R Z3260 u123 123) u125 125),Z4160⟩,⟨Z790,(R u60 Z2231 60),Z3666,Z790⟩,⟨(R Z1126 u94 94),(R (R Z2565 u58 58) u178 178),Z3955,(R Z1126 u94 94)⟩⟩,⟨⟨Z184,(R Z1655 u94 94),(R u120 Z2896 120),Z4074⟩,⟨Z547,(R u110 (R u101 Z1940 101) 110),Z3322,Z547⟩,⟨Z878,(R Z2274 u124 124),Z3868,Z878⟩,⟨Z1187,(R Z2620 u179 179),(R Z3975 u14 14),Z1187⟩⟩,⟨⟨(R u7 Z316 7),(R u106 Z1752 106),(R u60 (R u57 Z3001 57) 60),Z4099⟩,⟨(R (R Z647 u69 69) u73 73),(R u120 Z2049 120),Z3412,(R (R Z647 u69 69) u73 73)⟩,⟨Z932,Z2385,Z3913,Z932⟩,⟨(R u120 Z1227 120),(R u60 Z2667 60),Z3997,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1559,Z2758,(R Z4022 u90 90)⟩,⟨(R u71 Z370 71),(R Z1843 u164 164),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4130⟩,⟨Z754,(R Z2195 u171 171),Z3608,Z754⟩,⟨Z1018,(R u57 Z2490 57),(R Z3941 u22 22),Z1018⟩⟩,⟨⟨Z141,Z1606,Z2817,(R Z4044 u91 91)⟩,⟨Z493,(R u101 Z1896 101),Z3293,Z493⟩,⟨Z797,(R u60 Z2242 60),Z3696,Z797⟩,⟨(R u7 Z1137 7),(R (R Z2591 u113 113) u122 122),(R (R Z3961 u14 14) u22 22),(R u7 Z1137 7)⟩⟩,⟨⟨Z188,Z1659,(R u120 Z2907 120),Z4080⟩,⟨(R (R Z569 u28 28) u140 140),(R u37 (R u7 Z1973 7) 37),Z3327,(R (R Z569 u28 28) u140 140)⟩,⟨(R Z887 u22 22),(R u110 (R u106 Z2356 106) 110),(R Z3898 u14 14),(R Z887 u22 22)⟩,⟨Z1209,(R Z2643 u113 113),(R Z3981 u90 90),Z1209⟩⟩,⟨⟨(R u71 Z327 71),Z1761,(R u57 Z3011 57),Z4103⟩,⟨(R Z699 u94 94),(R u120 Z2056 120),Z3427,(R Z699 u94 94)⟩,⟨Z950,Z2408,Z3918,Z950⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u120 Z2679 120),(R Z4002 u22 22),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463770 ok2463770)
