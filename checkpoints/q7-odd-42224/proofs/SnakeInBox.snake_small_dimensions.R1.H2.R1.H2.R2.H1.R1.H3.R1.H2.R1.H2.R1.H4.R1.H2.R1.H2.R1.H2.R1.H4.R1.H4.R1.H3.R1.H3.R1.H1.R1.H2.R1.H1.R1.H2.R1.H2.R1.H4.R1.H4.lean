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
private def s2470677 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 647235) (lf 548869) (lf 548869)) (lf 88858040197222780681601030) (lf 7315497029) (lf 1153052362330144944)) (node (lf 112711552868493) (lf 16040583343) (lf 9076798002144061571222) (lf 140754468946156)) (node (lf 84023517546408279781031942) (lf 101717107875993) (lf 53332622901328) (lf 3342661)) (node (lf 14966579351) (lf 680003) (lf 128108608659657) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 13893173320) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 1712335) (lf 2023651)) (node (lf 1695903) (lf 12953460909) (lf 14564384969) (lf 9445881518900173848766)) (node (lf 48930482233367) (lf 35738356211759) (lf 15504023779) (lf 3342687)) (node (lf 53330676293657) (lf 125907571875973) (lf 16040960235) (lf 13087604776))) (node (node (node (lf 319495) (lf 16913129596) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 14027399313) (lf 8523800663)) (node (lf 11879587985) (lf 1466515) (lf 14967070931) (lf 3227907)) (node (lf 7969822190145161576596) (lf 140200686117047) (lf 1044961022799544484) (lf 11275395112)) (node (lf 15235063971) (lf 3837319124235667931144) (lf 139104127639725) (lf 1695916))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907596) (lf 1728661) (lf 8523833435)) (node (lf 204821) (lf 135802505339063) (lf 69825498701855) (lf 3277079)) (node (lf 6375612447) (lf 35738289143856) (lf 9076870068535266394278) (lf 1695879)) (node (lf 125905692565667) (lf 745551) (lf 13503584176538449985582) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 15906513101) (lf 1153051262549885104)) (node (lf 253969) (lf 1369121227842846736) (lf 1777753) (lf 572024230805094494)) (node (lf 100615985504407) (lf 105565532782744) (lf 53332220182560) (lf 3162443)) (node (lf 6509830175) (lf 1728707) (lf 128108608430249) (lf 10201194520))) (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 1712209) (lf 2056403)) (node (lf 2214731785) (lf 11879653521) (lf 15101272265) (lf 141304359002305)) (node (lf 396334361072549896) (lf 69823350956063) (lf 15504007331) (lf 3309933)) (node (lf 123708011454623) (lf 1630279) (lf 15772442795) (lf 117659019165736))) (node (node (node (lf 1368199) (lf 125358687682646) (lf 1368199) (lf 1368199)) (lf 11745468587) (lf 6107619411) (lf 7986667575)) (node (lf 1204243) (lf 3355738132) (lf 16980386011) (lf 3350935)) (node (lf 1270064574955216914) (lf 12819292319) (lf 61029808365639) (lf 12214919222)) (node (lf 15235113123) (lf 110514274869385) (lf 16980484301) (lf 15436447846))) (node (node (lf 110511187370117) (lf 4228259887) (lf 1761367) (lf 2072827)) (node (lf 10268876933) (lf 100617327796375) (lf 105785658223678075989245982) (lf 3178789)) (node (lf 4228112407) (lf 141300197744801) (lf 9076870067985174806694) (lf 15033491552)) (node (lf 125905692565637) (lf 1794253) (lf 17114718383) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 1941709) (lf 1007715)) (node (lf 9961593105864873607174) (lf 11879702701) (lf 5973401673) (lf 572022031244836926)) (node (lf 118209782145171) (lf 137451705548954) (lf 17248821457) (lf 3342667)) (node (lf 2214797329) (lf 55530236715013) (lf 15638012073) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 14362992726) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 12396576851988690042896) (lf 1728691)) (node (lf 5436088337) (lf 417827) (lf 1008925627905540248) (lf 17249050849)) (node (lf 88520954929289) (lf 11732696719620923834398) (lf 59930430971941) (lf 3309935)) (node (lf 123708011454609) (lf 127008023060679) (lf 68726792429645) (lf 138549740404776))) (node (node (node (lf 40133852209157) (lf 125359358771296) (lf 40133852209157) (lf 40133852209157)) (lf 11745452195) (lf 1761491) (lf 16577781975)) (node (lf 12013707411) (lf 30239992635415) (lf 16980385997) (lf 3178765)) (node (lf 14698111123) (lf 140200551833775) (lf 4353927054535982596134) (lf 1597447)) (node (lf 55528088969251) (lf 7969930299079227113608) (lf 139104127590573) (lf 12214362166))) (node (node (lf 110512261177481) (lf 7449600047) (lf 4353854988144777773126) (lf 2056427)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 123710025162911) (lf 3244337)) (node (lf 10805829787) (lf 1153027620231119024) (lf 57731273498665) (lf 15436144742)) (node (lf 1368103) (lf 1794243) (lf 9372022478413690945710) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 16913031292) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 663631) (lf 811059)) (node (lf 1695889) (lf 106114751766697) (lf 53332287234073) (lf 9445881521099734106334)) (node (lf 7896026205551422750854) (lf 8389140541) (lf 7181475939) (lf 3342675)) (node (lf 6509830161) (lf 125907840344261) (lf 7315742819) (lf 11544100904))) (node (node (node (lf 7231862348606289805445) (lf 15302516836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121808009) (lf 15101206733) (lf 974951)) (node (lf 14026940557) (lf 1499315) (lf 1827035) (lf 1157564759124213952)) (node (lf 119307280490633) (lf 12953575583) (lf 128108474425541) (lf 3219847)) (node (lf 6644080675) (lf 1646665) (lf 16980484331) (lf 1409091))) (node (node (node (lf 40134926016521) (lf 126459138850916) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577771) (lf 14430134419) (lf 8523849851)) (node (lf 1220629) (lf 531458844581576726) (lf 53332690034775) (lf 3260687)) (node (lf 32987496529932) (lf 35738356260913) (lf 135805726957799) (lf 13422878792)) (node (lf 6778298373) (lf 8560262142083443753096) (lf 1957999) (lf 13893025846))) (node (node (lf 7379454313395251101828) (lf 11745452199) (lf 122610110881991) (lf 68727664902204)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 8265145767599913156766) (lf 3277119)) (node (lf 10671579287) (lf 1153027619828400288) (lf 7047258185) (lf 17046757502)) (node (lf 56628003282983) (lf 1679437) (lf 17248936145) (lf 138551351017536))))) (node (node (node (node (node (lf 548899) (lf 1695811) (lf 548899) (lf 548899)) (lf 88859811084653856798556166) (lf 7315496973) (lf 1071986469257216176)) (node (lf 112159850864772) (lf 1450033) (lf 9076770979996205891734) (lf 2089087)) (node (lf 87421443301523) (lf 106115288604825) (lf 53332622901280) (lf 3211591)) (node (lf 14966841503) (lf 811075) (lf 128108608659625) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 117661166649416) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 1695943) (lf 2023635)) (node (lf 1695919) (lf 11879686289) (lf 14564384921) (lf 9408965512754617893054)) (node (lf 144128933447761928) (lf 35738356211743) (lf 15772459235) (lf 3178861)) (node (lf 53330676293649) (lf 15369609413) (lf 15906726059) (lf 109962437656616))) (node (node (node (lf 581639) (lf 17046683727) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 15101206673) (lf 8523800631)) (node (lf 14027071633) (lf 4093943829) (lf 16846151899) (lf 3252619)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 1062975421309026468) (lf 1409031)) (node (lf 11476983971) (lf 3837319128084159971336) (lf 16980484325) (lf 14362706006))) (node (node (node (lf 92918464454789) (lf 139654889193596) (lf 92918464454789) (lf 92918464454789)) (lf 1062944631225090188) (lf 14161584277) (lf 17114833147)) (node (lf 1677893637) (lf 135802102669463) (lf 69825364451415) (lf 3326231)) (node (lf 2080595991) (lf 35738289143840) (lf 8781695141208057757862) (lf 14362001415)) (node (lf 95119098552453) (lf 876623) (lf 16040943847) (lf 138550679928886)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 14027432077) (lf 1007735)) (node (lf 647185) (lf 1369129474381430800) (lf 53332287348809) (lf 572024230805094462)) (node (lf 118208171548823) (lf 104465551409306) (lf 15101321425) (lf 3195211)) (node (lf 35736342749209) (lf 1859779) (lf 15638241481) (lf 13892780056))) (node (node (node (lf 11074084997) (lf 138551887888456) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 53331750395977) (lf 2056371)) (node (lf 3288473609) (lf 12953460881) (lf 15101272217) (lf 17249067233)) (node (lf 396334361072533512) (lf 69823216672815) (lf 15772442787) (lf 3211631)) (node (lf 106113677861009) (lf 56630687899719) (lf 9224444023324234498218) (lf 123156577386536))) (node (node (node (lf 1630343) (lf 126458199326806) (lf 1630343) (lf 1630343)) (lf 11611234467) (lf 5839151123) (lf 17114783975)) (node (lf 1543675923) (lf 4026826772) (lf 2072795) (lf 3178761)) (node (lf 10671579283) (lf 17114325175) (lf 61029808365607) (lf 12885426183)) (node (lf 8338730055520019054755) (lf 128106595147913) (lf 16980484269) (lf 16912842876))) (node (node (lf 110512261111941) (lf 7449485359) (lf 52232641470487) (lf 17114816747)) (node (lf 83572884127876) (lf 105015642742935) (lf 123710025195735) (lf 3211559)) (node (lf 6375596055) (lf 106115288670369) (lf 1908841) (lf 15301640199)) (node (lf 774711505958748292) (lf 1925325) (lf 140203773485287) (lf 109964048269376)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 1679501) (lf 1007699)) (node (lf 1187975) (lf 106114751783081) (lf 48934106505241) (lf 141304358985951)) (node (lf 118209782210711) (lf 137450900242586) (lf 9445746397715736690848) (lf 3178833)) (node (lf 4362346521) (lf 11953832472922519257092) (lf 1049465172316979368) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 15033172047) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 12396644407632502292496) (lf 1126035161941164210)) (node (lf 5436219409) (lf 417811) (lf 1794139) (lf 17249050817)) (node (lf 119307817394327) (lf 11732696719070564040734) (lf 486445941139456068) (lf 3342703)) (node (lf 1008894837821472912) (lf 7896134315035445444742) (lf 1639370194860933196) (lf 139649252048936))) (node (node (node (lf 40134925950981) (lf 126458870415456) (lf 40134925950981) (lf 40134925950981)) (lf 15772016811) (lf 1794259) (lf 16577781943)) (node (lf 10403111059) (lf 34638307581975) (lf 2072781) (lf 3162383)) (node (lf 119857371898002) (lf 140200551833759) (lf 4353900032388126785574) (lf 1105987)) (node (lf 6778298403) (lf 8560226109437932765320) (lf 130307497500845) (lf 13087719478))) (node (node (lf 110512261243017) (lf 11879702695) (lf 4353854988144777773078) (lf 2056411)) (node (lf 30238650343447) (lf 9076653869361651925158) (lf 140202833862815) (lf 3309873)) (node (lf 10805829783) (lf 1153027620231119008) (lf 7047274569) (lf 16912449543)) (node (lf 30239321546787) (lf 1925315) (lf 17248936173) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 647239) (lf 679987)) (node (lf 1302663) (lf 97318390276241) (lf 6510288921) (lf 9445881521099734106302)) (node (lf 1253401) (lf 8389140541) (lf 6778806307) (lf 3244383)) (node (lf 6510092321) (lf 112713432342661) (lf 8255283307) (lf 100066832859176))) (node (node (node (lf 1105927) (lf 15435874383) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 14027432081) (lf 974935)) (node (lf 10805715081) (lf 12282388643) (lf 1794259) (lf 3162371)) (node (lf 119309428007049) (lf 17114341567) (lf 130307497435301) (lf 10200743943)) (node (lf 11208532131) (lf 40136939708425) (lf 15906726061) (lf 1597612))) (node (node (node (lf 40134926082057) (lf 138553766936676) (lf 40134926082057) (lf 40134926082057)) (lf 792728653582860428) (lf 14698569875) (lf 8389615723)) (node (lf 1677893651) (lf 531454995955236886) (lf 69825498701915) (lf 3293455)) (node (lf 1302559) (lf 35738356260897) (lf 127008828350631) (lf 647175)) (node (lf 10773348921001831055364) (lf 647245) (lf 69826438324327) (lf 117659958689846))) (node (node (lf 1155085) (lf 16040452267) (lf 122609976533143) (lf 8389607484)) (node (lf 47832447049751) (lf 9076653868811560468630) (lf 9371954918371161129118) (lf 3350935)) (node (lf 12819095707) (lf 1597507) (lf 7047258153) (lf 92369177608216)) (node (lf 56628540153895) (lf 5436448837) (lf 17248919785) (lf 139650862661696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597519) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 14027432133) (lf 1153052362329948336)) (node (lf 112161729912964) (lf 35737416622121) (lf 9076798002144061472918) (lf 69827243663423)) (node (lf 100615582834835) (lf 105565532897448) (lf 53332622835744) (lf 3227975)) (node (lf 1318945) (lf 1614019) (lf 15638257865) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 1827023) (lf 2023603)) (node (lf 927837191354318982) (lf 106114751733905) (lf 123709622509721) (lf 17249067261)) (node (lf 396334361072549908) (lf 69823350956087) (lf 15369789603) (lf 3195245)) (node (lf 106113677910169) (lf 15369543813) (lf 16846282987) (lf 11274936360))) (node (node (node (lf 1122439) (lf 17047347326) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 7986798679)) (node (lf 14027202705) (lf 4026941476) (lf 14967070875) (lf 3260675)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 1062977070777794724) (lf 1409159)) (node (lf 12013854883) (lf 3837319128084159954952) (lf 15906676941) (lf 15033794656))) (node (node (lf 110510650499205) (lf 1062946280693858444) (lf 1777861) (lf 16980599019)) (node (lf 172037) (lf 105015642841255) (lf 69825364418591) (lf 3244315)) (node (lf 4228112411) (lf 35738154827808) (lf 9076843046387410583718) (lf 14362402902)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 17114718443) (lf 139650191573046)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1679557) (lf 974947)) (node (lf 647199) (lf 97318524526761) (lf 6510288983) (lf 572024230804963390)) (node (lf 118209782161559) (lf 137451705614506) (lf 15101321377) (lf 3244363)) (node (lf 53328528793625) (lf 1613893) (lf 15638241449) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 53331750395921) (lf 1859795)) (node (lf 5435957257) (lf 1466419) (lf 14564270233) (lf 17249067201)) (node (lf 84122774184073) (lf 69823216672799) (lf 8634112179769926238370) (lf 3244399)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 1941613) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 6107586579) (lf 17114783959)) (node (lf 10134659219) (lf 1499191) (lf 1843405) (lf 3227913)) (node (lf 120407194820755) (lf 17114325167) (lf 61029808136231) (lf 12886007872)) (node (lf 1351717) (lf 128106595131529) (lf 15906480301) (lf 17047060606))) (node (node (lf 92919001391241) (lf 4228243495) (lf 47834326425623) (lf 17114816731)) (node (lf 1237015) (lf 135802505322647) (lf 140202833862875) (lf 3309863)) (node (lf 6375858207) (lf 141300197695649) (lf 7047274597) (lf 15301927012)) (node (lf 1026913085091496068) (lf 1794255) (lf 140203773485231) (lf 12885549120)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 15906480269) (lf 1007667)) (node (lf 1302673) (lf 11879702697) (lf 5973401625) (lf 140204578693311)) (node (lf 6715326495144419672198) (lf 1126004372394033306) (lf 1859683) (lf 3211601)) (node (lf 6509830169) (lf 11953940561512599404548) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 15034081376) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 14027432137) (lf 2023543)) (node (lf 9731940489) (lf 3691405347) (lf 6376087635) (lf 141304224555201)) (node (lf 101715094462601) (lf 12953575607) (lf 486445941139456036) (lf 3252619)) (node (lf 1008911880453079184) (lf 8486430125394151096454) (lf 1639378441399517260) (lf 12215222326))) (node (node (node (lf 22541666230281) (lf 138553498501216) (lf 22541666230281) (lf 22541666230281)) (lf 15771984035) (lf 1728659) (lf 16577650871)) (node (lf 12013723795) (lf 279253416822489110) (lf 138553499271372) (lf 3211535)) (node (lf 4093911061) (lf 9371810785588483047582) (lf 4353927054535982366758) (lf 1597575)) (node (lf 2751766533) (lf 8560262138234951729288) (lf 139104127393965) (lf 109963377180726))) (node (node (lf 6198790635083801870468) (lf 12819243183) (lf 4353827965996922093590) (lf 2072701)) (node (lf 47830836387863) (lf 9076653869361651925142) (lf 140202699612375) (lf 3326257)) (node (lf 12819112095) (lf 1153027620231053472) (lf 7047274537) (lf 16912539772)) (node (lf 56627600613411) (lf 1925339) (lf 17248936169) (lf 125357211287616)))) (node (node (node (node (lf 1409359877) (lf 17047249022) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 778319) (lf 549504032302579762)) (node (lf 1433735) (lf 11879686313) (lf 5973286937) (lf 9445881521099733975230)) (node (lf 18143619768341) (lf 1024061) (lf 7181492323) (lf 3277151)) (node (lf 35736342700049) (lf 15369576645) (lf 7449960547) (lf 105564391079976))) (node (node (node (lf 73735) (lf 15436734566) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 15101206729) (lf 974903)) (node (lf 11879456905) (lf 12282388627) (lf 2056411) (lf 3187075)) (node (lf 6789122479188201341064) (lf 106115691372719) (lf 1062977070778040516) (lf 10201653272)) (node (lf 11476967587) (lf 44535120453641) (lf 139104127639781) (lf 13423181896))) (node (node (node (lf 79790579942186610048679940) (lf 139653278580836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693907620) (lf 1777875) (lf 8389615707)) (node (lf 172051) (lf 531458844581478422) (lf 69825498701911) (lf 3326223)) (node (lf 2214846487) (lf 35738356162593) (lf 131407143297191) (lf 1695751)) (node (lf 95119098552483) (lf 745549) (lf 69826438291503) (lf 123157516910646))) (node (node (lf 1207006482650996740) (lf 12819226791) (lf 9076798002144061571270) (lf 68727664902204)) (node (lf 84022336846697872777953286) (lf 106115288719529) (lf 9371950412022486253726) (lf 3178821)) (node (lf 14966579355) (lf 565315) (lf 7047028777) (lf 11543969816)) (node (lf 56628540137507) (lf 7315529805) (lf 17248886961) (lf 13422362691))))) (node (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 1712333) (lf 1153052362061512880)) (node (lf 139271) (lf 35737416572945) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 118207768879251) (lf 101717040758936) (lf 436900846807679008) (lf 3342663)) (node (lf 4362346527) (lf 1630403) (lf 15638257833) (lf 109961363914776))) (node (node (node (lf 9463472261) (lf 125357748158536) (lf 9463472261) (lf 9463472261)) (lf 468396903785332744) (lf 1958095) (lf 2056419)) (node (lf 1187857) (lf 12953460905) (lf 119311441666201) (lf 141304359002337)) (node (lf 396330512580509704) (lf 69823350956079) (lf 15772475619) (lf 3244397)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 16040943787) (lf 13892911144))) (node (node (node (lf 1237127) (lf 123159664394326) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 1728595) (lf 7986798647)) (node (lf 7674638256168252833928) (lf 4026941460) (lf 1843419) (lf 3326211)) (node (lf 7969822190145161560200) (lf 12819292335) (lf 1892455) (lf 12214255623)) (node (lf 15235080355) (lf 128106595147973) (lf 15906676909) (lf 15302230116))) (node (node (lf 92919001325701) (lf 3288719399) (lf 118761350267028) (lf 16980599003)) (node (lf 10268876947) (lf 105015642841239) (lf 105785658228184424664121374) (lf 3277083)) (node (lf 6375596059) (lf 141300197744817) (lf 9076870068535266164902) (lf 15033171975)) (node (lf 125905424130181) (lf 1695949) (lf 17114718439) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 15301640259) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 13758931085) (lf 974899)) (node (lf 647215) (lf 106114751783085) (lf 53332287348761) (lf 572024230268092478)) (node (lf 100615985488019) (lf 137451705614490) (lf 141302345490593) (lf 3293515)) (node (lf 53330676293663) (lf 55530505183301) (lf 128108474212521) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 14362001487) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 53331750363153) (lf 1859763)) (node (lf 3288604689) (lf 450611) (lf 123709622395033) (lf 141304358772929)) (node (lf 101715094462613) (lf 11732417495893667069982) (lf 1876069) (lf 3285391)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 68726792478821) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 15772000427) (lf 12470404365078690807826) (lf 17114783927)) (node (lf 10403094675) (lf 34638307680279) (lf 2072801) (lf 3293449)) (node (lf 14698143899) (lf 17114325151) (lf 4353927054535982596166) (lf 548871)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 139104127590605) (lf 105565330604086))) (node (node (lf 110511187435657) (lf 7449468967) (lf 52232641372183) (lf 2089211)) (node (lf 30238247673875) (lf 135801968320663) (lf 140202833862871) (lf 3178801)) (node (lf 3468267126628559306774) (lf 869299194036617376) (lf 57731273498697) (lf 15435874311)) (node (lf 1026915284114751620) (lf 1925327) (lf 140203773452463) (lf 13893107776)))) (node (node (node (node (lf 1597603) (lf 16912449603) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 1695823) (lf 811091)) (node (lf 1433745) (lf 12953460911) (lf 6510288969) (lf 140203773386943)) (node (lf 7895918115861830975622) (lf 532541) (lf 6913040483) (lf 3277139)) (node (lf 4362346513) (lf 13758963909) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 15301640271) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 114912724066449) (lf 1040503)) (node (lf 10805715085) (lf 3691405331) (lf 8255168603) (lf 17248821441)) (node (lf 119307280507017) (lf 12953575599) (lf 468429893160960036) (lf 3187075)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 15906726117) (lf 12886310976))) (node (node (node (lf 40133852274697) (lf 139653010145376) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 14698602707) (lf 2056315)) (node (lf 7748434236364146507923) (lf 531458844581576742) (lf 1826911) (lf 3244303)) (node (lf 32987496529940) (lf 1581121) (lf 4353927053985891008550) (lf 13422362631)) (node (lf 6778331173) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 12214460470))) (node (node (lf 7379382255801213173892) (lf 16040468655) (lf 4353854988144777674774) (lf 8389607532)) (node (lf 47832447000599) (lf 9076626847213796245654) (lf 140202699579551) (lf 3244351)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 57731273269289) (lf 17046683655)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 16040927409) (lf 126456722931776)))) (node (node (node (node (lf 2483101701) (lf 13422420040) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 909391) (lf 2056439)) (node (lf 1433759) (lf 106114751766673) (lf 15101272279) (lf 9445881521099197104318)) (node (lf 13745439023113) (lf 1564735) (lf 6913024035) (lf 3318163)) (node (lf 53328528744465) (lf 13490495621) (lf 8255299691) (lf 11274838056))) (node (node (node (lf 188423) (lf 16912449615) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 123709085524113) (lf 8523800679)) (node (lf 14026940553) (lf 1466531) (lf 1794203) (lf 3195139)) (node (lf 7969714099905612644488) (lf 106115691372703) (lf 1062977070778040484) (lf 11274616839)) (node (lf 12013838499) (lf 3837319128084159971396) (lf 130307900350637) (lf 1409103))) (node (node (node (lf 79791760533807327459983364) (lf 138553901154406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707655931444491223180) (lf 1728709) (lf 8523833451)) (node (lf 1677893637) (lf 105015777091735) (lf 53332690001951) (lf 3211543)) (node (lf 4228128799) (lf 35738221944865) (lf 9076870068535266394310) (lf 1105999)) (node (lf 125905424130211) (lf 876621) (lf 13503516619794991923246) (lf 125356540198966))) (node (node (lf 95117487743109) (lf 16040452263) (lf 8191327264458147414166) (lf 8389492796)) (node (lf 84023517438318590189256710) (lf 106115288719513) (lf 1843297) (lf 3195205)) (node (lf 12819095703) (lf 581699) (lf 15638257893) (lf 100065759117336)) (node (lf 56628540203047) (lf 5436448781) (lf 1153052362330144976) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p2470677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c0e286329457054c1874a2986761a7a513c30706f12896290857f0a79288e35685e70c0128862e381e50a8912162f5869a88ff11fc3118484943f0c744f04a1d8ca20ec42424a1b8d7a1bf250cc3310df31be404846d98e5e1b6250bc2d308e928562378552862316b4132430b862218ac1854a13839a220a4c8c637132128460eb87c6941f0abc44a4a0d897a12fc1874a0b8c7618f43ed4a09855e0b5a4f6c5cd0c0916864f685a0940f0c7c1ba4a0586760dd2501c5850bce181a500c5e50b7618124ffc2af112127f618e82c693f7075c16449f983ca14842a0491985ea0bcc084891893ef082c17945a18c0e182420885a107ed12ee25d84b908f9261e31b898693eb03b423949f3881a101c1e749f1867e0cf405249ef884e10943ec87a7107a1a7c18f8894915b22b42be85730f5d27b61c28387079d22b645687a291cb0a9447246a186a20d4c05240c780da031a34fc6a10c3e1a7a4f5c4270842181a4f4c20d0bde15824f3c935058927962c5853c93c7183c16349e18cb219ea4efc5211391277607684d70901276e2d3825693b3092c0e549d7926a0b1a4eac44909b211c24e9c6590d19274639b86bb0009273e0c28508939b0c7433f49cb80e60912366c7350d99272632585e70abd23a617e88e8938f120c242845709f5271614c83709387104c04149c186321fea388c71107c926fe07082c6937b095c18a49bb855e0b6a11ac2f5046a0bea4dcc42f078523ae17b82f504fa23aa4dbc0e1025526d630f82f2936701cc1ea49b18a3a147c44049af81e603bc36149ad83ae220a4d5c0f70c920b624d4c3ab0aa5269e14f828f0149262e24c898a934b03dc09246d58daa02424d1c5170a9d268606c82c6933f075c4cec0e10591266e08380d69333083c179499783360d924cac57f0a7d264e08882f6932318f43f2470d8e1a0f92391c19306c51c261f287230e11263e0868482931b043417a498b832a262602d812a930f18e44304985821a0c0417a4983826208f24c0c20705e525fe1d1854292fb016c24e812684c7093c131497b821a0bda4bcc5210ca20ec42c08564912b191c44a49778b0608fa4bac03f00820b6a4b9c6410cb224aa4b8c57103f608924b7c17902a525b60fd8577044d248e340840d124525ae15c8335061d25a60678967897e054a4b2c1ab054a0c0c1bb433381220ccc37cc6d90e5e1be24b1c177018202924b0c521073a16042a0495f83ce0e942a0495d821612024adc33b0d3525662f185270abd255e275895588ae11f24a9c109014925460c28362852b0a54052494f8b6e2536291853c929703a4233494980d20e7c1ea49058cc6241214bc2ab052e02924a3c4430a2509de060827701491af635e870907c9251608683b10905250e28b853492831ce435f493f876e16241d9493d8cb219e249dc17d098a13ea348c3c1015a0efa347c6910c161a3a49cc60f0c2a1a3249bc5e9052a181a49ac6150cf524be124892e92670e7429e48c18d522302498c70b07c924be1a3830c90f30d3443c492d89de193434e48ef8cd219bc4314337866e23ba495c4dd0d1924a63da891d0f6d249e1a582f4924b082c1a382f09247199433383f692430d0c1a280a4923f09140dd8246923b0cd417a491b840e0bda48cc20b0149245e18c8794922b0c643e54913853a0794123491183be090a487c4510c9a120a486c5210a79242e2e8853e921318e431d87af07621ea2483c20f048524162f3869a920719bc18a490187621944241455d8aba1a8a47fc2f511fb187c18748fb873a150247cc20705760bda47bc207047923d61a0864f0d3523ce28b856d0a6d23c600c8385070e0f5220ac25b04ba105404148ef86720292474c20b11d20cf417cc62505f123b610382bb05e109d613a88eb82ea0292474c33d05e1239e149820b0489239614980a491c7091c12281bb03dd23862e5868091bf06bc09f48d18c5a1494468846691bb0c6c33f48db8c9a120246cc29d054e1eda46bc5d10d0123560f2858f0481234e25680e7028523460738018919f115406b48cd8d4e1fca465c7f5035e2142464c2a70c01229e45387a2918f05f40a948c581220f9436a87390e15230e228838d08cd23063318680917f1144241407b80f6099245ec19b0a0522ee33486329173115431948b789ba140a45ac451090122ce0fd85509163125441148af88a211f2456c575105121fe1a0887e91570a9c0d283769153191c2a8861905b5229e2c68826914b16b433f48a3817e090236ec5ad0ced1b2604886c90db922860e6889f863a0b1244ec3190cf5226e0e1821a91330a841ba4897853a1ef233ec5ad0cf922560fd82d691270734162487f86060d1415380a500da21fa439c64710e522460eb82c4911f06841b147238d7a1c8c2da488d83360d8a22dc45b0c65222e2c682a9048e02fc30446c3800a024435f87390da91b0600286c30d81222622b8486910f0abc163488581da0b62441c2af0591220600283e50d821cd4386487f848a091c0dd821a90fb110c154860690f70c0c1bc4879869e029243bc09105121b4c39b86ee90eb161c107824487e70fcc00c487383f6154430c82d690e3192407b848f08e921be07d84df064621b6239861b05b121ae26c850290d321a42468497104521a642384911049219e246849b0f1921963ed848d0fb9) (q (ReplayFast.packedGroup 6 0x2b9e42886ab10b92b960dc861c95c7016c1e14ae1883210742804adf92ea1d1a56ec31f06c52b6e3698ad98dde0a2a56bc19d0d892b56292854295a708ac0db822895a306540924acf9082005c00680150f752a1e33386650f1600345434acd871a150a565c6650cce2a32564c055032204aa547c5cb151d2b1e2e585c30f8d2b160d0836495870cb419586d4948f075c5234ac1831a2afe0b48124950f1e2c3328667150d2af6112801f04512aee02d8226957300fc01e8128956f1aa435a8856919b23343fd4ab58d4a1ac442b4ab383422aba558c389071618ca557c419083a141a556c3fb0a112aae145822495531acc35287fa954f2504080416182be05843464aa5883e10743444a4f8702293a4f2c7a7001a005c00a872487330e644f24a1b94360e4a546c7ef15192a8e01f803d024d044e0898482954318541644a9f864e0ca43624a9d8a2e15c429a46bd88621af43894a9b81b203b40934a998fb2005c00680150f41044e08984fb08f92a5e13e8218952710bc2158a929257190449543af8d8a1c141d74a958c8e07ec2b885170aa52a4e26d84e111892a4602a819f02552a3e3e085c9151300345444a8d802e00540068750951711fc240804b08ae116400b83889513005400b871e950f005c00a8784950b145430e4a838c9617ac2af4a8190a215ec3d54a7f82f2034c08c4a7d901620cc3b386c294f717ac29385aa94f30ae412581dd040e072c31082f705e604241a380a500da0a6c11e4a7581ce0414081813d124a01b4052428f866a0bfc53b836f051e269c0848a7494ef0a64181836e94eb0ae417882f50c3e194c186824b043128de1608a37002929ce41a849b0f15299e533883494e31e1424a873894df1f7424d877e94db1e5c24d885694d7006424d878494d3215c246884e94cf12344184a658f2e127441648b194ca22c43c34a65892212743c6499b927e1e3c24e8824927f126c24b8786926311fc24086510769240e291863291fb0ae41a5890291370b0415f83f090ff039c4cd481d85620acc36048198cde0c3240ac62511f9040e16084550206052c06b4567897e19cc2b382bf062520463148466901b0abc16c45678ce60fc440482c10625158e2b186210acd20260a883f0900b00cc04147ff93a21b04374870d0b62076a3f4c7ef049e00343f7824b049e00543a847d3868621fa00cc76900311eee3ba87ba8f0b1cf43c247a18e921e823a8c74d0ea11ce63b287388e6f1dc439b47358eda1cd2397c7790e5d1c963a087248e3f1d1438f47198eb21c623b0c423127d0fde3b083f68e2f1d7c38b46fb80761bea1c3c04b070d0dee3a9837a8eab012444d43b788460eda1d9c42307650ed621183b4875f106c1d743ad88360eb21d7c37f075d0eb61bf83ac87ef1d541fb4017802e0fda006c00d07ed005600a83f68033203400c47bb903200623c2c78500311e863e980188ea31fa400c47399012006239bc81500311cd640880188e5f207400c47258f42006238fc7bb00311c663ff80188e2f201400c46fb8ea200621f8c3f100310e1e1c3801886f70dec00c4389871200621c2c38500310e2e1c580188d8f1bec36346f58df61bd2371c6fb0dc50f9638f83e481231c7c04846cf8e3e1b3a002c72f00091c1639a87048e1f1ce449846bf8e721afa37fc7390e491b6e39c86fe8da71cdc369444f8e32113a36bc717089d0f9638783e481231b6c04846d38da60242362c6d70121001636280048d8f1b1c0024919860224622d0c9eb0b4126be01f89ae90df19244374413883e104a4d8c3831361248e1c2892291a30e2c46848ff857223fa455c303115527a632589e8929312b44a442638b82098a4a1c56d128524fe1c3893e925f0ae4497492585722492489c58d1225239e17e88e68403010410040fd807e03f2101c0410405113e1c0844e8bc3107c2f04431883210c22efc41f0bbd13a620e84e889cf1074273439586fa0e521c9c37d0725017e01e805e80bb00f402e43af80860eba1d6c043075910ce20c8432820300fc08040ff807e03fa52dc34b14b509de213827692c710944b14079808a01e203ac04500e901de0228076888b10842224117808e045a08cc047023104560238114913709e444d42198092086210bc049042d086e024821a89f7109427d43a7870a0e9a296c38b0a5913f621284fc89f3109427c43b7870e0eda1d9c387076517c621385f0876b0e1c1da49db84f6276a49dc4251275298e1a086ad06ed298628b855094bf182c33d4a5d8ca20ec42af49b3876226ca36cc6d90121250600289410dbd296e3278a598cde1a8a52bc2b30562075436046f98df20cba52ac6210a851afe35f800494a7018c11e4a5183f6089a527c3830c3909d626b86a28183030413a4a4d8a4a072a525c6270ac1292630c85348d7700140ed86bb0e6e1ba22aec55d05f5291e29a861905910a461518291014924a6125830c8e5719c4186424d849a072a385c4d70d19104e1f285df0e161ce439540c785721edc17f82cd0caa0434494408580da031c0a38413005e0212522c65502260bd2521c62b0d3912f625e84b90d39290618e89d68037006c3604a3f821a11fa51ec0a514770ae4023804905e128e615c8a378ce2093c1864a358cb219da519c77b03ae1e42518c40708221812517c6270a8528b62e38544838b) (ReplayFast.packedGroup 6 0x43e007810e948715fc521439386fa0e4a614c31716d92c5e1c08b16822719540894a79860229e2475cc1111d52516253894485f3160c17c4c2585fa3092611c29b185101ae2c7806a980b163c6024bf98d5a2fe25cdc64d1735263e32a898e932b14844ca43998b8a0e6243fc45910fd264e32a8992974319546114ab78b0a2e82512c5c31449233655b88cc94f719ac53d4a838a4e2a0a544c7c11511040e073810297a719c45e94805881e20123b0c04b0ec10ede02583b6876b012c1da4c33908a00346194c41838608625c0c055009e2e0203cc0bb00f130fe1278312987b0e742334c3b8852142261cc5c10d0130de07b848f15a1100e20181588e530b1c16280e50e5130d626384cd002d0e461c881d90a6d30ce4228017002a1cba5a1cb4308e930c6310853e985f083c3298b2c80e30a940384a53854a294a616c33518570ae41794c2983c6294a613c65502f125361ce858f12992cb62c18b2c984b239c1058293184a00ac11f43b380960eca612c09700ee239a522c9f1148a02921a3c2b904160d1c1794063854a018c1234c2388b204442434c21885e068c28449a9885e141a2b7c56f0a2e26a260fc42f078930761c783911101306e17b817f05e5306632c8688982f180430384090186111260ac66f06961a6a5a2c1cd1689304e233840d074d3046023804905ed303e0bc88fc981b08fc015824498170a6c0318c0983c6091a4c0c2bb13012bde57b847480d701ac1d083d282f3034c0bc4c078c7e0c9c2ee868a980b01ac601c1e7048d300615d82bd0ea12ffe37a871097fb1b242d785b10e212fee19a837097f30d0c2f4869a97ef190c56186d517eb1384346410f857a27c408780a497e7109c2128698821f043c17a4bf180e6091a038c071048d28be2e18923145e1a025f7c1a117a905e60bc811680a3038c028812a97db13b4336869c97d7149c2f1856897d3287c3d84be78576084c17b4be580f205125f1c25103952f860a0802902892f7e15d838697bb002400981ec97b708fc05e824297b30c7418b87f893270af44c942f98a42079c0ef83870ac90bc617c82f097af0eac32084dd0a9e18443444bd580b612640954bd38cd219cc56748c18ba22302444c3f10e720e1c023864d11112f4600a800d01d52f3e0eb82b301b60b225e6c65b0b5e19e226dc4db0a051b5e38686d70cbe187228dc1f10479146628c851a979704144694bc9821a195425188be978f275c0e981d901ba1ffa5e2c31d178703844eb4bbb8c962eea5e0c1550a11254e3298952977f179447a439393a21bf41c94bbd863a279a5ddc5ef06861a6a483c301120d2ee6180810902892ede1808874976b051c0b98142976709a42848503016605b43624bb1903a2eaa5d7c26b04ce1542482c6a50c9624125d6c61911212e8e0e981d9103a2e8a5d5c0dd058d2ea61628ba78c3214da5d2c1d30d812e8e16380dd0d7d2e862f1852714b92e7e2f185270ac1290e29085c703ca14fa13bc3410c9e0dcc1b88a4304ed2e7628a854293bf15fc4ef4b1587622c525cdc4ef0d561a625ccc5e70c961a640c1869a815302b40548506972f2bdc2384b95855e26fa5c9c3ab08e12e4615782c4971f0a743004b8d836e0b125c5c321064621da5c4c70d036e1b025c3c3ab08ed2e160cf812883e707dc0f986c297070b6c2a980ed0752120a5c0c9ed0da92dfe30d847495e32bc40944b7d864a190c5044b75855e2dd41b04b7b8a42149410d4b798c46119a5bbc65d0cf52dd616b821f05892dce18f818506dd2dc61b0836516560c840d188c496df0a1c0d1836489b3137c26c88c496db03841654b6b85960b14071881c96d31b5436286bf103a036c1634a4994920b12521c17302ee290a5b3c1cd14592d9606183d096c707341654b61839a2d7e06c82ca94af0b2c52b82c696bb00a401a824296b706542814b5983e215525abc0d913b92d5606580fc96a7137426f83329487290c17a4b518576194c10982fa969f0c5c1b14b4d88fe120c4e38631030629125a5c3ab0aa92d2602683c2968f03b423f4b45850608f25a1c6170a9d2d062938632967f03a4233802d02852cf61cf894a967703844c54a9d83ae2a7259cc19b0a092cde1d5854e966b1b1c3804b33874a00d42a24b318b861a0449186270a792cbe0f081e907e52cb6290856496570c8c594c18f06c52c9e16d82d7000a05a437080fe964b03640c2814696471afc38183ac84af09e412b4b2183b20b22494c2bf12512c7e3218b1e84af070c12b429585520a5258fc2af064a0b6248ec2b912392b4e0ea8ad2963b075c29b49dd824a2774281411981aa046258dc40d1021037e02780df02552c6630a868a92a70bfc4f882f305ea08544a94b178892112c4404b158caa043445f4b1385760af41c240f181ea03c436149ed856a0adc35f42a3854610ec4f64b11873a2c2c2a04b0f8c9a12ac586c4ef115d2c2e3168466961317b434d4b0783f608a2582c64109ba1a22581c2a106f12c0613f821695ff044422c890095fb167430e4afb82ba05ac2814af9863e226257bc6170aa52bd62f2866b0d31146e386851b0d812bce291854295e30b4c1144aef850a0c9c1b04aed8b0a2bae329852904261582569c6d50e53073c35f46f38daa024435f86f305162b4a1f2c5b307ca1ca2574c0af02550676143819d06c9))) (q (ReplayFast.packedGroup 6 0x19a401384170cd2009c1f680a101320f9c1328083062e0024446831f1455105e2fe868087df193c5f9423180be1b3436240a3807a028c41a831b046227844224231804e108421284270d56181434f81d18506320a051c4ff0cea0fb41f384d4811307ec16a40558636278201ec0270842109c3f7803d0f4e0a9c30286ad0d66211450f8840807b1fbc0138421084e00f42eb8834807b1fbc0138421084e00f40518840807b28a404487d90c7a28241f7878b01121f642b587ef0c7a08c4422865909fe29cc01e80f30eba105c19581d1044e089402a8ada83a315ac3f78231108a196401e832b01e620f40e8819f00aa2bc4379c0b30a11074607780f30ad6200c3ae8417135e0744379883900b6162c410483d8eba105c0108abd15222b6a01ec8030eba105c16d82d5188e0cac1968bf7007a27b41138021024d0fbe04487d907de20c431e8423084a0abc16d80ed094611fa1f7c7ef0462211432c856b0c7a0abc16d83ef107a31ec410858b1072145c30e8ac188da154a514c0890fb207ec41e83ef8afe20e412cc1d7177908de25188ae81131fbc16682590f162dcc5148835188620c431d8237108a13741f786b3108232344b98c6d1582036c26e856b10061d74648808900aa067c19785070dee02cc62f822a99231374648818d0a0532463ae84170df12b063ae841715222b0437c4237884a109c3568236988715ac3f782590f1628a441a865516e61fbc01388030eba108c20b8421084a109c22888af090e1284076882100b6310c420897d188e04a40c680db01c627bc30286ad108a1bcc4f082c30456099c1134c43804e108421380a38d66028a5b9c423084a122424a8c969453108401384270bad09660138421084e09642ebc6b7014509660138421084e028c12c883505fe17f435686b3108a21044a188310cb2175a4a1c2ff0caa17ee086891c8baf13744958b730a0509662118425091209621f7c0270842109c051c9ef0c09009e4a187c1004e0fbc3f78839014617ec2d683ed0b96314c2eb8a9d1079175e64885d710890fbe1f683ef151e16b405185fb193221024f7c2a10f81028e0138943107208742d684230146109421389ef108a2a7441e89c9188614a452d821693df16b41f687c10b9628d462949438b8e1f0212cca3f14cd095e0eb822684631ab451440278f4e1f041f685cb18a608c44f787d90b8e20e412c883d0b5a250c013825719321fba12bc29d084e108464e8606804f095c3d387c1053a073412d8231013217ec1208027082927be12c883d0b8e20e414e85ad13de17ec64686791286073411f82fd06321fba646c425084e196452d884493df0a7464a867906321fbc17e8bfa84631f042e383ed0b96314c3d3829d0b5a108421389ef0c0e161c41e8c8d0461325632b8659192a211211bc3410d3d08c614e8427046208dc0f884250fb2282418f869f108a175c1b887ee992f20c432a88ae846f18e431e823693df16b41f687c10b96314c64b86ad13dd27ae06582da846f20f410787d8846308dc11889ea94b30c7c52c4bf38cc61a945f94c958c9e2fca12bc3ed07de2a3c12b42598b0e310a12bc7c1108216b412c825713d632543568c96992b21042d689ef91ba1fba12bc8410b8e20e412c82570a8e16b42fd8c8d0fb2326c3f78c9d0bae21144f7861519293276323856b0a2e200c20b8425084e08742c888210a660e3c18d8679127a2f3430a865d108a1c4434f86f5063e0b5c1b1836104ce02bc1444c9b8b5a17ec64ccc97145310942138a2899270adc07782da991b20e4212842714b621142eb87ef17f60bf454e87a68baf0c6c49e4257907a095c41c88410b5a109421385d714b6325a12bc3ef0b8e15fc12b8c428baf1f64420883d0b5a0fbc1f3852f0bae096464987a70b0e109c2108607191a325e51a8844991b310c0f8863d084a109c33786ad0c961a8c3f7831f191a325618d867899270fbc1f3852f0bae092c41e88410b5a028c10e8217188617ec51a8845192319bc3258bf2991f306c1a380a4991b185416b42dd83ae216216ac2dd0c1e0b52645c28306c102f605e80749913186430682d6928325045aa4c87863218f45ba4c8586321f3a62bc20918ad320e18f836092ff07842e9897e98ff16fc63f4c8186320d8263fc5d3002d31f62088680937301644dc4c7b8aee07ec1d58649092222542a985550c2e1a1c2384c798996134c54c4c77862e0d941b182cb058a0a1c54f8c7581ca207240cc33b103131ce3158bf898e3181c204860098df179434f4c6d8d1a09c43444c6b8b6e14fa395c24904b5168e2d1872a98d316e454c4c678b721a02632c1d70ffd040636c86e10201318e42e83250fbd2dae18c8b6a98c316c433f4c5f83aa073c3604bbb8c96158c2af86270a5223d45dd821698bb0bfc17a4c5b8ba6150a62cc9391129315e15f852903ba276262ac2af0c8e07ec16d4b1b96362f4a629c5cd0b762b3a628c24f0b76178c2d54c4f8c5a14f2626cb0b0a79312e499839d095a2c2a624c30300da04f2623c055170929d60078a7494f3004453c49458caa2512622c0490096158a621c423084e158a5d9caaf17652e0618b8996807b00f45c04c1d86fa3072549c41d15252d4e20e8b5289b3107426c486d8c9221b20f9c04103e503c601f80f09583126c5604a75860229d25a1c6451685) (q (ReplayFast.packedGroup 6 0xe8c1fb8821802a005c1c243ed94da2cc41f688208f4f1ab42f388f487db183c4cf863909361e9c1f680bd067624123d3c6390f4e3212623c015002e003439b47a7817a1e9c31d8c46966329b431e863b0c7218d459887e310be320c4264b318c7a18ec31c80bd0c6a325424d8c7f1661325635484d310a6211c3ee852108a20d0447a86330d3a17ac15e82bb09ea003400c43ed87da20a2598c63d0c7618e431a8c9508a2326c0ca8b3099371484070898b12121f5264cc5eb11e9325659d882298ff18ec31c811b192a31fa64bc5210b02170c4994c7f90a6211c2658c7e992b18ec31c8635192a212c22884a101c206544ee4c958c1e25840e6899c94db18dc5368c91978a218a536c6370c76213c08d8a6d10ae261c4c88c9107da20b2648c45109420ec426581129777149431945d38746174c2a24a9b917e2a6c23347a78d5a0ec42f3858517751d762f38b9a817b02f43d3879d099e32343d840bd8f4e1d7405e8c90924f0ae44934c918c761fc427786390fee18d4228849f115e236c1d880ed0fd603844be40bd817a323618c8a5e9853224442440bd8c7a18ec31c87a70eba046c31a80bd099e30a442d40bd8d5602f447784ef099e1f8c42f8451093e14842bf85e711b61a7c175856091df0ecc4ef884a817b1aac254839d087a162c1ec83cf017a0edc22884ef08ce236c01480cd01d502f64b08a03005602f23d3c60b0f4e23bc3ce889d0f6123be3d3860f11de32343fc87f503ae227a646c8ef0f4e3232647c60f1122216a646c60b113a2086410885a91df18f431d86390f4e1d7431a88ef10a61f74641884691df18f431d86390eba18d447787f70fe21f3c641c52117ef1144484c66f188523be31c88ef10be26dc52f48ef8c6e126c5fb863d0c6a1484484845111de297c1f6882a9903005c38c48ef863226344778c4297ef18f431d8639073a2fdc42f89b710961144250846701b2275a5fbc52f0c6a1604290893317ee19f43f74bf78a4216044998961063224544c681e10ba616fc4778bf68cfb182c2c085210cfa24ca3d3c75d0f4e18e431e87af0f362d5e1a589048f4f2d5c3d386390fee214c0d08b3096af1d745ab8c8110a21fcc614c1d7185132063ae87a70236266c64087eb07db016c1f64c818236266c331863503421a942f38c750d31310e15c863296af1a9462149098766277a3d3c6350f4e1e743d5863b1212126c0d087a908a2128424180ed19011e9e3d3863919061fdc429849b16ae3216410885896af068425084510c6a0e745ab8466990718f43ae87a70942114408d860f0c6a0ec448088af01da13d463f8c851906267e4cf8850990b198c31a87cf09a62a342f585270ad20ba43194c8389360684640c0e1024931fe1d884a108a20e742c0846709a62a0c53347a78c7218ec42587a7188f2124410c0e110411e9e29785810a421e9c499475d8c6e1d743d94c438afe28f23aec6370eba133c431888d14bd1d7631b87fb10ae1d746238c4298eb135c2814c478c6e18ec250884e8ebb18dc3fd88570eba310e41680e117dd1d7631b863b109e261c1d889910c6a11443ae4c35808e012c2414c278d421a7434d84f70bd2029213bc27711e92fde15c834b10892fce0b4812897ab09a45b44a8b839a2a2a5e8c1f1063e0bc210bc1bb042d2dce2f38560969b134c5464b31905203845ea4a1194221e6256dc62d08be150a563c2c1003121c643884e8951716b429f4a7997660d8a013c027191d239601388e494eb009c63f4a73804e30d2517c027145d299e0138bd0821f009c0874a45804e291252cc027169928f60138b3092a7009c4a94295804e0a52006c027001900560138014946f009c51b4a29804e29d24d3c027134d28360138a7893f7009c5454017804e005a147c027051d27c601389f08183009c06046a1804e1a8243cc02710f1248601389209233009c48c49ef804e28f2148c027052123ae01388ea938f009c4e34297804e0a5a491c02712450cde01383368fa7009c3e940a5804e029245ccb131171270629085c7126526de42f83190fed263664287e2930b24ec2404437922a1eda1cdc065073610dc1ec488d9382218a422c027141a005400683f7156121060138a39146e0034558483d83a61ffa41cc0bf018a091241ac0d1057e1e82261c4c30c6520c6293867118a1208630789fa900703b448e47ef958e171c3e547d98ce2217c3e587c18a4e31423d3c8490ba21f0a3c5c2b905ed1d7645784b9022501ee03d81588e0b195415c89848d9b1c141d646c385fa30b22fec1b70d85175e18f8928884f055428144258332141a211c2f3184e0bc2210cc7505950fbe0e1821687db06544db403d81da11da013c3ed084e1084013803d0bfe0fbc35b86ab1082211402a87ee87df1f0401e80270842109c30185ff07da0fbc3ec884105060a8414e87ef0d721e9c18c8c81084627fc5c88839039a30c2211c425084e296220bc10505ed0fbe212842714b627bc35c43ed807a009c21084270bfe1acc3f78317084e108401385ff0d661fbc3588603106a0a0c4cb40a38caa263201ec0a3108200f401386b1013319a4340403d807a028c42088350f8202643ec8669004e1a04352884507cf0c94050c317111902664208423013207340508c2917921e2a050c3ef108a20d441884dd14ce22f204cc8350572) (ReplayFast.packedGroup 6 0x18ec13b884d0c1619ec25e863b018e09dc17f84f70c6a17ea27bc31d109912f605e82770f2a11ee18e8a5e84ef264406386a90cc618f413b8c4506820bfc51d86c284ef09dc4c880c70d52198c31e80bd0c6a1dfc1a08a67195631f41f6c00d002e332a13bc991018e1aa4331863b017a282c3c6834105fe28ec13b40c788f6031c27b847b018e18f405e84bd0a420fb423d44f78946087405e8a32897b128c3bf447b8c76183c23d8c291322031c31d80bd0f1a18e425688ee88f718ec18b87f0818f264431e863b0c6a11ec06384bd0fe215743e744bd8c7a11ec25e80c717b2329c31a899109ee1576277810d11b611fc31886290696157227bc63b109a0c6431d860f18520c6431d8a0b132218d4290867d076632ec0e687c309ee19ac33688b889ef148427b88b909da114c4a5863305760af444448b991ea316c64144f78a4231fc2df80490426150c1d288b90e7112f6063847b132218f431a86630d4e12f427786990bd613dc08684c909a22a6227bc4ef11b6115c268800d13f512f606383170c7612f44bc8848897b264435386630c76235c3e140c78c1e12f427b87f503ae031c420cbd90589031e27b847b1322198c31d87f10c7a1f3c086863508a230d424084f509a60d2c15c80c7125221024bcc1d7197113de25e84f717b2182c33d8c8e89ef13dc25e847b0c7a183c18b897911221f7a4bcc9910cc6087431a810d12f22a0442881d708a22f243068481071a13d4269846714da03a42938ca292f3043431a8693033625e424b845118ea12024bcc60f1122209a4a2cb5713211a4e1d88bc889ef12f431d8bf710910e6e05f8602842b04341d8894515fe16044bc8a1d1506115c0248215042613dc1c480a50736003225ec47b132218f431d86350d261fc425e87ce8d271a4c64b469588520efa349c47b062e18f431a8991097a329c4c885e70d4a170c66644bd88a2252c290810d179212045ef86330cd61a4c34a84bd16a2334a64bc9910c7618e418b88ef192e19f4426447b843a02f423d8a33946602f431e877f1322183c1628b57195911ee10e830908f52bae52f879488f702f431e877f0c761e344c886350bce277c23d892687db0fb44c84a8b83c61f324c8ca8b0c6e02f43cb863b109e2644086863505fe2472545c6370c76213c05e8797132218d457587b309462a2a575c10d0ef20c04107858715d6336a545c6371516217430781d719c22a2c2678637017a1e5c31d884f132204343bc863519be1ecc180820f19bb161c5758cdc99bf18dc66f87fa99c322341624cdf8c6e21745fbc1d70c1e0c5c1624b2d8602083c5758b2c951718dc2bf85210c76213c4c886351516170c5fb899503c21f32545c637111a2a2c4314bf78a421de42e18a250cd2265401b872f16262fda66dc99305ee0aec3974b2d99b62cb266eca5919b72f7c17b4cd98602083c178494b874a252a655c66d195512f623384bd11e91216335848499af19b427a86a299ab0e940f4854299a7039c1c34cd183560694052402d88ce00b460944798d3211e42af4b8f8b0e2e3a667c66d09ea1a62666c5210afe289452e85ff0c0210340628444921707944854ccb802a1e12664c141028e042c03680a4998f003400a80170e6929ee1278a7a998b0a5443a4cc3841e0c0465a80a50c5e17bc3b04cc1821a129427788b4997f19ac47a4cbd818a180265dc3191973183c1624cb78426159265acc110d422462488c207122132ce48188f499630c7c2ec8b5d89ae1a7a306c60d0a6d0186030814680df01bc0524aeb80ce0c0410782f105ee2bac5ae80c1027932be0338be10286030401a823c995b245c3c04cab89ea1a72654c31d0fc5329e52f87e29497179c2c38a4a8ec315a43b0856094e7131c5394b9b8b0e179c2b14a4b94962e6a63fc5eb0a4e15a2606c3170ff51b0e354866304ed07be449823c817b303431c81ef0c7a1f843618c7f017a0bf41a086a9138a1f22652c6390c76212a606cbc518192a2e305860f058a2a2c33c4c0d8c7a07bc3618c0d0fc61aa43318c458d021ed42e08c78981b18d405e86c303de083c5cfc34105fa0bcc3d3c62b0f4d2bae317820f0aca30345ef41ef8c1607bc18e867a93c7176460a41ef8c7a18ec31c86c3017a18d44f187f70fe21f3c3fc8451041e198c64e85870bce2e7c6228aeb03dd32762c1852112be32743194a5b8b961f224f1c31713c507be3528c270d320aa427a86070c0231c405f85cb001a07bc120447b88f6296a651cbdf0c6532862698a6c93c703844f14c9f86960ae417d4c9d841e2f7c5964c9b8416029264cc66d192b23d42a046c3817a18d44c88987041e1b0c64a8637191a1fea64ac63710c602f431b8635130e26441078587173e134c642c4cb18652fde22c863297db19cc47a4bdf857a2f7a05ecbc501790fb631a8bf6817b0fb405e86370f6618f43cd86390f5e1ec43548a670c761ea431a83410cc61a7427a8c7d13c929ce266849f14e6003400a8387115d299e3358c98925b299c23343ed87da183c07089fc87db0fb405e8635190a1abc31d863d099e1f8c4268341125a2fb433584cd159d32161f68637099e218a641c00d002a005c39c4a6d802a003400b801887db29b433783ec98ff2f1442f4b31885218124cfc57d0af6209a1f6cbc507d910c62188500920b005c39b48f5874a)))) (q (q (ReplayFast.packedGroup 6 0x3b40828109026e11d430b855303e22bbc5458a9295df1de414a823c92830eac2b9881b0eee0c04166811b03360c5c3ae8363063e0bc40f885530c32185c28f82c708e211d407284df12812bae22580cb08e92a5e0db855295271cbc3e682e983ba08f4146829b0149031e084807306020a54122824705d60ba40638441123127be105823c827327bc3f9845d10a603f418082cd027203b40868109026e12b45494a8395060062549c8470fe612243b48767101608744128573075611d430b855303e20a5411e81cd14f104e642984a3095a04e2541ca0d0f8904e65418139108e12243b3880b0602087416688250ae60eac07480e714ce0064540831714f2081c5a28360950712b442384890ece202c4198301043a0b34412857307560c5c3ae8a6709c6139453c8a8106c60d840c28197027a01341e183c107f600944d88553175e06dc53e4a81863e1a1c5ac82f094f30c5c3ae82cb058a039430a86190562301c2a986eb8d7e1bac10049ef93de29e426e84a30fe129e64f7845d0fee122453c80ed021a1fc42568b870fd529e64f7845d0fee03f4180848909461fc425687eb0ae60eac533c4710c26185c3468bd10aa527be4f78489094622f426e8055109927be07e830108ba299c0868105021204dc25684890cd222f420e84dd10961d8c411857303360c5c3ae899705060d8c18f868700362a7c05389ef125e1f0a00dc8070ec610840e6823d03e2081c2a887390a3e006a533c4ad01fa117453384dd06021224251884b0ec6201c411857303360c5c1b1831f064e1a1c17881f10aa21474549850894cf122445e4a5f9452292e0c2850294670eac1e045fb857a17ea511ca0d0f85287651d8c9b05e1282e2e3829104c927ee15c878b152e0bd24fac2b9061a0bcc4f4c279188126a650f87f89323265c3ae87a714f1261630686c292f302a411548e386fe0e0440384dd08e103f622e8489059a046c47187ed0e961fec3ce87f30fee15d425187f109ba12b43f583ab17ae066423b84710bba184c225892b02d21b6437080fc91c7238c42b895d9066202c3b387ab11730c5c45c48e388ba12244aa87771036210c3d9886103360c5c3ae87a706ca0d8c1438285094612b4362884f105a137c0b48b868387070c4714955894612244ae89550f5125762518489111322244aac4dd117922263b1882f100e066c18b875d132e0d8c3d38888928b00fc021847680df0114037491b8b86162c29f49058ba22b520e1c2fb03860c32477c1d718ed238e17d830d04f208623b0c2810ec113de3f884dd041e194c27b47378336182e1b1831f185513de305861313ea1e2a22ec4f708b9182e26e820f0ca624ac344831f0bb20bcc317876089ef194c107830105721e2c608860a88bb1224166811b09ee1fb43f3874b0ff61e743f9845d094612b43f887eb09ba066439b88d78312140a39bc75d0f4e1ca463686c4833306644d447298eba185430982c70e5211cc36f8b5488bb194c22e8bd889ef13dc42b883310161d9c3d5873711732bbc3ae87a710820d941b18889850e2a7a420c187032e1b123d3cc5f08411d761598baa8e6f194c18c845d10a913de25684f68cfb0ca459443af88360eba27bc2cd09ee12245ec867d0eee210c3d9882d0336140c4cb836302da308414283328cfb19f4361c9e10f6119f650f819b102e1dcc41f8c77039a075c42d87ef1329108621082c489ef194c22ec2b90cd2132c269845d09ee18cc1fb800d002e00541c546358ca62f9a306c3190f61182e60d8137198917ee22c811101ae24ec5d0455d857a1164088898501ad13de3328b4088f314a465b40c7805600dc1e940bd818e18e423c8853130e18d405e8793194a18f466087e088f3031c65286390c7a1f8405e87930c6a17ec0638ca50c7218f43f080bd0f2604344c3863508f20c04493447b860204342518bc9076a01cc469814301d22f7c48d873688f3031c31c87af08f2216416e87f70c1e21040638ca5130e18d405e86390f26128c31e87e1021a114424084f517920ed461a857b0cc61a9461384d3170211043068283071a1f242338a0101ce03a44824479818e18e431e87e1017a1e4c6528635094611445e4894b186a0ed41ce858b0f9223442e3853c818f18f405e86351322031c23c847b14161dfc3cd8749094a13bc2f385870d561d74525887d0d3e18a413e895d014911e606389910c7a02f431a847b14161dfc3cd87490aba13dc181860b0d5a179c1538587144631c460b8607199e2a641bb8445017e19ac29385bb0686091c4718479006a3322305c63d132211ec05e877f018e1e6c27b87490b0614844f48cd1067629dc3da44f78c7a11ec305898d194d11ee4c886350cfa083c5cf867d08f61b0c08684f719b11b0e30580bd195a182c05e8aea8cfb11ec30580c7017a18d43bd87b1191a1e742fdc2ff0bf501761e0869100b911ee4c8834b017a18ec23d878c8c17251431e86351322282c063879b0e92198c2f385870d4a2e6414a8c71199e31a4300455d894e0ec4039858913662a0c1eb8405153213d44aa44f78696264225ec10d09462f2459f8386842b129c10a447b8c76031c3d4820f0602264431a8cd91476260408281090e72330c61187c284ef132c26983ec818f09dc31e80c708f61f8a063c4bd018e264431a834109ee04343d38c5c89ef) (q (ReplayFast.packedGroup 6 0x17441d58573097a03b423a8b430c361a1c1638b2506c512f6540895102890b8e18082e2818f0ba43e2401b818e006c4d442e38caa043403482e311f20ed4039813991a603a41c340c780720c0407e801b0e9a031c17787f1091a13da063c74d00720c0407e87f702720edc3f884dd091a17443f584bd0c462cf43b080730e9a0c040a288d30ea223b40ba80c6897b0c0426e848d0ba21fac3a684bd0ec3041408480c6897b01cc18088f90286234c0e3c0e90ea104e63fb830101fa195417183b50602195408680fd0f1607c417183a9038e04e43fa401b897a006a39bc20f0ca6160c17c8906897b12f401c46c38a521d8225ec20f0ca60c0418b873685df083c3298301021a3372063c073018d006e5a2801a818f164414a894912b9006e36180c70caa188c01c830101fa0c5c425819b06c60d9418f8283003601cc25e82ef0b22091225ec301167e12f200dc19b0ada0d8c18f83650a2e14bc1808869117a1d74343855103e20bc4082801b00ce04b4609401b85061d8c00d8bb2908b01cc36646c3818e00e407e86c28d9b0e742c783d48d872d1432a86230c4a188418083171092252c0cd899706c60a0c18f8a3b0d8601b4366810502120bbc39c80a503be2f8a366c30111da287408187388d87188c4a58655060212f408282ef0e72077c11e44bd8602050c47680e70e710e860228142818f03f401c83010742211425e86c3076e01cc18086cd1096137424680c68d9b0ee418085170ada22242468317105e1d8c0cd836305720c7c179891903e2029c2a986cd153d22262b6851711dd031e15c888914be04242c88295018e257648f88f091df0c0418b819b06c60ae418f82f303e2154434385029113051417a8185063e2d3a25ec03906020434422807309790e8601c83010d8603f44228889076e0e845a28848874301cc180858f12220f5c1ea83a111e22c4c0828145018623aa444c0730602043425ec8f9021a114446984bc838f0c04039810d028a1b0c44480c1180a234c0e34889860201cc086814505ea0bc4318845d041612044b18c04908b00e418086c301fa0ed4171884509ba21a445e484586020c5c411884b105e1d8c4348573132e066c3ae828306c622f415c831f0d0e246417a80a700da041400d8a9e8d87011c024878a8ba315cc1d5803d14cd0b8e0868a58807300e4171455b89962d3201cc5d100721e743fb89a90572194c3a587e701fa0b3408d855b0fe2137424687b711121fd40eb8845084e04bc36182c4908b19a415c82c912720c7c51c892909a62112444c521144a117c45d46c38d861bdc30d893918da0cbc3d3c16908e5156e329810d08a2156c24083490e4b132c27d45d18e4a174439280390f5e261407e819b062e0d8c18f855a8e4b00e40cd80fd0f4e2d0439247a7862e2bfa392c19b062e0d8c18f87250ab620bc3b188071171156e32982b9021a0bec45f84510ab622ea392c76f102620ec45c44bf975a14da01cc03905c725743f9412f8eba1e9a01cc4bf0f3a04bc01c87f10e961f9c166811b01d2039c3a8872505c62f6201cc12f097e00e408686550a8e27ec009800b01b2071c3fc85d797b2275a05dc1d707c901a632a810d14b202ec0a18069076904be25f89a9025e12fe44484bf01d2039c01c81c7168a19a418b873903361f0c2eb8362838f19a415c8655021a11443c58c111562071c45d48d7873a162c1e744bf897e22265948984897f03f401c82b9017612fc2e8cb450f5112fe01c82b901fa02ec25f848d10d220bc3b188070f8617440cd88ef109112fe01c82b901fa02ec444406980d22f7a05dc655021a050c0a080bb11d500e601c84bf01d2039c3a889a905c70aec33482e30f6d12fe01c84bf13511ca65ec89e08e4b123426e875d0f4e1bdc3618c6d1256235c19746c3891a1374309872915f611ca25fc039025f1e7407e8547025e1fc424684dd0cd20ae43db86c312560c7c1878a39097e2d32361c7e70fda1854309865f0cc211c41d587eb0ba21fd40eb8a9d11e60b240118401143517462e883c8825f043409743c98b16312a1c9c401072504be32a88bf08a20ed4240846709720f2427d8177027d00e615c80390d86036409780e901ce1c940cd8317168a1ea432a8451138e22ec4eb87b0938f071c56e82fa8d8700e42a380fd062e2d143d4810d0d860ae433489c6968b066c5a0c4dd091a140a4e3c6550aba22fc228804b076a12043198467072e0e7c25c838b0a56279216fc0b30a0d00e601c80d9062e0b7a171c24b12520c4c1a4896885bf066c1b182cb0aea0b1c30a861905662a944cb8287043e154c021837f18be2a7a01cc9c7021a0414084813505be0b8c5948047057219a4444848d10d21f0c4178763100e24a4497819b18ee2ac405281cd00fe0e7c01c49c7938e2ca65ec8aff83360d8c1b2828713c220fc40b877318ee2a7c0ea8bb10f4d271e07e89c711121234434882f0ec6201c0cd8c77039a075c424858b16212a4e2818185027d271e33485470caa2a4c497898f063e0d244e383b500de04fc577c185169d2a4e3a187bf0f72066c45f845118ee0ed4233839d14212a2e14386c4931f19a40e1c2b9038511763188bdf131d04e628b856d0aa504de25c84fa81fb04e43fd885708ba03f4251884f10c21224256882d1282122443084ad105a0eac2b987790602) (ReplayFast.packedGroup 6 0x12d615782c716562e4433d867f179a108432e85b1096912de16f87b310ae12dc42b8779091229a424b8451105a252c2c7839d11a2119c2a080e703be1cba25bc84310361ddc4eb8b2b172219ec32e84210642066c3ae807d06c91086010880d0196108216fc2df13fe217216fc857055e210c40d877713ae2dbc16f8b2b17220c8433f81cd039e075436285ad0d82032c16d81fb132a218225ac70f16e20c841ae86f30da911ae4998c4b089f03a4468405980b207ca1f3c01b00d21f943fd885710861ddc1f38c0d0336113c19183210a9612d44278a690eba11ac1b244b59086206c3bb8451096a125c4168b3d1722221c0e680d90996119c1cb8c3304aa1f3225ac3210646066c15782c70eba0d940728b910a0601f45d984b5096e2b94360454b80d21fec00d87e5181a113c190832310ae066c42187770912128c3ae8365109e11ae435807c889f028442b442186c20d8c50480af04ce17f21f3c0690ff6215c00d8c0d0f661f94421881b0eee066c05083230642061e1b2812f1515056632c832502b2203423589d282b30abc192861d16fa152c345406980d21fcc00d87dd02b2061a1e5c1cd1721061e1578325172220345be836106c60b1c06581b704ce061c05780e514f9056618b87f280d3056403489a8874f1b1c22742558b82093c131825d0536020a034c01b00d2056426584d3151a1edc3f485c1053a097413081dd03c6020c12a875082b3006c0ac83e7074d05661f3815884ab025c04a8355146d056600d886500360c5c1e5845102b2125c3ea8b3d01420c7c19483270cd2108407388350f420c3412a8c788843066c2288467073a31e43ef87d70fa21d1c1b2828307fe029c40287b50b72093c13043ff8daa1b145d1842082b3066c18b87d70e8e055e3ae8b4f06ca0ca419384db00fb142405986d90da61b9c368814902ae056407283ff00f90f2e00d848909460f2a27bc56d1345122e0f181dd0f4103f60f28c3081130a34395406981fa1fcc36180fd0c6a03f43f987ab00361f743b3880b1066046c1928575011201a2230c0d917b2221a0e3c0e7038d1096245857707562e5a0fbc52b117903f627b89a909ee25043f8848d09ba006c3ce87cf0e961f9c3f685db060a03f418f89510cd218c4223845308aa11cc076830f02a605c4230814081fb123426e892b10da0224504868f01fa184c32f866101f607dc2388413084a0eba4a0c451003613dc3ce85db060a250418f89518cd2132c26987b7125228dc3f48751061625bc59f494180361f3c4a080e701d21d443db8669057e092c26588ec9283114423384cb09a62a34332838d0f6e25043fa857b03ae283c29b87f70a2a31424a0c52318a2283c3fb4907902e196452748ed861a23b418948f78a5222f615f88ba8e67066c216c31b06c5104e2ef84130e6610b436448658fb6137443288bc91df132c47a470987fa1c2227bc01b09ee0f9c3cd44f7803623bc19284f691df1d1c3e887d7117123b60bd815291131eec5e98acf08b70b0422d47c183f615d42aa88a907522d1a3b4c1fb14c11d86133826b16320b5a02fc229157a017a2edc01b0946176c3ee87ab0fe6211c19280890c6a1b0e02a88548c6b1f1442986350d0b132c65046358cca1f022edc4a3095a122400d89550fda1f9c3a587cf0f3a1fc43f584dd033203f4196832b0bb61b12305c1fb0add176e24484dd0e961f9c1578a1f18f61fe409787f7084e26b43fa8465144903f626e80fc89ef0c5c5ba43cb833622dc3ed40fd8d1a316449c868f0a02197c33082d7085603f216ac03f00820b521d3c7e3131a278217bc033074d0b7e18c8b74856b15942af81ef83762c02044c1fb0aea31640448c89142901a619281fb112a31640448873056a0adc0b585dd01fe1b7c37080690d7d056e05782de81fb07dc20940c38c3a1a142a840698db20a1c55e4039982600dc233401b8036056c18087fb10ae066c18b80390ca6083c1b2828306c60c7c66c898105e6041439782ad00ce07ba01cc01b0ff603f40ad831710ae066c18082f700e601a41db8365050600e406c80e701d20b2c39781cd11ed00e603983010ef2050c0a38bb5020a06d406183d1073e1f3401c872e80d301cc1808655021a2f2403488f902710bde430882d076a2f244278317033615cc24b836307561d744cb881b0eee250407684750c36185c16382c50aa603940db86c11765056e00d87b30ff603f40ad885710361ddc0cd831705ee29a44c842f78336194c0868b1508a220b4240849718e9056e00d87fb0f6603f40ad8a6900361fec42b881b0eee0bbe0cd831713210b8e0978bb282b71ecc42b877710861f3440d8655021a1144240893b03360c5c1b28363025e0a1c142831f0d8a056c27d867305720c5417d82491881031e1e583b48073081c174401b807203f400d82e30ed20bbc17b820f0ca61fcc18083170f160414084860b030a051c07480c700310bde10786530ed20c04033806d05ee04140848019014a1b0c4c042f78ca618d417b82bd003112f607380e900310b8e00d876900720c0407e84bd05c60edc27b8868897b214c3f987690ece202c41980390602087407e82e3108e0edc25e882509ef1d8403983010286234c0748a82897b0c5c3ae82cd0ae60eac2e88a7909c612f402683c107860fec01289b10a9e154c2ed8b88897b))) (q (q (ReplayFast.packedGroup 6 0x2392231c45308c62bfa2a0c5fb165a15022fcc71d0e6517d6337864d063e13d44ae869d0bea17e4352885f063e25742f484f50966193441d88130ee21dbc2518ae5115e043408583b50fc2029403783230642029c1ec839d063621645fe867e8be719342dd85cd188e13d44ae85f30d392e8e18e885e96d303845abc31d110d261e4c3885300362d5a53aca7515a92bfe316845515fe0e224f1c86100361964267885e9357125c1e4882885bb19d41ab82dd136e279a193c4cf10a501a60c980e112820b1c1b28329064e0ac41658069025524b6263892c918b18e42b983ab135514762c285e30c0110962be863b03f60eac2128b5113aa155426f86190a3e147464482db04e203e446249b981b625424abc64f13c523e633f867b0cb62ddc5e3413980e6128c1808655021a2f2447c81390285115e05e845708fa255c27a801a88b311640838482918b26e446286d508561afc02983c2962f0de41b881ab066d16a65f08be48893112c2248b17183a16a207fc2db05ae05a407f482196d21e4a1cbc39f072e2082584c66b16112e86463830a973f054c1854b9b8e9a0c643ba4b97873a2d8c2a144b7896e1eda5c4c5e718292e1602b8b8496ff038461b44b78b8212da5bec3930a6d1c3e2bb870e935703dc4d58b43196211da5bac0cf061d2dce3388bec8abb196c2ae4b718882181a45ec45111791bce19286370f121e0c39d83170de52dae26e847696d301543ca827710621df20abc3170336055a5b0c9e10f2923f619286f28847108c40a45cf8c9e173a476c6b3145d159e47e89e9124d07b63258b72837f07345af81bf0f6e00d40ee8751019e03445ec86690626132c26987e8837f1d340df81ed0996134c54687b7165e033c0688a7883db2f645b041bf806a07340f68bdd037a06fc06c874d16d2159c4764b69859619a45ec4b5b8ce223b25acc47308e203ec1d74871840e0ba22edc58d0bb500f6327869b0c5600f417d471d8342126c18d89e1158a09a455c8b770cfe19ec5ad8509155e0ff4309865b02da02cc46286d906660dfc38e88708e1718dc221870b0a250e8602383a08a1f1a8c287869a96af126c3c94b55835a334400d4b518c760eac2b98552862b057c5f9412186c6048440641c980260724463831487030dfc1c0847494e713bc3268af514e52a06327866f150223f25a7c5c50c112d3626589e4968f083c31a862f0ac92766318862d13b12cfe26b815a967b18c42298aa4965b12841da4b298b2207941ce8a2c964b03b426b847694c323d45304b1f841e2e6a58cc1df047d2c563138c98961b127c5864b1183b22e9257fca750a850a5614a829d001e001c008871e951f16e45474ae588ae13d42404add8b961f1256bc8870fb926ae32489aa957f073451687c895631b1452b88768b9f0d2c179440d881a173c4864aa587ee00544fd4a8b82be2afa541c82f1505231e26288c69507201c3b188c49503276c34d474f90ee0a243a78bfe8a332a9432c883e840b146429b41cb840a072a53cc671187d1f662e18098897f1f64567448f801e001c3c243cf83ae12fa0ffc2d705b207fc0fe89ae80eb123c45b402b873a0f541e780bf00ea00ac0148b1094d3199434249038ce2240a533c6d30e2610ca530c5c50a79297e339863294af0c6452b49ab81ee26aa52bcb6b18be036c52b49ab96fe26aa52cc44908e128ee2918c6a94570e742c7844f91f6113c5884197850e065a23cc5210afe265429e8479143700dc1c2405980a601622e4c5c918d101860748060942b186c1624a0b858a0e345d34a098ae615b44134043808601042a945a98b6214ca296c5a9039214b24fdc00d002e2ac20b3c06f07a105860ae81610c2a0b620b1c16702c624e416c402f84c600bc12a49f9849623b2485c5831215108616184208f83191c3e049b38ca626ca013c2b9004d1da632387689363193c4d849a98b1226a2482c1e1120901f6134807c830f0c5c0c34413883e104a212c64508491c2620c870884ab0fac12a41598c82056228cc3830a31271e0038cae9383194c64e49bb8c9e309a4d9c5831659009e60880268bfb001c2fe47698ae21da2305c6490c150ba600882e893630c0465a49a9894e26ca23dc65508f5268e05e89ba875f010c1d74999895a2cf22b7c6450add24263278908931b160c4fc49858afe27024bfc1ab189125ee292897e901b02f44064963817a2822088c65502211a16267868492bb193466b49558c9a333a493c64f193d1fbe3278926890b192c24244798ca611e2207c52f0fdd0fbe2e58c5285ef103c17b427984f20fba485c5211215254615982c6832f065c1b2494183262d3a379cb1f06c6221c3798b90911b19544bd48658b96026241ac5cf15111cae00a800d1901062e0c58ad68e1f016c11446f382ba1082373c06d028d1b4605583c28d870dfc1c1854e87eb0fd43388a2a8c6b194c4cc4101807e04022fec1e91415176e2e386088223116408884808bab016c2be822a8abb16bc33b454b987618122a0c6550ab909b61368550896f175454644b58bb2180a1f3c0a902510b7e2e0824f04b901a6055801f16d1006e03487fb00361f941f38863111a12dc42e82df10ae210c40d8777096a12245348497105a02842288b3d063e1f34421881b0eee2e4433d867f179a07640e986570cba1ffc49480c90e5d) (ReplayFast.packedGroup 6 0x25dc3b8404b85c21c2c15782c5058e00845bb875d0cfe19ec32d8011000e003c50f872f00961d4c3af803b0ffe10944ff877113be1db203ec09d0022003c003875100f6128c3b280190e160b84437875f0076066c0508317170221ac3ae807c813b1c9409b879307421d9422882e10e160044003800f00320b3404e809b0096011c26584d30a06054c1fb84d70cca121c340864d102a1acc1aa4137802204dc247474980b62942392c011091e001c007819500310e8600883a08dcb02b428443e7833e0f9a03dc09b0096011c392801100f60e8624782e1000e003c5bf801886d7038c5904137978a1dd203dc1370eca0044003800f003201ec3bc84dd0e1601140238a1f0eea06d406c8a92836b0b840088007001e220c0e6871f0293132c049800709a6270c13183f680f70b841578011000e003c03d82c7062e0c743a687750cde1c7c26984cb0d52052203dc045008e03641d0813f00f6026c0498011000e003c18e81b50eea19bc38f84d306da132c0a4cc3907ed01ee022804701b204fc0c283a105c21c2c15781370eca0044003800f0032026c049875300760b140e681b50eba21ac181836b0e8227fc097876d0e3e1b9446087750a0619fc26f81490b5a01ea09bc09b0096011c09b470b8136012c0088007008e003c244870b00321234392c765026f22fc23f864d026d1c2e392877509120b8431e804b0022001c023800f0e9229c445f847f0c4a187c32684d70ef2274c18f870a8e931c943ba848905c218f402587530ebe00ec0088007001e1d243a88b9b0f92087447e872f161e1d9424888590eb221143b647c98e4a1d245cd82e1055e1224166830513420e823a4c2e1055e1c943ba8489008a011c0d7813f01b227f2392c4cf0912026c0258011000e011c0078019091a1d9445f847f0c9a1c92333c61f0d662382170c74905c2003c15c809b0cce1dd433489670996134c5528a790e891e4e2e587448ccf011c02489270ef20044007800705720bec19a87510f161d4c3af803b0cce0c0445c87408ccf011c0248011001e001c15c82fb066a1d4418f831b0fed0b863a480470092249c3bc8011000e003c32a87650cce0c7c19a82e10ea21f243ba879312e600623c9c77506361e4c3fbc0110e46123a3e4c7790022003c00387510eca133c5a280188f27011402384ab15de0512333c09b001e259c40a45f3862e01a2193c31d13fd0b762f987f70cce0b7442987930be61fdc0d786b710be0c9c4f088610f920a845024327864e2e8a42cc8f9172117ce2f987c88e17231c18745f38be60b7426688528be71c2c16e88530d560c9c42f8357136e17ca385c85910f224dc3c982dd10a612ac1ab80bd0ee20c7c0c18291112606b42638c47140221844f1870a90f3216416e8853064e217c1ab89b70ee2110c43c893785ba214c2638c47146e093c5d048598f260b74429832710be0d5c4db80bd10b2131c33d8c4718de278a42cc2dd10a61e4c255885911270c9c42f8357136e1dc443cc8790be521660d689468ccf1f2416e86668f270c9c42f8ba317861e4a193c2dd064d1f86334828f125e3342099ccd1026623a23d7c4ad108917d60398303048d0b8e588870c85bb0b743fb82e30bea1ebc0eb87e10d662ef442f480586e62b941bc47e18fc20b744ae87f68fc30b8c2fa87af03ae0b743fb8771100a2fec58b87e10f26204e157899c900b20142fa87af05c60b743fb831d178a1e4c17f89ff0fc117d63b882dd0fee0a9c2fa87d910261e4a425c66910771a04414c4cb151d204e5e28805926e217a3ecc303162d11ae17e82a70d5a298c327896519a231cc4d842e390b211ac17147d380ce300a3b7c207163111ae16e87f7063a217c2e186b301310b8e42c82e31052162c3b7846b0f262f1451e885e88d70b8c414858b0ee212b41ce87d30b8611aa3e9c2e31052162c1ce8abf095a13fc5af83c908ce171422984d4889f0e74256844e8edf0b743fb86b30d5a217c2f9c9e110c10b8e2fa85f30f5e163424b82e305ba1fdc3b88a1f178a21843c983030fa517d616e87f70d661ab442f8a1f10c117ce16e87f71076204c3b78497025e17cc16281cd0f920a84476885f143e19ec33f8b7710c2196c3868a0507fa273a2f9c6150cf60b8e3ec885e85bb0c5c1ab84ff017a20ec409876f05ba1a0c00d898700d21e4a16ec83b10261dbc43082dd05c61e4c23dc0e10acd0b8e5c080a104d2066c16e85f510261dbc23d82e30f5d11ee3f082b90ede26c423d80a710962d4c2814567858e0ac416581a1024a04ac1b1836502d202ac00f8bd485bb17d43f08489093612343c9884b021a11ec22888db05ba039c463856685bb123442585f50fc2126c3c9847b0f5e1f24086864f01420c7c337898f0be6217c4d582dc8beb17d405e883b10261dbc47e45f590c217d435289368beb2cac5c080a10ede20ec42f819b15fe12344258321063e17e43c9866f055e0b343e485f30bea268444987c9092e20a4244885f0bf21e4c14184ff10761dbc4d582dd0f5e21dc2c88073014e09043aa825f100a0f6421a84d495ff1d745bb807c94b7162c49949378cd2296c34048ab887a12a446b47d3854e1f4c35688ab12ca0ddc0528185187624da333c8530d6a134433386810992170462346678cce19946234ae586720a5a4aec2a10f9117ee1bc8373067e)) (q (ReplayFast.packedGroup 6 0x12f409a413b8fba172c18e8b950f1d04d615780bd01461fcc442897e814704d43e280a30b8e079405e8357133a1e3c00d829d027617c40f6835504b907b618089a682771f1405181e50b1a28b42e3829d0276092c1d28018827709743e241358f8a028c0f2858d0b8e30c4516838d017a0d5c4ce878f00360a7411f81ed048201340338073027604d401d8859090611644ec838890b320942b9884710d228ca03ec2af017a2e44163807d05b1028e4ce878f10a2028c18088590fb9028e05e8357133a1e3c00d87c5053a26ac4d0882510b21f7415c834b0b9e028c21081f10ade211a42cc5cb06320874419880b0ece21624d5c5cb017a0d5c4ce878f00360c643e281cd03ba078c00c89a713532e443ee49a7820a1fba4d0c59117e1105e15e84168df70c6437d499d8b960c6c07089d70b95265618d8bc2931f012452d498d8b1623ea4c3c47d0d3e00ec04d46e783561b9a429c1ab10a509ce13982168b0f06ac2c349858c5631724bbc58d0b6e148c4818a3b0a7a11540ef88f692e709c42f048e1873a01cc47087af03be079c023886b08a2039c23349718a4a0e2a4b2c303139507b6007804903d925862ac809b0d3516a608485a892bb0cf40d2829692b30ec422c49538b86178a4a6c09b0d31251e2908262926f12842b245cb8b961f1242ac5bd12991a1646881448b97215434285cb0fe524c609c803b1791172e35985cb14d21a02342c8550d0a2b743d58767101620cc45c8ab501311c8e3278c148d0b21543e28357017a0a7418b88650d4a1a1426984cb00360b7c3c781e303ba1c8c00c831f146d24864788809061d0cf64868371067a2342235c34108d5246617f8a62921b0bfc1b983790556217a485c8530d390d9e1818367115a240608482f091e30afc5634635876e30b2210c3010c69095e08480a480fb01f4210423183f60abc05e82db141e05a44b8825704d202ac118486f960623c40d2886e83970afc12881ca91fb004c4fc45fb88a2149c3194007800e17ea3f0c0070fc104ce0038132900b001c40247d9800e1f62235c00708d5113e003844e88c7001c23148f9800e2d521cbc007072d23de0038a1a91e3001c58b48e5800e27ea470c007145511e6003847891a3001c66848c7800e33223a9c0070ea5230600389ba8e7b001c39e48ad800e239244dc0071489224e0038b1290f3001c5974587800e161a404c007101121d6003889a90df001c4d34385800e0e121c5c00707150fc600383f090d7001c4784389800e0e22430c00712610a3e003828e90bf001c4f840c1800e0302350c0070d41214e0038920908b001c48c4291800e0a4214bc007052d0cde0038336907b001c46840a5800e0292418c03f154d1cd6250847c8a8f038456843f3800e0d5c2a087850c6e1a0c00d83f3106115062a385408df72f344dc89350cf619fc162836b0cba074c6324541800e15043dd872f07120e2c38b86fb06f60e1448487a10632275c5c889b90cf619fc07181cd0cb619742d685430e6a27fc41e454186ae15022a3c3570a82151a418c4ff0d091506003875101c2046c2a0838907161c5c37d837b062e01a43978909110e1e8201ecb5d0079151e02a87ba8a83133c535452d8a8e150228ec5470a590b7628e82dc8fef2e2416e41ed83da0b723e4cb4705b91e4e58f82dc881b103416e4779976e0b723bac95905b911e623c82dc8c6b18d416e4771985e0b723b6c90b05b91d9647b82dc818f151c063475f8a8e27d239bc73705b9070e2a381c2856b0ad416e46938d260b7210ac21505b91d6653d82dc8eab2e3c16e4753998a0b72242c48505b91d364e082dc8e8b263416e474193520b7239ec9b305b91c962a389e88e17261416e465390620b72328cc5705b9192e5f582dc85f30be416e45f194860b722f7ca5d05b917ae48682dc8bcf2adc16e45e3932a0b722d3ca2505b9164e5cc82dc8b13277c16e458792a60b722c2caed05b9160e2a388ac8b03280c16e457f93920b722b4c96105b9159648082dc8423084416e420d841a0b72104c20905b9084e10982dc87630ec416e45638bde0b722b0c5eb05b9157e2f182dc8a5314a416e420f841e0b722acc64b05b9149e32882dc8a43161c16e450f8b060b72247c58905b90fde2a38592876f194c16e43b58b020b721d0c58505b90d562a387548433151c10c421b8a8e086a170c56905b9098e2b182dc836b158416e41498aca0b7204ec55f05b9026e2f382dc8127156416e407b8a4e0b72024c52105b9011e2a383b6808b151c2f8403b8a8e0ed2008c87505b9003e2bf82dc800f024c170863d055e012402287530ebe00ec0088007008e003c18b82c711fa0364070872f0e7a12ac09f818506c60c7c03d84c70cde205428784cd0616169c1fb409385c201240498011000e003c3a6809d01360c7444187750e3e0734268808304c613241fb413786ea0dcc14c8306813b0b8402482af058e1d3404dc0d9008a011c070873d0956237a03ec15d06c501ee04d800f12cd012e11280ab044d012617082af00960b140e680490eea05243a2404b80921dd403e83570e1601ec04e84a30eca0044003800f00321c7c0da842709ba2aa44324049863a0b8415782c5039a01f403d809d09461d9425687590022001c0078019009219ec308871f0096073c0db81d30e822d443b683030532) (ReplayFast.packedGroup 6 0x28c3d585750c7220cc405876700321fcc07a8319025e210414281f9044a0d840e681d704e221442aa8551075614544c688248033172c00c86ad02d503d601e88470b96028c3d586390f8a20cc40587670fe60c641b2836301ea1e3c0938135039a087c0eb88510b8e057416380d90792209442c8b51071a2e720aec319126904d620a85ca824f0c6411189e681eb0a141438319092a2ac407a831502da11cc1118a14807b1d9c40588330b96028c3d5803d104a00ec0938bc90f1e016c110815d03f204d20aec0a30f56172c01e88250076049c5e4878f00b615d41138221059a11a440581d5039e03844be812b02ba20c418e89b8831702bc378818b0515049e01e88250b96028c3d585750c72202c3b387dd03f6049c4b182af05b605a40c8878f1336016c3a4870f01de07540e7826913a229f437e80b3015e0f1409583950586100433f41918fba049c428803d007611442518190824f028c3d587dd007a20940eb8113910a23ca01ec4a1007904460eb88f2807b00f44288111177a172a088c0a303ae1eaa01ec7c50b160e745b383528033028c3d587c5064e171c01e8847022607c40fd87dd0caa049c24482210b160e7452d8c4d166618bc292883d00320334088899305f612e4184833f068213ea110c03b1792266a093c0a30f56044c0fd87dd064e00f4423812704420cf41a988250076016c5e4878e86a71f142e3858b073a313406c8844867b028c3d584a10946209402d878e824f028c3d5803d022607ec3ee81f903e2211c1a9833d0816049a19ec327007a028c3d5811303f207ec2e588470fba20cc4058767073a00ec5e4833c824f172c228846701b2278442b892701da0434093878e86a7172c42380a30f5620cc405876709460cf63c78135863a03840978ac90256049c0ae86c48227028c3d5803d108e044c250882509461e3c02d83270aea18e411381cd0e1e0a0c3e285c7067a04d42a8433d807a211c08984a1104a028c3d584a30f1e016c1938575044e07343e285c70a2a11942a1411381461eac193803d0aea0d4c1d48639108e11443e285c70776209419e878f1336016c3878227050607341ee838d074a0f1421486050c12176429c85510c3218441fd80ed05b61f7432a8893097618cc65f811287f7114443088bf09ae1934344885687bb114452a8a9a8777162c1ce8a5b07aa00ac6268029065d0d4e19386390f8a171c1a9882514b614542a9435381461eac1dc833d0f1e016c3e283270b8e266c2aa870f078617641418b30867b00ec01e884708a20c9c5e484a30fba06464a5819100321f140f085c715aa028c3d58a0f063e23c41258b7306190646251845108b2041c07386250c9a233c49d8860807b0c9c3e285cb067a20940c8803d039a07a40f0801906a62d4430c889e86a7028c3d585cb03e207ec3ee8105124e05ae50f8856807b0c9c23480a30f5615d419e8825075621a41dd803d071a0efc348816a807b028c3d583bb03f61f740f881910c8a0c9c2348575067a20941d588690f8a171c5168543007a14542a781358bb2181409a826482d7028c3d581fb0fba07e40f88191064e11a43228575067a20941d588690f8a171c2e588330ece10a40b585d90bfe00f4302416b8c8a0eac2a78b430c2e2e4c0b58a670d920f741fe8721146a139a01ec7c505420a442fb801b06a600f21ddc1910c8a0c9c23480a30f5615d419e8825075621a43e285c716a2155428a86170bb2150c5c9838d09ae0efc214860505420a4400d834f0d3d0646193846901461eac2ba833d104a0eac43487c50b8e14bc41987670f1e12c402d83c307820fec1c683bb039a00942a1839516161b6c06c87150256064421943bb8852016c1d585750baa089c14182670166181453385d901ea2d0a19ec7c50b8e162c1ce8a5b145a253c3138525039a07a4197833d054218242208435066e2484536433d8b961e3c3f9831916d90cbe1ce84ad10790c9e193803b104a214428b80a30f5615c42e5883310161d9c31c83f703ae2a741c885370b5a16c42d788850fba0cf411582270506099c0fa86010c1217642a783ab108e2f243c78bcf0d82220437b84b30cba0eec42b86890d1605b437d832e877719bc2f288c1087629b219ec0a30f562144193882503ae15c428b8537110a1f7431c805b07761e3c2a78957067922164b683bb15290c9e19380d910a2028c3d581d7108b0b2c205c31d0b950c9e42885cb064e0c74205878f01461eac0eb8b6c881718e405187ab0f8a172c19e840b0fe6187e0eb84158632279a205c64f095a102c1a088d117f22c24336839710210cf63e2801b05420bfc19e432790a21f7405187ab064e172a205c2a1123104d605c813482772344105898311d104d6205844481471f1405187f30532172c09a81dd04960afc40c825d10ae0c742e585ad127904d605187f30f8a04d409d833505720bf420a84bd03660294422861f125d12f60b9817111fd105605187f30f8a0bf414c833506e206ac05b878f01c210543568856882b172c18e87c501461fcc14c893d0b5a2d8c132413b8fba04d405187f30f8a0a6409d87d9034a23440d5836904920c2c3e2824901461fcc15785cb063a0a6416281cd082a00244b341358b960c7405187f30f8a0a6409a8a7706de1e3c17e80e115ad04d605187f3063e0cd419b87dd0276))))) (q (q (q (ReplayFast.packedGroup 6 0xec42f384bb072d02b610f832703de1e24256821f07c60f841ed808f011a022c110848d150611440c880ac83df0f7410f41578ada055a056c3a102d617bc1d8856504fe0f54085806e80a702b441f841d083e014c60c884280a7014c40f839d032215a41da8049043e0f8c1f083db011e02340458221091a126c541878902d617bc3a0821503dd0886570821f8442087c23288428443106441b83150ad615ec2bc856d0f4a207c21e82210abe0b8c30342218786088218ac53904420c5420c8837087a0cf442184cd02ae160414887be82af145c0ab4419844214e41ce858b129e0f0e25c857e867b02b428c431587c60f841ed808f011a022c31b863b0ab6210a110c33d103e12a410f8843098e0c5457a85590c9a088219ec33d09520e742c5894f098e0c5219ec837067a15b428b863902ad0cf6056833d095214e41d0843d0032131c18a85a10bce157c060882f0d3e18ec2e8433d815a107420d84190912127c21d83fb105e1e2440f83b30c7615c441b8579067a11dc28c83c301ee210c02d87d70f261e9219ec579067915c62b8863b015a16242e8c5191085087e056883f083a107c32c821e8b9711440298191103e149c2c9c3b10e6915fe25483148aef19342558af48ae315cc19ec645083a106c19e450d887a1822110c82f0ae61244322841d044214322adc4ab150514e6029881e880b0f5c1ea8405001907fe32381fe8a6f18fc2e844938c922d620b0c4931189057e0af816082bb19140ae452d8aee1d2228ec0410dd50fa61f48a6082c7190c0b1413b860604ea289c4ad11c1144617f895c8a1b19145c9450b8c822daa24cc499170912f61a58a8084471644111417582ea12f227fc3030dcd13ee2538958800f0bf400344f9812e23e2279c58d1441006e359801a89e313fc35c41b389fe06ca26ac4ff09a9111627f844489df13fc27d44ed89fe13e200cc513003106b60d68018836306c400c41a7834e00620d4c1a9003113ae27580188993132400c44c7898e00620d7c1af0031127e24f8018894b129400c44af895e0062273c5110031110e2218018887f10fc00c443d887a006226cc50d003113462858018899f13c400c44cd89e60062258c4ed003112ae2778018887310e400c44a9899a006223dc4d100311196355801888831adc00c443b8956006221ac6a7003110ce3578018882b1ad400c43fb8952006200dc6a50d62006a056c053103e06441d0819107f601ec056440b8b7a24ca056c4cf003202b4029881f03222b8424d848d0f1220bc293869302d617bc228876516010fee26984cb062b005c00a800d0e2d02b6029881f015a12b41fd40ad80a6207c267801908161fb418a87890322006c2ac87bf015a2b84246882f07621d0422b839688170eec1fdc789099e00641eec49b15c10eee35982df854e1f620b5c52707620522029c2df0032014c3d283b9032214840b5884301361aac43e83bb076615fc1318627041a164c05243bb8d5629ca1a9c4cf003105ae16f8019017a0f72029c3b9083610642be816b0f120fec1e183bf009a014c05e880107b61d6c20e841b0816210c570801909560eec267847108ee20fc30d844b01da10540eb81cf06a5105616282c90632036446f87ec8817107420c80bd0a32133c280801887f702f420c841b02d61e241dc8489092e124400c83bb10860f7626785188777064441784510a4e13bc43080ed021a1f5c406831f09de1aac4c3416b8afa05aa1a9cb3507290cf623882218c2e055a0c8c22100320644193c81f05bf125c57041918322145c41b851505bd08860c885150a2e20dc11082df8f7e171c52d4221832208844218617083a02f401d881f02ba20bc3268b0c84430644308841d083e087e05e8688832302f40c888370ada055a0c8c1910f4a107c20d80bd02ae155c2b981f1103e163416f8221043d0b7e00c82df0f12126c3c48019083a10640ca8506862b126c55942df85be0b8e14e87be85bf01cc46a87be84470a9c4b242218b1a12bc470421f899a0e7445584a9129e011c228892c832302f42ba815682d71274571415d89222e4a0abc41b083e153a080c71d111d02b62e087588147142428180b309b101d6215850880d331f42e08c84803702f400d8019014601a43f687f90f021fec3a587e70936134c265855b01c2151c0ca8afb0f6e04ac03a85090fd21fc4056865302021f3c157888301de073400f82df03fe0a741958ad30f39049e4dc849b017a151c0708195058e04ac16588870c2a0ac400f81271062137449580a918da1be2093ca8b17e901a600c81270342126c55c8aaf00d2206c18b847a80d30c5c034410185722d6c53c80cf0a5901a600c81270936068405e8aaf0cfa223c1b289b904d20c9403488e30a8e0384234812b01560402034c019024e126c0d08ab9155e01a2093c0bd0036006439d87890f2e055c05e801b01461e543cb80190912219c4cd8451062e049c1ce846704ee03642de81358a462e5a093c01910ce114441086f314de028415c86550cd20c7c45d851d061903d617183e4814719d45ec80bd00362f144f08796807b16b446e401981461eac00c885104b2172a00cc03d0f8a00642e385e303d223c201ec7c50032171c00785eb0b960c745b987c50032171c2f181e1001e17ac47b8455039a012431983b71351006601e88470b96) (q (ReplayFast.packedGroup 6 0x8ec18081dd0dce217c221808485db18d41808640845f00e40038301006a08bc003846b03c61f3431a800703c600ec5e483010c821f0a117c1af0876051a01cc007026608bc38c81e7007108be00381df007104ce08280e7045900e6003823b060208bc3118431045a00e4176813306dd10c601a80e708e108be003822f0602105c21884718e3207743de4431800e078c3de42eb91d21a12116c30111d2234409e413b800e0c04116806d10be0bc2068c073095e0512003c2eb000e034409d43e789220eac2b983958c722bda1b3c06d07290bae1f383670416234418082eb028a01b4119839590be0dba175c36704162344180810905d622b41b7436786020d9c11e806d10be0e52213c06d0a350f9e099833504050f7e01d8bc901ce1ce438c86410e5d0ebe07487ba872b04ec1b7438982da140a16dc49f08a2193430442d588020ff41df41a7835a069c052413980e604e43d780470d5508ae1158bbc852711541c4428b825e01f4190832307c6061a115c6c51399088618b8b948413099c1f9416b8a5208240b540c38cf210041ca4059943e016424684dd1495016602c82d5064a1fe411082af091a0c7c26e80c30122073410187b103ae216c20785e28187016416a83250ff2088418f80c30f62080e18182028443287c02c8b7f0f29080e153836e81a30a4c46840c385aa1374246863d0185016616a832509ba123431e80590d1e03443ce82210121034616a83250cc2123426e82d5063e0c94101805907761e04068877a8443073447686d71421034635982a714960dd2058c0d116e902464418427058901662a482d506560cb426e848d0c7a251402c857d0162088404884930e261cc43098b050bbe0f7c21840b189ba1234058805f89ba1234280405980b2123426e863d0406152416a805f0a0202c6058850280bf13744a2846911c60cac196832504421bbc02f822b08e611c4169828b04520ef4280422b842a112c62f405f865a0cac11086ef0d960c941d7850b05a60a2c02f40598c7a123426e82d5128a0cac1968325045608843778aab05aa0cac196848d09ba18f44a2822b08d2238c2a482d308e611dc2258059075d08ae26e848d0db625e202cc2d506560cb4192848d00b208ac36d826384422b62101c54905aa0cac196832509ba1234234863d01ee238c4a2868f08e611dc1f382db0c26112c1d483af044207c458286ef0bb2098c2b5820300b607cc4be80210b25080e26e80f70c7a123423b83a905aa1a3c16d81f10a9211cc3098b050bb2098c195832d128a0f9c04887310dda185c10181b70ad6177c2cb8535001e14843d6454985aa1374246863d0a9203dc347847308ee0b6c309854d1609152616a84dd091a18f42dc80c383f615d42a480c30d1f186c16784728187030c16d454989ba185c2a4847081872b0406145498c22152458245b985aa0c94334868f0f3a1acc04c8c7d0b722d32347c66107761acc04c85b904ed198600d88650f6d104e03984ad028d0b5626e848d08d218f416a88e310da24ac347893901f6184c330865f05ae11c4137854d08261402373c441035e0dda36dc4dd02b51b66192807c8daf006c4324287850e2c1a31fc2fd054e18fc36ac44106e118fe220863e8da71104464463585fa083c31a46c983aa038c4414339861a0c4c19c896680d319a403486808d7b273418e881b0eee16bc2d886bd17791b162d885af063a1af65bb875d01e91ae62c788fa8d6f01b43a946b58b32165c35340258caa217c4fb889a8047009401182ca8d6303d416246af96562dbc10a828506420d82355c73d020a1cda353c573166d1a4e19b830c8cfb12c428c41ff814e07fa320c49109ba14da31fc85f0362001a304c4ab08f917de29383b10975152e32c82a1063e17dc3458195093617642a545f7863e0ce419b868b088617642f745f383f615d407b88a88bdf0a4430245d1835206c40524121864a04822e5c443003116a602285a1812e11122c9c28b0455160624883ab0ade07c45a4823c8a1b1644286457f8c9a12ac34e457196060dc40d88336837b01242af8a3b129e16dc33885ab0ca600240de88f68ad302542d44567947632522adc4a9098e30ca29cc1b105560dd228cc5591299144629384510b25130e25484c71531049e360821480a7014c09340f580a603d20c5c053031501f6029807c8983014c37d423180a608c2224c0530be510fe0298566884b014c212441f80a6112220ec0530d79106e02988808833014c3a7420580a608120ffc05303fd0166029805887ff014c1ff43f380a621da05dc0530175061e029818687cb014c45c43e380a621021f0c0530dad07ce02981f287bb014c5c543db80a62862078c05301e10f0e0298a9e867b014c561433380a60f92193c0530e210c5602986c885c7014c36c42d180a61b52048c0530121088602986d2843f014c386421580a61b120f7c0530ffd064602989ae8027014c19940098012004c0f54157951a005400b800d07e502b6288890c811f18641688552811b1304261408b887e06c400c4053817a087c193821f00a620bc246822080a7022c02984a10c5a119c31786270c4206442e5807b076215941d084b913e60334472405380a620dc0ab84a103dd022e1f1808b011e02341ed83e1043e08842468a83015a125c40f848900a620dc0ab81ef8a4e) (ReplayFast.packedGroup 6 0x2f43dc87430202067452b83c30f9a0414232849b03422ecc56241058572173c0f8864f043a1fdc39187250aea17642a881450a2a114448441018f721d0c1b1836114ae0a140c5402381e21edc2bd81d70e86008c18b82e4804703c43db857b03ae1ee43a18317079e29241628023071e207439382590f9616d42658595047503c610087cb020a0b343db877d02021f1c0f382430f720c5c07081930eba250416382cb024a04ac54583650562076441880ab01e1090e146831704850a36134894084870d940d08352840304043e381050efa1edc3dc87430981079e082877d0f6e126c1a989950f9505e62a7855304de0802080c10502021edc3be817903a31ee43a18353093611220bcc7cb086e278208bc11702f2027c4de41cb937214741588b8c82031f343cc858d020214940ef890908a6159a080c2b90f9a193c3cc8977020204f626984cb151104063e6864f069619bc15c810108ca30544ed830c82031edc3e58437020a04043be410585721e6418081d10f8e0414103813d03961f344d389b10e3e0aa43e941cb83a21f1c3cc81cb02721ef20e5c13d0f320414105820703e207443e3822f00220c0432081a716a21454514895f0e3d04f63cc81d10b1a1f1a082c79903a21f1c2c681d10f8e1e6418081e70c42257c121813d02120414052871f03be072a09ec925027a0bc2121c799060207443e381e70c42257c15c85cf017a01b427c891114521c7a0f3c301082e009c0368bdb1222079c38f422f86020edc287820f082e009c17c8bda83a31e6418082b90f6e08bc3de8073051a090c107848f084207441224243851a1e6411787bd00e6004423483010ada011c256829b0b22090a172c2c51752292415882b300460e4a121c24307aa0734505429b80e60c045e5801108d2011c103871f0b222522146c3170f6d08be3db8317017a1e64008857906020ae416687b9051a186415882b3072208bc1db820f004e306c35b422f8ade08bc353428d817a1e640088491059a1ee416382c5004207340e9828d0a2e15bc1d586a715d608ba146c79906020ae43db83b7041e1084013831f00da322c11e423b89a62a2211cc6630d4a20ea11ac34b0385086624d835282d7123c0b541ed8a4a1ae2099c2ff000e234410c891902660a5a0ddc3b10aca22bc0c084ee830716f441a4145981e1fba09dc3d90942011a098c4410ba20dda06bc49f117d034615c84231859029e03d85aa80c312b41cf8b6500c101ae14e89a080cf0ecc1704013871a1a52008c013002100ce01980110caa043418084a500ce1174446820b041e01ac47580a501a2060c01d8a3e80d701b40d6814480cf004425280330caa04341808be1138e06b417288ea80671c14008401386021954086878b1262083a008ca23014e0c044d3801311ee0e143e180a700ce004c019838d00d62124180829d0022268401c8517062214ca009c0d70a421644053800700261fc206bc0a7060204c44d8809500da04ec3e188711816035c39c413b814e26c40368301027504c618082bd05761ce409881bb0766029c32780070fe20c0435080130f9106ee05381ed037626c20f6c073060207b409dc20f027609120f6c073008e12b41ea41bb8c620af415d89990e7104ee14d87c280d7029c32780070fe20c0415c834b03da26c42108981008e1ce40098c05018a01aa098cc0b0f85029e4278a1f109a006c43287c280270c0409d8039046a035c0988317058e036416281cd0ec61a0c18b8301059a0ae43f789b10212029c0dd8997092e066c05082690712004a11ac63906020ab430a86190b9e07c42a885d90e460c5c33d801b109906ee033843b0469019e033806d03761ce211ac301028e06b405281dd0f8508ce31c83ab09220e0423a861b08960b1c072863915ee2d0c23a826f0a3a186c5c6422f84de147209ec3490149035e1808105027a039c06b422d96a215bc28f86ba81af0af4492822d014a035c1a4862305e904f631c806d020a0c040f684f901ce04f2098c63902620c0411789a7105908be15e80e7020a233c1808683145213e4116c14b124a02920eec28d13dd06ee15d89b082630874098817b914e1ff43ab817b045620aa0bdc6d70f7905361a9882a827704343f741318602225c3de80850e32081c0ee823e810b019c6044039860215ac2b9856d104e00e448987bc807300e40f287bc8073019c01c8719020a0af4036830101ce233c0428235143a18840a68566810b01b4180808502f608fc10580a4810b041415e8301052a08cc60d817b0c46039c06b40398602081c3b7829502120d241784007800e00e411c8301027604c41b34039807206ec0038635060224c41178085006a078c11680ed021222b412281f10f860f9c3de41bb800e0c040dd891f115a04ce19f8900810b0a9c117808508760c0412281f1026618d449887390e320c041f380ed045a11ac1ef4085845e04cc31a893111ce23441808085177203b4456891f048a1c6439c81f107cd08be31a8931008e04cc47388d1060212b44a48bb910d622b448f40398b2200e2042c30105d500e6099822f00720214235872e810b001c0ee846b0f9900e611781330c6a00ec5e48039000e021439c81dd0f85021634181330c6a00ec5e4800704760c0417681af08762ee404283f109fa06bc37384410b96217a042c1af000e))) (q (ReplayFast.packedGroup 6 0x319a0a7c5c1001101fe337830f029e2024052807f0bf90e1e2648386871f0eac1af43898b9a00221c3c47b07d90a8e151800887031194255851886f301543ca83730036028418f83250efe0ae433486810b4609da1b9c37306a6245a1b9c35316c10be63b6800883db114422a829307660be40f643678b8e00221afc63909ed05be2f7800881fb163407e416386321b620afc4e1065a2bec0b1815f02dd0d262548cc6867f131c47a431191de169a184c70b00110bb60f0800885d730f4318845508a6104447242d9802e003400a8386811710cc33684b101150b46294838a8577191c5c141e583ca002205fc60718e2111441c8097017e0ade48f821a85530eac3f8429b89be1e9a14cc3ab092218f43088613142e2d420aec61702b90a3651c800884db28b4004407981da01e2121c66f12b508e615080088117022c485422d8dba24ca106c30300120a644e2885306f107d614c800883bf127c45741db8f522f243bd41c18f3e1f440198782837300445e487a882f309c4136405d82f2017436786ec836f21e4004419f997a111203cc14100f2050a033c52904260edc2c28066831b077c0f64183841a08f2078c19f085e1422004c0f1063a00220bec18d065a07d20b0c4af035e051a082c2530b5503d6262817d09d9002607a80090f6a0abc0b087cb020a0e7426984cb058a060c54481cd15e5058600487b5055e0b140e680f5020a0e742c588a50a89041600487b5055e0b140e682c701ea04143db8a1111b216442fa80e10ef903d612187cd045a1f2c07a867b020a1edc35686570676258207ac1050f6e090c3e686ad00121ed415787bd038215cc162863d110e008406c822d0f9603d40b084a9098e2a2407080dd0b2a15dc2f2877d0f8606bc1d581b90cd60e345bc81b683730efc1e08429009a0064592813e836f04143db86ad00121ed42b987b90e8606e434c869b13a2135c18f86e902ba283c0ed8617083d03d608287b704861f3435680090f6a0abc3de81c10ae60b144438021045a1f2c3dc87430cf619fc32d865d0676038406e877d01ea06dc1fc87c309aa193422884a309ea261a116c24304721f320dbc1cd020a1edc00487b50c7a1ee43a18425045a0eac3cc81b713aa236418186bb083610ac2c040db8bee149c06d424380121ed415782c5110e090c50889e10f9604143db80e107761df2121c1cd13c21f2c08288ed0f6d041607187cb020a1f1c3a187b9045508ee2328576820b0a6c121852f01c61f2c3dc828d0f7a0704254823b0cf62784544865b0cba1f3433f833308ca15dc3e183b3020a162214dc23b01c61f2c121852f0f7219fc33d859b0cba0ccc1fc84d4820b15cc082428d81c61f2c121852f0f720e742c5894f15120fe418d8b770cf619fc32d83328487038c3e5823b114a131c11d84b30a5e038c3e587b904861ef40e0867b0cfe196c0cd80750665090e11d80090f6a162c1ce83cb0a8908ee0718914844f167c57e420186460b620fcc35f06ba01f20fac0f302c613840b741ef8ac21a8a0f5c525057e18ca0f3c0dd03dd074626b815c83930b5419941c183821f3424b8353143e1f2a0e0c4910f86125c24483b909561934457803b0c9a12ac2328af5013612a44aa8a888373073400487b50c7a074c0db81b9039e1f1c4b185510f32163418f85d914762c5434d416180121ed424f843b0f8605843be40d78c9a035a0ddc65b0cba087a00ec01d0042089a0d0c2b713d5067614b8a068317073408b41458c7a15d44594129888206bc1bc41278dfe0b4208bc57d15750406220802386e60dc40d482968013002419a802280130024078c7cb01c7006c4254009801204040114009828a03c43e68799001209643e340db88a212840dd40098b5a1e6415c81a101b6162c1ce8a5b129e313c2a286210c4e070400481eb1666266458584a1022e070a06dc52f0b5a067432c80bd0f721d0c3de803b03161f0c228865517921df424e805b01b6038c19985b309661c9c0948903039a075462f88f5103a1134542854281c710041fe83c481b719542288659017a16642cb85510d161a240f881f503f205b426b82fb08fa03b424f897d0932038c06d812683171ee424883ab0d6a0b5419984e314b104a601187b90e86250c32a877d093a016c2ea822703e207d40fc82fb01da25f409480e301b61b040c541a18092263c00785e30a7a002423c83b316e617ea0cec57d0af615d43de898f0f8d05160788a350f9904f615d8bba8203001c0a240f181e20402099c29706e90406011813d151204043e3866f0c9e008c1a086ad0d3a135c4b085c50266296c48487bd088e11440ae87c28267008c15c86ad0c9e2fe41a089610d3a08e43e581c9026605165e2877c827b1ab43358bbe8203008c11c87cb178a1df412c80070f3103c6327802306821ab4336869d098a114c32783410d5a1a7415c8909039212f2011c0230f8e03c43db87b90e860c5c08087cb081e0d4c26984cb03362a242918a5b0f7a125c4c841018f6e0c5c01187c702021df409e87bd0b160e74256844f129e07345af83c908ce17142298a88827b1edc18b80230f8e04043be80f10f720ee42be867b126a19fc32d865d058a16b419981cd0bc600ec5e487c3092204161d582d482031edc08087cb0036074409e87cd0bca1c8a080c7b7062e03c410e811b0612) (q (ReplayFast.packedGroup 6 0xb2c16487a1062e0ab400487cf04960ce206dc0d7081631e2062c48d0fb6114424b87d509361dfc24482590fbe035c61e844f045a03640e68aa08173087424687db08a2125c3ea849b0efe122405c80c50f42041c073813f11a630f4182836d0fbe075c06d8111977a1f8a06dc4cb0b92248c23340c580de1f443a384970faa12343ed80c50c9a1f940638a1f0fc60f943e7800901b624143ef40c7871a0e7408887de818b02e424687db08a2125c3ea8489025a0f1c0628c3d01b200244828a410fc503163ef81d700de15d424687db092e031c3a380c4818f14ac63c80c6825b01bc2ba84970faa04b41c6839d0fbe145c58e412d8912125c3ea83d1091a1f6c24484510976101c00b81f709a9031e12c87e2817301bc24b87d5091a1f6c24d877f0912031c1e6812d01721e82096c0e716f2116205cc4970faa0f3403780c70fa21d1c24687db09361dfc24480b90c9a2de43f2812d08fe12e41f287cf0012036c3ef81e114e9036e12c86670fc502e624b87d5079a01bc063848d0fb6114424d877f091222fc096846680df12343ed8451092e1f5424d877f09120ec4293856509f6042c4cc87a105a202e4037821105c2158c06d40b98912126c3bf848d0fb6125c3ea81590f36149c27d87470f420b4405c856b076a1f7c0eb80c585ca22f465440b98912126c3bf848d0fb6125c3ea815908a21594085852707620f5c04e8149056a09e413f80a50172031412d800882b3149c27d83b100e6123c0b5894910d5051617480088267078c004411f8882135c267819d0d1903c61bf83830aa501a603480088187226400440a9855e281c44a404f855e03c40e782c480570abc015804f01861294234811b03f615d431e82cd01522b7c18f86c3028a1f04308851f09ae12ac26780f10d120c5c3fd81af088204ca08ec39d058a221c0e680d90a862de440885bf05d503ce1a987f881970a4400440c38196011c06187630012201c027802b023607ec31e8a0f028a0c7c28f80f106321fc40d78441113103c615782c5110e07541c940c3801203c4015804f0c7a15d40fd8b4b01861fac0d780f315f2283a079c44108ca1fac0ac882c81e3013c01584af087a235c50781450ed20c7c308889d0fea1104027802b0fea232c44c40d78c5a266419740cb808e013c01581fb0aea18f4065884d169620ac257843d0ed2235c42d40cb809e0d4a00ec1d7003a08c2027c04f091207ec2ba863d028a1da42aa88a90c220ea407680d70f82135c34480cb121e2172065c1450c2218f4027848901ae1f0426b868903f615d4454848d0c3200ac08d84970aaa0eb438386e301fe032c06480ed0752114445f894b0c9a20b439782c711060c741ce81cd10c6132c53a800881af07ec2ba88a9009e12340a286190c7a00ac08d84970aaa0eb438386e301fe032c28a87691092208c44181cd131902a62ba8872809f07ec2ba863d11521b0c0a2855510e600fc0b4851f009e0c8406b80f908de02a41ae850281532af411486c10152085206bc57510e6013c0a2851f0c3207ec454863d0aaa1b0c015811b064205a401f81fb0aea18f407880d705c60c5437087070a1203fc1d680cb077a221c1ac822881e318f40fc835b157a1abc16381a10d81035e3728286809f035c2ba887303f622a40b4803f01e20734027801b145d03c6112804b04d2098a027c009009e0c74078404f81ae171c2ba8873063e0514308863d00561fe4150825d01e60dd4356886300b21a24027884c81e7092446840f181ae051428f86110c3214540fd8575115200fc31e86c30056046c44381a1003a1afc36f80ff084a19ec16281cd081e03c452d882a81e323b448d87ea81af0514308876901c6216c33d876901c60c7442d40c3828a184444e404f89ae128c3e0402b877617cc015849b01e207ec2ba863d192622a436181450aaa21cc01f80f30a2a147c08f826907860eb402d852d039a013c20780c3159a307a061c26901e600fc08e8bef04c5013e0fd857511520eec31e86c30be600ac24d85551926051428f88730c2203c4297804e80570eec16780f10a5e07ec2ba821d0c7a324c45486c3028a155443980ed0c22147c1d4804f091200ac24488b108a2218406b84d70d122992027c57503f600fc08f826901e6030c1d687030e0e1afc18a804f003a2ba2061c26901e600fc0fd85750a5a030c08e826306ba2622061c05b015e02cc4c483c5003a1b1c38082c301850b3e1a980f1059e21341dc803b093e11441dd852d039a03c40fd857510e622a43e0831f01da133c27584830012103c3128a55074623d451b83f4859f0d4c415858b073a131c4a784a9159d03c61dd80f103f615d431e82cd10e622a43b4855501da03dc1d48849059e035c63142cf877603c40fd8575115221cc167821d059a0c1c1e040f1893607ec2ba863d192621cc45486c3028a155401f80f701e6147c08f8269078603c41d643c38e061c1c35f8315003a2a42078c0f103f622a4439811d1315047e3878abd1645047608f811d003a2bc41348190878322543b4831f02021fd21ddc0e3028a18443ca867b063a1e52015c58b00550e4e0d08b26870f1acc425424f849e00221bcc3790f010af614982bd0c6509de1c38781066a09da1c3c3790f2e0d2c13bc009147209da1b9c387086a10543cb83730f010e1e23d8387150e) (ReplayFast.packedGroup 6 0x1dcc40b823b00120f9409082c706c60ac4159826906520fcc05582cb02460764418431382360b9a12bc19301c20c5c4a08269059604ac5458aa303ae02ac1f94135862e131c12b84a9023a038409a423b892a2654426823b061f12a4175c4c7159d0b9e26584d3023a0d4c0cd824f029e0c5c1b2836305060c7c018830b046202540a942e1901e1dac09786ae85b7039406e841a80830fac1f4403f807e01044d18746806300c40f442c38b120e041d9429f8cde002214ac1a10a420212053c24f014d09ee232800884e72ddc1994267898e0fec1ce843d0b16235c4a784a905b1095e2db85c50239094e255800882b312b40ac41ed854e11040f6420d93c20024356820c848718ac4da404b86620f6c37b8c5f009508ce32c8637088214e418f868b0bb228d42d68232844b110429c407f869601fa0cfc19f0bfd07ce0f98224827704ec1e941ff83fe0a8210cc5eb0abe0cfa0f7c2730672085a06dc84d00b21f8a06ac4530572297a045c39d0732114c4a78c8280f70864415807b0fd6022c00486590c6e126c12184c70e56110433b85ad053e06a203dc49b0486131c395811b1162114412980090c9a12ac16d80db0cd600ec03d81ef01aa18ca129c21900aa20aa121c49b0951009617e802481ab05fc17380d50229022e24d8433092a122408d833b0cde15fc4588243086619bc19d857f0c4a18c415f82c10d3a022c39c839f08ce12a4268802919060f440238484848710cc40c82430c9e092e05c85d1026d090e219824304f60e0a11ac51f152d08ce22182ab0c0906a6061819d0462094c0d48b9e83db06bc43d416b866e030a09cc3ab15ed046622884a1187902ee33e80088147129c03985910bce149c1d880bb08ae1012034c47b09922b2c25b8680806729fc189830b02fe0462004c23505d601a43d9831d006627fc42e82af014620b425680d70011028e03487b3063a00cc4ff885d055e0b140e6811b10361ddc1d4875d04cd01a60b5885d0146218c18e8069027200ca0b5c0a30d7a218a09cc3cb059e156a05dc52702d5028e1a9806985d61af418e867500660abc42e82c5039a1634227806909e20b3c2c6825503420d9c12d82610b521802034c85d063a00cc15782c5039a16341668303054e1f4c123823f00da09541b3825b06aa0b0a019c06910c600cc0f687fb063a02ec3d987e510361ddc18a87970022123409c882d0cf6066c5c080a10cb601d413480a2827302ec3d987e5062a1e5c034886302720b820f6c0bb0fca1ecc0038234828f1dc4287820f00920edc3a6895f03d900ce1a9803319221e5a019c0331482218a019c86305c21f9405d87b310c6051c41680d9063a08bc01c822f00660c0421d8141124a03b4119414781b21f9405d87b3006611a41808863095e01cc0a08347076e1af402386cd10b905060d38147028201b412b41b18af60f3a05dc7e501760baa034c01b00d1059612785aa817702ec3fd83150f2e0c7433d8657036204b205dc31d0d7a217405e80bb050a0d845de867b039a18441d4857502f102ee18e819710361ddc097867f16ee0f8c10a836302ca100c05d4235862a1e5a0d8c22911a1067622081518ba2030a018c1e70062270a0a5c441020306c408040d395aa07e415f8b730d2606740f3407f857219bc327822904960c3c11a807f01a625ba040c2c1061a0c3c05c81510296029411882950102078a1d4c3670bc50e4e228893687070cec33784330ba21a741c18a0482d7123c039816b09f621aa1c1c4cd052d0db621c816e86bb068428641cf839e0ac416242678c72317c01581fb141e1cb402789730b3a2d420c8c1cf0321045e21781170baa099c131435b825a0ae42c340bb8cf624d433f865b01760b121acc18501850ce62d08602865f0cd406143198abe1b4a18acbc505d7038c43142e988722d3a171c0b903cd0b8635e885c83630cdc0d8880484030d9c136853d189a00d441e40fb81f6080215bc0110fb5091615b8244823b005c08e42cf8b1a28ea161c08303ed047600a800d0a821e12004c11d001101fe03f800881fb03f40044085810a00220eec1dd001101ae0358008856b15c400442a199aa002214fc54b00110a764378008852323f4004428f8e8a0022143c463001109e6328800884e31f84004426f8ca60022132c755001104de09b8008820f041c00442618bb60022044c0890011097e279800884bb2ca4004425b8ba6002212ac5f1001109361f78008849724a4004424992f60022118ca37001108b65068008845324bc0044211922600220ffc5bf001107e6125800883ef097c00441e984c20022040c0810011079e12e800883c7099400441e18b7600220eac1e90011068614e8008833b0a7c0044149835e04b6147800882230c7c0ff8336820f14ac12640db893e236a063c303013e069446340b984920022037c26f04e2258a00ec2af017a25d40fd801d135900be246849b092e1dfc3ed87d508a2266403784970faa126c3bf80b9005e1e6c06287df0fc61f443a381110aba074c0ec831d139a275c5bb81e6818b163c289402f81721e6c037848d0fb6114424b87d509361dfc2448c7910aa1f7c06288f3071a119c00480e7091600ba062c79b039a095400440b989361dfc24687db092e1f5405c80c50fc6036c3ef81d700de11442448c790cca031c23380d901ce)))) (q (q (ReplayFast.packedGroup 6 0xb4c18b8475089601fc5888215132e10bc36840cf86260c0412182f1164a0022066c027109a0c543b987b100221f8c1918317046e135c0cd80c7892e0d940ad83f28183094c1e440b181360f1a055c09b07020f1a04fc341077a0dda031c0b9061900d600382fd0f2a200c2a3402983ea0dbc36a802901ce0ebc0d588d1034a0afc128830b0d2619cc0a9402986de036401480b7006a03ac06780b1019a23fc5e987e30712284c0f14035812a002c01a806314a6027c3ca818501b2126c09280ed01561f8c4b488fe81570b3410d852080530dbc04f80a502ea05c418580ab006a00a4123823d06aa1482055c36f013e02940b8881502ea1f8c0b9817701b203ac22a80b1053e016442682c3090e220c03b803b039a1484123409f812e027c0d9406d80da20ac00387e31106037407281ed02aa036400387e30ee6125c02c8bc109b6213421582050946230a036c0070fc6220c06c830300e6058402c884d094e050c07689a303e2088a030c85b004e1dcc03082e50ff2205c3b981f500da0abc3f1800705fa034419a820b0f2a0dbc02985d080db1fe40fa81cd058e01b4070879480db20ac3fc83031341018601387f900c201b415780aa80db01841dc806d137e1e52055c6350fc501b601387f9000e1f8c1578887058a03640e6802d00da2132016c1f50606114425184ff018e0294016818280c30ee401387f900c21f8c1578887058a03640e68b950f2a01b44268451094613fc06380a50112026617b846680db01640f6406190b6145c1c883b9043a009c3fc8817059a001c3ca807b00c22134012c655000e1e5417e83350572009448e8347054a03b42a3813080c3145c2b781bd0bba072a013c0990ee6205c42d8317003e1e5405586d90fc60f943d88011060211a4013814f0a2e011c03082910d0e06f2030c3010ee620ac17284ad00e607345e581dd045a0ebc3dd8bb500c20292013c01f0f2a0c5c3b9881701561b643f183e50f620c04008863706c60d840c280af1452009c28b8baf00da20ac1728413039a03041d7406d852213941f94027876e0c5c1b082830602083c013806d0ef102ae00f87950af615b43d880ab029f0c7c19287e305721082055c57b0f6215b41ab801f0f2a15e441580a3109a01cc18b87730c6e0d8c1b08283015e1de43f182af01f6053a04cc01b06ae0262046c4511332060428880ab0a4e21d4168808c82af0c5c36c414f84ea0fca04cc4d30132132c0a78156870712a45e9401987d6006430284b9079a0e0a094c2970251100621d852f07ee0d4c41587b108820fac3f182810c16176442685ff0c0211442688297021621821fdc3eb0c02139c3014037806e1e720bfc2ad004904761898351078d045600a82d904a60c5423e8487094a0f0c0bf811d068204521fac32b06521caa1f5c4c707d609321f7c253062a0f2a1f5c31d11490fa6129831503bd0f3e18983ce85d70d4c17543e7898e0472140c7b100561f8a122c281008a09140368343868a0d0c05243df84f60f7a08ec11d15190f8e1958329198d0f7e18983ca87b70c4c1a083c887a30cc4313832b06520b6404e431186e20dd4468830683030e4c0c08510833f0d4c18885c3001e10342af819e840f0e845b84145845a071a060c207095a01cc0a2823d02122ee406082f084fb026c4a3414188a2127c18a825305862182034c7f9119a01a201bc21d0cc21fe413e814107a20cc404d83df07c60f9c0078049131e02740da80410bc614f41d981ef006e30042fd41418cc21fe412c87f50092003c10e8041098e0504546427d8cc21fe41ef83e304b21fd400783db13c20cc404d83cb078e02ec1e0825304fa17fa1edc049001e01041ed8a1f013509f621e844308720ecc0528a8d04fa192a1f3c2590fe90f8e32b86610cf61fe21efc5ad07be0d9c3fa43df8af6075c52443db801e296c0cf43d986960a321e7c34b078d06060c083ce87af0a7c1e442a3854602921eac4d103c205ba1e9c39f078d0e3e2ec838f01350f4634184f0879f1a0c27740458d0601121e6c68309f90026351800887971a6400443c98d3a00221e3c69b00110f0e34f80088783133400443bd886600221ddc56100110ed62f68008869b0d34004434f869e00221a2c34500110d0e1a1800886a30d4400443b189ea002219dc33b00110d061a08008873f17a400443998bca002204dc09b00110e0e34b800886970d2c00443818d5a002219fc6a500110ce6354800886631564004432b8cda0022194c66b00110c5632680088627193c00442c3894222d2159c66300110246157809082bf190c0af4291892214da0d4c3eb035109d6195876080a7007c029408b8c5a022a09cc6450271098631d86b4837b19143534141801e06f207dc64901f5034e17680d280cb0c040a0406180ca0182068c33501a1023e307808e84af12744c4423b8ce6116a053c671014d088615f8290807300e42c141ff834209820c9c0071849048629181fe81fb0d9c07e40ab8a4e13ea03dc49d00f501fe18b8b90809f02f4027401f932a0c4c40b8773024202ac297831701c2064c22480091372088421f82cb058e04ac33787e304ce007c15882c300fe087435d413584ea0022091c4b100110486055811b093a126c09a807a815702ac1898bc510b502ae0c9831706ca095c24a849b132a064c070831706a6) (q (ReplayFast.packedGroup 6 0x2cac11583f30ffa02cc03985910a12090424681f1100e03c40514175860201aa0aec21d11ba16bc2d8849703360c6c4cb87330a0630845bb826902a705b420c4151978a1fe2058c331016104e609881388283007c3fc4139826e04e43d881cb004104e609b8139102e1dcc0008021062e075c2bd8bad05ca125c1c88891103a066c5c08bb3014104e609b861f004104de0ee87f881970ef409c40c1862a0302000c001077a032c09b83c3073e054209bc3bd07820a5c26c8374813f0c4c1a082ff035e027a085c399098504260d783bd068a0d0c22181ad04a60062065c33b000102ee19d8375052e0f041eb409f813e0a5c1e08109130a0f6a057c29f02e901a611c8a2680bb0ef419d813680030d4c034801f00021e5401cc73b0f06000e1158020800300e405e80af00d2032c10e802104f605740008469028207043a381c8800309ec0d0821d056e0ecc0008183013614840fe827d081207841e8820f01762a62000c56d0a2e010c0e4837f0002000c1be87fd0922017201cc0cb004200e413d815d02a60fa4085803b0135054e415884d071e09ec0a9834d069e029422181aa82a709ec1e183c109a206aa01cc27b00d2032c010815d02a60fa40d284a9007600e416c415383420ecc0db81530662060c04d852103fa102404e83d10c5e08120a9c2af0c7a0b342b6803f01f608ac1bf837d0ffa293c24882990d22054a0dbc8070ec606da102c0bb0662026c290877518e22a920fec09b0a42181a03ec31700f906b60d685ca82b70c4c0ad406980d2077601081cf8e961f9c115415b8416056a0c1c09b04c9032e06581830042032c3ce81cb8e7e1e7c0e4c31b18c22ef40e981d916ee2f3420d82db12a106de18d888718c201fc06e8b1116ee2f3410f40cb819604541a98317036e02be3f180af06a60e6418740af84f602ba0dbc9ff0041045612c8020821706942528253062a0fbc314832b0902093408a810b06d906ae1f5816e834f12a41f381a586520e641f7418987320f041ea411d8c520fba065c02100d2075c18e80cb16da1e02065c31d04f6131c254843b151a0ca41cc83ef13fe1f3c189811d07be0f1c0d383c109a2032c00c411d876a04720c1c3530f6106061b98794815f0a7c1e74039865602ea010c02101c6216c18e8039178a0602010c039043a038c42d8021063a02f43fa801f03361e4405780110cfe12345bb867b0a120d9439986130cb60ff4059826905361062057c7f50042038c057885a82cf0a7c1a683d281eb066c18e84970cf6142432d842b04e619fa01cc0e310b6287c01c80e310b62f143c880f50fbe058e17f816187020a7207ac16100721eb41c0802102e208e40b18a0f063e03d414f8815078d058e1c083a1040e31c405541618072203c071885b0f5a1dac1c08021063a209c24b8b770cf6275c0e782390cb60b6c19d8375030a01d2086c18909d100e6071885b143e203c071885b063a00843d687f50ed600e41dc81431092007c3c881610626043416184d70cfe04bc33d8b3907fa06ea0a1c19b0cfe12345b78b770cf6142432d83fd083900e63b5880f01c6216c010819b063a209c24b867b16ee073c4eb85090cb610ac16d40218042038c50f885a8043050c01081630072059c01040398042050c01c81638fea053e1de82fd027307d415a40398286008400f87910022209c2488301029e00e409c40218fbe038c42d831d00421fd40a181f5110e1fd41de814301b203843c88303119610ec1bb84ff068500865738143004205761f5835c8043203c3b580e310b6050c10e829f063a02f4413818302ba0c54198884914120eac03f88870eba008411a86ba82bb0f241e384d704a6176404d884902ba06f20a1c7ad034a06ac1a083bd062608e40db8791039210f40b1814302460e641a441c981c2209c1ac8256836f0bfc37341ab834a1eb43ef81ab02e210f40a1c3bd028506ae3ef87ad034a0ef40b88239098e28c41fd8cc707ee09ba0d2c7ad0fea05840d2816795ce007c3c8814f0282011c21e84af06260a7c1a583cf07920e7c1cc83c102460e5c0b34141821a05020d2c80f01c6216c18e8827133e19fc5bb814f00760fa4424849104c20eac0e4414f81c6216c04d814e82c31fd43d680e310b6203c3b587df063a0a2a09cc31305720d2c0b082f301da07c409c40af815e1f7a0c1c317101e1dac18f807c830308343c8417586760f220b9c27504c505c62ec802b013503d614f83c3078e0c5407a416395ce0f2425483e282c30c4c1a582f482b70d441794063853e0d3403141558776029a098c33f109502be3b58317165604c41b08363015e054a098c76b101e058c0ad829f062e0c7c0aa81a306ca02cc0b8816102e600242ec8317110e01fc010801f017a037433d85090d76184424b848d03fa155c09883ac82e70c54424848d0a11058605981a302c105c6059809b066200240b0c4d70a09056e18b82e082ab0f745c04153862e321c4b1820906c1053e18b89e1066209ec14f826f078e02ec1a7834d0546331a0a1c23907d61812098c7030e0e27b437180fe81d7117c1d288931965034629182ed05420af40db40ab8662026c1a183d10155033e31d863d00221f8a066c0cd003e1e52066c56d0c72145c0bc83b90076125c29780270f620c7c40b8773019a15bc1d581f106be176406787e30646) (ReplayFast.packedGroup 6 0x206bc0d7000105ce17c800081fb03f40004171854200020b0c25b0001057e176800082bb30f40004159851e000209ec13d0001052e0f58000827308bc0004137831a000209ac98f000104c61d48000825b1ae400041298ace0002062c0c5000104964a98000809301240004117850e0002007c00f000104565268000822707fc00040ff84be000207dc25d000103de51d800081e7235c00040ef92960002072cadb0001037e47a8000819f103c00040cd84920002063c8fb000102f660280008163000c19940ad84da0002055c95f0001029e10880008147162c000409d800616ca04dc3a30001026629d8000812f0e9400040938a7a0002046c53f000102262a18000810f1494000406d8a460002035c3670001019e2c6800080c30e7400040538b1e000201cc88b000100b600083310092003c1b3809b075201040f781b4800b0014014c2550001009e00080490542034c0538b730526024c319402586120002010c329002d00260008441001e0d9c11c82190c0100160008049001e0104198809b070202ac1e881b5013a0f2c04b82ab040e085c1d983b10acd000e297800180420014001837d0fce00040048783000e1e7c0eb88f306b500260028003178a038c40b4001800a000c00087d10c6e0abc0718906800b000402a80268007000c07180010e5202b2001c003000a00241388943008e009409681850161009601081b904b22132004c00506b6000e0048003003b038c3fc4009804200940eb8bbd0012038c3f14009804a008401f81d7177a001408d801d110627fc07280dd00520e1c000803900b22134004882a8053000431b8039004215ec24b8bc102be10bc0434025800a0e1c0008025143e1f8a012c0390002008402c80250ada287c3d8884d00c207d41818451094601b40e687d900a623441b489a1011200a404c402580022fa4000803900b2009450f884c804b0c0c0fa8001004205640128579143e018403681cd0fb2014c0168369005100960008a1f1055002601c808d0001001601c8001000a002407180390042009424d80a30f29009601c80010042287c3b98795032a038401287b10af6075c0354025800200e450f8795032a009445b884c800b00e40008005001300240718bd8800b038c000800500af287c3ca400580422f1407087e3135a1ec40fa80e10072065424d8001024a03bc01082af06d62f143b982c903a6001435f84db16fe0e9c36081cd025626b43d8863700ae145c2b6861d07c2197c05e4057809a1dcc2908067048220ac0f88057067a258a05ec0bd155a14ca05ec0390936065400084db0e12142205bc117078902c601c8b41000102b600080270ff1021e0b981f280a70c0c0fa8203063e0cdc2138962807300040298021007201540e7405380a600e604381150071021e0438039043a0d4c11c8441095202b421e84c707d62b3c30282dd0bb2052414040ad810e06bc21d8039043a02b417f8569025102b604384a906a600e410e8021098e100425f40a18ce20882043c0390042021c0eb831d0362318416582c516ee2f341be80e105621cec16d4087810e0cd40ce83830451021e01c821d00c70c1c0a540538002009c079403980720004029806300aa1e72031c053007200042208233098e12a44f283370351000e3a58002807300e4029800100aa077201cc1ed00a600e45b4863f00421f443a3822a80a70d4c000802701e61ec40f6863f00a6148425484c705d6093418c405386a61e543f18817055e00841b58441047203844418111039a092c1f581e680131f9c3a5805306f100060048bc500010026004802104b2000201ac33b053e08741c0823902e20c441e3862500c500760eb857b01410026004801d006a1dec0fa838106760dc201ac161001100760008009004202f4181879f0e7e08aa008c39f0c01000600480010042021c3b980350af6075c008849b032a0384035401187021e5400880ad0fc50046008829f067602c2008c2af0f2a15ec28b81fb003a182c008884c803b15ec00e4035810e1ec40048001018e126c0708035039a0a7c19d838101c2046c3d881f506e20dd417e87e3186e213418a83c902ee0ec40d9824d016e078a01ac8830069031e0438795010e00241c082df0f610286089801c810f0024039c339056620ea01ac7e3062600d2035cbcf148e0b2406f8b3b0c320ac45be406781da03dc1c9884c80230c542518451057500260988137003e04dc09c821d0002008404387730f2a00243f1830100220c5c033856d00e620ac17281cd00d501ce28b8773019a06f41b1836104d6068c0c783f280cf004423483010626026c033820f052a105c3dd400983421e54004856d0a2e1e5406788170ee6087418b82af00fe221c03e81cd03b2074c06e8321019a1b04002882b0e5a1b840398591048207c44d180ff0aa6154423682270bc1002604d83310336205c3b9821d062e0abc063882b02b22134246836501f6028418f8321053e0ffc59f8008818f0c5c0cd88170ee6265c03e8269063e0c8c14f8135018d021e09b813900020084043831b11ba14c44f34087810e02f63c180a38e7608aa043c15d11ba16c42d7831b03360d943998269043a2ddc49a82c5039a028c04387fd02ea1f42043c32704561bd4043828881470c6c05e8935058a07340cd83650e6609a40d0821d12ea))) (q (q (ReplayFast.packedGroup 6 0x411c806b066a067411280b900610026003821d0002018a003c001000e002c0d7846908760022005c001001e001c23488b1143e009a003c005000211040358239001606bc00c87a900ce05d400383030c02005c1bb4019800a06bc22083530c72129400c87b10cb205ac08f81ac8033001411c806b001e00ec03380ff01fa05d400383030c02021422c8377047e09141c284510b4a0712005c00504720004220800f0076002c03d88b10ef6019c07e81750306077c0c784eb07d9002e0028001001e0064411800b0f51009e0028353001e20ac3d8800b8ae6002a00cc00500020d4c00c857317d2002e002823900d6110403380ff022605d43008183071a10a422183c5009a029c12082fd06aa09fc10d81f70016020a00cc44106a6003c41587870f460c74070811316ae0b1c221817f0fa9005e0c782448003000400c8072800300640008163003200041c0801700d608e401387e3006a1ec2013c019063a24d416281cd06760b8c1884017800a0e04007830300ce0a9c00b80bf073e234200bc0050702003c1818067054e0ddc05f839904890006007801900020c4c0138381005200cc59d87950f061cec18e867b025e195c0dd896b015e0fe42628016805301ac00782fd00ce05d4089803902c21112000c00f003200a41c08239000200cc59d80350efd00ce3d88bc50ef50006035806702ea044c0b08601011a11141cf8001114500a6007802790562f143c34019870e00640138005001e0bfc01d8bc9143e20ac320884c804f00a4013402d810e057c0464029801e006400382fd00ce0a9c0c9800502ea03fc053806b031e025c03b8045073500661c38019005200140078a1f007e205c41587e301b60a043d8849708a2128c2ee8a0f01de1a1c19681990122033c10a80d318be03243dd40298032009e0078a1f10561e5459d87b0803300640338303054e0014035817503ce0d5411f401980ce0014007893f143e01ac07f8175102e20ac3f18795011a025c15781950c4e03d402881110101003e030800f014620a4269809309960062012c3bd053e0cec060884d0f2a18fc02e87e3030a2692007c1a3000a009c012884d008e003c1ab84ad005a00cc00282ff018a00a2019c005018a1ec42ba88170ee61f8c14081fb18aa283c037816901f2012a016c05f085203ca014c00506820c4c14f875e803712b400d4027801e035c18e80610cfe16b404481cd1779009600784a700370184051818c801f006c0128795109a219c0ca80e1001e00a42a3812b01da013419a8027000a0c4c14f81c2804f001403084dd0a0e10a4051813a801f2dfc00787e2804b01845de81cd014602b200dc01b004a19543ca80e1032a11442508026804b1e540708025005300143f1849b102e1ec41408c5500de220c3648a910321009e24d89dc804b1284228879501c2065424d817513ba1884096401b823203645204011852e004405240198c42005200bc31305720f6414f8aa4802b189c317806d1549003e17e813700a607d40ba80bd047e031c038838b04161884087400d888201a2004c44102d600640614005800a20a409a801b033d0016002800f0662012415c80d5053e18cc00b812102e20e240064005801e0014012800908760cc40248029002a1fe4016838903c22b3a002c00f000a00945ec8027006e00f4016c04900120cc421d802902aa037c04481cd00fe12a454c402988a608ec0a580ef07e1009e1988026804b003c012402780921484055817502b209e4094823b070900960148025005900560d783bd0175003e00a800f0012287c3b988170ff204e41f287b08033025422084430556006200ac00f06b60022007c00f0c6e1f44157890680130054004802707120784004829f002a0edc59e8015076e01246214027809205c41db82b9004e005e2298293019a084c0af8107002d002600a800904ee0d4c00f8669028e01244148135076e00cc41486690996134c0758b3b011203443954033870e1e72004c03300ae00241bc4057802a0edc0248bc500ae0e240f080d5159d015e00f87f90c6a1ec41db8049026a20ac070897d01da0ae406a8335051a0bec06f81f103160222019c057003e054400a8635004a2f143d88b3b1055005600a803306a620a40b9813500590106554884a80470c1c19d8022806700cc3ca8015003e00143fc4015802a0d4c09281cd00820e1c1bc4041905204d40b988130f362cec3ea403380662f143bf4033855e22840984027853e18ca007c00f143e1f8c3b981570ff100560078379003e0542007c05b143e1f8c00781af0876012401381cd02be05dc44187bb0526036416081030952119c2638b1b0bf60a5c00a80990462093c19b803303d202d409f4027801e01242638027159e037c0d24027809204a40f08121011202843dd81e10582009a007c059109a128c22880ef0a4e0124007804100d609bc0698888829719cc0a540b796d21e6a02dc3570092003c012806b026200a404981cd00120e3450f87e30ee61e5441587b100f615f402d817d016d06961c4808880032dec00040eb81d600020cfc19f000103d64b8800081a303440004003800603d2020c0410001048609080008347099c000408b81160002069c0d30001063e1678000828f051c000418d840200020c1c2e90001046608c800082ef0754000417583ca) (ReplayFast.packedGroup 5 0x5b40b487e317922e1c42640158002004400e401381c600140018001003600ec00880cf0f6220ac03380fd01fe05d424b808d01360054009884d0946115a00fc461028a1f3a008c0010022036433a85d68023007c2448011091a00640ae81190146022a00cc003000a003c24b848d0076006441187fd0eae0c5c5e4802f03f6013a00fc003000a18e400885750036007c011819b063619ec216819711ba140c03a86110cb605e40b6809d0086049a011c0030036007c3fe875705dd007e00080050aea19d43f3874b0fd6287c5ec867b025e19fc5bb81bb0e3610ac16a80750a020eac086401180221224035800d000a000c00d803b00d61224246849702f6208c3d1818d005a03f422c83848033000424b87ea8023004418d819b16ee19ec39983650a12196c059826911ba140c1fe8152802700141d5857300d6019c0d080ff02ea0e3404683bf0a2a10a425a81bc802300043ce80030002001406287eb0ae6019c3f3867500d603fc0ba816101ee00b404b808d151a1d4431784b317b219ec33f865b101202c443f82a905a9003e08d8002801b025c585817080130a6433d4003800600341a98008801b000400280190e761e0c007831b000600340d1827b00221e1c0d385730f1a0eac009877b0cf604bc0dd82d50cfd006600f800e8007000c00482e7001d000e00785f90f06000c3c3831b01f61dec520814301b204643c6401381fe004c089400980121e5200bc39906520f7a007c0010f0200340208150801b00041bc801f00020de450f8661001300040a040078952019c03580fd02ea02342638014800300040038009001a0ef404f400b800a07ec01585d90016003c1298315094a047423e400f86a62132006c0010012001c0068345052e10ec084400d801e0ef400680170472042c03583c30c0a048c1e0844308722a6400c80a4802f00140fd802b0bb20f0c0918253078201ac0b784430872029400b800b1906006603683290209005e1fa872b00da0412006c00d077a131c25489e5073206241e1400d8606032a005c0050ae618e41d58491072a023c16b8b51063e185c0e883c28013003400480070002002c1a9814f0f61003600080090302003c0038011077a01cc070802500450026000800700120c4c1a083bd0019002600080070012087418383bd02010046002803b07d222c2004c001000e0ef40048341062600360b3819c801300040038009016e1dea004c06b077a019c08980fd02ea110c1a1801107820f24313808c800f00040038009143e08e42208353035e00340a487e2801b02a4002400b8002003c0a68181088208740708257030a0cbc00640098012)) (q (ReplayFast.packedGroup 4 0x2241c2800b0cf61f8a005c01109520c4c26380210279001600285750c720b1c156861900860b2c1f281cd01e200641bd4001800200441a98461001300441a98003000a001c00884c7001a068c01d84a9062e00243b98817029a0f94567827b001600543f14009800600441f584c7001a10ec02a8bbd0cf6073432b80e508ce037c036839902c9001e0088353000a003c0068011034600ec00387b10e7e1e7c30685830f4600243cd81db000a0eac248800d11ba275c49a8b7701ba098416a86b080130014006801103461e8c3cf873f0076055c03e83e900121ea2003c011000d0036008835300060004002800d037e071c07480d9002615d431c801117b2068c01d87eb002e1f3c5e48c010fe20eac16386190aa600660fc81f10229005e0008460801b00441a9800100222f643fc84c7001a1f3c25489e1151a09ec00ac189002d003600080110346004c10e82cd060a0fac0028003043a004421d8c55001a01e2009c01106a6000c000879d003e00043ce801500ce004a00ac0010006004421d8bd90ff21e7409980150f9e3004032830113c2056a00ac001039a2f645c8401380060044263843b031e04a406f8b0a8023000c0028015002618e400d819b062e0d941b182850032038c0018005062e066c01d80110ee6205c41581871656) (ReplayFast.packedGroup 1 0x18011001a002406c80e901ce001c1a98317000a01ac00080f5058e185416581cd022e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470677 : (runProg 6 (evenMask 217) (s2470677,get4 s2470677 0) p2470677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h14 h22 h26 h28 h58 h60 h64 h93 h94 h106 h110 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470677 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4081,(R u1 Z7 1),(R u1 Z7 1)⟩,Z938,(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨Z289,(R u71 Z1175 71),Z2219,(R (R Z3206 u94 94) u122 122)⟩,⟨Z519,Z1428,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3641⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),Z2676,Z3945⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121)⟩,⟨(R u71 Z331 71),(R u120 Z1223 120),(R u106 Z2251 106),Z3262⟩,⟨Z553,Z1558,(R u121 Z2516 121),Z3757⟩,⟨Z777,Z1754,(R u101 Z2729 101),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u120 Z2056 120),(R u57 Z3011 57)⟩,⟨(R u71 Z368 71),(R u121 (R u93 Z1280 93) 121),(R u101 Z2313 101),Z3321⟩,⟨Z595,Z1586,(R Z2591 u122 122),Z3900⟩,⟨(R u65 Z847 65),(R Z1842 u164 164),Z2788,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z178,Z4161,Z178,Z178⟩,(R Z1126 u94 94),(R u110 (R u106 Z2150 106) 110),(R u57 Z3117 57)⟩,⟨(R u26 (R u14 Z452 14) 26),Z1374,Z2392,Z3427⟩,⟨(R u7 Z714 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2642,Z3920⟩,⟨Z897,(R u37 Z1879 37),(R Z2830 u56 56),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u101 Z1934 101),(R u120 Z2911 120)⟩,⟨(R u7 Z304 7),(R (R Z1205 u22 22) u56 56),Z2223,(R (R Z3232 u64 64) u191 191)⟩,⟨Z525,(R (R Z1446 u90 90) u124 124),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3661⟩,⟨(R u14 Z762 14),(R u101 (R u65 Z1703 65) 101),Z2683,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4109,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z995 u28 28) u148 148),Z2011,(R u121 Z2940 121)⟩,⟨(R u7 Z339 7),(R u120 Z1227 120),(R u106 Z2260 106),Z3294⟩,⟨(R (R Z571 u28 28) u140 140),Z1563,(R u121 Z2529 121),Z3816⟩,⟨Z794,Z1765,(R u101 Z2745 101),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u93 Z1051 93),(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨Z387,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u110 Z2358 110),Z3328⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1591 93),Z2606,Z3906⟩,⟨(R u65 Z856 65),Z1848,(R u120 Z2793 120),(R Z4012 u22 22)⟩⟩,⟨⟨Z182,(R u7 Z1137 7),Z2170,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u106 Z481 106),Z1381,Z2408,Z3488⟩,⟨(R u7 Z722 7),Z1642,Z2646,Z3926⟩,⟨Z909,(R u101 Z1891 101),(R u120 Z2841 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u110 (R u101 Z1939 101) 110),(R u57 Z2923 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1212 120),(R u60 Z2231 60),(R (R Z3236 u64 64) u191 191)⟩,⟨Z535,(R (R u93 Z1497 93) u94 94),(R u110 Z2475 110),Z3670⟩,⟨(R u14 Z769 14),Z1728,(R u120 Z2692 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4117,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨(R u7 Z343 7),(R u57 (R u26 Z1244 26) 57),(R Z2274 u124 124),(R u120 Z3304 120)⟩,⟨Z577,(R Z1577 u29 29),Z2554,Z3824⟩,⟨Z804,Z1799,Z2770,Z3997⟩⟩,⟨⟨⟨Z156,Z4147,Z156,Z156⟩,(R u93 Z1060 93),(R u121 (R u106 Z2093 106) 121),(R u121 Z3039 121)⟩,⟨(R u65 Z421 65),Z1355,(R u110 Z2369 110),Z3372⟩,⟨(R u93 Z644 93),Z1597,(R Z2616 u179 179),Z3912⟩,⟨Z868,Z1866,Z2797,Z4036⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R Z2191 u171 171),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z497,Z1388,Z2415,Z3547⟩,⟨(R u71 Z733 71),(R Z1654 u94 94),Z2651,Z3930⟩,⟨Z917,(R u101 Z1898 101),Z2858,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨(R u71 Z322 71),Z1219,Z2241,Z3258⟩,⟨Z545,(R u26 Z1513 26),(R u57 Z2493 57),Z3706⟩,⟨(R u14 Z773 14),Z1750,(R u37 Z2706 37),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,Z1008,(R u120 Z2051 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z364 71),(R u121 (R u93 Z1274 93) 121),(R u110 (R u101 Z2304 101) 110),(R Z3313 u124 124)⟩,⟨Z587,(R u93 Z1582 93),Z2570,Z3868⟩,⟨(R u1 Z821 1),Z1818,(R u120 Z2781 120),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z160,Z4153,Z160,Z160⟩,Z1106,(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨Z440,(R (R Z1364 u28 28) u155 155),Z2383,Z3386⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),Z1608,Z2625,Z3916⟩,⟨(R u26 Z884 26),Z1870,Z2806,Z4040⟩⟩,⟨⟨Z190,(R u71 Z1167 71),Z2201,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z509,Z1392,Z2430,Z3610⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),(R u60 Z2661 60),Z3938⟩,⟨Z924,Z1905,(R u120 Z2893 120),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4082,(R u1 Z17 1),(R u1 Z17 1)⟩,Z940,(R u37 Z1915 37),(R u120 Z2908 120)⟩,⟨(R (R Z295 u69 69) u78 78),Z1182,Z2220,Z3211⟩,⟨Z520,Z1437,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3644⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1678 1) 37),Z2677,Z3946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121)⟩,⟨(R u71 Z332 71),(R u120 Z1224 120),(R u106 Z2253 106),Z3263⟩,⟨(R (R Z567 u28 28) u140 140),Z1559,(R u121 Z2519 121),Z3810⟩,⟨Z778,(R u106 Z1755 106),(R u101 Z2736 101),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4130,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1020,(R u120 Z2057 120),(R u57 Z3012 57)⟩,⟨(R u71 Z369 71),(R u26 Z1305 26),(R u101 Z2316 101),Z3322⟩,⟨Z596,Z1588,(R Z2592 u122 122),(R Z3901 u22 22)⟩,⟨(R u65 Z849 65),(R Z1843 u164 164),(R u120 Z2790 120),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z179,Z4167,Z179,Z179⟩,(R Z1127 u94 94),(R u106 Z2152 106),(R u121 Z3132 121)⟩,⟨(R u26 Z454 26),Z1377,Z2394,Z3430⟩,⟨(R u7 Z716 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2643,Z3923⟩,⟨Z902,(R u37 Z1880 37),(R u120 Z2833 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u101 Z1935 101),(R u57 Z2919 57)⟩,⟨(R u7 Z306 7),(R (R Z1206 u22 22) u56 56),Z2228,(R (R Z3233 u64 64) u191 191)⟩,⟨Z526,(R (R u93 Z1494 93) u94 94),(R u110 Z2463 110),Z3663⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u148 148),Z2022,(R u121 Z2941 121)⟩,⟨(R u7 Z340 7),(R u120 Z1228 120),(R u106 Z2262 106),(R u120 Z3298 120)⟩,⟨(R (R Z572 u28 28) u140 140),Z1571,(R u121 Z2532 121),Z3820⟩,⟨Z801,Z1773,Z2748,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4142,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u93 Z1054 93),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨(R u1 Z389 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u110 (R u106 Z2361 106) 110),Z3351⟩,⟨(R u93 Z637 93),(R u93 Z1592 93),Z2607,Z3909⟩,⟨Z859,Z1854,(R u120 Z2794 120),(R Z4015 u22 22)⟩⟩,⟨⟨Z183,(R u7 Z1139 7),Z2183,(R u121 Z3142 121)⟩,⟨(R (R Z487 u78 78) u90 90),Z1384,Z2409,Z3500⟩,⟨(R u7 Z723 7),Z1649,Z2647,Z3927⟩,⟨(R Z911 u90 90),(R u101 Z1892 101),Z2843,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R u110 (R u101 Z1940 101) 110),(R u57 Z2924 57)⟩,⟨(R u71 Z319 71),Z1213,Z2232,Z3240⟩,⟨Z538,(R (R u93 Z1498 93) u94 94),Z2486,Z3689⟩,⟨(R u14 Z770 14),(R Z1734 u42 42),(R Z2697 u124 124),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,(R Z2035 u56 56),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z344 7),(R u57 (R u26 Z1245 26) 57),Z2276,(R u120 Z3305 120)⟩,⟨Z579,(R Z1579 u29 29),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨(R Z806 u78 78),Z1813,(R (R Z2776 u22 22) u56 56),Z3998⟩⟩,⟨⟨⟨Z157,Z4148,Z157,Z157⟩,(R u93 Z1064 93),(R u121 (R u106 Z2096 106) 121),(R u121 Z3040 121)⟩,⟨(R u65 Z424 65),Z1358,(R u110 (R u106 Z2372 106) 110),Z3382⟩,⟨(R (R Z647 u69 69) u78 78),Z1598,(R Z2618 u179 179),Z3913⟩,⟨(R u26 Z873 26),Z1867,Z2798,Z4037⟩⟩,⟨⟨Z187,(R u71 Z1161 71),(R Z2193 u171 171),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z499,Z1389,Z2418,Z3550⟩,⟨(R u71 Z736 71),(R Z1655 u94 94),(R u60 Z2655 60),Z3935⟩,⟨Z919,(R u101 Z1899 101),(R u120 Z2887 120),Z4072⟩⟩⟩,⟨⟨⟨⟨Z35,Z4101,Z35,Z35⟩,Z969,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨(R u71 Z327 71),Z1220,(R u60 Z2242 60),Z3259⟩,⟨Z546,(R u14 Z1516 14),(R u57 Z2497 57),Z3753⟩,⟨(R u14 Z774 14),Z1751,(R u37 Z2708 37),Z3982⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1009,(R u120 Z2053 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z365 71),(R u121 Z1276 121),(R u110 (R u101 Z2307 101) 110),Z3317⟩,⟨Z592,(R u93 Z1583 93),Z2586,Z3895⟩,⟨(R u65 Z840 65),Z1822,(R u120 Z2783 120),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,(R Z1123 u94 94),(R u121 Z2109 121),(R u57 Z3110 57)⟩,⟨(R u26 Z443 26),(R (R Z1365 u28 28) u155 155),Z2385,Z3388⟩,⟨Z705,Z1609,Z2636,Z3917⟩,⟨(R Z887 u22 22),(R u37 Z1873 37),Z2817,Z4042⟩⟩,⟨⟨Z247,(R u71 Z1171 71),Z2214,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z512,Z1393,Z2432,Z3613⟩,⟨(R u71 Z745 71),Z1659,(R u60 Z2662 60),Z3940⟩,⟨Z926,(R u37 Z1906 37),(R u120 Z2896 120),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u101 Z1932 101),(R u120 Z2909 120)⟩,⟨(R (R Z298 u69 69) u78 78),Z1187,Z2221,Z3226⟩,⟨Z522,(R (R Z1442 u90 90) u124 124),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3645⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1225,Z2256,(R u120 Z3292 120)⟩,⟨(R (R Z569 u28 28) u140 140),Z1560,(R u121 Z2523 121),Z3811⟩,⟨Z790,(R u106 Z1758 106),(R u101 Z2740 101),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4131,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1021,Z2059,(R u57 Z3013 57)⟩,⟨(R u71 Z370 71),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3323⟩,⟨Z597,Z1589,(R Z2593 u122 122),(R Z3902 u22 22)⟩,⟨(R u65 Z851 65),(R Z1844 u164 164),(R u120 Z2791 120),(R Z4010 u22 22)⟩⟩,⟨⟨Z180,(R Z1128 u94 94),(R u110 (R u106 Z2154 106) 110),(R u121 Z3136 121)⟩,⟨(R u26 (R u14 Z457 14) 26),Z1378,Z2401,Z3445⟩,⟨(R u7 Z719 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2644,Z3924⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u120 Z2834 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,(R u110 (R u101 Z1936 101) 110),(R u57 Z2920 57)⟩,⟨(R u7 Z315 7),Z1209,(R u60 Z2229 60),(R (R Z3234 u64 64) u191 191)⟩,⟨Z529,(R (R u93 Z1495 93) u94 94),(R u110 Z2465 110),Z3665⟩,⟨Z765,Z1712,(R u120 Z2686 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,Z2026,(R u121 Z2942 121)⟩,⟨(R u7 Z341 7),Z1235,(R u106 Z2264 106),(R u120 Z3299 120)⟩,⟨Z574,Z1572,Z2537,Z3821⟩,⟨Z802,Z1787,Z2753,Z3993⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,Z1056,(R u57 Z2083 57),(R u121 Z3037 121)⟩,⟨(R u65 Z415 65),Z1341,(R u110 (R u106 Z2366 106) 110),Z3353⟩,⟨Z638,(R u93 Z1594 93),Z2613,Z3910⟩,⟨Z864,Z1860,(R u120 Z2795 120),(R Z4016 u22 22)⟩⟩,⟨⟨Z184,(R u7 Z1146 7),Z2185,(R u121 Z3143 121)⟩,⟨Z493,Z1386,Z2411,Z3505⟩,⟨(R u7 Z725 7),Z1651,(R u60 Z2649 60),Z3928⟩,⟨(R Z914 u90 90),(R u101 Z1895 101),Z2847,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨(R u71 Z320 71),(R u120 Z1215 120),(R u60 Z2233 60),Z3253⟩,⟨Z540,(R u93 Z1499 93),Z2488,Z3690⟩,⟨(R u14 Z771 14),(R Z1737 u42 42),Z2700,Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1004,(R u120 Z2049 120),Z2999⟩,⟨(R u71 Z361 71),(R u57 Z1250 57),(R u37 Z2287 37),Z3306⟩,⟨Z580,(R u93 Z1580 93),(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨(R Z808 u78 78),Z1814,(R (R Z2777 u22 22) u56 56),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,(R u93 Z1067 93),(R u121 (R u106 Z2100 106) 121),(R u121 Z3041 121)⟩,⟨(R u65 Z427 65),(R (R Z1362 u28 28) u155 155),(R u110 (R Z2379 u78 78) 110),Z3384⟩,⟨(R u14 Z664 14),Z1604,(R Z2619 u179 179),Z3914⟩,⟨(R u26 Z878 26),Z1868,Z2799,Z4038⟩⟩,⟨⟨Z188,(R u71 Z1163 71),(R Z2194 u171 171),Z3158⟩,⟨Z500,Z1390,Z2420,Z3551⟩,⟨(R u71 Z739 71),(R Z1656 u94 94),(R u60 Z2656 60),Z3936⟩,⟨Z921,(R u101 Z1901 101),(R u120 Z2890 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4102,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z328 71),(R u120 Z1221 120),(R u60 Z2243 60),Z3260⟩,⟨Z547,(R u26 (R u14 Z1519 14) 26),(R u57 Z2499 57),Z3754⟩,⟨Z775,(R u106 Z1752 106),(R u37 Z2712 37),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4123,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,(R u120 Z2054 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z366 71),(R u121 Z1277 121),(R u110 (R u101 Z2310 101) 110),Z3318⟩,⟨Z593,Z1584,(R Z2588 u122 122),Z3896⟩,⟨(R u65 Z843 65),Z1825,Z2784,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z162,Z4157,Z162,Z162⟩,(R Z1124 u94 94),(R u110 (R u106 Z2144 106) 110),(R u57 Z3111 57)⟩,⟨(R u26 (R u14 Z446 14) 26),(R (R Z1366 u28 28) u155 155),Z2388,Z3390⟩,⟨(R u7 Z710 7),Z1614,Z2639,Z3918⟩,⟨Z891,(R u37 Z1875 37),Z2824,Z4043⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u71 Z1172 71),Z2217,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z514,Z1425,Z2434,Z3632⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60),(R Z3941 u22 22)⟩,⟨Z932,(R u37 Z1908 37),(R u120 Z2903 120),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u110 (R u101 Z1933 101) 110),(R u120 Z2910 120)⟩,⟨(R u7 Z303 7),Z1199,Z2222,Z3231⟩,⟨Z523,(R (R Z1444 u90 90) u124 124),(R (R Z2460 u64 64) u176 176),Z3651⟩,⟨(R u14 Z761 14),(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4108,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121)⟩,⟨Z334,(R u120 Z1226 120),Z2258,Z3293⟩,⟨(R (R Z570 u28 28) u140 140),Z1562,(R u121 Z2525 121),Z3813⟩,⟨Z791,Z1761,(R u101 Z2742 101),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4140,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z2064,(R u57 Z3014 57)⟩,⟨Z386,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u110 (R u106 Z2356 106) 110),Z3327⟩,⟨Z598,(R u93 Z1590 93),Z2594,Z3905⟩,⟨(R u65 Z853 65),Z1847,(R u120 Z2792 120),(R Z4011 u22 22)⟩⟩,⟨⟨Z181,(R u7 Z1135 7),(R (R u106 Z2167 106) u122 122),(R u121 Z3137 121)⟩,⟨(R u106 Z470 106),Z1379,Z2406,Z3446⟩,⟨(R u7 Z720 7),Z1641,Z2645,Z3925⟩,⟨Z906,(R u101 Z1889 101),(R u120 Z2837 120),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨(R u7 Z316 7),Z1210,Z2230,(R (R Z3235 u64 64) u191 191)⟩,⟨Z531,(R (R u93 Z1496 93) u94 94),Z2471,Z3668⟩,⟨Z768,Z1724,Z2689,Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,Z2029,(R u121 Z2943 121)⟩,⟨(R u7 Z342 7),(R u57 (R u26 Z1239 26) 57),Z2267,Z3300⟩,⟨Z575,(R Z1574 u29 29),Z2541,Z3823⟩,⟨Z803,Z1788,Z2758,Z3994⟩⟩,⟨⟨⟨Z155,Z4146,Z155,Z155⟩,(R u93 Z1058 93),(R Z2086 u42 42),(R u121 Z3038 121)⟩,⟨(R u65 Z418 65),Z1353,(R u110 (R u106 Z2367 106) 110),Z3357⟩,⟨(R u93 Z641 93),(R u93 Z1595 93),(R Z2615 u179 179),Z3911⟩,⟨(R u26 Z866 26),Z1865,Z2796,Z4035⟩⟩,⟨⟨Z185,(R u7 Z1148 7),Z2188,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z496,Z1387,Z2414,Z3545⟩,⟨(R Z728 u143 143),(R Z1653 u94 94),Z2650,Z3929⟩,⟨(R Z915 u90 90),(R u101 Z1896 101),Z2850,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4099,(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,Z1958,(R u57 Z2926 57)⟩,⟨(R u71 Z321 71),(R u120 Z1217 120),(R u60 Z2240 60),Z3257⟩,⟨Z541,(R u26 (R u14 Z1512 14) 26),(R u57 Z2490 57),Z3703⟩,⟨(R u14 Z772 14),(R u106 Z1749 106),(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1005,Z2050,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),(R u37 Z2290 37),(R u120 Z3310 120)⟩,⟨Z581,(R u93 Z1581 93),(R (R Z2565 u58 58) u178 178),Z3866⟩,⟨(R u1 Z814 1),Z1817,(R u120 Z2780 120),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z159,Z4152,Z159,Z159⟩,(R Z1072 u69 69),(R u121 Z2102 121),Z3105⟩,⟨Z436,(R (R Z1363 u28 28) u155 155),Z2382,Z3385⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),Z1606,(R Z2620 u179 179),Z3915⟩,⟨(R u26 Z879 26),Z1869,Z2804,Z4039⟩⟩,⟨⟨Z189,(R u71 Z1165 71),(R Z2195 u171 171),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z503,Z1391,Z2427,Z3609⟩,⟨(R u71 Z740 71),Z1657,Z2657,Z3937⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u120 Z2892 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4103,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121)⟩,⟨(R u71 Z330 71),Z1222,(R u106 Z2250 106),Z3261⟩,⟨Z548,Z1553,(R u57 Z2503 57),Z3756⟩,⟨Z776,(R u106 Z1753 106),(R u37 Z2714 37),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,Z2055,(R u57 Z3010 57)⟩,⟨(R u71 Z367 71),(R u121 (R u93 Z1279 93) 121),(R u110 (R u101 Z2311 101) 110),Z3319⟩,⟨Z594,Z1585,(R Z2589 u122 122),Z3899⟩,⟨(R u65 Z845 65),(R Z1839 u164 164),Z2786,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z163,Z4160,Z163,Z163⟩,Z1125,(R u110 (R u106 Z2148 106) 110),(R u57 Z3116 57)⟩,⟨(R u14 Z451 14),Z1373,Z2389,Z3424⟩,⟨(R u7 Z713 7),Z1620,Z2641,Z3919⟩,⟨Z894,(R u37 Z1876 37),(R Z2829 u56 56),Z4044⟩⟩,⟨⟨Z285,(R u71 Z1174 71),Z2218,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z515,Z1426,Z2435,Z3633⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R u120 Z2674 120),Z3943⟩,⟨Z935,(R u37 Z1909 37),(R u120 Z2906 120),Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470677 ok2470677)
