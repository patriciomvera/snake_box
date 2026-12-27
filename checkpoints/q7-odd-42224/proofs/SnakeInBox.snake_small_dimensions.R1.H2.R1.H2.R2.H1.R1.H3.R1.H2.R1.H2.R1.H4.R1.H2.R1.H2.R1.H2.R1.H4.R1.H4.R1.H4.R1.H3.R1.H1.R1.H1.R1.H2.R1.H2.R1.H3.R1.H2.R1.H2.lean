import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 303109) (lf 5436448781) (lf 69826572574823)) (node (node (lf 918820095555379332) (lf 126454038577176) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433767) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 84022336846697872777953286) (lf 109964048269376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738222026797) (lf 139103322218715) (lf 3293449)) (node (node (lf 6936696433977169445004) (lf 126458199326806) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 581699) (lf 7047241797) (lf 3408201))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 11879637157) (lf 778319) (lf 9372026984762365821102)) (node (node (lf 11879456909) (lf 131951865233436) (lf 11879456909) (lf 11879456909)) (lf 12953460911) (lf 119311441764505) (lf 1720444884832075870)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 8389107741) (lf 9298167940976811344028) (lf 3473689)) (node (node (lf 1302683) (lf 139654083887216) (lf 1302683) (lf 1302683)) (lf 918844288368394372) (lf 13208364209366475784230) (lf 3277139))) (node (node (node (lf 581639) (lf 13422362631) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 101553901350691461298487312) (lf 132507192107217)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (lf 417811) (lf 136903761928345) (lf 141304358904033)) (node (node (lf 720660063086346376) (lf 116561655005256) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953542831) (lf 140202833862815) (lf 3309867)) (node (lf 106113677910173) (lf 57729796874309) (lf 7449960491) (lf 3318163))) (node (node (node (lf 10268844169) (lf 16912539772) (lf 10268844169) (lf 10268844169)) (lf 130304812884109) (lf 6107619411) (lf 811091)) (node (node (lf 117108257235091) (lf 105565599039546) (lf 117108257235091) (lf 117108257235091)) (lf 12282290327) (lf 53332555817045) (lf 3187075)) (node (node (lf 120407060603027) (lf 16107044943) (lf 120407060603027) (lf 120407060603027)) (lf 1144019870952046750) (lf 123709890961617) (lf 3506487)) (node (lf 1335331) (lf 876621) (lf 8389500973) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 6241755149) (lf 69826438291503)) (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 122610110881991) (lf 1711436586065690716)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 8389107771) (lf 139103053766813) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 139652339056726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1630403) (lf 7315431461) (lf 3539273))) (node (node (node (lf 11074084997) (lf 10200743943) (lf 11074084997) (lf 11074084997)) (lf 11812520100) (lf 1827023) (lf 62129856946225)) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (lf 11879686289) (lf 136903762043081) (lf 1720444884832075870)) (node (node (lf 2214797333) (lf 15435874371) (lf 2214797333) (lf 2214797333)) (lf 139101174472891) (lf 69825498701915) (lf 3244315)) (node (lf 1826975) (lf 56630687899719) (lf 130857387475110) (lf 3424597))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 132505178579089) (lf 132507191877809)) (node (node (lf 5704425491) (lf 13087719478) (lf 5704425491) (lf 5704425491)) (lf 3959840787) (lf 9150562459341049888920) (lf 141304224751809)) (node (node (lf 972865490711117960) (lf 131954818023496) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953510047) (lf 9371950412022486253726) (lf 3211569)) (node (lf 123708011454623) (lf 12101532530700077023240) (lf 16040943787) (lf 3490145))) (node (node (node (lf 7379382255801213173892) (lf 94568200896536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488437388) (lf 51132995624981) (lf 2072825)) (node (node (lf 117108257235077) (lf 12482895930) (lf 117108257235077) (lf 117108257235077)) (lf 4362526745) (lf 68725718605853) (lf 3285391)) (node (node (lf 981871590655615122) (lf 16912449615) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362575905) (lf 9445746397716005191888) (lf 3440955)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 132507057873069) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 11745419427) (lf 15906513101) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 105563585773596) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 122060287959238) (lf 14020088513050138345532)) (node (node (lf 118209782161559) (lf 16644571200) (lf 118209782161559) (lf 118209782161559)) (lf 4362575917) (lf 139103322218701) (lf 3293455)) (node (node (lf 6375612447) (lf 138553498501216) (lf 6375612447) (lf 6375612447)) (lf 5704851525) (lf 1603338648525766692) (lf 3260747))) (node (node (node (lf 13221601413) (lf 11543085063) (lf 13221601413) (lf 13221601413)) (lf 11812503688) (lf 62127843418185) (lf 62129454063665)) (node (node (lf 1204243) (lf 13892943916) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 136904298930389) (lf 140754603065566)) (node (node (lf 88520954929301) (lf 2031683) (lf 88520954929301) (lf 88520954929301)) (lf 106115557073053) (lf 69825498701855) (lf 3522845)) (node (lf 53328528777241) (lf 127008023060679) (lf 7584161895) (lf 3359063))) (node (node (node (lf 9739988966106397196292) (lf 15033491552) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941055131685) (lf 132506252353681) (lf 1153054011731837104)) (node (node (lf 1677893637) (lf 116560447045686) (lf 1677893637) (lf 1677893637)) (lf 499749) (lf 6376087635) (lf 141303956250849)) (node (node (lf 32437539397651) (lf 14227767375) (lf 32437539397651) (lf 32437539397651)) (lf 12550856879) (lf 53332689952801) (lf 3424565)) (node (lf 106113677893777) (lf 119310502125705) (lf 8389501035) (lf 3424613))) (node (node (node (lf 9887797112474236461060) (lf 10201096216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 1531274456545771540) (lf 17249018073)) (node (node (lf 954848892909928580) (lf 123157785346106) (lf 954848892909928580) (lf 954848892909928580)) (lf 11585104750433446281258) (lf 68725987057741) (lf 3416479)) (node (node (lf 15944730714125) (lf 117661971955796) (lf 15944730714125) (lf 15944730714125)) (lf 12953559201) (lf 9445746397715736690848) (lf 3522881)) (node (lf 93469629776035) (lf 1794243) (lf 132507057627309) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3539325) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 15906611405) (lf 132507192058031)) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (lf 11216124835161333661712) (lf 122060220711062) (lf 139104127525053)) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311917) (lf 121510330736797) (lf 3211543)) (node (node (lf 10551960966121102983190) (lf 138553901154406) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 5704818693) (lf 61029942616135) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 12482723847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831877675) (lf 62127843385361) (lf 13577312605488510795824)) (node (node (lf 5570256915) (lf 126455380754476) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 136903762026649) (lf 141304359002305)) (node (node (lf 119307817394327) (lf 17046683715) (lf 119307817394327) (lf 119307817394327)) (lf 1135012671898730652) (lf 140202833862875) (lf 3211559)) (node (lf 53330676293657) (lf 1646665) (lf 1925227) (lf 3490135))) (node (node (node (lf 110510650499205) (lf 16107233392) (lf 110510650499205) (lf 110510650499205)) (lf 130304007577771) (lf 8855446076609906966672) (lf 1153054011597390000)) (node (node (lf 5704491029) (lf 131953610063926) (lf 5704491029) (lf 5704491029)) (lf 1387141673934684180) (lf 14832853147) (lf 9482770506747171700960)) (node (node (lf 10404369013426501148690) (lf 15033172047) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 17114292383) (lf 1585320401323032608) (lf 3359031)) (node (lf 123705863905425) (lf 936859236700815496) (lf 7584194637) (lf 3359079))) (node (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 14564368533) (lf 8389615707)) (node (node (lf 47832447000599) (lf 138550948364346) (lf 47832447000599) (lf 47832447000599)) (lf 12550758555) (lf 68725718556701) (lf 3522821)) (node (node (lf 121506572230805) (lf 16644735060) (lf 121506572230805) (lf 121506572230805)) (lf 141300197728417) (lf 811043) (lf 3227975)) (node (lf 303139) (lf 1679437) (lf 1135039063399170220) (lf 3539313))))) (node (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (lf 11611185315) (lf 6241755205) (lf 62129856897071)) (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 1540282755446358038) (lf 8255266875)) (node (node (lf 84023517438318590189256710) (lf 12885549120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311931) (lf 123709890977949) (lf 3326217)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 680003) (lf 7315677221) (lf 3424585))) (node (node (node (lf 78582687194285503361908741) (lf 3473791) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11208532105) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 10805715081) (lf 16644276252) (lf 10805715081) (lf 10805715081)) (lf 16174686383) (lf 123709622509769) (lf 210015244730478)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 68723570745373) (lf 9298167940976408625308) (lf 3490073)) (node (node (lf 14966579355) (lf 16913465468) (lf 14966579355) (lf 14966579355)) (lf 954873085387358340) (lf 131407143297191) (lf 3342675))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 1677893651) (lf 102266795671606) (lf 1677893651) (lf 1677893651)) (lf 3959873587) (lf 9150593986187843240136) (lf 141304358904001)) (node (node (lf 972865490711134356) (lf 117661166649416) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953542815) (lf 140202699612375) (lf 3457325)) (node (lf 123705863954589) (lf 12101532530700077023300) (lf 7181459499) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 17046683655) (lf 110511187435657) (lf 110511187435657)) (lf 6936768500368374268044) (lf 5839151123) (lf 811059)) (node (node (lf 117108525670547) (lf 12482797626) (lf 117108525670547) (lf 117108525670547)) (lf 12282282134) (lf 68725987057755) (lf 3195139)) (node (node (lf 120409073885339) (lf 16107823216) (lf 120409073885339) (lf 120409073885339)) (lf 1144016572148727966) (lf 123709890896033) (lf 3277113)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 7315497005) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 56628540137507) (lf 100344827939109294114897932) (lf 110620845065368920025317422)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 122610110881943) (lf 1711436586065690684)) (node (node (lf 118207768879251) (lf 123158187999296) (lf 118207768879251) (lf 118207768879251)) (lf 33539064438813) (lf 123709890928845) (lf 3211535)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 1603340847951921220) (lf 3162443))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (lf 96768164659336) (lf 1958095) (lf 62129856913457)) (node (node (lf 14027071633) (lf 102266124582956) (lf 14027071633) (lf 14027071633)) (lf 16174686381) (lf 119311441666201) (lf 17249067247)) (node (node (lf 1677893641) (lf 15436636262) (lf 1677893641) (lf 1677893641)) (lf 103916399599773) (lf 53332690034719) (lf 3277083)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 15503769766) (lf 3473749))) (node (node (node (lf 1122313) (lf 14362001415) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 132506252353737) (lf 132507057660081)) (node (node (lf 15944596496389) (lf 109963377180726) (lf 15944596496389) (lf 15944596496389)) (lf 499763) (lf 1794139) (lf 141304224686305)) (node (node (lf 1269787) (lf 16644636744) (lf 1269787) (lf 1269787)) (lf 17114341559) (lf 1843297) (lf 3309873)) (node (lf 88521223381137) (lf 12101532530700077006856) (lf 130857723322538) (lf 3514795))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 46734814781461) (lf 2040021)) (node (node (lf 117108525670533) (lf 13893058618) (lf 117108525670533) (lf 117108525670533)) (lf 532505) (lf 53332555767885) (lf 3293443)) (node (node (lf 981886983952629915) (lf 16913129596) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362477601) (lf 8302034753247350751392) (lf 3522875)) (node (lf 11208532131) (lf 1925325) (lf 139104127639725) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 14832738501) (lf 140203907735787)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 11216124835161333678124) (lf 999917878962077846) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 138551351017536) (lf 100615985488019) (lf 100615985488019)) (lf 4362575901) (lf 123709890863261) (lf 3326223)) (node (node (lf 2080595991) (lf 139653010145376) (lf 2080595991) (lf 2080595991)) (lf 46734143692805) (lf 1603340847549022244) (lf 3293515))) (node (node (node (lf 11074183301) (lf 11543830572) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 123709622493337) (lf 141304359002361)) (node (node (lf 84122774184073) (lf 2031811) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472877) (lf 69825364451415) (lf 3522847)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 7047274569) (lf 3408215))) (node (node (node (lf 9740205138888510980100) (lf 15435874311) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 90673421238059478307651620) (lf 8855446076609906966728) (lf 1085498367919390896)) (node (node (lf 46730922074117) (lf 117659958689846) (lf 46730922074117) (lf 46730922074117)) (lf 499733) (lf 6376087579) (lf 141303956250817)) (node (node (lf 50031738724379) (lf 14228774996) (lf 50031738724379) (lf 50031738724379)) (lf 12550856863) (lf 1585320401457348688) (lf 3473717)) (node (lf 123705863938193) (lf 119311039013001) (lf 7315742765) (lf 3457381))) (node (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 1531270608053633044) (lf 17181909208)) (node (node (lf 954848893111279748) (lf 126456320278586) (lf 954848893111279748) (lf 954848893111279748)) (lf 11585104750433446281242) (lf 53332555702301) (lf 3449251)) (node (node (lf 51129237069845) (lf 123159530176596) (lf 51129237069845) (lf 51129237069845)) (lf 17248559293) (lf 9445746396616225063072) (lf 3547567)) (node (lf 1351717) (lf 1925315) (lf 139104127393965) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 15503646887) (lf 14832738445) (lf 140203907735727)) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (lf 11879702701) (lf 123709622509781) (lf 1153060608667254972)) (node (node (lf 6715326495144419672198) (lf 1695939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311901) (lf 139103053652125) (lf 3277079)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 97926090784102505085681668) (lf 13208364209916567371846) (lf 3244369))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 62128917192721) (lf 13577312605488242360368)) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (lf 450611) (lf 136904298930377) (lf 141304358969585)) (node (node (lf 119307280507017) (lf 17047249022) (lf 119307280507017) (lf 119307280507017)) (lf 1135011022429847708) (lf 123710025195679) (lf 3227943)) (node (lf 53330676293649) (lf 44535120453701) (lf 7449976939) (lf 3539287))) (node (node (node (lf 10268778629) (lf 2031623) (lf 10268778629) (lf 10268778629)) (lf 130303739125925) (lf 5839167571) (lf 1007715)) (node (node (lf 5704425477) (lf 16644489270) (lf 5704425477) (lf 5704425477)) (lf 1499191) (lf 14967070875) (lf 9482770506746634698944)) (node (node (lf 87421711769747) (lf 15034081376) (lf 87421711769747) (lf 87421711769747)) (lf 17114259631) (lf 123710025212121) (lf 3408183)) (node (lf 123708011454617) (lf 972888033719779464) (lf 7584194605) (lf 3408231))) (node (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 121510330671253) (lf 8389615675)) (node (node (lf 47830836371475) (lf 139650460008506) (lf 47830836371475) (lf 47830836371475)) (lf 103366643761306) (lf 68725718491165) (lf 3547567)) (node (node (lf 103914386137229) (lf 138552693194836) (lf 103914386137229) (lf 103914386137229)) (lf 141300197630113) (lf 7181492323) (lf 3260743)) (node (lf 3020201989) (lf 5436448837) (lf 1957999) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185285) (lf 5167947789) (lf 69826572574767)) (node (node (lf 918828892453707908) (lf 16644243480) (lf 918828892453707908) (lf 918828892453707908)) (lf 1958063) (lf 1540278906820018198) (lf 8255135803)) (node (node (lf 84023517546408279781031942) (lf 13893107776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4094124077) (lf 139103053766869) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 16644751446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 811075) (lf 6644342821) (lf 3457353))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 11879637129) (lf 1712335) (lf 1974385)) (node (node (lf 11879456905) (lf 138548935098396) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 136904298930391) (lf 210015244730462)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 106115557187757) (lf 1826911) (lf 3522841)) (node (node (lf 1302679) (lf 17047683198) (lf 1302679) (lf 1302679)) (lf 954875284410613892) (lf 15973802182) (lf 3375445))) (node (node (node (lf 1237127) (lf 1695879) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 46730922074131) (lf 105565330604086) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 8265118743802991411352) (lf 141304358772929)) (node (node (lf 972861642219094152) (lf 123158724870216) (lf 972861642219094152) (lf 972861642219094152)) (lf 17114341563) (lf 8265145767599913156766) (lf 3522861)) (node (lf 106113677910169) (lf 12101424440460528091144) (lf 109412288176133265261609002) (lf 3408225))) (node (node (node (lf 13490069641) (lf 17046757502) (lf 13490069641) (lf 13490069641)) (lf 8707709976289488486564) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 86321931657349) (lf 13087752250) (lf 86321931657349) (lf 86321931657349)) (lf 532535) (lf 53332555816989) (lf 3227907)) (node (node (lf 102815008776339) (lf 2031695) (lf 102815008776339) (lf 102815008776339)) (lf 1581121) (lf 141302345474209) (lf 3359035)) (node (lf 2886000675) (lf 1695949) (lf 68726792233005) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 14027432133) (lf 110621361578709332567638062)) (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 119311441649815) (lf 1711436586065559612)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860077) (lf 139103322218709) (lf 3244303)) (node (node (lf 2214846491) (lf 131956428636256) (lf 2214846491) (lf 2214846491)) (lf 46734412161093) (lf 1603340847951921188) (lf 3195211))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 10000375941) (lf 10000375941)) (lf 11141415048) (lf 1712209) (lf 62129856716849)) (node (node (lf 14027202705) (lf 105564659515436) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 136903762043033) (lf 17249067231)) (node (node (lf 2214797321) (lf 16107044931) (lf 2214797321) (lf 2214797321)) (lf 139100906021037) (lf 69825498701911) (lf 3293467)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 130857387475110) (lf 3490133))) (node (node (node (lf 40133852209157) (lf 14362402902) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064422562) (lf 123709085524113) (lf 141303419117745)) (node (node (lf 1946361877) (lf 12214460470) (lf 1946361877) (lf 1946361877)) (lf 417829) (lf 6376104027) (lf 141304224686273)) (node (node (lf 17044376608787) (lf 138551887888456) (lf 17044376608787) (lf 17044376608787)) (lf 17114341551) (lf 53332690051153) (lf 3326257)) (node (lf 106113677893785) (lf 110514274869385) (lf 1941613) (lf 3375461))) (node (node (node (lf 24740957888517) (lf 102264782405656) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 51132995510293) (lf 2072789)) (node (node (lf 954848893111279762) (lf 116560715481146) (lf 954848893111279762) (lf 954848893111279762)) (lf 171528109342744) (lf 68725987057749) (lf 3326211)) (node (node (lf 981886983952621714) (lf 17046683727) (lf 981886983952621714) (lf 981886983952621714)) (lf 1441187618913386528) (lf 9445746397716005191840) (lf 3350935)) (node (lf 11476967587) (lf 1794255) (lf 139104396091597) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 15906480325) (lf 132507192090799)) (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 11216124826914795126800) (lf 122060287959190) (lf 141304224653533)) (node (node (lf 118208171532435) (lf 139650862661696) (lf 118208171532435) (lf 118208171532435)) (lf 8389140541) (lf 139103322218653) (lf 3178773)) (node (node (lf 6375596059) (lf 131956831289446) (lf 6375596059) (lf 6375596059)) (lf 4899512325) (lf 1603340847951675428) (lf 3342667))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 1812111379) (lf 117659287601196) (lf 1812111379) (lf 1812111379)) (lf 16174817457) (lf 136903762026697) (lf 141304359002353)) (node (node (lf 119307280507029) (lf 16912449603) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472861) (lf 69825364418591) (lf 3178785)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 15436144742) (lf 84122371432581) (lf 84122371432581)) (lf 90673421238057828838834188) (lf 8265082710607389065360) (lf 9445818464107209818288)) (node (node (lf 5704458261) (lf 123157516910646) (lf 5704458261) (lf 5704458261)) (lf 303125) (lf 104576584825608357357961242) (lf 141303956119745)) (node (node (lf 32437673615379) (lf 14362001487) (lf 32437673615379) (lf 32437673615379)) (lf 17114292407) (lf 1585320401457348640) (lf 3506485)) (node (lf 123708011454621) (lf 972891882211819716) (lf 68726792478765) (lf 3506533))) (node (node (node (lf 86321394720901) (lf 109961363914776) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 12544200348022960848916) (lf 8523849851)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 94905178115550791936065562) (lf 68725987057693) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 126458065109076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17248559281) (lf 843875) (lf 3227973)) (node (lf 3020202019) (lf 1925339) (lf 1135039063399415980) (lf 3457393)))) (node (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (lf 127005875298467) (lf 663631) (lf 140203773485287)) (node (node (lf 9731940489) (lf 123155772080156) (lf 9731940489) (lf 9731940489)) (lf 106114751783085) (lf 119311441764553) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 14227767363) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094009373) (lf 9298167940976811344076) (lf 3326231)) (node (node (lf 1319071) (lf 16644964464) (lf 1319071) (lf 1319071)) (lf 112713432342661) (lf 13208364209916567371814) (lf 3342673))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 16644407340) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 123709622395033) (lf 141304358969569)) (node (node (lf 88520954912905) (lf 13422420040) (lf 88520954912905) (lf 88520954912905)) (lf 1135012671898615964) (lf 140202833862871) (lf 3260711)) (node (lf 87045020344130017658339344) (lf 57729259987013) (lf 7315742763) (lf 3359067))) (node (node (node (lf 110511187370117) (lf 2031751) (lf 110511187370117) (lf 110511187370117)) (lf 103915460010125) (lf 6107603027) (lf 1007699)) (node (node (lf 83418980732527781374738436) (lf 138550679928886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691307031) (lf 122060556427418) (lf 9482770504547611443392)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 17114259615) (lf 123710025212113) (lf 3424567)) (node (lf 123708011454609) (lf 972891882211819656) (lf 68727060930605) (lf 3424615))) (node (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 1433771) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 105181121531399715726917660) (lf 3178761)) (node (node (lf 121506572181645) (lf 139652204838996) (lf 121506572181645) (lf 121506572181645)) (lf 1153027620096835744) (lf 6913024035) (lf 3342663)) (node (lf 368677) (lf 6241787981) (lf 62129856929895) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 94569074278532) (lf 7315628109) (lf 69826438324327)) (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 87421443301523) (lf 116561118134336) (lf 87421443301523) (lf 87421443301523)) (lf 4094124061) (lf 121510733455517) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1614019) (lf 7046996005) (lf 3490121))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 96768164659336) (lf 1695943) (lf 62129856946257)) (node (node (lf 14026940553) (lf 139648446742556) (lf 14026940553) (lf 14026940553)) (lf 12953460909) (lf 123709622509721) (lf 210015244632158)) (node (node (lf 1677910037) (lf 15033983072) (lf 1677910037) (lf 1677910037)) (lf 106115557187741) (lf 53332690034775) (lf 3195163)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 1630279) (lf 15973802150) (lf 3391829))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 123709085556881) (lf 141303419363505)) (node (node (lf 1946329107) (lf 12214362166) (lf 1946329107) (lf 1946329107)) (lf 3959840803) (lf 9150593986187843240088) (lf 141304224751857)) (node (node (lf 972865490711134344) (lf 126457259802696) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953510063) (lf 9371954918371161129118) (lf 3178801)) (node (lf 123705863954585) (lf 12101532526851584983048) (lf 16040960235) (lf 3440993))) (node (node (node (lf 13490135177) (lf 85772107743256) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486540) (lf 1744981) (lf 1666398938913718322)) (node (node (lf 117108525703317) (lf 109963645616186) (lf 117108525703317) (lf 117108525703317)) (lf 450585) (lf 68725718605909) (lf 3252619)) (node (node (lf 120407194820755) (lf 2031823) (lf 120407194820755) (lf 120407194820755)) (lf 4362575921) (lf 141302345375905) (lf 3391803)) (node (lf 6644129827) (lf 1679555) (lf 139104396091627) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 1433759) (lf 102265050841116) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 122609976533143) (lf 14020088513050138345532)) (node (node (lf 118208171548823) (lf 131954281152576) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860061) (lf 123709890928797) (lf 3260687)) (node (node (lf 2214846487) (lf 16644833376) (lf 2214846487) (lf 2214846487)) (lf 5167980613) (lf 13134568226422138634276) (lf 3244363))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (lf 11812520072) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 109962706092076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 123709622493385) (lf 17114718431)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021021) (lf 53332690001951) (lf 3326235)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 130857387475110) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 15033171975) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 132505178546321) (lf 1153054011731837136)) (node (node (lf 46731190542357) (lf 13893025846) (lf 46731190542357) (lf 46731190542357)) (lf 417813) (lf 6241869907) (lf 141304224555201)) (node (node (lf 32437673631771) (lf 139651399532616) (lf 32437673631771) (lf 32437673631771)) (lf 17114341535) (lf 53332690051105) (lf 3375413)) (node (lf 123705863938201) (lf 114912455614601) (lf 7584194667) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 105563317338136) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 1531274456545771588) (lf 16913465556)) (node (node (lf 954846693886673028) (lf 117660227125306) (lf 954846693886673028) (lf 954846693886673028)) (lf 1531963) (lf 53332555767837) (lf 3350935)) (node (node (lf 1286173) (lf 17047347326) (lf 1286173) (lf 1286173)) (lf 12953559217) (lf 9445746397716005126304) (lf 3440961)) (node (lf 11476983971) (lf 1925327) (lf 139104396091565) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 13758931085) (lf 140203907735783)) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (lf 11216124835161333678096) (lf 118761685827734) (lf 16980484285)) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (lf 35738221912093) (lf 139103053717709) (lf 3227925)) (node (node (lf 6375596055) (lf 16644882534) (lf 6375596055) (lf 6375596055)) (lf 5704884293) (lf 1892455) (lf 3457357))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 53331750363153) (lf 111225344864161882050265136)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (lf 16174686353) (lf 119311307448473) (lf 141304359002337)) (node (node (lf 88520954929289) (lf 16913031292) (lf 88520954929289) (lf 88520954929289)) (lf 1135012671898730668) (lf 123710025195735) (lf 3522851)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 7584161865) (lf 3473751))) (node (node (node (lf 9731907717) (lf 16107044871) (lf 9731907717) (lf 9731907717)) (lf 90673421238059478307602444) (lf 8855378520966094717072) (lf 1153054011731607728)) (node (node (lf 1946329093) (lf 126456051843126) (lf 1946329093) (lf 1946329093)) (lf 4093943829) (lf 14967087323) (lf 141303419248833)) (node (node (lf 10404368998033204142098) (lf 14362992726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114292399) (lf 1585320401457250336) (lf 3522869)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 8389533805) (lf 3539301))) (node (node (node (lf 95117487743109) (lf 10201194520) (lf 95117487743109) (lf 95117487743109)) (lf 1450159) (lf 1531274456545656852) (lf 8389615723)) (node (node (lf 47830433718291) (lf 16644522042) (lf 47830433718291) (lf 47830433718291)) (lf 11585104749883086422042) (lf 68725718556749) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 131955623329876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17248559265) (lf 876643) (lf 3211591)) (node (lf 3020202019) (lf 1053962173398220994) (lf 1135037413930401964) (lf 3482023)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 647239) (lf 140203773452463)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (lf 132503030849709) (lf 136903762043093) (lf 69827243663455)) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389107757) (lf 8265136760400524181660) (lf 3408153)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 117111478853765) (lf 13208337187768711561254) (lf 3227987))) (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 101553901283135817486237712) (lf 141303419363565)) (node (node (lf 84672462880915) (lf 138550008840236) (lf 84672462880915) (lf 84672462880915)) (lf 417827) (lf 136904298930329) (lf 141304358969537)) (node (node (lf 119307817394313) (lf 13893173320) (lf 119307817394313) (lf 119307817394313)) (lf 12953542839) (lf 123710025162911) (lf 3309863)) (node (lf 88521357631641) (lf 44535120453641) (lf 7449960547) (lf 3277149))) (node (node (node (lf 13490004101) (lf 16912449543) (lf 13490004101) (lf 13490004101)) (lf 130304812884133) (lf 5704933395) (lf 1007667)) (node (node (lf 86321931657363) (lf 139650191573046) (lf 86321931657363) (lf 86321931657363)) (lf 1396146124410372118) (lf 1810525) (lf 3162371)) (node (node (lf 102814874558611) (lf 15436734566) (lf 102814874558611) (lf 102814874558611)) (lf 864793395251757214) (lf 141302345490641) (lf 3473719)) (node (lf 8265006124671624773776) (lf 972891882211803272) (lf 8389501005) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 1761367) (lf 8523833435)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 4362575931) (lf 123709890978005) (lf 3227913)) (node (node (lf 121508719730837) (lf 123159664394326) (lf 121508719730837) (lf 121508719730837)) (lf 565315) (lf 7315726435) (lf 3375433)) (node (lf 3020201989) (lf 7315529805) (lf 69826572574827) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3e7880f16421a4c34482d715d12a6654c8b55920e2d4e33589109533175c41f890508b613b423787ad0f96205c59986930d12238418f8675115a245414d82a91531291e30b85a48f6b291c3da4a4b9496203a5a8c4a509292d3e4e6880c969b0e442b34b4b8cd2269a5a4c2e511bd2d1e33986690db52d163638672968719ec5a0c4f50d192cfe18a89148f2b1e541f14b3d8cd625f2570c81115c12cee28284dc967312541e8849894b3296410b82e2966f13b422d867b166b2c84556868c96670c245384b31860626e2597c04b03e6089a596c65f0cc61a44595c7d30b192ca622d839108e6297c2c54b2789822c9603383da964717f44df457d8af615f44df4b2189da11c258fc4bb0ce52c761d885a4963719742384b1984120b8a4efc39113bd2c5e2928498962b1a44589caad08e12c463458b0f942a18f2586c3a90b3d2c2e109811c853b0ab414e809093670a444d9808696131f4c2c54a6f8d121f4e53787d2960f1f1c57e47258bae1a2a37dc6fb0e492c1617589148e171c2c0434b0387522c062ba859a95ff271416c4afd886a156257dc11705c52be63c783e2946f28dc5754af788b611ba4efc5750b151fee2ba845b08e6277c3d2881d0ff52bd6088849695e70e442db85948e4702f43914af181b22bb251cca390b212bbe1c88a4295db13bc575c39108ed1e4606a84728ea30ad432c46e987c61ba43c84723833e05b237ac7cb0e451bce3a887530de61bd440987d30d222ba632d858c93e7071c4f94ae782220b8a545c67b15161a2a572c08d06c52796198837d069e2792571c6750a5a13b43528a890d192b863e7880f15bf163456ec65b0d151e2e219843b07c601c43c588090e091c5640e87b08dbf001406e86df10121c5256dc10f09292b662f3864e95af18442d249f993f21d9240dc81b103a1d3a56ac2a301212b4e10a85aa95a301741cf83da959f086c2d34acd85720a940484acb889e0242564c0a904f20242370c6e10f160f8a563c11114ed2b16300852d0d4d2b0e40586e295830a3c55fc43b0c792af633a868a95770af418482d913b61a2a2dfc5c7050a18822ddc5bb0b7e162a0d1c1a309b6151a55cc45b0905025e1e3809707852ade104821b13da265a55ac68105e12ace32f86a48acf13b42b34ab1839a073c4854aaf850609e411745678ace0b6432f86650d1a11d4556c8130def201c3d445678ea21d5437986f710261eb42b341df8336077a555c2a715252aa632f868c954f0d44552c35301212a8e1508aa1850208ba54fc6010c652a760af80be8f1b1e341f14a9b86ae2a661ac8090952f1d5c16c4a95840607c2549c203044d29861a08a60952314b43524a8f86a20242546c31105fe22aa545c6a5151328344064a87869a0d3c0484a85845e07ac1184a1f89da15623ecca1f0fb12a0e151822e95030c4418a88be94ff13043394a7d93ee0b6253dc2ab046129e610d822c8ef71fa43bd4a778762125a53ac6750bc21a2a539c9cf0b3d29c633d868c8acf11d432e868c83bf159c0ef474384ae1d0c3454a6f8fee2052536c19d06f929ae10982e294d319a44894a67803229961c3838907b5298e4e2859094c30d0c0484a5f8fa61fdc3d54a5d8f96205a52dc27714b306740484a578542085c1174a55884a109c1ee47318df61cc23a1c8150fee1d0a529c2a1012129463f88a4f90221f3a526c231045e07ac10346f18f9e1bc43f8863c94971bc43e2855894930f741ed840d0749291e37987c6948b0c8427a81769487116c2394a41864213e43484a3f8aea220251ec3b10b5528ee38c872790161c9a51cc66108e528de2ac8a17942e1e9a51aca35054e0aac4874a35915a0ad445d4a33896e03840a2491f923e0062518c44b07b928be26084b712f11f4640387d091cb239441d8018945b1bcc3d4847694570ad43284a2992e625f435e8978944f13042558984944b0ad432b473d8fd21cf2511c6a1144328343e14a1f903a1fba50ec08707c61c2c405878c823b0b8c0d2811c8f931f2c3e44a1b8aaa28664078a1790221f1250ac9d70fe1284e50687ee8fbb201c3ee4a1189de06dc2aa4a0f8f9a283640e881a94171f7440388209413067c05e811a940f180431a4a058a4a1a823aec8070eb9280e10d85aa9403120c4ffc82113fb201c3da47578df61d5a4fdc6670d1a1fec4fcc81d101927de4ec875493eb07cc11849f383b202424dec34b137927c63fd866693df116c27c847080a7021c029870910121bf24f6c5750b3927ae03c82688e271df4377c0870dde1c4a4f4c079015d279e0f7821e93cb074404849e38392077404849bd869e0ad404880611379278615b8061045d277e22d866693bb12b44a149db9376204a4ecc6f70f5907b6134826703da09324ebc811101d2756335894093a711442b749d18b3a273e3e689cd903a1f623acc81d0eb1272e11889c9814e19624e3c005010e1b8c405870a80e705dc0ba807302a21c1e38386e7800a1b9637386e4938b1d4c4e1c7f70fa51dc637d8770938320443d349bf800a0f8c37288050f1d26f6117823103d6087a4ddc6f30ea126e633d868a936f114415b86568ddb001437786ec936b0aac32849b38e1220243a349b186560be413341c383a6070c04849af843608ba4d6c8e711da0e4423743f387e600624d5c0f9090926a610686030b39) (ReplayFast.packedGroup 6 0x1dcc0f441998ee60662011c77300451d163b987448e67201c3994783900e1e0a388c8110e211e7e3e587b88f0f1f2c3c3440b8fee102a3cbc7f70fe91e4e3fb87de8f0b1fdc3c245c5903a171226ac81d09a9199e40086668e6f200c33347338ffe199a388c7fd0ccd17163f285c489ab1ef426a44658f3e1192386c7a308c91c263d0846488171e5c20543e38f260f8a0f4c73703d106663998198810f1c4404346f98e12021a375c70d010d008e37c8022800b1bac0024ae58d56171c31f862094a701145294a6596da2de23c5c41d0f1529261568ae48afb0e142be45bf885616fa029ca65149100ee01d8052974b06fc5d24ad1896e2b420efc0ab03bd083e01f820e820300f4080446587061192306c4230c1910fe20e843e8c17108c305460f8846183a1cdc37f0735014601d8050875f01041d743ad80820eb21d5c041075510f620e843c888310742204105807a0412081c03d02052ee62128bb8963f1b4458f4ac988562b22034c04300d1115e212845688ab109422a4459884a1162229c42508a5047e022811e8237011408d49e784f6279a10fc047043d151e214854687430e1c1d043a3870e0e8a310c42b0c41152621485488a8b10a42a243b787120eda1d9c3890765188e2158622876b0e241da424984fe09220d1c429034528260228a0893db18044f64bed96361a325f5c21b04512fa629e856c81f3116c07c8482964b0ec4592470f8e1e021a561c00515861c625f3c3d9127d16162c287908dc71b8c0024be580ae089a3b3c7671022207a5f1c06115552f86599814b10322f7e179876b8ee61daa3b2c81d0ec9296e0548a5a93e320744f8429f85620a7c04849e980c627a25eec2a901212f6e06d86e582ae0014372872897b30a140484bd780b6051a5eac2b316f52f4e0308b6f0292106c016808497a31a845e7c52509212f3620c841b04cd2f2e30d8654979308141134bc788b62c4e589868c892704442494bc5881e106432a4bc380c205025e0c3210612223a5dfc5350a6628725cfcb9f08dd2ef62a983bb09012eee046808b06c51fa633a868c8e1f1fa43874bb9881e11625dbc2af03a227a25dac52d0e692ece47888fb0a5a23ba4f4c44f13d12ec603c8180972703644534ae581160774572832506f92de65bc8b92874b0e1c1d24baf96f20e941ef4bad8c2e195a5d5c065015d2ea63098ba78bd219525d2c0df1747041c0a14ba18cba1a225cfc66108d616425cec10b09292e6e11c82f09733116c23843bd890a0ef423745ad8856109c2d64b978222050a5cac06516f52e4e32b86590832171c1fb4b91839a076c2904b8f806603c25c6c21b1717169c5c4c5fb0d452e1e26b8490970b019c0a34b838826103c1ea4a058bf628125c0c0c116ff019c0a44a5386fa06945294b7d83fa1dd25bdc349068e02425bcc38707120f525bbc2b314a52dd61ad8b7386ba02425b8c111028d2dbe03080ae96db10ac212865694bb0b5423b47ad8f5a29743494b6b8d1a19742374b6988b612125b3c3f50a392d8e21a863c8a47086430f85a68a43148c1f4852096b3086c1714ae98a4a125254cc665059e11ca124c5c9049126ae101824104c5203e1018215048207c23d8c15f03091ea610c86190b4d1e9e15b878f80ca08ba3bac2bd06120b623a3c4610a4e120239ac6750d490a4603c81cb031106f6485890f037a0a4448842d7900a1dd2148c435120210b416b86710cd6241c276845b0bae1cd43d287ad103a1f2c40b87d516661a4c34488e105a2196c2c9829107160f541d387b109091cd62768b2108de03541c58ae8852319ac483845b107e241416882d316421eb43e587d50b260e2c1ef87cf00ca21bc553829085af19ac48384ed08b610d448084330bae240c47e883d0e8e2ccc349868911c2196c33a86790cee24541f1878f100a1de439a8b210f4a1eb440e87cb0f621f541aa88c516b216c41d689ab05ad1cd639a89008e8f116c40988070f522c8439ac0d505af29fc437429181f223120dec9110cd6241c48584ed08b6243c2eb87a70d0e240c41e8a990db6203c16b88110f8a1fc42a985590c6618f4297826f0132021c38488090e6a1d1c0de8b210f5a1f2c40b8693063e0a420dec0d501b206f2407c68708ce19bc54c86710bae11fc2d885b7121a2404407886f05ce23145afc21b0d56169a407c4ed107e24140338231045e07cc10d8219118a0aec5b1889116be238433d8b331576203c060881102921f145b2c1ab0ab12d8e19080d90d262d864ed82d896bf0d6404881cb028e052405d811e95331a1c233866f153216c42db890d120219cc53f886f05ce23145adc21b045e0f442d54a9989da116c2eb82d710221f143f885530c6617ec54c4b5780ce08ba5aac69305a62c8254cc5250a5a1ac448a47a79216243c5aa8a990716175c343883f120a119c1c8845b09da19bc4808b570b6224345ad886f09821f3c5938067085a02b41d387a71642030406c8149112206fc0488ac904ea169a3d3c7a50f4e207440887b10f8a15640d5814716bb03d42424b5b89da20fc48280d516421eb43e5881716661a4c470831f115a0aa41738aa711892d5e27685d7050e0b5c40887f10c7a10b45ab8b210f5a1f2c40b87d50d261a2432d8b5985a216325abc90101aa2ba63e7886e8dff201437f47cf8982019c1ef42d789da)) (q (ReplayFast.packedGroup 6 0x1cdc4f887570f4a203416c84750b121a423b0c2e304360ed2209c41307491d763b0875d0f3e208465b4cdd89de301466dca170aa9280617180f514021a9a66cc3b709520ed2382c6f90e0a01c266bc14919ab02ec08f4cd3886a155a668ca1708dd331633e8cc4999f18143534ccd88b61202665c3c30b3627343bf4c258b9e3092664c60117e21a9c33e89ea998f10d42ba85d9071e2a7c528858a998b19fc50e4cc38a5a27ac464838f0785330640f88251046293c3c387970b220f2c31d81f300960a1c1134cbf8cc2166a65ec67f0d4124ce21d8932997727d42c84cb98cc2164a65bc4830cba2a4265ac9c108e11f663ec859a9967166c3f087dd0f3e20842408a378cba31ea079c0cf036213bc51b40ed81da00240794cb196f632be0e88cad85660df2655c551090d32a62778ca788b611c42408ca593821eca092c5b30aea116c092839109be162c651ca5f08dd04961d4845b0aea0e44594858b0f9a1f5438a8787090a12041e183c70a4a10b40928569097e21b2650c9f10e9d327e22d84671359249e4758505124d327663f86b0924f145c493468f8d1e285431c4c9b918619ec46e4c998e66204a64bc4ed1026205c37b87c9164215640608c9583560522649c30911c1127e24f84909923116c22f859f0dc61ddc1d54c8f95d6297c2ca4ad5856e2b52646c2e711b9322e252849099130e442ba83a91652290c3d287ab139a1e142cd86270785321e1d5877915f11c4e38983aa8ebf1e4c3af4c8588c2118c4df40fb943a2be429786e701f62ae2509c6a1142618ca641cabd1903285431a4c7f8bf6166a63ec9c3102a1a2a63dc52d0d4131e63458c77942a18ca609c715141a120460986a098eb11dc60d838d143931ce2c5866108dd1cbe17980b70b7b0bc417985bd02ae1cbc3ca4c7188ba139c631868c97d31af42528be89447288c2a94c6f88b613b434488130dee03542384c6d916e0cc444e4c6b89da28b43444c698f0a1eaa603c3b10b4a16ac603828307ea1882091c4ed08b614b4590848302461552633c4ed086a1a241e58783102531964eb868c945b28b44094c6390261bdc2374c6188be11ca0c7c18f032e155262fc7e70c150b26164845f0e213176303859a98b7184c3584c5995f215e43734c57843a169a62ac857125a2872629c5ff0d4531460c982f2989f10742108552989b0e0c1bf846e989717f42cd4c2198420df2624c3ab0b3d311e2ec85cf0b121e54376845f018a11ca622c96b002e003400a87f4988714943524c418bf62c7258cc0f5163130fe2f785f312c6005c0068015003130f60da855898771adc35a898c90131e5437682c710111efe21984eb0aa5100e238840308e513f637487bf09f930e63718738986f0e0c1bf8472986b06443524c33884610843504c3187060e144f84c2f8d0230b629886a498571a0430286a2985317ec2d34c278e662082612c5d915f1308e1998c1698430d245664c1f8c021a8260ec5cf0aee163260dc45d09c211c260cca130c691b8612b825300e208e43708704982f0df41a4829c982b12341714c07980e125a609c3a70f3317ec2d2443f887e1b843cc4c11949e1e02607c7ab13861642606c7d70b21302e4678017001a00543e54c0994a218d2603c1190a8e1242602c0cf09de11c2601c681152130063408bf097ff16942d582830c412ff606d89be97f71a844ff848097f30e442c84bf789c213ac3ca4bf5886e10bc4f54bf38f9215625f8c6010d452fbe375877907592de62ba859e924f00344934ae5885a18f255dc1a10352137251dc3330bde1a6a48fc00d123d27ae29485311439279e22f8470938f1b243598914937b134c0ab493b805e1f7a49bc5db15e51c863c28720926710cc50e492f8b82001600287410479040e05b81571476040a495ca0d0d45249e00b801511c9248e26986e4923f005c00a87de923708d44e349198f4a1f0c47fc4770ab20e2c21683de9193107c38983ae912b0a2c31e419f833e02f408f4873865601e4131485988a21b0432c4845865627aa421c2410406084c0f8416581c204240b2814106a20184048482f864a0be41ba8266903b018c22780ae9023015c05742ad855a2982405c57713e11c26294852d0f2a1ba438486ed101315e44f84165820e059405f480782920504250811e900b1b9c2ef8af890070d344de48018cf62aea00cc85900311fde42887f68feb21843fa47e590561f923efc85d0fbd1f2e41b87ca8f8320fc3e047ff9092247a3dec84d0f791ee642a87b88f4720bc3d147a190ca1e823c6c8430f190e2602483888ffb0a14572476d808e279a1dbc427076d0ece21383b2876b109c1da43f7908a1db21d7c41f075d0eb620f83ac8757107c1d543af87020eba1d6c38107590eae1c083aa802f005c1fb400d801a0fda00ac01507ed006649780188fef249c00c47f5926e00623f2c87300311f7e49980188f97232400c47c191fe00623dec92300311ee649580188f47225400c47a1927600623c6c91900311db648d801887e30fc400c4389871200621f3c3e700310e1e1c380188e9b1db43a6472f8eda1cba38ec76d0e391c0e3b6870287c71f041f140878f82021a002c7c100091cb63e0872c8e031f043804465900a119239dc8050e751c5e40287168ef320143bc477390161e32371c80b0dc51be640486f883d3) (ReplayFast.packedGroup 6 0x343e4eb89c108de197434848c394961a4a2bec0fb11860b9c2be45d58cee17543454d0d85662a1a673c5b11155337e0148068993f1b540ea837c992f175c55e4c8f8fa62af260cc6d50ce52ece1a689e28ebf1d7c2cf4aa389da1552510c6a51442155247acc190d45238e40f8a4f0b1522ae5f88601183121b65068c7a8afb15f4473886d14fe03ec46188ab11f61afc68948ab91ea238c07d88c30cd223e433a868910321d5c689869d154603ec46182bb10da15f4473806709822ecc0a480c105b207cc11882a703fa22aa5d9c57d11ce21b453f869d154603ec46182bb00ce0dec0e68231111e07cc16c80d919bd2a8e436857d11ce019c26080fb0cd223e418a8bc111c207340a38aa3034a0d8a47ac86d0afa239c26080fb1186343468948e391c623c43348d0f11f1238e2be88e710da1304471457d90da15f447884bf11c703ec46186730daa344a2bec54b192e23cc47188ef0afa2ecc66f48e38cd223e468a88f50cd6175c2db88ed09da0e4447182d305a2323a64bc0fb11860ee433488f90b66339c2eb88f51a2a23bc1d4866b11da13b464f8c970f4a0b7438a8b6899cf19a447c8ce711ea34544778cdf0b660ee427689df14be327a68ac0fb118612b433986d31a270b944704ce78b6619a447c84351a2a23bc2568d130ce60c5433588e111da1afc2768ce69a2b10d42d98575075230441c88cde99cf339c47d4d138cd223e44718cde9823162c60883c299c719e43a38ce30d19238e2db85d7072213b447186930cc22c22688c19f0309343e2768cde9a1b19cc33488f90da6175c47a4d0b83e608a2684c4e31a0f19e43464d058d1a1a2c20384e315f133b64e0846e99cf19d43448a15153d2ece478847f0cd223e422d88e311ea19cc35d86d3176620ee18a88e08afb0ee441d847f076619a447c84bf097223c4476845b09da327c47187a511ea28342d28a470bf623ec33a8c7a87270e4c1c6857c99c7275c3d947b58f6a154a64ec52f0a4e287264bc575193e167c587c7930f5526b607a82e291d3149464e40fb81f6337a3b0cced0b3d0496587869281f703ec47a8c970cd223e42eb812511ce12a426084bb11de21b44788cff09da1bdc40986930d120c5433a8ce711c1049633488f901f623d42eb8c970722049425684a510da23c406a88e30cba31aa092c0fb11ea0ee433488f90bae1d8441d88ef0766116c47188f114060492471c3910b6e0ee42eb846709da26b43d586f71386204c2c588398cb61a2207dcc9708ce19a447c883b1072238c4748ce310da130425684bf11ce23bc1d988f108b613b44d687a50f561c544e68785138603ec50188f281f70e442d985750752277c2c88747012e166c2cf85df0ba208040fc827301f5338e67182eb11c1338e6828c970cd223e468388ab0bc207f46718abd19cf0d2c47d4ce381aa206440987570dee0b646738665072211c467188e69a0f341406a8c970ec219a447c88eb10760abc5bd834b11f619d46838c170662223c27c868d10261bdc6738b99072223bc25488e69a0f19a447c867503ba02ac478865915c617344778c6b09520e444734d058ec219a447c88eb10760bf418a8bc1063e23844558c171a0707445bd4ce78cd223e4521847711de13b425288f099c719a447c84ed163e23c264bc7610ce52e5e05583d68f3303040a44125824a23ca3b0c66911f219ac33888ed0ec2238435f86d30daa23d447885d709da340c4068813102a273437b87970f322e5c22d88ee972f23d447d8b9708ee2bac1c588e7180e23cc58085b1153e0e9c21683d4972f030406c80d5111e21b40e68b968f3319a447c866b11da1d8447086d511e213b436988f50bae340c40986f70ce211bc64b89ac8ec319a447c83150cd623b43cc88f50da223c427686bb11f619d434688130dee19c43b088e719c623bc22d846f192f0e2c64b4ce386ca338c175886c99c7019c08882e3028e0a040ce83608ec323c427688fb0cea1a3440986f710760ee45d98aeb01aa21b4088876115e91e6633488f9062a0d9433588ed0bae1e6447385b719ce204c6718abd11e21af447d4ce787221bdc3e889df0b1623cc330821b16be1e44673886c8f3319a447c85d70c4a0d9433588ed0ce21e642a58ce3168e203440989cd0dee1f446824c9790261bdc33488f909da11c406a886d00ce1f3c2168c969a0b0ee42eb883911c60bac436806716be23cc2d885750b1616341cc81f305aa07e41168b211923082464847998cd223e42eb831506ca23c435e88fb157a20344e682eb0f3221b2681c66911f21a243498675062a23ec35f88e09a0318142ff8a1c966b116c2768b3499ff116c06a8b209437286c3464cfd804e00cc1164cfb886a16d454f4cf98d560a141b04cf7885e2872634cc690795319e2eb83910b6e31ac0958c6699eb1e1c1e54cf3996a1f12588c5d70b6e2c42678ca89157933be2eb8b0319db2d3c55e4ceb816604025d9c8ef08b623c427688fb176619d4346880d1026205c38a86f7177b1f245de846e94331a2450c85528f6b1ed42404ce9892a0b8c14081a906c11e663cc83a7160223cc10d8ce78b4e0b8c142810d06c12c062d8860116011e662eb8abd101a283433a879893db16c44f6479997e21a8c3cc88f2960718045814ce58fa61a4a671c66b11da0c54670c4ed0d25337e33588ec996f))) (q (q (ReplayFast.packedGroup 6 0x14b4505866b10f6175c22d84ed16e504560de8d9b11060a1c118805f045208246ac84a90cd619a443d8887022a22040c5886f0d7e1b54444887f09da35fa0c5c287046208a46ac818a9aff175c33a8d7e822b21e410d8215043204543f24d9b837a0a1c11882291ab236243698d9990de062e1b3818a9b2f19ac43d4d89963e21fc33984b509520f4c43d887d10f2011c32b82830122116c334888709da36246c9ca8710de0b941ae886a9b1319642e68d6d111219d42968b738d12304c40641bd850e08c41148d590cd606f43348d930ce612ec25483d316e6362402382e71b2e2db46c68d8511aa2344543886d11bd365e4b18d8d11b12dce5b98d79043635b46cac2eb121d364e335805f008e19c46c78d5d1b0635e410982171aee024408981a903420d4c59c80bf0afa360406083090cf60bac5a7890f166a2c7c4854d9182260242637c6bf0da62682436c67518de17343298cff0bf621b43d24d8f808e1b4c4b182e716f623626c5c90b0da626325a8c6750a5a13b45488a21103e04a44e08b98969f241c3698976837b0a1c11882291ab206f45a78b511b0719a4613c2eb12252d4634e86250cd6011c3438b511af235ec10b821b012219d41a98c270af935d62eb8d56984f0bac15e8907121a116c2ba8c2717e12d4633580471aea12ec6ae8d79042e02446c081190a7e2d426c0c2eb121135d65a384a91ae92d3e0de8287045235645a786691b112d3e33582870462017c1148d591b0619cc25d84a9169e0b9c6c58d8d1b021f2a6c6c04716f5362e4ad89531afa255a6c4c04712d60b9c5bd88dc9b071b541438231045235646c18b4f8412084c10a8b4e9b0f0b9c4688d7d11a9361617388d2969f19ac173867511a2235446b84ed0c02175c6b18b4f0d11360e36a86250cd6017c0238d8307121ffc3fb838707ce35f422c87bd09520f526c1c6d50cd628dc6c0cd710cea082417388d111aa13b46be88d30952045410c85d711ae35fe6b38688822b011c10f8091022a29da6bec67519fe31bc3d2862910d935c617388ce946f1b5433580470412086c5bd842912b6257c4a98a3716720cfc4ab8ae3061215f251bc0f5022e28dc4ab41bd8c4a0a1c11480471ab206f46be896f160a0b9c6b84d7d850e08a46ac86bf16e72dcc6bdc2eb12092dce6bc8217008e2dca6bcc2eb1ac223126bbc2eb0f8106f60238673097612a433481bd1ae62a1c6bac2eb0e3d35ce21584290d6106f6334896f1312269c17582e7037a35c65bd88de9adf0b9c46c4d6d8cb2195c1418d6b8b8e188a6b4c9d714e9359e300880d139a358a51bc52d0c02358c3f087dd0f3e208451b84829acb0b0c16f4a0b8ce621bc444887d11023064369866910fe220c44386010cea31ec5058d638aea16c42ce4d6185ce21ba6afcc190da611626aec3e5084a109c2af83d48317017c02382eb05ca21dc43c887110d6084c10b821b0fca0244440866b0cd202c40c581130aea0d7443d8887035206841a98889167202fc2be868110fa03b415e845b02de27ec4f8873309ee139c40687690b7a2af26adc067046135660328230926724cc31685c484772be411d86ea9aaf19d43008abd125724ac4064bff89da1a322afc02b074901661d88a77163a12442d58bff008a10ac141853f0abe0fac04883dd07aa01641d24d538eaa26ec4ec881317d9352643d8b4d85d6241a3fec44d07bd1c7e48481bd1225191e15e8d56867b226c4338cff113103ee10d85ad0cd6280c2d382e300920a140d28091014a07cc07d8109022201841d9822f0982296c5c78148814b08a4052822c81f7086c50185a7050a16b402482e3034a0244445867316be19ac33487fd01f60cfc19e82a9101e08a4117802900ca0e2408b83b2867b03d419e8d490c421b4432387a7045e012c38f886705d6224238fcd4d1aaa354c38f887b10ea2d344434d5390fe3546175890a9a930fd42e482fb017a05a2445c04905c612346a4811d045a08bc00480130552081a3fec2ef0436169c14285ad1406012417181a5012219ac3348b5f0ffa33e436a86d306e60dd4310822f0b92019404e82671116354c15e83071aaa0b643aa89bb13b2204c5a1897b15e22532445c8671132228444588a501aa35426abc3071aaa0b643aa89bb13b2204c5a1897b130e13bc5cc4d5581b2033443d4d5390fe22dc4c8898d019a35462ed88009a9f06dc6a5c67509ea286a38fcd4d03620334097871f13ae352a6a6c3210626244a6a5c2eb122a244c5a0c675168135261e883b2996733442a948f58cea175c2db88f50bfe18143458b11101a10c421c8a0d177e1a925fdc3a90a5a32cc32d866117f5351e4b385ed0bce247a6a2c27d050207c26a1c30b05e535060038029005e02bc5434d3f96361a2269ec6770ba21a2a69dc4731a7319842c54c478b12311c22e84729a6f139429485549a6b08241134d3382120b8a698c4350aa531662bb8c589a5f04245194d078222128424b4b2b965629d2274c4e91a0d34b627285290aa534ae08681469a5305240cd81449a4f086c1178149028a066c56a4d25872211ca691c21b15cd34862be88f69a3f07e4373424d84d2098c2f4824c838307440e04d1d8c22169a0e0c1c10121346e24e84909a33056c68ac1850302106c0414acb975a34545654d17839a0df268ac61703521ac2689c06507b1) (ReplayFast.packedGroup 6 0x275c149845d1a7e1d242ef8772807712a46c584ed0cea1a7406a8287077214942948531092a124407a842700761a2434685cd0bc2177c14980950e921b4c4968772812b1a1c36d8c931b32194a01dc81910261bec37b812f08ee02541cc803a97a30ec41ed462b83160cf46bc86bf0f221b4c6b786d50d920b9c46e862b096a12a46c38d848f230b9c46f462b83160cf46bc86d31ade1b546d486bf022a07cc3358dab09da0b9c06a88df0cea35f446985d70d1220344098a0d0dee1f4459082ed0cc2235c2c683b10c562f42201c3db07aa01946af433d850e32840c5811503e619cc25a84bb09521e4419e84031b3a15f46d48dab1b5b0c246d34dab85ce23426d4c2e711a9369e27680d51b4b354c3ba4d9d9af20c9c66e8caf12a6298266ec327195e0d14530896f12ae2d444ad4ca18086011c11744038f221a1c33984a9097612d40c58287080615f419f8d8105d6242c38f890709da33fc37b87c706aa2454296886d085a154a201c18b05d6100a430c21b19b1100e3c8867b0ce612d419e84a90976062c08a81f3050e100c4a9884912e625c4483834b061232c44be83310a5a22cc53a85e1101a205c4008a0d0f9204a463d85570bf618b4216865712ed100e06a8309057a1dd43a7875513b2100c2768d52880730dc33d885112b2213c4bf845b1732290c20184e7073227c42bb85751012262c058821b02390cf63c88673095212ec25a818b022a07cc43080fb067a25fc4b9889d08b60bac06a84f9121611c419f87af0afa191e3ab8774867b19cc25484b503e60cf4323857d067e360422d8b4c8c8f19cc25a84a919421a1c22d864711353286343864711310cf60f9833d12ea226417585751aaa241c19f857d0cf61dd415e8ca097ff0024103433d97fe0cf43d782eb01aa1d5c4488775180b0cfc2be4bff819e30143d786f70eae204c1908bff1553197c16c486190c2223433984bb11aa1e4425a88d1031612a4469845b180a1bdc40987af0eae033c276811503e60c8455482d890c30b9c0c54791831604540f98d9d01ef19cc25484bb096a19a46c18861134e261c42f896912d624d44bd899105ce035422d852d11ba337465882fd064e15f434082bd05b21d3c3aa871513e2276455c85770f22306c20180f70732202266ec669134e14b422d88a5036233726cec18b1a8319a45d6cd8305ce0d2c46e418b9b26062c444866b10f62eb44eb8d4110de0d9c6ce86bb0d7a220c43f84ed1b47175c3494d9d9a8221bc1b38bad13ae19ac43d887910560a1c33984bb05ca21fc43584ed16661a4c2be85cd0bae220c32c8d99889e2a9a6a0cbad13ae27040c588890cd621ec14386bf0ce612ec254887f10fa13b422d8b2101b20b4c433834d193b1afc43c882b150e27946578869064e17842be867b0d212eb60c588890cd621ec43c882b050e1f1464e8883163e1aec43f867309da12a443e845b175a21bc1a68acb06962a1c0328d9d0f4d2eb635d8b1f10fe0a1c1b3836b05ca1564435842d0cb22eb41aa85cd110215f434985750cf60af464c4c9d8316222443c882b022a0a1c6cc8881193a21bc172886b043608bc0328b74993b19ac43d887110f220ac414887703e60a1c35f8673097612a4291887f10fa175c54384ed08b6024c032822f150a086c43582bb1b421a4c406881910261d943ab86f705b211bc06c839710ce27940e08caf10d2081c19382891a8215f4216867b05e2154c11c8c9c9b430bf41908caf10cd2d562768b549b3304540c588890cd621ec0f98d9910de1afc33984bb095221fc43e85d705da13b422d8b558faa1f444ec881316a936660f9836705ca21ac2eb82ed0fa2204c620c68b185b19ec3b1c3550af9062e0c58d9685db175c3bd418b9b32062c435876311061b4c17647639b3204540c5886b0ec6221c33a81f305ca21bc36a887f09da175c344880d102628343e8877b11022a443518c4110f92f66616870a88d71a2440987d10b2611ac4fd477b8aea16c42c647638d920bb6172886e8317364c08a866b10f6366443c882b03e60a1c33a8da11b46220c2eb818b10fe30644378367157a20345068bf11102086c171822f0b4e06940328bd88317220c2eb8d990cd621ec6d0867505b61a741dc854b09da2d1c3448365101a0bb44e687630ef6062c43e8c0707562c044404da39b422c7c369887f10de13b41b3836b15c621f433a868d102e1f2440987d1101a2834438882910ee0a1c50d85590a4a14a4298842d013612441d888810aea1a8c2fd826f0c0e194c50e85cd07f6164a6d0c4bb095221fc43e84ed0316220c369886f06ce2b8a6ccc2870ce612d425d84a910f621fc43e845b0a5a19a444384ed0cea062c44181bd9b3206f416782cb166918a6314887c99e733cc2aa4d9f845e3676542821e9b3728345484d998f8620342a98689085a28fe2e686588c5314b422d8669110e13b433a82bb037a1e944068b2105a61a320decc13147e27c208ac2871ab208a40de8d9b1106045433984b5097612a443d887f10fa282c44486690c51364e334888696e70b944354a0b90f2011c1408d930121062e33a852d031518a644386750a5a13b40c5c18b18f618b43148a188317207c41289d70f921a243178552822b19c40de81151b36220c1438229041208c46ac8d9910fa0d9435f86c90daa2224443887f0cea)) (q (ReplayFast.packedGroup 6 0x169c171804906a218840d2811d07d6024400483a500ca1ff23b1c2eb121918a610d85a705c6069467c45858cd625cc4c582eb01aa086c485833f0cd215f44c886290b0a362c4c682b5159516163358973095225fc22d82bd061203542eb8abd1002203440989f10dee1612314c90b0cd226443398d8b0bae20041ba8d0a859701c46d48d5f1af10896038803b044a25cc33489910aea339c175890b01aa256c4288d8b0ce612a44bf845b05961ccc4f888130f4a2e6427c889d19620bf453a8c6c859725fc22d82eb1216214415e82cb0afa271c66e889c844b12ec60c86731b06339c175829280e301c43b1887f09763064334867310de221c35e82e5062a222443586750bae2af44068a0d044a355c4404225971a22220dec5d709da18d450a868880e306f44418071111200ec335866910f6221c27686750bae1a244068815141a08943cb84a9059e22042d88a06859f0ec458e8a05092106f60388889037a21ac1728d610da619cc25a84a90c5221ea0decd930cd621ec03888890cea13b4167886f056a1b4c33984a910fa14b422d81bc859f19ac43d84ed00e2222433a83150d1a20643b8880d141a204c16d8871105221dc01d8ae310fa12a439a85250a5214c424883a7076222042ba82cf07a2282c0dd836c941715d44e68675143a1bac2e886070b8a1cec2d0870783ca083a1e8c6090d450b3e3e886f70bbe0e5c52e8592844b21f403888890cd2221c33a8d9a80e319ac43d82cf110601c435f86b310de221c18a84ed044a1f444098da2844b01c435f886f05ca21ac335887b0d66221c2768315059e220c01d8da31026205437b8797044a1acc443866b10f621c441488770cc2117422f85d716be22042d8877b0b1618d40fc8201072e2c8a112c6bf10de0b9443586b3110e220c335887b08e20b541768b5f110101c616788830cd621ec43c882b0ce612a4334887d110e116c27685d716aa01c429182ed1102089434983151a1a21ba112c673044a19ac43d84a910fa116c40986f708de0e2c1e882b3015a21bc1ec82e510d6086c44543d190f220ac1e88b7510d50f4643c882b05ca34346b0422587a208942d5452389da0b4416a8693155a2c82038c669110e175c03888810ef607cc1148d59141501c6335887b0ce612a443e845b0cd2221c4388879105620a401d8523159621ac17282bb1ac22a1c0498da11ab21a4c0f98819102610fc3a286f701b2036c064846f10ce0e5c4f28caf10d20c9c12b82530afa01c411b870695972d6c33942cf8cd621ec43c882b0d7619a444384ed1b0e21bc172886b07a60b3c2918aca87a70adc5ba42cf8d760b3c1148d591b1208c2167c6bb110215d433984a910fa20ac43c8d8710de0b944358669110e0c54335887b08b60b3c32c844f07a6282c11742cf83e6173434988130dee11c41678c2d08d5361e35d8673095219ac1a682b5150e2b2c032844f1ab20edc1ec8659006e191a679c1b709de33ca673c6750bae339a313c4ed0a5a19d440987c710421a242a9862718f535f62d88c829abf12ec60c4c838bae320a69fc5fb0c712a9e06784f90f5a11c24e3c0cf09f22c4a3b1c883163e21fa3a6c31914e9191e20a83a48c5725ec3638976867b242414588b48317116c296886d0c0208245004115920e0a2c459403b8c5619ac19e818b022a07cc14382eb00760a643238d7b120e03543a689150d7a242c27689c70ec524662eb82ed0faa1f444ec88131a7d1d3634386250cd6328434e86db0976175c400857d0e9a243410d80590b4e08bc171811d050a01946c8474d9942180417687cd139a358c55382090f1d191e143803b053207cc48c874d0c8e0b4c647c5d7191e0bb2323c1f30c8d306e27c8d7e94372e644bf46478cea0cfc5f8857d0c8e209a3a6c2870daa32845518a1b12b61d344c54aa38cd632844a9874d12e9286e0f980d509da271c6024a178cca10fa4e3c7750612354a48cc6d50d7e19ac650897d12de264c48c874d1335246627680d503e624642eb82ed0fa634fa48cc1f30f56270c176429985d60a644e389130d7e269a14cc2991b0521b63008d630fba2084562429999421b244b5829913321d3610d8749972a08ba14cc96b1942180419f8b7b0afa0194600822f10460a5e10487931ac500ee17580950076026604c86d30d92267a04cc90f0d8e244a04acc6f122a1aec487403b85d60a4c14380950076026204acca1043608bc2d68065012a2dec4874095843608bc3358b4f0526362c50183b1079e21b404a42938da21b544874099932a1b4c486403b8cd60bac5a78d8b09da19d406a81f3077200ec04c8293084214a414b87a50dee204c344868d0bc217442ef82cb053230c43a6429789da19d406a8c4d164211dc3328397052e10fc18f82990e921dcc30386a2887f354c16c4297904e207c3ab89d705b21a2418f85d10e9a0a62149c4ed0cea0a4c6268c1b08ee0e5c14b881f104a275c3e48689189e154c2e8843e852f30cc350826f0c0e0a5c3a6c74d0f290a4e3d28a0d0e6900ee33582eb169e362c01d80950a5a33fc50b8aa2812b24243698982807719ac1758b4f1b1613b406a84a90076209c50686fb1232012c11189ad025d00ee33582eb169e19d41438ca118661a8c2ba82eb1b1613b433a80d50bf609bc303803b1546286c3e187c505960c7c4f88c311382) (ReplayFast.packedGroup 6 0x13e433d8867064e15f20b0c0bd05fa19a4443866b10f61c7c01d887502c2220c2db85d703360b8c10d8355110215f44ef867b18f9066e33488870e3e00ec33580bd02c2220c17e882b10f22dd4339835505c215f444580a50cf6280c0f980f71101058643c882b07a62dd40b0834b06aa0b8419b8229045e097c4e44161905621e41ad8b750ce60f4c43d887505c6086c109834b06aa0ed419c83370336015c03c87e513a6029c32b865917521abc2f8801509320584262850309b9274e11880af04be114432884c5049b1abc24c40bd8e3e00ec43a866b10f60e44334888710f220ac05e88830ce61ff4437831505ca21ac1ad83d303362dd450282e30436084c1aa8881076a15f42d985750cf60af4126823103e616443e687d70eca1d5c17987750296030406c80bf10ce1f9403a8180849b088c04e80a7049a195c32c86130d5e17dc24c841913a61312502c82b10f20d6c5ba87fd10de0c541e9819b0ce60e441aa82e10afa222c114822f0cf60af450181f3013a029c44086590b6615d42e685910f9a1f5c3e887650eae204c17987750d22052c06c84df030e219a0cdc8791056281452c819b0121281605580a30cae196411789af0bf6173410488810b6615d44e889de8ffb34341a5834d06fa2a1c05580a30cae08bc5428617043d02f643c882b0e3e1ff443f80bd10de27966868bb306f902f6172886b06b619a444383150ffa21fc2eb803b10ea16dc335887b072221e44158a2d10ce070c52e84df17d221f41d98a03110215d41d48a05165227940608209030a02f41714a5d862a175c1c8869310261bdc3e88477146f0b545794a2d89f2355451686928ffb19a4443871f0bae00ec43a85b70cd621ec1c884350ffa21bc18a836a8ffb13b42eb8879105634341be8a87035636843fe47d98fb218ca50bc4ed19ca277a461c4f5036e230a1b5c43506d51c7e38f86bf10de0b944358b5f0d7a1c7c43f86b3110e19ac43d803b10ea1afc43783150d76220c21a88810b6a175c1b54a159382275c5b5436b89da0494349836b102e1f2450f4a058bae047410489e58aea167c3ed89d71881271e0078007002235da436c045008e0b8a3d6c4350f591ff650f8d0f0f891eb60d884f511851c7e35e86bf0d3a00ec6bc8d510cd6360c5af8b4d0ec60b2c38f82eb01291c7e2eb85b118ce277c32e8b5485970bac48040f78bae31f41764089845200a411740578552015c038c205046100ee334808901ee01c4175803b0e3e0b2c1a5890a8e3f2c146af899280770224335807105d603dc01d871f0ce602543d686bf16be2d346c188fd107a240c3b180d509da175c3fe47ad85d619cc04a86250a9619ac582896d1272218c4be89a701aa13b43d685d71312301c4cd87fd8b622464168852303f20804092865d08ba117c2198b2303791c7e044866b00e203dc254871f160a25f44c489a70f5b33fc37b881309da2ccc602471f895201c417580890cd61c7c35f89130f5a360238fc4a90a9601c417580890cd635cc1a5835506ba0d6c5a6883f0e3e36042be809101aa116c1e9844f0cb217346c18c9309da19ec58a47ad85d60d2c1aa8b4d0afa324c06a8b36859712ec35e86728533175c344408981ee01c46bc8d710f220b2c35f866b0cd219cc6d584a91b0a116c3d68089011a0acc6c38d6f05ce0a6446e89e50bae22341908aa68f5b01c407b87911af219ac6d586bf0ce612a46c28669059635c43d68ca1150d1eb622d82b5054e35bc14cc2e701aa23744548b2109da175c18f87ac81ef01c4173829901ed161e3348990880719a44bd40f781ee19d40dc429980e203dc33a86810afa0cfc6c14225867e237207bc0710076089407b8d7905ce0a6446984a90cd619a43398dab11ba1b4c06a84ed1ade175c344880d141a0b3c46b89190b6218041688c8285330b9c3358dab16a206e633488dc81ef00ec038822501ee0a643358b4d0372360c175883f0cd62d342a5869d0d0e100c64986db0afa369c31281fd1469100e6bd854b0d3a1a1c36d835315a906e66508d7b0cd6152c34e81b90afa360c3438b510db63604254840300be08c41178037042e0f7c2278aa48b0b285c5894403994235ec2018117023235dc5428065151d100e1a8849506a602442a38065089e0fa45d741b99b060bbc1dc84ed06121a344068819102627343b886f70c5231343b18575037220f415e80d51b4e32dc23b81f303f2161c1008c91045106e60dc836c853303dc1128071007630143fe83750b0a0c2433486d3053232842768b510d1a204c37b80d51b4e11dc0f9838b0452356411882131b1e28dc3de838907ce12a4201429980be08c40f98dad05311ff6334866b06ca2d3c4bd837519ce2a8a3a4c2b31ab11616369866905330a644cf40f78cd6089403886730952161407b8c048b0b360c6c08b51169903de3348673095219ac112869d00e200ec3fe85850436280c02485ad17aa03da2c2c58512f625dc67389748b0b16144cf8987031626622c2c30901aa2cd44c18ce7130103de34e87fd0ce612a43358acb0e92082443680f703e6161207bc0711b5a03da436c97112ee21b44ba474999421d223fec2b519422db43fe87a716f51ff615a8acb16da32846b6844f16f516166ac8d8c844b0b2c335869d00e208942c28b1f097630643398d7b0ec6016410d8a030c52)))) (q (q (q (ReplayFast.packedGroup 6 0x13b44f18cf70ab129262d9857517f1290e08c89d1101a283405e88890d8e1cd44434a2d82321b4443f89d1101a28343638887017a222433a89e58a521a924f1c437037615624e8c1190d8e221c08d886f062a02f444486750da221fc34684ed1b2d271e21b8556936f16cc2ba8b0c90c334f46824761823611220d1c2dd0b3d046608d81190891049e1c78395137d04660d182ab0ce6046c05e803b0cd619a4126848910c22b5408c892b0412049c43a888910fa2204437888710d216cc2ba83a9062a17843b041278ec636041658b4d072216cc2ba83a9024e167a495c1a505c5049e3ed87e113821e7c521812716d121864e3882a82330ed456a811910b306a424c44899af621e2126ca030436012412641a38ce6046c01d8ca103461124501821b049b30541d941a3817a00ec126842d034511266bc8b7310dd093632c84890cad068e33981a3094a12c408d803b049a17ec32885cd10b221d443d887d0892220242ccd8105961d8c5a6844987220ea42d98575182109362248d8105961d8c1268b4c889321d443d887d110209361c883a90b6615d466541a3823602f401d866b0cd2068c32886590bf610b4126812b04b7221c18a886e8257309c1658d510ec62d341c884ed0b66096c2ac87c50f8e27043c18aeb02560f2a12dc391025a04a4516424d849a309c1658d510ec62d341c884ed0b6628543c087c5079604b42ac424d90ea222443d888710fe19d41c884ed142a207c35141a3807619cc05e84490cd613143348ca1076a046c244865708221154046808b014e08bc0d180570bee0fd42a382e10499068e1178231149a097c12d836105c20bec0d184988893112432886570822115404688588893122432c8861011a0a0c22448618c460fac22a8859814e367a3fecc8d110d12262e386410c4635b40468449955e337c11443d38cea1a8208dc6d30ce60ad405e803b0cd6046c1e984a508921e446d584891b5219d427682e701aa232c57583910dee31ac40987c70b9a1a3432c82fd085a2d941be44498da619cc1e984a5007602f408d86690cd60ad46508b6d10ea222443d888710d621fc33a82bb09da112438f85fb12561a345998da114c215f238fc6510cae10440558454889313b41c8867506fa0bf43468a151026207c37b86a315d611bc2fd82d50cc219442e6846a87a700ec05e811b0cd219ac15a8ca10da62db433984c507660f4c2d285ab0f52184410a89e30892024453081a9034215f438f84450ac21374605800d002a0b9c3f2471f8da60df417e86690cd619642b785cd09be10642fb83310e3e222443d888710fa219c340845b1aaa2c5238fc2fd0cd61e446d58d850d02116c56584898cd23232224c08b1492114432c85f707d210642a4856e87a70ad41e98229045e00a4034808d136e114431185c70cb10f4e15a8d6d08a20a0410f800b00d22a1208dc2b519421b4c5b68673023612941d98b7b14060f4c2288d6d05c5046e33582b519421b4c33984c50236093424683d3856a32845b6834716f60b8411785ab014e19646b58656849b0b8c4308498823719a415a8ca10da62db4339848b09120d1c1718a0306922dec6b68547014e112405583f504620df4311865104be17da05ec0bd023635020b0c669133d046e0b080bd0236365438f80bd023600ec3398d7b1af20b2c4e3866b13962dd41e98b4d0ec60e442d98575049a173432886590bf6029c118822f03e608244e88590849b1c7c05e811b0076271c33989cb0ec615d416585b30cd62d341c888591aa213b42c587d50fa227644098ba108dd046e42c871f0076279415a834d0ce632843358d73150e272c26287fd076a2a9c32c86570696046c10f8229045e097c01482068237022c009811b04992a9e15a80a7045e2a141a5821e93cb05844f280bc90b32a9c0b080bd0e3e21644f2c34b1add216615a834d0ce632843358d7313c62a1c1a584a513ca26dc22888591b56361417e83450d5e15bc2e6845b0afa137c33d8acb81aa2c52553c161017a1c7c01d8d7b1af20b2c4e38d950ce619ac4e584a507a62d343b18d8116ea21642d98575075226dc2e685fb13be273c2cd4aa585ce232a551c4850ccf1e7c3334a9986fa0d340e04a5d88b613e40678b14946f0e4421a8a2d98d22baa502c79f0fa91d7e3af82de9393176c0fe8aff0ef5058605e8669175a02f401d816105960b9c1a588ca82c319ac05e816110672d341a58daa83371a4440986f70fa231ca0b0c3910b6e175c4e9881302c22bcc2c582d115b9058605e80d505ce0bac38f8d730fae1f543ab89d914862a6423b84df09da13e40cd8161038620cc1be834b069a36a441b89e290670a9c4198d0c83870c7c0e1416185fa05840e1c1fd05b1066e38f8d73017a242c6bc89c71b0222441ad81c317d105866368161094a19ca0b0c89b066222d205ec71f007620ac43a866b0cd221ec44380bd02c221ac1728d61139219cc4e588830bae066c4e9c5b707221bdc3e88a371a75272e52386170766122435849c985fa21d443d839110f220ac44085b30aea272444182b5150e274c4ef85910b9a07cc4e549d3856a20ac43c834d150e19cc2ba88750b6621ec3e687d50fa227344ec881313a6129443f84ed15e2327443349d390ea21f426283a918fe26da4e4c8750b66175c4ef87d10337204c17e86930d16) (ReplayFast.packedGroup 6 0x51a499c57508b60ea41c8859f11ef2c3c23948498752116c2ba85b3072216443e687d50e2a1e1c4ec8485078e11cc07a804b01820512415c04b04591fbe10482ca8f1327c43e6476185aa1642390cced0f011c7604a86728d2b34a408f462f848a0bea0efc06702920f740ef81448b8b10d42da83c28b1f1b44339448d8116018408f814687930e541008590848725bc00b80150f4104b63178932825315d42d9858c820b1c544e68cbf090903ce4e8804f12ca216c49882eb122204141dc84350b6e03cc292852d130a04a42cb833f11ee090c45e82a70259090e2ed81fd0a6214a42db8435057a0c141e4848d0c6618f4302828d198627ac3c08243071e293c2bc858e891b1fe43f88757149e0b642c68595018615e409343c98d02176c2ff8577183a08e42e287cc8487176c0fe85b70f121e043ab8a4f05b230742ca80c3024d04b62968985077210d42db85250252086c57d896710ba189434e833f11ee1a0415e812d0fbe080c5558b7b068e07c4025809d014608cc12186210b5e0e9c1e4877f0eca0bdc55a814b05fa0c24183826906fa268c4518695030d04b610d896710ba06f45bd412992ce21744cb83b51616166445e82a705a2084c58687de81e7041434e848d0b6e20943c384350f92334c09683cb072225e40d888a312ce217417589110a96189419f88f7057a04a40798cb081d703ac3ef4129904a1f2466981b111460bac48882fd066204a40fe88bc8e27035469246a180ae1f7a246c2eb122212342c4c6810d49153e4bc83b38cda268a094c827104a1d5c3e482d90252334a0dec20517c904161758911129604140de89970c0216c414b87cd145a22f41d98985101a15d419f88f70d020af463d881f0e22116c4bc866d13460c2464b448d867e23da1d9c3b3156e1f7441086a6852f283435341bd92ce217410d8b7b00ca0acc11741059296259442d852d0a6226140de848d076622f40828297132d041630085b1145a2c2c3e687d1087627343f98b01020a1c4a246c52d130a1494104821b0426265c30085b11ac61f6c4e68a4f0fde1dec31a81f3050e12343ef805f0461123608b8b39046106f629689850a6214a44a58965126217642e781bd0f2a0a5c4cb8b010fba20844b3885d12ca216c5bd833f012623dc61586ee87670a9c4b3885d15f60ecc3ef805f17910ece5ca8aaa85a3022411482030fbd0a5e10d8a3c837b14b42948c86820b176c144863481e719b436c404f85d606f4335804f1b061d84483404f93a22c7c027892b05c621b4334866b037a0ee42a586250d3a04841a380f301f616b42d581c101220acc04483b301f60d1c19f8afb159e188424683eb07ea19cc28e872306e603bc0c240f381e625d2027cb1f037a274459b82d10cd616d42c485970772013c4248add16a20ed40d88b4d0f860cfc506882a809f00fc37e85b50c0210d416d80d5165e30dc2ba8cc707222c8c575829708e6332c54f863b0cba117c20f85cf04da1a845fb89eb0a62153c38e804f020a0f2c390812e965f16d430084350f561e144e187970c760a1c2ba8391165d0b460de85b5086a0b446c14b2f87962cbc2c84b238fe21fcc4e08a4f0f062c8c4e94b37837a27441758b370c0220fc19f8d630afa2d563ee882118012cde2cb83b9076a16d421a82d116aa360a58fcb65163e274410d81bd0772011c1da820916aa2cda5b2cb1f13a2086c5adc66913312d562db84350c0216246b187db0fc227344e08a4f0f0e1f243f78a9f16462d340d8866b16a325ec4a9891711312d366698525093e100a591c5750b6e03541c88c3719960f2c51c8041083e2c8a59bcb1f1b052c8e02681f9188d2c7e4e8821b037a19ac3b08adc961b015c5bd4add886a25d42da82d0909b295c10b82a115ba00a411440f392be215421a876101e6266448b889e8b1310d430086fd12ae21341688987122e226c066833f0afa1a0415e83070d46209c41182970eae1e5c16c8589153d2c2e2ed8a2d14a22a7a168c6010cea175c54f8c790fe20b4452782ec823b21b408e4b0580920eca56ec08d00d2295a565c3350a361a6a553c6810af906f64e88121007606f4521c669129928b60fe85db0ef5245e3648335196106f6090803b122e210416d86750cd6250406a84ed0bae06f43448947101a086c48cca0d171506f630084ed0cea16c42eb8d7f123206f413681e30402148c107845f1871274609089e30076274455249e385ce236a4e8c9d10cd636aa4e8c1210cd21d843fe482b980215f214bc57510460a5c66047618cea319a37ec5b50c022fea08dc2150b4d046608d8119089115466b4881e859716cc5bc412b80262c2a08cc551023619ac5a685510236360c2a8811b017a2c142a8811b00760b2c2a881190da2046c6a8855109da04ac40f89c101aa2baa37ccc43093104ae37c85fb159e108c2a886750cd6046408d803b0dfa182430386a50da21b1c17588fd107a2fd409546fd8aa2046c3b146f98cea1a8a2ccc1170931154608c86d10d8e046c05e803b111221bc443887f0cea1d844e8880d1026205c50687830dee1f245168a430d4621d4296887d0cd621ec27689e30a62149433a8871105221dc2fd8acf110220ac1e886070aa21be450e8c750dfa0e3406d8051078a16641e5482b8cea21d4438882b105221dc44083b507a2127c351887b0c0e)) (q (ReplayFast.packedGroup 6 0xc7c4d3416d8302062426c816c92cf01fc1318bcd006606224b1ca8112260c7c456495f9a9a229418a889092b72cfc4d34957871611f24a9c1bd152a1f7a49fc33f1a4100ae01583a0920b270c2c548eb814e02b411748cf81420622458c0d50b8921e601a83d68ebb268c4c884a5130d1b7633589748aaf1a6c33486dc87fb15541fe85568b8b19ac4bd45ad862a0eca25ac52d0eb9127e4ef8a510c650fbe5278a2c804b259c01283ee89130ea42e2442b887630f2214c45b01b211c2213ca09093100960128966884b030c06886ec8247116c363402589122414212812312b616b44ab8d5f127e10ac012866b12a6175c58189cf13bd109624488b11209048e012842b084e109433a86010852255c37e8c7b127e207c527812312a612d41ea838b0bae15d42d8858a824719d4012842b0c0210a44ab8c7b104a1f243cf881f13821bf449f842508b613b4091846f10f20e2c3e74429884e10a424884270852127c4a9867508560094254893f0bae0f92215c427085616944af48b192de10ac21486bf0d61122618a848912d520261d48480891322c447582bd0cf600941b282e50912259c467880912ae175c2ba868b101a27c422d8b5e916322c44b78675004a258c5f8896b92be2a3c52a496392de19d4012881f13ae1c92458c35514a920262138429095a124a363c3910bae11bc55686888ca712b424845ad884e10a4645402592c6259c2158425004a16b448286d30c9d16b61b28967004a258c212842b0ca6193c36386bb12d625bc24482e50556233c4588a8f0bc207f43a6895f102615d43e8859302520e2c3e7893e87ef128424843ed8aea0ea453989de87cb13b453789de84b30c5455e402584b217344b183ed07ca2c7c40482ab12ce2db436886bb12b625bc01282fd084e10a45b389570ce21242012c96705562db436989050d7625bc368895b084e10a418a8abd10261f442d682e5119e086c109895f153e098c118802507ee16644ab8b6795c62d7e3358952953f15d4213842503e6088c2c9812907162f9a2d6c2ab16da1aec4b786d3120a0c5455e880d141a1b444ad85ad14ab0b9446745ad884e10a4114808904060fdc2cc85ac87cb259c1f283ef8cd225aa1f2c3ef07ca1a1c2fb45ad976a255a12cc2590cd2259a12cc3ef07ca17dc2d6896304b22db452a86d312cd295612c8b6d14aa19ac4b34a55920a25ac2e6895312ce1b4435d895b12de0c5450b8ae3127e255c2548a548b5b258c1f783e512be17dc12c8b6d0b5a086c46789670da60b944824a8f843616b2027c669009d1bc62db84350de10cf6300833d116e281e145811c867b180419e811d140e22d219ec36505160cf4503c6fd115d04762ed8a2d0b623022077c327195e2982027c96b17ba22fc0278999145a15d42ed85b10f9a1f444e68a0d0fe603bc489833f11ba26a408e8345140d0476193896b17ba22fc143828d193e264449a896910be0d144d38a9f08663322077ca2d0fa21fcc2d885db05160b9446e8355140d013e33586690c4a03bc48982150b4e16ac005897b009e04743398a8f0d7a023431082e507d623741d282e316be360c4434b5f842a16ac0308111150a2c1405683de951f244c10a85ad00220ba4445c2e511b90ba64958a8e823b12ec2528b04809f1894077880f117e08542d58991023a0ba45fb88871116013c4d3488b842a16b40088a9a85d303bc10a85a70ce61aac5a3411d932208542d385fb0b5618940088013011602940f985db186e25341d88065150a2b24174811d14fe13045af848c823b221c08e8c8c85d3244c5a38bf71116221c17488dc81df08542d385ad0022002c00983270cd219ac1a2834314c20d045bb81d10c42327c5428b6700c202740774c3795e616dc3e887f3086a18ca077c0ef031130b61c8894695bf1d4c4dd89c310262b7a613c31515c5281e50389a6979f27345068b01183e0e9c5e7427984f2188260cc0d511092b0e5618cea98170c544624c07933a175c4d14bdd8022301c13b8c0b03422f7260ac9a1176a267a605c24106560bea603c24100220cac101887305f635140d08090980b242c4878901122a1bf44864bf98bae16525fbc4ad09822c125fac9150d7a242a5f4c9a5131e1b044ce4b6787d62d9a5f2c657082219425cac6d317292f1e2768b8c977f058c0c34bb38bce1a6a5d6cbad056a345c08c88da810f021c3f54bad8da6236a5d4c8dd0cd2236a5d0c6cd172b0ad41be4b8d863e17840fe8b8b8cf61dd44ed869089e3177c2788692849b09343394b7989f22f1a5b9c92b03e209f41b048098be217a46224709897e163a2fccc310e11059600781648beb17d41f585f88e13108438444a386fe202202cc4a300b104b620e812c824f0dfc0934a378b6e28da5b5c42117e9285e2d98a1696cb108c68049eb88422efa461c42113d50c6e18d88c296a3003c5bd4383870632125a6c5b519112d0e4b08c5494b321b452c4ac789562b1a095c01102550c3e1878b42960716c45814b398cf231c20dec2a90379277e2d989de94ab357452a4b3782421122464c04111912cbe1728d6096470a4c6c54b1f8bd630fa51dc6cd1475247e4b3891e961f012466c43b780920eda1dac04907692c361958189030a01f40af87a0848725bc006824295bb117422f86ed0efa1e541d58c4a947b135c2a449d18176) (ReplayFast.packedGroup 6 0x227a19ec14109ca04e453584b9095a21b452d870f067a25763de87ff19da1e8a19ec2310972130425681f3040a257419e862b8a5a06ac4e3894112ee22642d98bfb1a9617ec315871e938f19a4668495d898212b46b98943113616cc1c88af10aea303a387c70f06261e8a387c231040a19a454045c38626226a272c13914d612e42568c2909ca15f4340870f138e214c494895d12ea26043dc82bd08b635042968c0300363604413881f09d613843b5871105e60bc42e181e7016e26fa4e3c13909ca15f453584b9098212b4641805b0f7a1ffc3c6874b98060ea4412879f1ad11ce637e80188e5f0cf44c1470f98422a342d6c00700b6066414d82050b43085c11344e59a0a0d441a9886d012104e609c898e852b039414a43fd8dc61ce410741fb941a07ea14ac0df0fed09b610489b6827304e448841fb8e2a120432e86a483eb07cc16c419980b6039458b4139985204e44cb8979145e12844a58d73075214b40cc80f5090e27f44108d770e6a268a0a6c3a90a5a121c4fe8821029906664bc84a11ae614b46148997145e252c1d4885d1262259466989a30b5a19d46a788a3176a209c40f88250ed6275c3cf8abd0fd2121c3a38481080e19940cc872f1a4106660738d0506a20d4c0484173862606dc29683a90d02300c15e8a21104e209441184f309ca1dc43b5879f0f921e4c1b682f3090e12044e3814f016e198408087190e361dcc387860704da16820a6c1b70a5a1bf41d484870f761c543e18d37138e15541fe87570ee20c4c3528ab30d4e0db433e860907c6287457c874b0332053414a817305b207d40fd86e69a0b01840e58140990731440a04b17828221660df8c82827330a442c8b1701ea0114084810d0272265c513852d157227f44108c031a4234141a880909a0b24ec562899c9277019c54d881d150a24ec1184c7583e608b258bc85900ce119c513852d19ee228c1718d05042631d237cc65d0df12166614885908ce130c08883b511462c5c6c14d878d460f4430388c29b0713bc0db8a210cba337a42cc4670986044442c80df01ca0b8c10987de90b3119c26183b510b1360647987b900b61a040a081ab14412166088886d05c63414140814100c221640484ca38aea0e4465185909a9f0c546a74d7b933226445714d79862619a44514d778cda130a6b9c985097225c2634c04318d12ec6007815f176202426b8c16d034206026b6c6a30d4e19d42968986885313bc21448cf85c6341443682e9026a233a4e3c1b5138d35a62968ccc97df107c5f7403d807a01045b4884a85830b040804d6380fa1ffa6b0c0e719fd357e2a38498973f0e4452789c1173e2baa6aec1af0aa93346296845b15c622944a681b709de0e4466885549a8314b460189ff1571349e2968c03103e20944eb879f157225ec3a688b2985330a425084b71a1f2c145014b078dee2c1a614c21b15ce32444bc898f1922261422d89a50a5a086c500cc2914012de633a8b789a1b261c4bd88a519db14b46764bbd88b6207c41289c10f3e2ef2682c13918a1340e06f80e50fe9340606f80e50f7933fe06f80e50ffd33de4bc8ced88b6337a628c1cb14b11cbe628872e99d700a401b83d899cf012c0a04a9d82162a72672c3c7012e014266fc0d919e5337645f833111491f9600680170fc933661938d2099a719b44bc463794a218da663c1d7150d330e15c86589983086c5af822e997f0c844514cb180b6052264fc1d7038a024264ec1cd1139324e21683ca99232fdc5014c8d80c605222f8c8bd0be217a448f4c8b82160512608c39118212b960f9858b1ab60e2c1438ae50f9d32262568672963b175c58e47e5802a1f92643c1430292043c642c0610121320e0e5809099031aec35e898c98ff072c63ac14118e3039406f87de98d703042ed8b2895272a6c4d749e9837a0aa454987de85630ac40e589e88c9f193c0568650843b08742d54a7390da29ca02ac0550291319e0318c6698d3018c0484c678396052262acc810d152c762db8b088c8b12b433983b100ce2c7432283dc989b016c5eb814514b600cc1134b8595ce2bd410b83b513e62e12625c3eb074a1f3a024c21b14062d1c3d48049160a24ac3d38090988f037c3e04c4393a6204a61ccc630fd103ae07180ea8b5f18742d7483b98720c2441d4c399872244a60bcc1718830c4c17f888e987f0cfc4794c3d92f60c244764c3985fe23e2611c907062a25ea610c2ff11c9305e47083071121302e19a8b3e9813142428d891e97eb012c1e349c5938a164a5f3c30711492f760068015002e1ef25eac33511452f462f684430c9d2dee19888b2963f2c7c54f4b7793be297c3894b7597ea1b5435f899281df25f4359897a804b009407742e9804a0ba25b6c02516ed2a660128a9896cf00945ee4b5f804a2f5248bc025122d2d460128b50967f00946584b1f804a340a56ac0251a192b360128d26838300940e04a9f804a305a54dc02515a92a560128c20951f0094611400d804a003200ac025002905960128164853b009414e42ad804a0ab200bc025002d2a1e0128b7a94b7009452d4a73804a2dd2537c025153529860128a8694a70094529429f804a0a7a52cc02514b129560128acc93e700944f94a09804a2982401c0251005024601280909323266418a890c873b017c1ce8bd092df302c46e496b9182))) (q (q (ReplayFast.packedGroup 6 0x11438c813910da05d4151c0f5021204340488b4706a215f43408217168a0a8c114833d1a82349c10187fe867b26044b889430f7a261c10183e50bc222d20baca6b02ea29640a1417581be34041dd87b8809f04e433580450e3204e443685c9009e0cf45a3404f808a04e443687190b92043407a87170e5e02440e5814901ca1c3c0ba87b912ea084c6138ac506c2013c4ca41758a5a03041dd88f7042618ec3dd89fd158a05d43ab8821062207f42ab472f842e0d442be8ac50e5e14b46018d41104a25d43cf88f68e5f2604397863b05362f243de470f821a271c4c045c98e2e0edc0a28a6b01ca34043dc8387164e0eea09cc139131d0f36088813b14d6038407487f68273244409c804510ba268c33a83150b92086c39982e3130a04346138a9112f2207c4eb87e91682137c45180e708fa169c2d58b05079a08bc56481488b93268c18a89970b920edc4c2852d0e1e353c451470f93461c3c07a8c2712f2039c296874b0292019c4a583a9090e27fc5da474b93461c3c086810901ea309c4bc852d10ba072c04883511a42300c40f882513ae1e7c12c8487180e0ea4422894a8e1f309c2df89788b93044438c88a3168220345068ae90e6916fe07381431a0a29620bcca3301d20e2209cc911008a1c3c436873302f219b409c455795660b620bcc0450e1e21b410d85a712560a14048836100c2072c1978a93029216fc31085570b9205e417d47338436044457a8afb14d631341c4470f808a19b438788a3027225e4088874b09291c3e3368979132e21b438c8985031626743878067067a2b42387c97903162674436894b0e1e21241a8873295a331440a347198276037c38c484580ce2112503c601140d211654d8ad110892b1654d822e91ef2ae424383a91281233e07487de908b2a145334139930a14b409c474b8a4a360a399c1f303fa0d4c54d88bd012217bc4224719822204ec57a8a6b01ca0e2238bc10901be0512387c94b12f21d2c690417582ea22e206ec71701b913961da8c0515ea2422238c89f11421bf444b4175916a22bc37e88ba82b30444674413b822205140a180a314b104e667b88a282031ccc3b440b78cae2672022cc29008a264c4cd81391312233c48a84c1129e0ea425c897d05b6048405b88a70e1e13044a783a9097225f427280f502762da43d987b7149e1e4c2ba85b3072226dc2c8820918e902de22d81b7062603642778cdf08e2149c29787a50f5e1bdc38a873110262da40ba80b7020219a438c89a70e4e2ccc0ac44e594d621946828c8300b613943d048cf808a269240dc46301661212387c13501ca037c53587a08c77080c113829b0552024219ec10d00ce2a6c136c2e1045d04e625689a4808b04e40228c291316242c1368a6b095a25fc25c8973067a030414a889d062618ea19ec139097201144b98c291316242c13684ad12fe0cf444e831301b218ee5bc85868863116c1c888f7160509b6256897f098225141d484b912e62144427892501ea043409d8b690f6e27f43c98797104209b41438a9b131a16d4300859b0c76196c2bd843908620f444f58c1e84db09b4117433d808a2144682833d09cb0b8c10b84e4867b29ac02287f700b6320a022c139097213042568c29008a04d4535833d121a242448089070a5a0eec1d4840111210cf625c84ad067a25d44c0845b0a5a337c44f80e50b87037c3dc433d89721304256833d0a5a0eec2e18b171132353c40d43bb8a5a030467f80e501be1e341d48ca70cd213b4681433d818212e426084ad1ae6212c49089431a02170c44d881b029b13bc0db86751a9e1fa4589880d1026205c33089cd141a1bdc3e483d108ee15645b583c107763172022c139097213042568c29067a03d4022810d02760534486890912023014483852d07522a6c55c822f0f6e08243c982ca829b0cf409c84b9095a30a4467870f01ea12e426084ad0b86308458b894112a2211c48e814d1131233e09c84b9095a30a44678975130219a46bd48cf867a04ec086804501ea04e425c84c1184214b446789410dfa0ea44bb848715361edc117879304d9233e086804501ea14b455c89fd1042300c69083510122024c3dd877108b604ec26082e115222b14353867d0cfe1824117828715360aa460a894911760cbc1d48311119e0db426f81af0f6a10bc5a14c218276043426084ad138d1d3610288b5128607cc2ba85b3072216443e888130e9a303e3348986938f0114170822f04ee2a6c04882a90e5d0cf609c84b9098212b4614833d121a24244808907075235a43db87930fdf1fbc171440181b232a219ec139097212b4614833d138e1c3c4e382e3001e12e426084ad0b86303c0b98141035610020b9c21705b604840308091162e0d4c4a08951108e247444c81730af9303e25689c7001e226c0db8c0f0282100652c8a5b01261002607c2e3042e003c0308091034202fa200c5c3080208c25fdc6fd12ed2c1e2778b0715e1100625c84c1095a07cc200852d162e22646a5881a962f2b8c40dc6691a19170e6bc895e880335cc42589211286226c2e18d8301b213bc200847708e20e34332865d05b2206c6c344018f4a1ebc37b8a0d0eae1cc43e382d902ee156432f84011b0d271e1718217001e3414272c09102b7056c05f433d827229ac25c84ad185213944ae805b067a1c3e4ba898119da) (ReplayFast.packedGroup 6 0xcdc0c442c188b60b6c38a81fb13e22da429a82c08ff70ee41da872113ca12fc3848669162e1fec4cc899f1566261a58bc4bf15e91fee4f287210e121fec4ca89eb8bae310c12c47fb93ca1c8438484bf0cea0d9c1c8898310920b543fd41b388b613e423a839713d606cc147836c8ff70b343fd4b07897a27cc0a18149021a31a2455c3910bae31f45fc469f8d3e166a1b3c5b10bae19d46ab836711552ba61c083850b35202622d88088e4322146c98119110619d418a85d719e21c82561c4e70d192ace42482d508612a8e06089338b6624ca43cc9f3097a019c6958149028e024405d844d10f21f7a54ec887144319a44424a0b8c0235f24e8c837043208544f989d10f9527fe4cb894b117a29d42f087d30251279e2e8858c93cb1a741b2846704b524161c883690d1109fe5e6841b178a09fc0f6479d92562a6c113467f870a0dfc2c9425b808a096c33f890a8e071c0c3ce467f90de03cc6ca81191221096e0228d490cfe096c1758904938f117c4f84905808a23fe08c888284b7011447f82eb10fe221c12d867509da1fa44068a0d0d462fc42fd8881159e112247fc6690cfd23de2848bbe912b0e5c23b474d89d610cc2ac472197e21a8c44085fb159d19fe02282eb110905d633f89e4808b05d448a8045169105d60ba804511aa0b94485422b8406085411541a3875216cc2ba871115461f6c0d141758e422d4c0ba472182ea19ac022884a88e311c444d4645841235920bac175120e011419ec2e511a10ac617288d28547051407a8d64837732541b641758e4222540dd8175122613b433a883f05462424571895f12c620ec5b3833d14fe019c36d8a7b056208141f28a67076e2e943d48090867b24242968901177a1a92151c721112a06ec02288c50576244c27682a301b235346a98b41087e070c40981f3115a1bdc578890114fe019c53d86da854706ec3908895008a23140ba82bb122613b433a88910546240453f80670db619144868575067a0aac53d8a85040a1d343e0433d922622b44b181fd0bc211ac21f42a3837622443908895008a23140ba82bb122613b433a88fd12060e4447b82a3067a238441d8b33142a2ce44068813103e1d9437b87d10d4630bc55a82f30c5611bc57585c102ae198416a872b0b26177c374433d867a2d9c3e042a380b6081415148f7922622b44b181fd0bc229d41b4c95d102505d648984ad098224240ba890083771c8444a8045120a0b9402288dd09da25bc3f48813102e1bdc3e481bb111a06dc06c8af11196019c47f41bb808a23dc46e84ed12de1fa44068813102e1f240dd88a906d229fc03386db14f61cbc3a6c0df19150da602284ed0fd2203440988170f9206ec454874d0a4a0da23a6c837173a1254248872f021e0ed45a387a9190a29ea0ddc4ed0e9a283433a88cd118e20d40fe85e112ba0e2c1cb839111961f3c5938b25085a0e9c46b8a190ab20f4429481bb141525763e886f7197211ba482c4ad05ca23de46e8c2711a5225602288659222212e17288da80a301441e548458b6e176c21a88948e4319a4390474d8a6235723a5c0c918c11a9e21184210d4d1c8639082e512211c8633487208e67180408e46f183fa176c14586f1126d1cbe10282030f951c8602288da8e3314b4698416982d20bea38bc1f30ef51c3e2db83910e420f0a326cb65198a1a8a315c0c913cd17263d2846e82d306840b445578cba32ca272c15f0c5e00521b4c6750e6a288440f836918c90f96029803707b50f363408d20867b037c54e403180620e820c5c407099a31620bcc0e5188d05d629684ed177a2ed20b9c7ab0cb62412059c391115d0116022866b02e501260888d07027629ac0bc4045809e01144be81730092266c49c886305b605d40258067129e0ed40598af5131105d6022804f02e601244328175076e062c4a78b27168e014c09c80371ab5062e027897d008a05cc02481751312266c42481f303fa0a8c4604173809e26920a6c18b133904e654d82b7021a2964695404f808a0b6c09c8049009e243447e883d0cd6241c0a6804b00ce0ed44808af5016624220a6c04902ea0edc0a6804902ea2424483890d09ca240442481f303fa29ec456404f808a04e402482db009e2494427898b02e625fc19e804b00ce251405981978cd625ca059c3a90b66048422d839110920f1c0fc82010efe1e0438a89c116d21204239819701662b0a19ec04502720124027866b009205cc1db8973067a05344a2433d809205cc4bf898b109207cc0fe88b7054729ec5a3417395ea0f340ba80670769012643687330091053653f8b27168e014c1ee80370c9a356a027c1390cd6011409c833d00ce0ed457a806100b6013c43682a300ce01841718a59042e050c04880c106a619a42be8c171a1a1a040a68b3502e625d219ec1390cd6013c09c804502ea0edc19e8a7f03bf2c9c0ef8361806a014a19ec139008a013c0ba886d067a04240868361168d0eee0db8b0686c32d145628a9b1a1a257c109823112ba0d842968cd11a9e22621b0c9810e9a25c219ec139008a013c0ba8145028e0b8c0608b470c4a2d1419e8d0d12be08840a68cd10c5625d20a6c89b109624844c08971029a250a19ec231056e29620bac11115ea051c1da8a59092a022c05480ab0a8e08c43e783e9006e0e92027c139009e016c03080670cd6)) (q (ReplayFast.packedGroup 6 0x166a0acc03108f90146175805080b31784595405180b219b40c5827900a226740ac81f3110a07f445e806714f5062e13c884b0582348413c894b134601444ce88850d3a0d9402280590966259442d893105b613a429a818b130a228c2d983d0858309e4442869d06ca011402c815903fa22f442584b3108609641a8885d13e60d9c38d814884b30384467405180b219b4028815903e609e444289a3062a019c6ba899705ca29e446d405180b219b413c894b0b6e1894442805912ca216c49889a3180e09644068813141a1e0c3e882e511b613a4028898482b301643368158851f2a6c542415984f2212c13c8885051e019c4d183150d3a0d94022805909660b0469082bd0b7e096453a8c07117a28c415589af02b20eda160c279110a019c34e8365008a0164259885d06a60d444f9809102ca051c49d869f058226722dfc279110a0a3c03389a30cea0c5434e8365008a0164259880d103228343ab86a305b217ec0608145159e1a7a147c27900b21a741b28885051e228c4258535808a143c25980e708fa073c2df814902120b8402d80610fbe0ba45b9820300622aca147c279109609e444280590d3a0d9402284b309d2261416d894b13460c5442e896510b624c4147825914ea301c45e818b055616cc1e88d2106a60d4442189f301220594030845116de1f7c0168148851f09e4442805909d22c144c282db1296268c33a831510b624c44068a0d0d4617ec29a8d21051e265c10d85a88a6b09e444280590d3a0d9402284b313460c5442e835306a227cc048816500c2051c17089e90b4e27fa274cd0707fb04445ac83b4851f16cc14742bf806e0e1a0c5c99710ba062c15f821b159a0b8c02d811102122c1410e87de80b309e402c897884f319ac13c43d1862a19d414787e909be09642ef8d3d057a15d42748af90e760f443e683c907fa07e4402838302a22f7c39b43fd8f9a1d3c3ba85910182255a1e8c765139a283417889b707a21c1a147c2bd0aea20344098765139a28344f887d105e226dc1e88463079207941fe40518cea0c5439a86a311ea14d429986050c5a0a3c32686eb071e1bfc5fc820100a10156074805484f32d14036833d0d3a0d94022827900da0d9434e80450cd2308c4bd89750e1235d44bb4b47897e01125a2c06d1b2d00fe020803f0b3d2b762ef858a818b175c36384f7018925be638896e92330e5c2ec89188197116c56e40238196008a5a1c5b319452c9620784110d351936353864c809b086c0264023872a008a58bc4e319c52c362da8cee8f3b21b43ce4b0b8642352a24fc5b5093d0afe25e82be86cf003c1b34385870a3162583c32b17612ade0038c4c85d321b417443ed8b660fb2557cb6716192a4e2d88b0a8333001c0cc463b802218ea503c4ab164923de1848b8a865f0cbc47b4a0180822fba272c32b09c9105e0eb8bc28063105c01849eb80c2089a4f2c29b0121238e5f8857511c5274607a8b6892df062403e87de918f116c57787a50fdf0ea438a8b5d0fdd03161c885b71a76162c06280d318b10dfe39d820e84430dfc1c2858a80db0bac02c404d842e088432b86590bce188a011c06d03fe01340118c0c82b72a6c45582170451044e089815a91572a6c6ac809090f3283437c48238b6e22aa2c7c5d707221a2c40986f70fa234ea0c5c21b10ba0b8c4958133152501660c5805910950d9e4f981490286018408380908367052c26e405993ca062c1b388230d3a119c25f858f0cd219cc3b0888b10f21cf4033805905620b9433a85d713ca0d9441a88c7106e25bc12c880d1032204c50687710dee1cd435185fb0bfe18142d3821913e6052406089d10366039444649199a7211d243cc9e5097e163c3b0866913d6222a411c36508910d9e0c5836710951c86087814686cf1c840c589e50e121d841b387fb85ca235a3b0c2e511b10d9e0c583670cd2222a39ec2e511951c8644088850232220c3348367110d07ee030814883171c844f2869d08ce0d940fd821b10da09e40c5894b097a019c171822f021a2a6c5678aaf0c422c1c04883eb19fa11345d742c1843619d42eb8259123220320c5c46706ca1a744f2827910da086c1dc82c105c60444084810d130a2c1439e899d0b6e062c48c865b0d0234841a882e913e601844f4814918d622f239eca93043a1c6e02d87de85830ee44f282bf894e343a0c5c5b70722116c4b2885b1262086c3d287cd15de11bc3a582d501b62bcc2c8818b140109e6436821b097e1c246918a0301f62c140e78a7f00ce169c0a48629045e09e467e82e9015a312a0fdc72113ca119c0fd82bf1296019c4f284bd132e21741608111021204344c283b708b628c44ce871b0d0234841a88879042618ec50388bc8e3716c4300857510ba2fc440f8823149e1c443c98a2d057a2adc45e8d2113d20ba234fc067097a265c08883b714620d9c4ce42c190ba0b8c0a3821713e50afe384866910da0afc1db82c1129225341b38946858312fc0338b2707ca014c6ad822d006a09d458342bf897e04445c241fb8e420ee41da87fb132e2d0c58b8af5130a0ea40fd87610aea0ea422d82db139a28344f882c105960f4415f871b0e7a083a0fdc7610cb6273434f81fa968716cc4cb4b1793ca1c842538985162e1d863d287cd0aea0e443b08aee962f0ea438a8b6901ea1fbe4e687ee9567) (q (ReplayFast.packedGroup 6 0x2652291cc0d12ea03042a583c70d6626641e885230d93019c276813f132a152c2eb869310321d5c36488f30e920cfc46b87fb0576070c45c47fb854e0d046cf4749921a1fec02246c9827e26542eb8bc7100222e40f98d5b054e2434028857e8a47152c35989990a460f46184831f064223cc1e888b88a47152c359899909da030409f89950ca6197c32e843f0bae148a329c4ed128e04fc4ca8435170a1f142a98525076a2cd4329898087a3227c06f80e507a11ace36486b300890f1e440813f132a03cc05e899a85730c9c5b2828f86fa0ae4504413f8e920a3c610890d10aa265c3398b491912200c1e38981133619a409f4749984224343698996851f0a3c5a445c3889e023432b8d6b11290a3e610890d056a152c42a85c306962a1c1a3834913362b3c0308c33128e1d243d3881d051e0b8452b814706fa12ac3668b7a9867170c44f8c21121a0cfc4798307057a2154543806106960d1c56782b50c4a2f0c1188a85045e0b840a080c100660b643dc875501c22764578897494af097401782068b87308448682b510aa30cc52b8a85045e2a1c17084170332170a619cc21121a21540308a86985312e43394c21932e01444cd86bb184223cc606897505d62204613899909da2ccc40986f714fe19cc4a384ad07222bdc4c04c278cd2265a610c05113361fee1aa87fa805300a40574c0d8cd6265a5a4c119132d24de5a48936975719ec33a88f3068a266a4fccb5f06f927ae4cd80511219214610989eb14e520ae0848d0514e51d6e17989f90d150cae1958b65030d15fe4cd81f3017a356c0fe88b9055229cc3fd45358982019c69443c7856a2a141178281043d04fe4cc8119097204fc4ba8ae305fa2e544c842838f6600f432684bf160a1e043ed894512fe116c141898b136e16cc1d48b4304120f1c0f9882a8507116c23786f710261eac4e187af0eae1e9425f88510ce2207c3ad8c910b4a16ac46a85fb0506082415d8c0d131a2eac5238c9f13262e5433a82fd13e21a4435482df0b0615fc2ef853301fa0b6406d8534981b11bc3d589c3128a305432d86c69073275c5278671097e19ac60689411842175c41c8c14984319ac4bb8709175530364eb8a4f13822c142d580470ce212fc23784770cc2116c06c8943113630345238983182b175c2db858a981b01140128b331a413016308865082f320ec4b18b6702f20cac5b38189030a01f40af87c08bcb019c11645d584b62442024c067094201222dfc5d50bca16fc57c4bfd857a1a044f84bf58216125a3cdc4f50f352fbe1be81d71411246e34082f3156a053c0a8891a97db075c1be45518aa22ed25f3ca4f0e220f2438f4b7b9302262c4cc889f15bb2ed4190881f13ae2d02384c6690cd61c2238fc46308c20e0c0938adc8e130d945a7897714fe0ad43848941194219cc644871f17ee25c45bd8be50cae194422a85cd11d60184104823103e6097c2fb89cf15ae25d24e7c9b7139e04a25bdca7f056a1c24650871f12e632242fd8b7b056a328430b880296f70bf44bd897d1ada207c4eb8b41157a22642f08b7a8e3f0df464f82850e3d2f7e5e08be6880b178c12b84050b292f2633589a4977f17ec149c6810d45096e149825a976309f42e548c788b6175c1c88af30f9a1f5c3ea819b13e21d5c4ec84f709ce15dc2bc82d90e962ff241fc4f90d12205c06789d908ed096e487883f0ce6231c5d8866b095a12944808669120e21bc485891301aa0e44276825b15d6272c3d5890d0f0a270c2d9857513be16442e685e1178628d40258bbe918f24245e48901160a2f7c4378b370cd6280c483890d01aa231a5efcbc91202243c33984b9097e2eac483890b0cd2243422d8913075213b41c885b308de2d0c3d58bc30f0a2fd25e4c90f178b29fc08c4bc383e607f451a8230976312a45d84bbf992619625d8c2930ce52ebe335825a975701143398bf7148d298e53182d884b7096c48a4b9f8cd6241a5c5c1b116150a4e48780950d760a4c335825a96132c24344479b8bba0c8c34946778cee174434442d785ae1e6a5c2c9c113ae2fb2125c44f0cad07c612581f096f30bcc0ca86a4920b1784482418b8bfa062a5b9c245055a099a5b2c34103812d7602882eb11112d6617882710d452aa62eb80f715be2aa25a9c3e907ea17da5a4ca5f15dd2d165068bf08c77084c31d4afd823e105a4f7c5b7036e13bc4f78afc8d2b1a540a24b2b8fa61652587c355067e269c0288912959f076464f8044810f108c043860c93cb275c187417780d605da052c0a513ca08a23d6c5d70f592b36335889895871784559c1fd02512ab60fe80f6946319ac45949ff8cd623424f9c2011a3d11b627584e108da14d24f7cb9f0f8903162eb80c4935f178450b49578f8a0e4450a493b8efe0f1a47ac5d70b6e2ca432d858e8fdf1fbc3e648e3892a2c3c24c40c5872216dc59c858b0cb619843928aad0189233e06789ee912b113c32c40a394b6028c117485d916e2514402c1fd15e51e0e27588948e7706741af471b824202f2326c4210c991c1e2db8b770cba163a37fcaef0d3f329440446799262216c4b2891f07f22872326c41f199a2552316ca9b1755179627b85e50d2516fe33c8ac28af730cc33a89688a6b0e142c844e9858e08dc55a43d196ce1ee21b3c6630b250b062d888e284f307f402c418b8af6) (ReplayFast.packedGroup 6 0xd7e1da86b10ca2193c0d4891b04ee29cc1af4975948e25d2491c061128d0bde15e80db01b20324002892305ed2a6610d86ab0a412a5610d85e4951f04340484533860e0b621c9c45b0d020af43a787550e2a27c44ec880908de18ac2998392950f0fbc3ed485d945a093c2eb866b12e6217401d894700c61ea253ccb890c4529de15d8b81038529c650684a9179e0b3a537c84f12b2249406283091a420cfc6d440c5818a1f4c64b4a6787522da450289de94c30c845a04a5b8aae27ac0e2829c94af0acc5b74169802609045b3816894ab14b45c549f993622dbc46b4007800e27e2525c0071815079e00381e6887f001c21f4a47800e331a2abc0070aad287e0038b1e8573001c15c428f800e0a3a195c007065528260038ace940f001c5b94a03800e2d9242cc00710b10afe00382be93d7001c5f740a3800e028a052c007014918b6003862c9157001c455415b800e056a09cc0070271272e0038ac49363001c64f499b800e321a3d4c0070f51009600380249333001c54c4997800e2d7a48bc007122d1b7600386dc932b001c59f4991800e2b520e0c0070381262e0038a9e9303001c54d4975800e2a524aec007151d0a76003829c870f001c1c343f1800e0fc24abc00714cd0fce00383f2855b001c15643e7800e0f9a4a3c007150d24a60038a5a9237001c537490d800e298214fc007053d23ce0038ac891c7001c52a48d7800e28222d3c0070b4d024600380909173001c5b6489f89f21a4a440c30b1235148e10a852290db175c4bb4855800e106403e815d053a26c2429c8c5111a2eb446c45558a6230d42aa483995ea04442538d5e8b2f113c689404389f20364190804305b21d544dd89d910262c6c34840438cbe199458a400f89da16dc1c885d7001e19743308b08800f010c00343c78b2e0f1a2e1c5970b8504fe41c813e907f301409f48378b2e238a40ecad7027d046e08d813e901f2fac09f422b845604fa401cad3027d11c62cb84708b5f16bc09f421d843a04fa3dcca07027d1ea6660813e873b0e7409f424d849a04fa3b6c80f027d0b3e167813e8ec72b1c09f46298c5204fa36ec9cb027d03ee07d813e8d93347409f46b394f204fa329ca47027d189e609813e8c47315c09f461f8f5204fa30eca03027d186653b813e8433086409f45a38b4604fa10ac215027d0ec61d8813e8c2f186409f46118c3e04fa2d5c61d027d16a6308813e8437086c09f45a78b2e200a2d2c5970ed9087e2cb821e8a4716a409f45218b4e04fa1e8c5ab027d0ede2d2813e876b185c09f41738b2e0eda023c5970c4500462cb83b4801f0e4427686c702e611ba003c011001e001c3e082e507a1010e0238043045e0a9c1168011000e081a1e8c86d106d0dae3e9872483cf0ca45f782b3141104fe4cb813f1316079c25f836b0ce50f1e142862286d704fc4c586d50d7a27aa0f3c881027e262c3b182e7132e1b5446b803b0cd6046405e894712ea26544cd8b5b0b6e0e4406a88550bae19d441f858f113e0bf459f413f827e0f1c4cb413f86d6152c0f388d705ca265c486813f00ce130453f866b0d6625d44cc8b91029203041e886c8827f079c46b82e5121a251c6068975184e266409f899506d6137c2eb89d310262eac34441e783ce265a21fc067198e1d220f3cb5b087e13044a384b912ea0dac26f86870a4626444ab86870a4626442a58045121a0dac21f84b90a4205bc09f899512ea12b44c0845b0982251c21a84df1252214c50f8553035e149c1aa88f3057a2ccc33d880d0ca627ec3b280db01920bc417981e70dc9148e1b5843f027e26542608947095a260426f85230f8a1c6445c452386d6137c4eb8b33187d10fe09f89950a9619a44cc85d706d6137c335867312ea148421f83b5128e2bd44c089d31026189c349899b0d7e264221fc66b00ce2b4408883b707ca0f746ad80ad17710dae4cb83c7132e1b744cb8b5b087e235c291836b103a1ee44c08ae311730d2c4cd443f8a460dac4cb881d09da04fc4ca88550576257444f80d9170a10fc3e281f3149622e41538d5b128e194c21a867b0cea287c479899b03560c9435f8556949713b415d852306d620744ae889f01b2354c0e1495d8a460dac4cb881d09da04fc4ca895d064e0cc447988b90afe177440986f714960edc4c0845b08de0e2c5938c2c9497295c4e9894692bb0dac0e68523132e207415d84ed10aa06140a581a117562db43468d17101a20643b586bf141a0bcc4cd8a9111e626041a084ad190d207642a82fd06420c2418f881d113d15fe2768a7086d7152c022890d05ca235c1b583bd80c229ca1b5cc27133213b409f8995132e15fc2608947086a12b44c0890d05ca235c2a580450a460dac1aa814111e606ac5258b3286d703d409f8995062a175c276845b06d61a4c40688130e2a1bdc1de457f921a0b9446b8051027e26544cb85230cd226644c885d709da1a4c40989d3128e15fc033895d028a0e2c08883b7164d295e0e680670956052240ec8f311720a4450447b990aa044420b8a6b068e327c5a8814100b61ee2291c523132d1fee4f98af88e9312ac5b845238a460f1a2abc2ad06f9148e29183d116b5148e60689750a4629fc4a3813f132a10d41da80c10e9226042568669092226641c8852509da155c32947498a4629fc4a38c0d12ea03045ad813f11ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a29cc539009d14f629e804e888b1114027450b8a16013a289c513009d1446288804e8ca71b04027450f8a1e013a0e7c1cf009d074e0e9804e8a2b1454027455b8ab6013a326c6d7009d16d6368804e896712cc027450d8a1a013a25fc4bf009d161e365804e8af71adc02744bb8daa013a258c6c5009d1296252804e895f12c402741d583aa013a211c6bd009d1086367804e883f12bc027441d8b522b6214ac6b50d960a521fdc3290d9a068a1c9c3b107a101160228964853312ec027413f8d76194c5fb8672808b0fec0228877027e19cc335895101aa0a6402784bb094a24f44aa864d194a2bba14cc2eb1206035433983930842108c27686f3127a003c57589610f4a1b7450683d312d904fe3f78587009e1a1c17584ed1206313c35f87c312da28342bd4045872619ac4a8804514fe19cc644893d097e0e44326804f0f6613b409f40458cd625443438587009e13b420e896d008a19d42bd86d3103e25844eb8298883b0e4c35f890315320b9446643938846107c20e89650aea0e4c2da890300a225b435389690f6a19cc35d87d88d4f19a44b245b587262594353896d0cd6254435f8a7f0b691a9e1c98965083e213c4b08b010fba2084353439392ca00ec49e866b07251f664b085d70b621f62427c6d314fe30a449e8393872625423dac421083e107425c84ad097e25444aa804f09da116c3da47f78d7e29fa379c4210846107c20e84ed01aa329c4aa84a90ce61afc37947ef8cd62542379c96d0cea288a2dac3931279161e4b286bd0daa25b4028890287f719a44b443938846107c20e85750b660e4466542f9856a2d5a08ac11512ed0a560228b5d175e2442141c32514b5048e19282ad04c5031659686f2809f263c53780c5113a013c127858705060e4c46a82e5131e242c5588c6d06fa0be45ba86bf158e2eec1fd86750b6a1fdc14a87ef050202440d08ba50a6a19ac0c284ad128a25cc26f812312fd1fbe2c380c5113a013c141839311aa0b94558824f121631b41be82f911e20c244c78b750cea2b1c335897304522d5c0f98ace8b6b013c14182030452013c2c380c5113a0a0c1c988d505ca2ac4127890b18da0df417c88f10612263c5ba85b504290e4e062889d009e213c02283930fde0d6c53980610c761fdc0cc82e10379213e062889d009e0e4c3f7824f18da073419f83fb128e1fdc1098be28fdf042406f8d05105602441a3804487270a0c062889d009e023c08681990fde1fdc14a882b07251fbe101885107270d240224283809e0aa4153890b008a0b9453988d4832f0aa414d8090818b263c0628197008a161c190816f050603ec02783550aea29cc47882a90cf60af4335897309f203643f78cb7158e116c644897e832f0a0c0628a470b0e263c190816f050603ec062804f12b2213c19f88f1032e07cc10182050fee04241a582e313262d441118c8f082e051c38480c1098212b427c8775128a0e4c4bf4197809e0a0c0628197131a248c53d4197931e013c15387ef032d0a0e4c788d5018a013c2c382e512160a9c335897309f203643f78ac714fe19cc644894514360e444e082828fdf03642c384f9064203142eb804303e6356c4a283910b6e11dc0cd87ab0cb6270c60a45b58b0e19d456440c590fe263c01d8119017a25144c68993032e161c1908959124a213c062437f8aea16d40c582cb0b362be4139837e88eb0e4423a866118291e2610586e4887b0af4184867b0312060426f8be087f70024072807d1ae10e6e1de8a7a85af0fec1cd82d7087907ee0eb81fa8bbb075c48641a3856a27aa094c0610461013e4c78a77034623542c388b70bba2634563866b191207f453f897312fe2c144a285e108b6013c4c986530fde04a2027c1fd0cd625cc2c385e1191225fc53f89450086227422d869d0cea013c15c88f1057a093432fc5750f1204a22eec587116e29dc0d188d5063e07f42ee89450cbe264c3358973104619ec1aa88f08cbf22dc0d188d514ee17744a281fd0b0e0c7c33a8823032d177626081fd0b0e177418f885d008a19ac53f8973153229cc17685b101ee1f4456f865f1026070c44f80c118ce227242ec36510ba2dd453f485d8b0e177418f8abd10261f4442e4a77931e29be53b8ad1128a263443f85871aa202f44c98a6f032d2b4601d898e94ef04644c748c784361e9c4a346718aea194a0d1c8b705ca0b9c43f898f034607f42c3898d0bba242c15d831f0cd625cc338867316ea29d433a881910461d5c4a281c314ee036464e46718b0e2564492884f0ce212b4260804312fe251444e85b7004a231c33d88f0959f208c4a241a3931e0b9c43f82e51216189438482e512160b9c43f898f0da629fc0fe8c8912fe116c4a28b0505760b6c2c385e10086227401288f10cf6068c401861f052a194c1b181a50342066405f87f690e719cc5fb83d085f3227446b81d106860d041938b6700f22b3c0c08b0705f21fdc1028872959f22745b3833f11aa0a54173887e913f0c8444f49b9861226e2564c587158e1c944068a0d05ca2fc45ba46f38de60b6250dc4ad14352b1e5918c8100a2264a562c3b117e918661da86b0893b127430c4a9f8b52172a54dc6cd056a179c41f488189d2220204ec997068e251c54289b1013a029c5b7464f9362051a024c0490022341a1afc62518760d7a2c3c587131d) (ReplayFast.packedGroup 6 0x2144a5843f130a019c238896b128e0d2c17087a7029a2692218c0070f5215d4042894b087e26140f988a3067e348423c897908b603641c6874f17fa10c223cc007057a02144a587a908ce11e40608ad103d6080c17c88bd1392267223cc085129612dc1a38ad888e30d1c4d88140871b0af42994085800e07cc3d483b9002202140248111067e0d1c4918a6b1a4226c40a38141095a129c06080331262216c4bc8c710fbe228c1a589470b320d2415e830709de269404988390a4a0b6434084cb0e9e1d543b28a0d13b20bcc3548477029e181c304838d10a110c61a589a484db0ea45b48a051491097617089ca810b248c042417b8cd603c2042c085021a22e41364085868e26c4491814708e2261423c84b312f20d1c4d8892302820d2c4d280c10f520214218899c810b251c1598007068e26c4491814100661c74326896d16de09740bd808488f311c41a389b1124605041dc8479098511c649184b9097e001c1a389b1067e348453581f30f520504060803308e21b4c15a89750e1219a417e8207045e259410489331136261c2778da488e30d2c3d482e3041211c44b88bfb12f911c6060833f1a4229ac3d4847112662622238c7a90772001c019873908e213bc06086810ff60ea42968ca68e73287468080df0e7111c623888a68ff7001c0f987a90ff6262220dca2713ba252a042c0850836296a523c949126625da094c067097a051a003cad5148e001c4a3836f02512b664d881fb151e050a56bc64d13392b564a3837502512b4e40f86f895a309644bc4acf89f22e124e4c30513911ea649187a8959334844d18c07100124de4a5898512f222f445180d9126d2b1e10d8520958b12cc4bc4ab1992e22fc362897a955f07640e380908e771ac4539891b050a1cea541c1d9089a013a53bc44d0ae529be06f891b06ae0d640e58b0694cb107c225857294b70fa4222856f035215224b5c4bd16fd259e23180fd0905240e152821904511f665b3890281f303e42768886805b061401681868f33019c25b81488f2310844df471d8c9a26fa387c9150aea198432d86630cd625f433489a7004e0ab4276870f09822fdc4a783d10722003c10c846f134226c43d786f7172a1d5c40986910bc2160c46082d906622e4a387c9150aea19a44d3866b12fa0ab427680270cc61c7400785d7129e1a4c03388190eae0cac15388b9118214d4208c0c103850cae1178231043207cc4d8879905b10ab65ba8243897e19ca11fc45b07521c3a013c68706120c844b588fb004e229a091c4bb1219009e5b3802707d60fd412284e50f4201f41028122804f0c943c882ad14b6280c013824302c61f64195402796ce01fc0c3815f02ba1e840198967004e09a411f8411015e024252dc79114062aba3c8c32514b6280c3c887d903011e4619f8b67143a1e444444a5b82c6090c5b3815f10aa1e821efc44b07bd295e3a481110d6a2962514c2191505287e4e08a4f18e5044e08480df1a0a044c0484a1d81ca037c3d0440d87ba10341ed46198a72186250dc1290121170e15b85c294130ad453249e7853219ca4dfc94703ba001a36ac7650da926ce0a881531101027e1348265013e25660ce895893271c6c43d429f853e19520e4c1c903ba02424c7c44b07b92636228804e92ff293c4f3889c8e130464312870892e712a4339496d88a2251a4b4c4510ca925961988a1e92c3048408c495984fa02424aac12914e525464c08656928b0d640cb493d897e19cc25d8a2900a2241a492c66918452436192855703ba235a485c299094a2c12481cd6116ce06140c4815f1ac523c626d85468db319340ee81c90db1235637386ea919b17ec1db47fb857a0c1c06c82d90e9e1d5450689d908522fc44c14045808a1fea1bfc04506fd1b5602286d48e3f011438f45bf808a16fa45bc045184922760228be689fb011427e446d808a11b2440c045137d0e16022838481970114065487f808a26ca11dc045047521860228860824f01140934877808a2f6242ec04519911c160228704870701141c145bd808a16f2428c0451439128e02284a28dc3011437043e3808a0f8a374c0450dd11dce02287728f2b01143ca46ef808a1bba385c0450e15213e0228af88dd701143754805983225e23f7c4450ae51b7621086dc8fbb07744a343d7889a0f5a3ecc07911ad1ed6228890c8eb70ec468d46f38ada02ac2b446dd8a221a6a36dc44b0cb10e4e10a83928db3024447186170cad1b5e25e81db0ae51b5618588808b1f16dc2c746d18cf61d6a367c68116b11b2e3408b7884f30c7c13c46c58bb62012316c08b0c591b062558ac48d7b075c52b46b78da629fa35ac08d14111a9e1778bde852b1b3414a454b8a961b6a2b8c54b0db1130e2a584c2898f152c263451f8a96147a28ec54b0a3913162a584c488ab152c22a44598a961162229c54b08a5151e2a585468a8b152c2a2404f8ae2013a2b5c56b009d15be2b7804e8adb15b402745698ad2013a2b9c573009d07660ec804e83bb077402741c7838e013a0e4c1c9009d14de29b804e8a07140c02745018a02013a2b2c565009d13fe27f804e83b7076c027449b8936013a253c4a7009d12f625e804e8ac7158c02745618ac2013a223c447009d1146228804e889b1134027444b8896013a2aec55d009d14fe29f804e8a831504027453b8a76)) (q (ReplayFast.packedGroup 6 0x72c05488a30536089a02ac4b7073e2e5c02a408582f602140be429b841216c42ba8051134a216c498829b06aa3482042c085000e244402889a500920d54699835b14e63484104821b10b20764451833912960e8c4db866d0fb627944d143a3809211fc003891100a22694699821b010a29cc0ec894b02120aa4030897909860514060813c867302140848007122201444d2835b10b2228c53981d900c20d546908049146625e419c81f3085203644fb838c8673001c4888051134a29cc03082a904610a6e22d82bd085203643d286f719e627344f887c70a5e149c2ce86830e9a180c428408582f6001c4888051134a01240be810906aa29cc6908061055231fc0a088a301822b4404284290f5e1d5c4fa838c82f7001c4888051134a0ef40bd417d8fbe001c4888051134a015c539417b8026084c4f48a72827714e4280856e821b0e9c4d68b68810b02140ec81c701220a6c10282170c7601445398d330f4102160428051021a051c25f8a7313490436084810d012218ec14d820514e61e82042c13b010905ae6b08898827712fc09d821b1a6627a209dc4bf097a252c2598979011618ec02480570fbe0424699814104122a8a042c2a9010a086c117408582d60424045863b0d4201240b5814908fe05cc09d808501820424045863b055204f46b0805702f504f6424893303e634d209dc44d07b9021608482a9010902760ec8061015e052404e817d0ae5044e2fd8ac681c3019c25e898e816f165c01b88aa80f7198c32d82f2809301ec02484ab07fa01ec02484a1095612b41c381130222126429280e10a66252c05b897881c301ec0888049095a29ac3ef807b0222126402d852500f6012425084ab095a0e1c089811114d601444a58979134a29cc63f80b7914628443e289c115e225e2024c07b15ea01ec09e811114d60e245ce833902762b9c10d80110092296405581cb01260304104819d125206ac1c3811301c2014405b8a7f1ab61f3c33486ad03e60e2c4d3856712f902de4bc89a511460d5435686af09de34841d185b1016d0e8e2ba82bd10b624c400883a70b3e1f8c3ed87570e62270452782d903e607f40fc820102b601cc48c899c827b0ce4494807b027604f40198230867301ec088814700ce0184573821704360ce4048438780f604442538ae7042e086c0b58a59012204a419cc1a90022124a0b5c06103b2051a089c00700f605ac003807b022229ac19c87c102262adc10d801115e9044e02d8749022600cc4948d5a867301ec00381110672019c2558a57092a1ab453f89108673001c03d8afb043600440b58af482270444535800706721f0457d813b042e086c255801102250ce6003811100b605140b5c4ad1221044e09d84a70222044c05f85990342136c478835502d503860708111000e0ce4470835506a20d4c04880610d6a051c5a38910867303840888a6b000e0bbc1828c17115a14cc2d687c081c30bfc0888a6b01c22a3462085330b5a2392070c31302220d4c1a8809100c20d5435a814101c2014445340e1822229ac0288a1c80f71614003890900f60bfc1aa88ee80f71614327807b04260ef41aa892b11de03844c2838b1396260c1b58c0e81c301ec109858506aa24ac003852119f2261453f824c80f7193c2c2807b1a660ef415f822c80f701ec12784790b0a29cc045864f01c20e1c15f821b0aea082403d838b12420ee41cf815b12e2260c2d885db0b161f343e889cd102620442df87791891038610d807b049e193c2c2800902120d542d08a7306ba01841d283e902d60ce407089710746056c238898281c3038405f4339801201ec0f6c24f040d01ee3278585000e22d441583550b4229cc1ad806105520e941f5841500f607b43fd8338874b00241d08d2f074920ae45a864f0b0a0afc1c3882b037a29ca415c8b50b0a0ef453d898306aa086c327838b11de0dac408c7fb130d0dae2d885750bae19ec1b5858a8ff719a44c247bd908a294451645a18b421612327c5850c9e250c539835b0116018439c85750b6611e431d82a900ae08c43de81f306aa23bc15e89850cd625c41c88a6301b2044c44d44798e72161453980610116250c45a8479130a1fec4c18981149911e6030808b128616144088983130208c423c89850cd219ac4c389af12e120464c287fb8cd219ac4c38971001e1ea625f84230ce51ce6582861c8c9f1614539864f043623ac3e789848c9f05cc59389848c1305cc10d45a19a0220aa2c2c007121201444c4453395ce085c089429b85361682042c231150a021223cc2b703b2114421f407180b601c2238c8ef113622d406c814c887f00bc40844319136229c57188a484bb19d42c2414d857a272204ecbd30ae50216019878c800f02140a68431124627540a68007022212b41a3864e800f053421880851286001c12e809d0f1909763d4857508b60534218808502120d2c1a3833f08e2253c4d888e701be051c5fe8897097e1e942144007829a10c4042800700660814238825d129219a421f425d821a097221fc14d08620214457894d063e1ea400381f3191e0d2c4a74431800e1ea4033843f0cd613040b983e4829b02144a58431039a05340738798829b10c400387a90aea02144a5843f130a25e422d814d18e207ac10182f9117a267451687cd06960cfc4d28bfd1a41053621881cd0f52) (ReplayFast.packedGroup 6 0x2120bdc67b155905b629d856e8257002c051c08511090156005888500aa0216175891080ab006c31280550212252c04285f50cda028a084c21b01a30d244a388b90f1d0216005801b0146015445e888503fa0cfc690834b134a251c04985b70bb60af41828085021203443a74109860a0af416c80f3019a2f543c840d18d021d9450682f105e61b3c36586a30d4a08cc11c814b0bf614942698b3b0b9619e2042cd21057a2694312885b1262268c0428abd159215e440680d101861d9450686e70d9e1b2c37540a38016006c02a88bd067e028c69041058eaa1d4c4ec89c31a75028e4bc82bd03fa0c144028aff0d89021631289a3180e1634034c7d313710156153821b05a208bc57d894700ca2c141e8401b8436002c442899d00360aac1758911118e0b4457d8738803722f44ce821b0016221442d893100360bac488833f118e0ad4690894b045e08a404482bd009601a41a58093134a1a0403a830503e62bec02a87df03c2087431183a70bf6021416c80d101861b9c33689a310c22a2453c40858d021d3c3aa8765141a1e1c55a86a9046a08e44618b6b071e0f1203ac12b040d015624d821b056a193438e8afb01120dc43ef82e3128e0874475848f009d006e4ce821b110a216c40282eb12220cfc46382b51a4208bc1148089060a0af4171804b03e601a41a580f505b2024c4d2874f0eaa1a043b28a0d0dea0bcc178812f031a08d411c86ef0fda182c351400b8016267400d821b00e9006e04280071222002c4ce8051134a012423f817300aa252c0338075042e0d7400d40a18852036453e401b930222ac048801b14990156042800b00aa05f402488bd000e2444690830110b624c41d480a1041226dc3f0879f0e8e26dc3f0879f0fb6293c3f187570b660ea42ba81fd057a2acc1e482d90bc6174c40d87950dda08dc0f440a1800e244402889a5009202140058055133a05f445e8d210602216c53982e30126018407a879d03e609b44bc80a10bc20eca050c2bd0b660ea44e78ab30f9a1d9438a8105090a121c139865d0a5e2e6c0434055933a012423f8173000e244402889a517d203844a5805514e60b8c03082b708a203d43ce809d03e612cc136897880eb001c4888051134a278453940558412012445e8007122201444d2885b12620ea44db87db0fc22704527879f14e60adc228809d096625e422d83ed07222bbc52488090bc6174c237881b003e07dc26688808037113c675400b800e244402889a506aa0214005801b00262ffa00dc007122201444d28a7300c2021445e8d210602002c0f9828b009211fc49885db00ea1f7c15f801b005e00cc02a8141029203d405080a312d612cc4a58979126e116c579839102de35c43e687d70faa0cdc38a874513b21a1c55c825304ae11bc2668239081213f2051c21b0bb60af4003891100a22694539806101260c04145804910b624c4051894b145e23ac1ec810d0f761dc43ab874506da0b6412981af019208d411b88d48147176c180828b0b6e21143fc87f10ee21d14527836d080a094c12b81b7035e08d43824055800e244402889a514e60184024847f00aa086c05140558396228c0ec8173029a1ef406c894b00aa25e203ac8bd0bb6001c4888051134a29cc0308d21060207cc145804914d603d403a877b029a1f5c060877103760286180828b0142252c517845b02f502862ed8a670f7a2b1203ac007122201444d28213117a176c69082bd14e60184045830103e60a2c11780a3014201d44d183370cf620043688743018205c40b688a280eb001c4888051134a084c024847f14e614842fd86ab0b561abc03a83d1074e018411780a1014623ac53580f5117a176c69082bd01260c040f9828b126204240b78c090ade07c416c80c10f32060c4bc814b0e46036c08684cb0f761ecc3b58745149e01ec37083970b2507c63a7875313761c543cb876f0c7232ac1b641099a420af445e8911060207cc451866d12f22e3c06c896b05b227dc2144075917a176c4888d2106020a2c4a585b70212268c03a86f119a501d60f98075129616dc45e85db12220a2c0ec85150cda15bc4bc842d0c6e2bca084c67b18a901d6336893680170214003891100a22694024847f00160d6c0be8075043617946998b0502121f7a03ac049117a001c488817d1a420c0403a845b00a22694539828b02f505f6003891100a20d544d2417b8bb607f451687d70e8a095c3ea89d90f9a15d40498931057a05344f880db01b21a143708397081211ba03ac007122201444d28a7300c201d411641098b5e07c203ac979000e244402889a514e6018445e821304361f7c56881091a5e05144a587bd0965002e003891100a22694539805b0d660214005894b117a01d400387bd122101d60ec80850016252c02483a900b622f403a8149028212cc07a897916d20fbc3d94075917a001c4888051134a03041aa814d1a41002e02d8007122201444d2804908fe2a540b9800b097a29cc0ec83d7007300d40a4400b800e244402889a514e6001c488804908fe2a540b9805b001622f414585db0aea16c402a897902f605f401c8c71114628b452f84288073024c02d80071222012401c80750142228c11381b7053505f622d838b006a162c0a087cd0faa1f4407a871513b21fcc241846f0a9a18f20bdc093000e244402d80490356))) (q (q (ReplayFast.packedGroup 6 0x15d401f8c2f0d0218046158b0104da31ec04d83ab0ef222da14cc325066623e214ac4410e06339204fc7850f26027a139c4d1099e154a136c529197908ee270846e845b11bc10ec45f08ba220204fc09f19ca1c0439f40878aea00fc165859b04e6230c30680870fce14ac3b9401b8036236a107c30b0d02350c27489b2840f0a3455f41f78e1225e20f8c9e3110907a600588da838307f42ca41b184322d5a0d6c4bd03b605220c7c6610e3d06360da81ad10fd05f62b986ad0ad5026e31a809b0c6504be16289c681d707541be40e38c9a1b6a04dc09b10fd02ce361834d039215ba04fc59b0b3e09cc10740558a4a14b4286841f0b0e112c2b44047808e048445e8055023222ea02ac055115e011c090803b1179015607188bf00aa22f40078a3080ab22f402a8669117d015645e8055097619cc04f80470bae02cc17388a8816722f425288b5095e22cc22d8299115e242c0238b770c39027e45d88bd12c2011a02ac04700aa22b2023c869117a19a445e804701d622fc09788ad1462027c46084ed02fa22ec35b86d3115e02cc64488b508b614b434f846e82fb13b433a800f0bae35fc45786890412019c409822d0fa21c5a04fc6bf013d04be45f80eb0aea22f402380511182027c35d866b117622cc00785d70b6213b44578a810d26204c40a87d10f2e2b943bd40eb917a011c33588b301c622fc07588af14fe04bc46087f7153222b417288a8825f13b445e80510cea22b436988bb0bae1a244068a71116a04ae22d852d0c4d03ae45e866b1166011c07188bf09da003c45d813f1182014445686d30ce632245fb88b5076e14b42fd8bbd07a5011e45e84bf0ce6108c25d804681c719a445e409f94fe19ac45788b3013e04fc3348673117622fc00784be813f027c64488b4813f19a445f8a7f115e16cc2ba866b116602cc34e88310752116c04f8673097e13b423787a50f561bdc38a89cd0f0a270c3e38485136e166c04b818f04e616ec043409f8b6615d400785d7097e2ca416a884880ab22f4028871b1181011e46080511159002e095834b0015008e1c68d208017002c02a817d0256011c0118885031a25e407583b30aea26944bc82170412056c4a5801101c604bc0dd809e81c70bf4104885b126219340e482e1128e0cfc04984511a4206c445180cd0382038c4c241c1857a16cc33a8575136e1f8c3ed87570ed61c443ba82f3156a118423181f913e6053c11d83e1113906c6198850f117a15cc2f081fd0936273c4c2415b928e0dcc2e140eb934a25e4109821704121c7433689a303d203ac0ad88a3019a0c840d88b4110321cc4522806b128e0ddc227862c82b707041a4894702b60194227843f176e081a075c57512f2252c0dd88bd025e228c0e080eb128e0cfc03c843d1a4104be4a58011019a0c8452a84f503622c2c5a089850a4a203440c88170932273437d87c901ea0b2c09783bf0ab107a64d2871d0cea15d419f899505c2251c6908bc111462b742e182bd168213d44c28011101a21e44fd418d801601540be812b008e008c4bc820907660cfc6908309134a01344ce40e38936125a026cd67192d008e10488850046268c026899d06962694071818d1836228c19888bd19b203540a6418d833606344df419b861224fa071c1e9133901361a580231346221406a89a50cea013432684ed06920b8419f8d21061236b45718b13170a07cc4c2881f02b6034600886f8809b008c4d1888501aa01344d284ed0cea0b844a3833f0b863484008830915c62c4c5c28ad3130901364d2867501aa1c7417e8947067e170c2288d2112960af42ba85b30722013406184f9013f038c45e404d92960e442d98a3f0335008e44280d106960a5402688bd134a0a5419f8d211496228c183885b1262251c04985c30046252a026c3330bde25741a58947013e02ac02640d181a224fa0f4c0f3134903461a5888501aa07c2023c12b02fa01540058885008e25e4402834b067e348406881e903e326744d2814d117a0ccc079879083d30cfc69082bd128e0a543d38a4b129615d42d983911146030c18388bd14c6257419985ef03e6027a068c33f1a420af44d1830901a2252c2ba85b30722342c53141bb8b6609e2071c3311145030e18281fd14c5011e02383b28047033415e857503fa16cc16c80230daa1d3a023c12b02fa015400580c3117a0d244a3834b068e0cfc4d28d21061207a407181dd031a26fc475856f0ae6126c20f89850a92252c1fa80470452097c14f8b0d133906361a589a50cea0cfc69086870c9a26740c6881f13ae301c34540e3917a06ec27a88a30662074403c818901c60b420ddc9a51a420c2415e8675037622f20f4c33f1a420c2415e834b134a19d445e894709be07a40ddcb33101a1d9450682f1180608cc0dd898483d3137c1a589a50cea0cfc69089470a1613fc48f8b33101a28340c686a3133a17ec3268451174d06ee57d8952835f195c32c85c7078d06361a58c011349030e18f8467110a216c49885750bc2063419f8d21057a19ec0d787cd0fae1f443b289f10eae204c5be86910186133c3868425046e0bc20d7cab301a2252a0c6c31f031a0d2c2a889a4831b0d2c18f81fd031a11fc1278687134a323c4ce871d0692251c19f837108a20cec287856f0cb22d4c2a4418d896219344d28c8f133905f60058885132e) (ReplayFast.packedGroup 6 0x19cc25f84ed0bc207f41c883690d21026644181cd06ca066c17080d1013232bc68b8a5304ba0a840cc42e1839a12fc25d8caf14a62f5c12e40d185c2268433a819b01a2220c00388d9057605bc1b284ed0666348420a831f15c61a344c18819095a1d5c0e180c103f6235a20ac365008e28d45b3807100310cce27686750576220c4968857061215fc571880d1032204c3ac8765141a1d5c37b82f3061a1b2c0ba81031aca07941998bc705b22bac51a81f31ab62522199c0c917b509760e68365004a32bc68b8a7f1a420a9c45c8a35034206a468a80c104ba2f1c0b0425d897e013c2b6840f08ad066e33583be81a300240688caf0336220c68b81cd01be0a9c68c88b8833703444ca8d6e81a30b844d08365013212ec0cd831f15c6260c08b888306ea03420cdc4bb06ca026417089a1146a066c571898301a2220c08bc1cd01be12b4085814281a313b43f488130dee20345068ae31306048406a8b2104ba35bc01d81f3101e045c068419b86ca011c04c83091a42280c0cd834306822c1c06f8d6f1105033e44180cf133a0bac48784bb013231bc530881300761bdc5768948857f243c06c899d082a107c46c82bb057e026421283211032204c3ab86f705b207cc57881c3129228d46ad42bf882a267415f83330dee204c5308160857f10f437b8813057d10f620a899d066710a4578841b0ce50afe4d082bb01b224b442b87af0eae0afc17e82d903fa011c1998283133e348433d821d843a160c520442581322984637441f800e243a20ac99d03c712ec12141df921e0bac44180d908ce05bc20a87ab05ca236402480fb08fe05cc0f18a7f0982019c0ef41e38aea270c2338949148e0e4452485b307520f240f1809e882b0bac44180d9082a29fc4a48aed048510561758883084610a4204c0490ec1087637b88130f4a07e4100867b057a29044f885d10bbe0872202ca8713d90ff65aa89ec87df023c0e2899a86df13bc296836e800b07e4100800484c7098c02343e7809223121f0c67d18a5009e343802712b50f6e08f808b11ad02ee0a380bb02910abe2f983330d9a0abc13f8a3a87af199c24043d38a6e15b20adc57507a504260ad810887a7277c17187cc84fb179c30985cb18b609f42a08091130225a2061c2bd01850c6e21a85d7063509be31e826f0c650efe3848976877b2684028825a8757073c41d817916ce140c28984e50f810e9622586d6874719d42f08690873f140414cc511123d03e600b800d002a0e2203ac94d0532267c21a847f160a200c296807511ba119c22d85b7072232cc26f84ef114a03e44e08a4f13ae2bbc06083a3074a0734688839e874b035444343a385fa0cc4558439f839a34140a0804b07961dfc5068c0306e7235c69040f989de22943d98781157203e41e580f5039a340c6734299929a14b423f8b0500ea237436982b50ce6187c33583b7057625ec26285fb13620df417e8373103e1aa43408d210532009402388a506ef07f405043738722116c03a88dd0576217c4e08aef15e211bc11d874b01b622942758385004a2a9c388437188fe05cc1b286d309761afc04c89a70dfa2534335803b0982019c01c83dd081a116203ac00700ea04640b0407580ea22940038887019a03ec335897b169a0dc21b7ccdb085101d6003836500ea0dbc4ca82e1097602644d386fd06e300ec4a6436f82de337403a833f0afa001c44382bd05fa0d2c4d3866b0d0207f42ba897b08b6035454b873680eb001c23f821b06e20cc41b7880f011201d21b8c007110e0d944ca82e10976026407989a6814f2504276894c811b195c5f2845511d60234053821f950a087a1a4c11911060d1e0078339807621d2192c3e707e2147214bc52d052d0c361618ab4860313b434442ef872219d42eb86c70d12198458e42e387521c544e688e910110a6e2eb8b6282f71aec5e24125855e011a088c325008d00e61ee805307b602ac01c40eb8ec60444356883681971a4c40987d105da162c0f9838b04621f3c143842d0249008633d868701d61a9c392880d141a2fc433d868701d61a9c07b85b10bae15d439288130fa2162c0108221101a273443182bd03f227c40658b3c81d705ec02382a70b6215d42eb867b06ca0cc407582bd13720b8c4068813102a07e410089cd141a30c44f887d10f2e00fc2c580cb167a16c414d42e38cf60c2407b429b99f60a6a075c4bb01d50926124824704f614820bdc30d02f50b8635f8991133102c645180b1058b19a445241ad8666011a058c2ef0d0e06b419d80b1114e0d94162888d0cd622641658897001e0ab4168c2e710cd0b2e3fb80bc819715d41c8839701950b164538007017902c61538309057a0d9464b88190eae02c42db85b1112e03ec44682e710ce019c260832a835b0c2433d85d70d0e26e40d6880d0b6e16c444b80fb0cd6223444c82e710ce29fc3fb84bb114e29c421841ad8612175c34382bd1372206440987570fa20b140238a2d0382070c07d838b0182223417388670cd62264362889700ce1fdc3dc843103590b161b282a70162229c35f80bd057f177415f40b1849e175c4dc88150f2e204c3e8880d141a1d94184867b057a224c41686cb1856026c2fd86010bfe03ec446811b0b120b9c17984d310ce19ac03888990f4602c40ab87290e5627cc374839717f10afe4c8837c8537)) (q (ReplayFast.packedGroup 6 0x8243c788d6835f000c65f4199863e0c2417e8003110a34840e6832d033231c40d787df00fa06040b1841f001a066c20a41af82be060403c88d683330cb463887b106d104ae538812b113505ee2b9856f0a6e132209fc00313490466326849b09fe14dc2b681c90922004430f40dd82ae1c9c38540958bc20e4406a81fd011a1c4c3328661138a070a046c1fd0bc21ebc3d5875713860d9c0e1408791ae077414740038232021c16d80030c4a0254028825b0da61adc33982b518520efc64484bf027e02340bd866900ea03720bdc2b5090606bc030845507d60f1c5f2408d8da619cc25f82b50d6e021c16d8281050a0234439413f827e0bf418489eb0af904fe27686750d0e2b8c346894310261bdc57884311a2e02b40fe8904812b021c15d80030c4a19a433589a712fa009c09f825b012a1c3c15686b7191213b44a789890722116c23787a50f5e27c43ab867b0afa0ae4141843101b2070a09fc2e5010d027e1c88198810f021c2da8242810f000c3128087013e096c02888df000604e410d862913c20ba209ccb470ce5027e36987090ce612b4003800311be2ea446981b915c5021e09080030c4a021c69081390da61adc00388df11961a042ba85b30ce612e425683bf11a60e4422d852d0752121440486ff07ae007c3db82c7013d04e60438d210006189412d80510aea237c02486690cd6269c4be845b08f5021e0018625027e096c028893911be01243348b470cd611fc4d3897d02e6021c4a7806707ca04e46ad413f80061b4c35b828303460ca400388df119623742ba81ba800719a4312848104b61aec08c8003009232241584003861e15f4001811902f611e4312848104b61aec23f8b050ce204fc157894d072216cc1d482e309090abe27683370b660aba19bc3550e7904fe09f8118861f1894240825b08f2000c187845b02f611fc582867108f60e6c44542e383e607f419b804b05c624ea1cdc17b0c4a120412d847900060c3c22d847f160a19c423d894d023204fc2d9848503e607f41cd447b85fe0af433d84ed13f50c3e08c830f08f6101e02488d2861f189424082e504b503766448986800719ac312848104b60cf40bd84790d760464644866912f612044928971027e25041d48b170aea16cc48e8847024229cc1aa82b713c234844aa8209057a19ec0f989b7139e1f8c3ed85d10bbe1d5c52789d712fe213c3ba83c9061e000c06e429585d6221a0adc2eb10e9025e2d983910aea0ea415782e302b6101c3bf8097052a0f0a23cc6bb0ce612fc05e41b986ca189423c81b8890b29243ea87870f9a1c541c883a91092116c40484bf078615345a1447b8d7611ec3394483843e08ba0ccc0d90331120608c85a7027d11ee2568118816f022c44a8597016e191a23cc2fd0642214a209c119001500d623d8035082511b6123837c875729c44b8422d983a165451c85910bb211b42bc822c81a70e640698a38855f116c2ba839105c61722023c2af008d093e1d5804680e301c40234249849e092204ec24f013909fe13f804688ef251402344718fb2011a14fc29f008d115e53780468247048c0234441921a011a141c283008d05a60b48046822b093c08a4197832e011a1cdc39b008d08ae1158046887f1db4023443d936a011a212c557008d107e42a8046882b281c0234409849e2d4a1ffc63b008d02960528046877b18bc023436992de011a19fc72f008d0cee1278a80866f29ec023433389ca011a198c24f12c50cb65b38046837b06f4023405780ae011a170c98b008d0a7614e8046857f28ec02342ab9086011a154c82f008d0a9e5e68046852326ac02342698522011a133caab008d09961278a4c80f301e4023407780ee011a122c245008d0986130804684bf17ac023425d849e17da03ec07d008d09061208046848f0a9c0234083849e020a10ec24f048d084e133804680ff01fc023420584ca011a101c269008d077e127833a833717a4023417d8bde011a0b0c25f008d04f61968046826b081402341318406011a068c2a9008d033e1558046815b0cc40234099849e0cda012c4a70ad900664ce8025121e0ef438d88830cd625dc0ef88a1003202642608c6714e61d8204cc025121e0ef438d8883081225240b080ad0cd625dc496847f010e2c1404c861d11b102b601283bd0e361ea444140198cd625dc0b08025077a077c450871b1106030406f80e50032026446c804914d6033c5398135026204cc26f84ed02fa108c4f380ad129204f412640cf8182084c535892b06aa04cc690863b171a011a04cc02505ca243a043c3a908b613b41c885b308de1e943d586f70e2a27343c289c31026202404b83c313be19dc1ff8086804b0d940cd80251106026415f88a0804b0584068819b0242009406780d5043a233c576898312e6252210ec02501a2048437b881314c202f44d040d1843a0344690421d8336048401280cf13ce252406a892d10ae0e440b081998cf613e423b87af0dee1d5c409821d071900960cd80d51142066425d89e71ade00946908949033609344b280470aea0e442d980c28333066c06a812101a234846b7803b122e25244cf84ed061215fc40986f715d5034619f8d6e8133066c04c83271a420cd44cf8883000e23640b7836501a231bc19984ba81a302641938d21066a267c33d8331008e0bf44418a7f1292) (q (ReplayFast.packedGroup 6 0x860018021003103ee1f18740804319a4010802701f604cc33a85d7060220345068bf1004e008407d81330cea003c2eb8301101a045c50681370006009c09c824700e20944260806716ae08ac10c813f12ad09465488942822f04dc01380fb0266175c0108675060220643ab880d141a003c001847f095a0124339854b059e091c46580710576045c05880d906420b6419581f300c208a410c821501221e340d48b9c822f091c03884ad059e045c3c686a30bf6046a09bc027004203ec0998137001e0c7c571841b0bae19d418088130fa207f433f88190eae203450684ed00060124339854b059e210446582bb0386030406d80c908d607ec1f7857901221b8c135821910ee1484146843b0bf61a3a09bc00f063e2b8c20d85d70cea0c0440c875700a2250c4848673000e019c0e788d306f60aec1664133804e03ec0108133026e07f42ed8251129a10d41c885b70d8a30dc3ea85fb0f0e0f0c1d383b684a30144489800714fe0dd40e7c067098209946ad8009006600dc3dc8694826f07f42ed8601080a047461b8209050e2d5c4a64133804e03ec01081cf026e04ca108c3c9110104de26084ad066d04ce0288913048e01c4003867306e2261c099822f090608241a083fd1a4104ce0338011092e2fd409b8133021e1fd44cd8131042202920e7c0511226091c0388251129a01d421a83910b6e261c25681cf009601841e5877f0f0228344e08af10162045c46b87f51a422efc08d41cf848e01c411581cf045d094612380710982019c5ab822b039f086409f87f481f7009c02880fb03c6244a07dc4bf058e009c12884bf00a2073c64b880d0756231450680270cea2fc407d43ab804e325c40c8757097e008415d83ab00ce0f4c0f98131026a0b644ab80d9073602ea1e9cd5b032e0f1e0e381a502510eae0138c971026175c010802700a2274c48041cf92be073c12780e519610946013825100420c7c64b88190eae07f46478675104612fc02882c7120203ec03388c505760b6406080d902920e6e0e780b084a3009c25f8051058e244a096c2510a6204b21c9c0d913822b3c2148986870f12ec4f3436780c202ec2464337929a1bf44c3430f833e0bea010c02105950b8e12382d1835a0df2165c6690b89008601380030cea008426084b9095a2fdc25f894112ee35cc21a852d0dfa21b42db88cd142500860138051173e0084163c4bb0ce50b162b98a3d009d039e0018018804319cc34380270006152c33580211a4201445a7800711a20aec42380030cea21b4073880d1032204c40a89cd141a1d5c3e88797058a0b1c4a084350b6e0a6c31982870bf60edc290811b160a08644d8899b1ac202c419088d700c20caa163c00700ce0b3c4b88c7b0bf6148410c89b101760f6c0a342c58c0216c42ba8c1f145a26a4298809a81cf19d43928a610d120bf418f80b109be07342384021804e01443358b4f0d0e000c2a58021004e01443358b4f01ce250421a86870006152c15e83090cea21b464b85b716222a2c63c8819050e149429685fb0eae25c41db811b06562e7402d838881cf19ac0018309004e01445a7867510da325c545880d0a5a0eaa013c9a5004e2cf2047c0e70161009e4d28b4b058e0b1427689a50006009c04782e711120b9448a89a10576003c2eb894f0d261304033881910261d5c3e882cb06f6091c166c41102910b2e0338d5b0e2e0caa163c2c5011e0b9c44489a50006268453f800f129d0b1604782e711120b9415689a4815b02b405842b18a020f4a10bc32d016106ee25581ba827f26c405d408f934a04fc48a82eb1112085c04780030273152c09c42af8cd6002a09fcbc9011e04fc00c82af129e085c4d3800f12f90abe4d288df000e00ea155c0c913e5023e047821791be19a4005408f811e26920b2c50f0161023e4d3802711be000c00c82af111212fc07d816501820a3c0478351042e23ec33d80f703fa07cc052428f955e05240a18061151d062e1d485750b62175c598867b06d620341c789cd13e2062c1c1416591be03ec2ba8003003216c41c3847f02e6175c0038915004e218c15c81fd03f20b340b288fb166219ec1b5880d071627344f88b2708c2118c4a781270752062a0b2c8df01f615d400180190b620e1c23f817306a20aac55782b1129e2ca44be8165051e1e8215cc5b115510a3e003828e856312fc3358067164e0d844b540fb870e11fc25f8007000619ac10d861d01f6148458281cf0ce618a41a8896b05d21884072844d18950a3e02d80e9051d0abe4d38121055e2d7448a42af8006006446f8027097619ac4f3897d129e09342eb80d50e0d0a3e5a38148818b0c8427c80d9018907560ea80b0810f193404341bb80ce0e4c360895683731a0c40540cb8c9a0e92058c8a30162224406580fb05ca2232095c9f30dd5032e3358003114216c42ba80b1112204ac02888a70e36219c44c81b9112e019c33488a512be175c27680ca8373000c450800f058904ae058889100a2229c38d87a910cd02c600188a10162223c09584bb13ce225c091866b0ce619a444c84bf114a0254433412b858a04ac44b80031142003c566412b858a06e407d888d0cd6226427680031142175c0dd88a70cea1a24095880c83771fdc16841b980060b1445080b1111e19ac44c84ed03720b2c45341b98b6215d413c8d7f048e) (ReplayFast.packedGroup 6 0xc5630d802686270ed401343118d5e009a181c355004d0bfe361802685f71ae401342b78d7e009a05bc2b7016d093e2d9848480c7093c4af400583fa001201cc063007109fe1f5827e85e3091c4fc417982f2257a14dc5b7053508ee22e823a859f0c0c1b5404787d6011a166c03b13c507de0fb801c81c70ad407142c5897a2a0a14ac11108490a3e00185f080431fdc01042718bce2a7a134c3bf003b0074483425f84e224ba122c94b000625220aec85b0006215a075c8ff1109034649880031259022e068808b05d62882045c0d1062602c417f831105fa057404580791a4203ac122825f032e084a075c0eb06220bfc18980b101a2057469081cb00f20cbc134851b0cd2247a134c31105fe0c4c05880d102ba348422b81cb065a0bf4334836882bb0bfc0ae8d2084a315ec013415d923603aa068c31301620c5418882fd06ca20ec147815d01a2268c48d802081a30cb4681807900c209a40e580d1030202bc0b1840f188905761b2883b062602c418a8311065a0bf41f583f5048a0ef4199815d0fea01f4128428f862a0a520e2c6b91802009a09ac9b1094209644cd411d88fe0ee4033841b1ab622e40e28720822b022c0cb8077026a080a077c357004d03ae0288026803b25e4001897701de16c407585db06ca045448e892503fa28b43eb87d10e8a204c3f98257051e047431e85fd08060ae4684879b003a1e2a147c05101d625e4001897701de0b9446881fd06ca249401382c5097e19a44bd82b906b6030414742c592f201444c9802681df25e407786870805062e12688d081df03ac4bc800312ee0144013897b03fa1c6c43d893d01de0c642ed88450b6e2b843f84183819e01c2077c941059a29fa075c97900a2009c162887b01de250453f82cd12f20b1443d80ef128201440138a7f00ce130419e80eb14e605cc01c40ef92f20b2c4bc800312ee03bc1dc8365124a014401382c510f6211c19e8355049a0124690836b0cf60af41ca80f703f2062a077c97906ca2494001897700a2009c162887b01de108c43682cf067a0ee41aa8a7306ba348403083ff057a1b4418d814b016235840e58079015e060c0c9c40f08a5040e0c98102859f10d41438b110cf611dc69042cd95320cf2162c0511066009a158c653004d0a6664c868a847b14f401341af856a193409d40dd8d9e0374179419988522bc420d418984820bea0c3c189016105ee2278cc282db04840cc81ae8213142405841058a0e02c207dc5a9087902ce17882f3047a054c07d40878006020e312864d027e2fa2012c537004900b627b85df0d21008e08287550ea627644e181370b25007e043866d005a000c0118083099202cc00f8587011611440ee82c4810f008c51080b30006251c4f140858c2e1942041c0231442000c4f1808312da02ca041c0b30006161c01680850a0219b4011817b039214dc26e86d900222134213402d8046288400189e30166007c084871c804702cc0ed8023066a021a011c02d094e161c042850101660e94001866d057e02c44c2894b12f207f406c8aef0f5e020c3ab8022810f02cc04285010b0e1a6c1be88e30c9605b2041c087016500b60018587010a140405982bf0cda076c1d282b10ada14ec47183e90ae6114426d802d016226144a5897903fa036457787af06fa1d5c1948022805b0cd40c3802d0105025e001809681c3112c07080670cae034e2d1822e8167007c0138003027d021600f80270006021409f40a3955e129c4cd40858b0e000c0428d47056a02cc32c894b088a247c2d98a9a810b021406980a3016109f6253853f15b5068630a8bb08277076c1be40d38b0e145419a8bb2819b0e5c1cc84a28147028c69080878652021a051c003060e028c05ec00b03e102ce15a86da814719b40ed8587014606b4092837c81470af4001897901b207f4099894b089612f450483a4810b161c0018d47123e144436e8acb057e0bf419480b11a4207f415e808503b60e943f7894b096625e406c8132810b000c2c385110dba0ca469082bd057e07f456580b105fa0fe442d8931003e009c51080cd05b21d3c3aa87530eca27644e180850cda25e4069820e812f104c4f140858aee174c2c6401f8006021400f85391a8d007e04b801f0f6a02ca04bc085000614046a34085817a007c04281db0146161c09d81a1012d09de001891e812f161c00f80b30a82238c3578654810b007c3368587017a02140e482770166025c2a088e301c509de05e8587003e02140e4813b014606860018298817b1ed400f4097800602cc2b9853d099102161528bca803f161c001801f017a025c28884450fde068455780851441068630d82770ca9025e0518003123e007c2c38096817b007c2c380031a8e025e29c85010ada1bcc39d401f8146000c05e8539003e17b448f401f803e2884175827c803f0d7c05e853d0006261400185870cda25e405e84bd02421494312894b0dfe20243d98a4f012e007c52440bd8146161c00180bd088a11442b086b10c3602440d084dd123d0b1e2ba85b3182102f605e827d8006244205ec0bd0b0e028c00182eb144207642b7813b053102f60518003073e161c39d856e8147161c13e406d80da009c05e80a284a3065c09a8262827f014448841398c32009a09bc6610b0211ca099c39105b2298c3aa866113b2349208bc4ed1209))))) (q (q (q (ReplayFast.packedGroup 6 0x60448180df1746024202ac089043202440d28bd703e100de0018657056a04fa00dc0270aba06a44a840138832004c00f841904ba033c00b8003003608a410c8215027e193422081c90cae0d6c1be85610896069405681f10286268c498885b15a2252c04f8d208037005c001816103e206bc09f4013856204e400940178006002a006c6cd001a0c4c19e88e306660244125802701560cb458283b6802b0c14690400d8d9a00dc00686971455004e07c83b6801b006c02a8649001a0f3c069400d802e015430b801b089e024422185a900262aec0064013802e015430b801b089e024432484430b5200dc19a81ad0cda004c02f801502ce13740d380be80bf006c2d48055088609dc40183f0802703b4078801303da356a02ac0550d2e00da02ac6cd0ea1005e01b86cd0d32015400b875080ab0a940424017885a007c00d805f0a0a029428b803709be06b41948017043a09c44938bdd01f21a0402a88cd1445005e02f85050a2e2a6c00b405f806e0cd400d801f0c4a017c1d880b7095606f205bcb87170605ba02fc003130a00dc19a81ad06520bf400f800312f2348415e8376806f006c366803702f6235c15a865106fa185c0ce894706b500de01b801b0d9a0ad41be819d016e195c1e78a2900bd02de30b85a30f4e024202fc44f0c9629b40484037876e185c01b89b1174100de00d83b70c2e0f4436682b5006e088c53688aa806f19b400d83b700be190415a83d90c8e00dc118405f80360f4433680ab076e085415a86170d9a000c00f81d30d3603b426c84d7016e02fc24c83f1098e017c1f2823082f30f542af83dc816f02dc0d280908157006c3668179015607bc40e817c83df05e400d86cd03de168c5e880f90bce09c40bd883f11ae092409241ef82f202ac00d86cd0d9205f60be801482f3006c36681f703de1b240bc41ef83de168c1388bd1002d07de1db801b0d9a16a40bcc17d002d02ae00d86cd015605e436481f682f31b340bc844f088600342d485e704e2235c328827b043a04920bcc6cd083a05e400641f7801a05f622181798bda1d42055c0030fbd029624e80a50eb5006e336801a80df178c279806f071e102a023c6810eca283418684e90d5208e411a86e318bd006e023817907d2000c366801f0c4a25e400d82b50576008c3a881d308aa07d405582d080470aec15a801f000625e41c886cd02fa07d419a8023027a2012011c17d03fa173401181a385760b6418281a283eb07f406c8aed063a29f20e9c33502121a6a0bcc625048904f60e6837c808f2a6c312824503ee000c48f86cd0bda05e4023813d024a2c9432c4179803e1b342f6817915e21ebc3ab80d903fa0e340d1c6cd0c4a348419481a3037b025c0754179866a0d8c34d412b811e059423e4107968a2032057c497014b069c1ac40398072018e335801c80bb01740728148807300e4480825b020e00e448083910256018c252857504b619a4339891316ea305433a8bcf0f99018e09580af0072240412d86691226003c252867316ea19d45978913001e09f405288230662018c0cb8070814b07cc0fe80a5032e086450d412b815e00e4480825b000623f441e8909160a0b9c43786691226003c2eb80fd055a0f441db867505de086426f84f709ce0d5c55785b902f2213c47a82ab104503f612783a914ce0fb416380fd01fe083421c812a815f00e4480825b118a02bc43783e708fe2c1453485d70c3a299c58c83ec815f00e4480825b01aa02bc4848b05169a1872057c0391202096c0de866901aa0e4448980950bae19d4160858f043620ec1748afb087e02ba0dec0391202096c0328107801e29a2057c1bd0f8101962528b750ce500e623380af00ca00ec4628a7f07ce00e423f8173060618a2032c25b0cd2244c2eb806509da02bc23382bb0076019c2608039074e041c0fe83310d26203440c88130e2a1d5c3e881c30ef603041d8814513a22422083c03b0982019c0838197034a24a40a34107807602bc23380390982019c15d825b0cd2244c2eb8d5b150a01c411781f30f8202ec083814501820cbc6a68b61113d041e083810b02e60864021811383960242057ca6900ca000c343835d14fe00ea032c25b0cd2244c2eb81f5118a279c5ba8675022620344dc889f157a2384198835106a6065c04881d300ca113403c80ae822728343518bf1022507d612d86691226175c15d803b055a07d406c8d4d113e20643ab81c305b207cc1e941f580ce244c1cd896b018203941978a85050e018c64b8a0b103208543ab81f50bc9018e1988062865f039406f87c083bf0cbc048403980ce000c2608a7f081a0f745ba803908b105be0b7851e830305bc0ef40f182de03c2040c16f010103b60b780ec816306040584185830a02c20e9c1d301610dc628a80b086d7140c05841bf837e02c203cc079016101f603e80b081cb0394058417f82fe02c20e8c1d10161072e0e580b0839b07340584327864e02c219ac3350161037e06f80b080ff01fc05843698a3202c21b1c51b0161058e0b180b082bf057c058435f8d3a15c21aec69d0a950d6e34e836286b31a742a343578d3a1882013c6b1004d0d562a08026869f12c4013434d8846009a1a5c5ab004d0d161ac8026867b0d3c0134333869a009a197c35b004d0cb62a1802686571844013431b868a009a18cc34b004d) (ReplayFast.packedGroup 6 0x232c0778ce100ce13040d58819102601740a387450fa2014c1298a2d076208cc18740ef803a0a2c2ed88dd19c220643b8836c807b074c01e40e185ca00e2062c0e501be1f7a045c8c90ef222dc1374089872e287a01ec03905d600f40ac803d110e268c01c82e511ba012423f808b00ca039c00e8089036e13bc1dd8393129a1ecc3e280670982156421683dd0c120432044c01d007a221c4d1803905ca2374024847f01ce24d40328b0f012a05cc0448391086a0ea4127823f091207e427084eb0efe27341bf4089929a019c2608b2706c2022204ac04908fe18743148a7f160900f601c803d00e7039c0e4405780fa1f7a01ec0730b6e00f419c8884807b01cc2d885b70072022c2eb862500ca0b940f4866b003a338440986f7007a10a40cc8049080e232c0dd83b1073a015c22c8178807b07a404a803d1a4101ce01c806500e6029617281ec80e7022c2eb801d09da003c67088191026205439886f70fa21e5c1108ac101de06dc06c80c508520b9448c81f3040207e40f480e1009220d40528073032e0d1469040ef803a003c0778d2105ca07a4070803d8cf60af404585d719c2204c37b880d0e2a13b4089804908fe116c57b862b007a11ec0dc80cd0aea1d1c1d3861c822707a42eb8ce110261f4400788cb00ce13040898197037e14d40a380c1021e2cd4203411383d2232c2608067014a08bc0f9833f0ef6037c05d82190a6a044a077c01d001e0b940f4809501c300ec0ad40958606085c46584c1012a039406f87ca814b356c465409581c23234077406582fa019418c80950cd2278a04ac17d00ca0d3c51081e7012a0cd469081db05c619a400380a512f212cc286856d047a0d9c01b40a583fa19a400f801901b20e340a6875313861b144a58139025225ac1aa823d19a902561a780a5006d01960be809513460d940328319006e086c3fe40ab83ba12cc1b3409582fa084c05580950016278a055c17d0636348401b81dd067a22e4109809500160d3c442813b058a05bc4c28367096625e40d8894b08b607a417e817d06363484161867b015a17840fe865f0156208c00c416f82fa084c04a8037069e0b144a5833d117204ec17e80610636348433d8333094e028c0d386f30182006460384df0d22204c37b87d108ea2a14568409586320d3c18d80371a42029433d830902de0d9403280e70bae19ac6c28dab012a2974056416f86ca019410d83090cf607741c38b0501ce175c335834f10fa21ec43a886b08b605bc1c882c3037a137c4e983b70ade1da41a5844705e606cc3f2421b83ba12fc1b3421382fa0c64109817d0436278c04ac66b070e36ac17380951195086e0be831b1a4219ec01b8213047a0d3c05282fd015a278c6c282e701ce19ac46885d714b9084e0be83190426178411e80370622086c442887d10d619ac1c3887b10ea2c140b783b6843707741b384b3097e19ba109c17d06aa0d3c2208d21047a00dc0ee80a5015a06c44428871105219ac1c3887b013e21d20d8c1b106ce12cc25f89791262216c102c09f1295080e28587ee83ef113436b41ef89fe247a0f6c66b03d1077e335888482fb05f40ecc66b0339074e01c81cb8cd20726005884a827319a41288027078e04e20e3c3130cad06f663186908363019c25e8cd7025105f60be8038834f07644c6417d82fa0d340cec00b10c905f600e817d08920bac54e800b01d6279c0ad824d07220b3c0c0c3031a4105f60be8243001505f6121886482f7023c3cc416f94ce0b741f64167862610f20acc66d00bd04e625e832b06962abc048839f14ed0426521894a807300e448840ef81de0d1404840f985fe092c01b40178966005a055c2b5069e02aa076c4c100ce0222070c1cb037e03bc048402980f2061c058816302be1474153802904820c92018c1650966023c01840d38fba0b8205fc1cd030e050405881090e4502de4718bec80ff0da403f818681570c4c32b8451006d02960ee8cac813b0acc01b4081833e02c2017c213040a00bc0404089829234a40e581de80df10bc0374085910226cc3428d4280ef00642db894a805301dc20c840f0052080a041c1b11361017e33589a2809f0af415d822511f100d60ac8186806304ac0188186802f060446b84510139004e00986410c86171c31f80170832007c00181f110ca06bc1428035123e0dac4a5804f0d7a0974130404f8006216c498801f13460a140ed86410c7e235c04881a9009e12cc690809f12f100d617c8067043e0382009c0170006219404180130022000c00b81f1003e106401a88650b9a137c4d1891f09fe0dac4bc80d900be19d452088130dee2e644c284a7170d017e0d7801f063600dc0c0845104c21af201ac017000600d40f84037867a0ccc0484035802e00d40cd801309be007c00180370c9a0ad40d781db0cae0bf4228856111ae06040bf8143034a024419980559346252c1d187d3158500de0438003006e157402f4037806e000c32b898100aa156c02fc13f004d0156027813f06a900d6001808300be015401a4083889619345124035897a019c4b5803507bd016e004805b044e00cc0a48141094e047a02fcb37110900de0e3803680ab071c2b280378ac62542009c0030106004a00dc0610175004e009819b002e007c001801b006e192c2b184510ac2046c09f837d11ae01541f981f103da)) (q (ReplayFast.packedGroup 6 0x1f2440a87970d0e0d9415e8037056e216c4bc80b700a6252c04e843504de06342ac405392f2091c19084f50bae1a4c40987d110321cc4033805303560de40418007048e0c8417681f3044e169413182d502ed014e123879904b204c46ad403780e619ec00e800900ca13d42eb8693102a1e5c406876500a619ac53f8847128216dc21a80371621014e039867b003a002403284f50bae1a4c40a8797101a1d943ac868710b607a44bc80b700a6252c04e8435006f09bc1b2803705e6024c0a7887e80a725e4517810d048e1e640488052816f007400482470c4a16c403b8d5b00ba02460988258810b039c00c800b05fe0244092803700c2021204fc07300ca027c1a48884813f007404c807300ca002400e809f0032175c06c880103e6003c12380b7056e03366ad894a816f03642eb880103e6003c190867b166a106c6ad86731295014e01b8061044e014c0a3409f8c4a000c17f8125012203440ae800b013e252c0338d5b01f2058424183150ca1021601e823102c2059a03fc009003a019404280ad016e0adc17f888512f2091c0e6808f02f601fc229803700f22dba042c467001200740398687016e0adc337407382b2002400e806501da02144bd8073019a0072039c0731346018c1418d21060e0af427780d9048e29fc4a685b7146e04cc02589f4810b043c00e83190109043e004801d05f60b8c086c1d7006d03e6189812501f103f60568247027903be1c2858c81db00740048073016f02b41238094810b19a40f84073856e0bec4d140639346000c4cf402780ce009c0a4405d8f3226c41508082809f0acc46b4049800e2342021c0b509a90026004806303fa0074032804900ba0adc07386730bb619ac6aa8043059613d447b809880870c740fe8043009e021405084a9130d01760318009017a012602e801d00ca001c02482b701ce19ac03986730bb601b45fb82bb076e17ec04282cb12821e6c2db843518ed02160fe81f500862532024c05d003a01944d181e9057602dc04c8979057613d42f0885b12620c740fe867b11ee1a4406080d7018e203440c88150eca1d140248237047201ec4a5806f010901ee0338a2f0f32009e69488b901050026031805d003a019401382b701ce0c6c3358d21001201ec43d803b01d309346d5407b80f603545e380cd86321ff203dc347110d002600e82b719120074003833d006e22e403082650012039457e402780c602f44d181e900ba007403281cd019a25e4047817b004e252c03b8019086a026415d831f03fa178456f82d90242216c498867b13722c4463c880d10260a2414687650fa2070460e858d072a183c2bc87ed0dbe1bbc0aa807a819b00740e680991346019427681e905760c7c2f0885b126207f402e867b178e1a4406080c901b6203440986f7004e0064007846b129619842bb857900ce11bc3768149019a1df451383ad162d009e02e801d00ca0bfc18982b5038e2f9407c865108aa102419e841703f6009c245854480c719a405e801d05f6018c0f38d2080c7018c15e8669016e334a070c00901d2201a05bc31d03fa017400e806508ce07d4050894b130a106c03383b107ca047204ac37d03a200da02ec05d003a025405e80e70bb628b43e88813063634844dc814d1162221a04ac05d012902965528874812b19a405e406983fa13bc0fa86651685017602e8065012a28b43ea87d113b2204c034879b014a25344d18af10b89029600e82fb012a01a40f38d21029a036405240a993fe07a2052c66919a501a651687d11026176c02e801d00ca018c003806d00d20adc05289a280db07a446588dd0cd6003c4684069945a1f4440985db00da01a4335897b014b26e404c4069945a1f443f9894b134601a4143829a813b252c14d89a280db0aec0e685b10aea28b43e689cd007e1f4440987d50f0e176c0fe806d129a268c49a8435072203f41e58987009612b40a481470182043c53188b905fa04f2031c0630039025602e801d00ca0914073801903d20ad417f8069063a02544d185e1158613d43e888130d2219ec04cc31b1a41025603282bb003a0ad417f806903ea334a034c063027a268c19385e1158601a46904091867a02dc01b405381ea014a02ec05d0032019400e800700e6236c04881fd063a28b415d87d70fa21d5c40982d90f3603642a7405d803a019c003805c8123018c0038067039a017400c80731346176c0fe8a2d063e1f4415c8813018201b43cc897880e70adc53f406d863e3382031c2fb066a027409e405d856a00f2024c25502e20bd200ec01d007100f65508482803b0bac00e888500da018a00ec03d014a007201ec03d00ca01240e5807303fa0c5c23380d913de0b940f4805d0122232c181809481230194024803d062e06dc048830301dd024653f8d210c52024202ec1fd057205340c088dc8093074c01c804900e5014e10482de809303840f4866b007a03840f480390676012404c8303007a007403680650de20a2c2ed88dd1196338403384c11032204c3b887d1145a0db40d5805d028e02ec0dd8345023d0126032803d01c207a401c801d00da1bc419d80531a420244024809508b615d40a6847b018203b44a6409183fa176c46e88cb1936200403384c101ee03040e78535029202a404888f304ea1482029c03d003a01b403286f103fa0a2c2ed830311ba) (ReplayFast.packedGroup 6 0x2c4433085770af2203440981c305120a3450687d110ee16541c7839511861dcc37184e3008501660ac80148077005c2ed80090c021dec50786a8802b005400b8025129625e40048675006707f418f8822802b268c019800900a200e4210800b03d225e4012894b002e07f436282bb0f9a1f5c3b2875703e2076c0f38d21002a1a0416c82f3018203640a5833506e20612019c979004a252c00b8435001207a401983910c4a01dc49880510072176c01f81fd0d8a0aec4428c370faa1f440fa81cd0bf618142ff878713b21f243f983c3079608ec10383a7009600ec261847f008f0ebc46487770a621efc3b9403b808e0522019c9a3002e00244bc85db004a252c4ef87cd139a27b40f4820b0016014401c87d10fe633ec2108a0d0eca15d4300885b12620aec0f881e71a420054340814d17fa0bcc09780d901b61aa422e81950dc9009601d805d08ce00cc01283230772016403280090cea005c39288130fa2176c30085750b6203dc5058c790b1607fc14682d680b307a401980090cea005c01283230e4a216c498805900cb00cc0f4800b00ba119c0048675002e0094191872510321d5c028803903e20aec208807a80bb00940198979001219d40f480278576009a019c3b312f2002c0f489a3004a0024028803903fa0c7415d80d905b21d3c3ac8033084207c40ed84bd00ce079c4b581290176348407880f50c8a33f2019c017004a0c740f482bb03fa25e406c82d90ea6270c5168009014226140798036804b0024028803900660e1c0048051007200cc0ea8017004a19d418f872510321d5c0f480bd057610444b54033806600ee00480510072008401d4033806600240288039007e015202cc009102a1e5c40987d1101a28344e680170cea176c30085750b620bb460f89a90c6a18cc136812c8067005c2ed8009004a19d44bc830110261f44516831f15c626141d88033017900960048051007200941c3800900a200e44d1802508420dc419a81d5001607c401c81f714a604a2012c15900490156442804f839a05ea012c025007f005c0798008804b2a7400480510072016401f803703fa001c01081cd00ce216c4d1897903d2261419a845b057614b402a802505b2013c00a4025801214b40fe80170bb6030406480db028203d455c87b313fa293c012882102ea03ba01fc1fd0012005c2ed8a930c0215d43bd8733087610cc3e68289139a283401f8ae910b9016600b85b1006e2a7400b85b103fa002402880390bb6001c01081cd00ce268c4bc81e9130a0cd415d852d08b6015402c801505a6013e027814101ea067c55c81850f66137c65a404f8012014401c80e5009e099202cc2d90182050407a819f1572061405887bb0e2a137c03587450f86154c318825680ab14b40288039039a1d3c38a8d6915720e9c07a8297028217ec023c523018900de1d88a9d006711fc00480510072289c08e806707c900b627d838f16561a42009c0cb0026038a015c30b05860c3414985c1041d009627585e301110076250861f1335005e073800b03e200ac00e8025001219d40f482bb004e25e402885d5133a0ad43438017001201442ea8675004e25e42f0831d03fa057453084f5101a20644098815102e28343ab87d10f92070c06080d7018e0174122806f005a016414c8593078228642aa82730ab214b40d581b5130a119437584a104d6266a016ca0d001215dc2fc86a480570074012800903d2267402885d5017a002433a82bb004e25e415a86870056005e3268017035d00ae00486750576009c343831d14c213d4406881900aa1d643ab8a2f00ce0be40e182090182051407a82de804f178406c8a4113b6070a012c0e700c6334c03180e7133a007c00e800900a2175400680691296036418e81fd03d2002c15d81a301421d3c4c28759004a0b340754025856a1b340f3841b00ce0be408e8d2104ca082401982a2803b002402885d501ce00640058027010e075400e897902ca29940f884b3011e080c23e802b0291007600480510baa009c0ea8019010e0074031831f0cea178407381e905760ad4005815d01a207c41be83271a4200944b58245006e011c3e687d70fa21d943ab8813156a13a40e1802d0d2208e406480db09ce2202023c00900a217540ea896b048a0e4404382b506fa0c9c690831f0cea178415d81fd02ba03442c985770af2019406480db0dce1ca4023880d005a1a44273884e808f1d9402382f3032a26f2032c1fd072217842c981c1011a04da01bc39103fa00242ba80550b66197c23480c2804b021c0ea82b506fa07c4060817f018a070c06587550ea609144ec89c315862bbc10a89850d92129c01287ef123d009e00e8063063e002433a80e703d20aec02885d500320ad400581fd14ea07c44068819102607343b28a0d0eae1f440e1802712f205ec1228ac3006e34841a188d700c203841324037861a1b2c14986cf05e605d411c860b016a055c39687ea804f030400486750bc213b408b846b15c6252c2ba841b004d0076073800900a2175400c82b500161b3419a813d03e1002601b8073003a0194004832100fe1eb4173831902420b34465407f8242025c00c40098012007401b80ad06320cf414e8095056e278a01bc07f013e00dc029c1df10f500de04f801d0012021400e8099003a00240328073064213d42eb8693102e))) (q (q (ReplayFast.packedGroup 6 0xb0c106820b01660e0c080402389660054004856d03520d6c140805b074211f412c81311a8900861d485b30aea0b0c0048675002a1d944e689f1156a26dc2cd846308c21704106820b04be001409380d714c5006e009864d0966076c10180150506001c08c828f123e006c1fb8015001206a42ae835b050a0a7a00dc01b0011007e0cd80fa803715b40d481a106b5005e07380bc801f0064073801f1345003605784908003003c0008009001a039c023803f0011003e006800901ce000433480f3110d003605e80018012000433a8687002a014401c8247001a039c2eb8017004201c40078847128216dc21a801b00460c8453084f518f22c4440b8605031a2fca00dc6871a4230f4545852d12e212b400d4023839a02b4123843f11ae1ffc06f8028803719d43438d21187a2a2c63c85250bf62e7408d87fe801f175c0048675001e0c044068a0d002a091c038802100122a4420d89430d4a1a8c29285fb09222e7408d8388802f000400680e70bae00240288039002a091c33a8687002e041c5308abd015a073461e88d700f200a4148816a801b00240008675002a014401c885b12f207a427682bb003600340078391003205b40c18ae30fd2285459c8c39130a203440987810f8a207c22f87650dee15545788aeb039a030439a86a30a4a17ec08d87df0216050420b84990096235c1d38d21078a10dc06e400d803600e400a82470d0e00244a5800d0c4a01c41af81bb01fa2b744c2401b83d20aec276885b1262002433a80390aea005c00c800d02da0e4450b87e913f62ce42e885df1026117c3e880451491005e00486750bae041c180400d9296019c00a81e9057613b401c82470012006417c816d1ab607ac57187e900e22f0c3ef841b103202ec3ab80650399000601980230012014401c8015048e005c1dc83910002039c01584350cd201c403a8987095a003406c84ef15e228dc37b804b0f8e00bc2ac87f5035602ea006c4ad002a091c0388669000e00240e68027074e0f0c3bf8a0d001a348421f88d700361fd2006c2930b1217ec292811b173a1fd2000c0170722008c1dc800900a200e449889a3001a006403b8435000213bc57887ab0dee1e143cb87c7078610ac38c8d2d0ab2154c1d781910115000621a80090772014401c800d00ee00540d68391007a34840008681130a130c5488037104a012c67a403d839a10fc46b8341018a01e41788193030d000600a843500120ee4006807710b624c41c88d21007a012c1e5877f0f021d9450689c1149e30bc2c4817507c230ac3a58041000207e411640418e960024340801505ee1e0c51c8201110100f60e681ad005e03140a080bf0216015a01bc1cd02920314017c21504cd008e0198017077200442d985750012014401c80070722008c07384350c02127c66585d90b9e01041c0866900da0cdc2568bf5005e13bc57887a50dee27343e389a90856230c2a9402f8012180421a849f0b9a005412380ad005e348446b8079022a0a443fa402f8aea0e442d980090c0210d466583810082127c2e785d90d020ff4149820b103e270452782c904760842013c4ad17ea005400480710fea04c410b8d45092e06941ad4023802e0e442d985750012014401c8015048e07a44d18023003210d401380d909de2bc451b87ab0096270c65d4027800e091c07e803d009601841e588d70efe348450681c4804700540048051007206b41238023057e1b341fd827f01fa0b8c0eb8959005d005e08480150066009c00480510072091c00b812100ce00840388b57006e08ac04181e9041226143ef82bb0a5a00ec07a80ff0282037c1b78429080206d43d28a01141a333a01dc4b505bd00ce2018978804f0424033800900a200e40038025802a091c01e401781ce006403182450016049400680670079005600a80250012014401c8017007619d4013866b097607f418f80f700860164019818a80b30934465404385b60b9c021803303c621ea021c1e30149009e00a866b0076005c0048675002a00940288039004e010c0198049008f03cc43d40439282232c003803f81e60d22013c0170bb607f4004831f157a204c3e8867f0cea00fc01385b70066211c0214027802e176c004831f157a20643ab82bb0386030433a81fd01ee014401c88130fa219fc40a8797101a2834343802510822504053887515c6009c06480db08d6106c0e689430af2266c371826b043221dc290828d087634fa01dc0150cd6005c00480510072009400a802b03fa176c02e8047097601644bd894d11ba1b14003824d0f9a2a745bb89cd01aa199401d831d0265017600a800900a200e4023805c80cb036416c405d83c60b9c54e403b8012014401c81d5002a12ec0fe8025002e0044581875d130e1244292853f11720df419383cd007501663348014808f005402c8669002e002421a8a9300a200e40128015005607f42ed893512f601d41c886c5186e1f543e886050bfe1e1c4ec87c90fe60f0c11d8207008d01660128a43002900ae2db8a42802b017402c81e90016005c0048015004a252c312807710b624c402880390bb607c40fe831f057612cc56f8abd0386203440980c10eca28343e881fb0b2a0e2c1c78395025600ac1b9405d80b207a400b80251296189403b885b1262010e00b8435001219d42ed81fd063e09e415d8abd15be) (ReplayFast.packedGroup 5 0xc242d982bb0006002433a8575166627ec40688130eb21d9450687d105e630bc60181750792040c05c878905bd009e047866b039a02b401588d7020a01e414782a90161007600e8027000e077a013c01d05b6004c013401d803a00a63368687002600ca00ec0130006000405481df002a004c00c8003000200240e6866b011e015407e835f005200744c24029811e0aec00180090cea11fc2968bb5160a209c40f88250ed6275c3cf896707a2082401d80f501fe105c46b8d21061226e468484f10b79007e42d866b108d006e33588da8033017c4bd401388ce003e0008003801e004c4bc82cb0026003c00c887b002a25e40048051007212ec1348003108e1a1c4368387024625044768c3d0b6e0af44dc880d102a1d9450687970d9e1b2c04d860101d100660078013003225e2009c00900a200e400a80130976006c00f8a9d01aa039c1c3802d005209340d6894d0ce62d343ae402d953a0b9c5d4401f80360054009800900a200e425d867501ce175c00f80d909f2290440688130dee1f4423a838710ea0b9c5a28058803f12ec05681d508d9006e0098019801201440f18038802702f40048051007200540ed8013003e268a009c85b12620024028803903d200b406c801b1a4200bc00c8013040900be00483210576175c64b86d1101a20643b28a0d0eae0c3436783e1002d006e00a802d064213e406c800900a200e412381e9057619d40ed829500361c9440c88130eae1bdc3e882d908ea07cc066402d802a00243438051007202b407e81af0036301c0168d21137220344098a0d180200bc4e9894a805f019c25e8036805b076c056800b042e0d0446b80c5014601e404084168057061c0c2807d02be058c0b487de805312ec0694027809221ea011c5df0059006e25d8ad6802f0e340a88004801f003c00b801b0cd6002409f80670cd6005400481db009e25ac0ac8259064200bc1338209009900860288038802f07640078625003619ac03b80150012076c00b801f180e24c442d81e91296268c15d86750642325c40688130eca28343e880211a420c3461586d107c205440a98005159200b42c680d707090086004801503b6007c33589a30cea001c1a088d717e202ac21f8134803f1084171401b855e19ac0f84017802a02b41cd8030801f003c073819c801f005400c80cf001e039c32680170966076c00382830406004c068815d03d2091400d801f03de008a00dc64d002a03f41418d210586004c06781db035e0bf400480070966080c33a85750b66004400d8985075200843e6880d0792008c26f86910ba2177c01389b70ebe1f6c07a87110286063c0f08258804f)) (q (ReplayFast.packedGroup 3 0x2214005806700120094010400b8016004c054400b82b20aec00480070026000c00a86870cea0c84530880d10321d643b28a0d0eae0b9c00f866b110a002c69086cf061a300c149858905e617044c2852502a2005c250849501ae03d412f81e505bd002e0048021002a000c141843f06be002c007ca911309002e00480210c3e04d2003c0090042001c49880130cd62472003c0070016000c3358000800f003c00d82e7000e004c0294007800e00a400781df003a003c047866b039a005405680130006002400c80a9003e19d415d8055129603f41af80271a420c2401584df030a00d40a584a11ae60bcc3b38c028057) (q (ReplayFast.packedGroup 2 0x415780030002004c054866b0cda216c15d800b0aea002400380130006268c33a832114c220344098765141a1f441738885002e252c00885b30792003469086cf061a0a4c2c482f30c0e054400280230bf1003600189a3001219d4007800900420054088800309420d04248800d026a136c0c4401785ce) (ReplayFast.packedGroup 0 0x98001123a19ac49840018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h44 h50 h58 h59 h60 h64 h84 h95 h116 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 (R u26 Z884 26) 50),(R u37 Z1909 37),Z2811⟩,⟨⟨(R Z295 u69 69),Z3955,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u95 (R u71 Z1172 71) 95),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z514,Z4067,Z514,Z514⟩,Z1502,Z2358,Z3357⟩,⟨⟨Z699,Z4142,Z699,Z699⟩,(R u37 (R u1 Z1672 1) 37),(R u50 Z2544 50),Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z997 84),(R u37 (R u7 Z1973 7) 37),Z2856⟩,⟨⟨(R u71 Z363 71),Z3976,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1213 84),Z2253,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,(R u26 Z1519 26),Z2378,Z3436⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4164,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R Z1761 u114 114),(R Z2620 u59 59),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1054,Z2035,Z2888⟩,⟨⟨Z440,Z4016,Z440,Z440⟩,(R u57 (R u26 Z1245 26) 57),Z2269,Z3298⟩,⟨⟨(R Z593 u92 92),Z4105,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u95 Z1581 95),Z2418,Z3524⟩,⟨Z787,Z1830,(R u37 Z2716 37),Z3756⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3936,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1122,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,(R u95 Z1384 95),Z2330,Z3318⟩,⟨⟨Z632,Z4124,Z632,Z632⟩,(R u95 Z1603 95),Z2472,Z3578⟩,⟨Z811,(R u37 Z1876 37),(R u50 Z2771 50),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u37 Z1914 37),Z2824⟩,⟨⟨(R u71 Z319 71),Z3959,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,Z2201,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z522,Z4071,Z522,Z522⟩,(R u26 Z1507 26),Z2365,Z3382⟩,⟨⟨Z704,Z4146,Z704,Z704⟩,(R u101 (R u65 Z1698 65) 101),(R u50 Z2560 50),Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨(R u71 Z368 71),Z4000,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1220 84),Z2257,(R (R Z3237 u31 31) u59 59)⟩,⟨⟨(R u28 Z558 28),Z4093,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1530,Z2385,Z3445⟩,⟨(R u95 (R u71 Z751 71) 95),Z1773,(R (R Z2643 u113 113) u116 116),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2053,Z2895⟩,⟨⟨(R u26 Z450 26),Z4037,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1254 57),Z2273,Z3303⟩,⟨⟨(R Z598 u92 92),Z4110,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u95 Z1585 95),Z2434,Z3546⟩,⟨Z794,(R Z1843 u44 44),(R u101 Z2742 101),Z3762⟩⟩,⟨⟨⟨Z189,Z3941,Z189,Z189⟩,Z1128,Z2124,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z481,Z4054,Z481,Z481⟩,(R u28 Z1400 28),Z2339,Z3324⟩,⟨⟨(R Z647 u69 69),Z4128,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u28 Z1618 28),Z2482,Z3593⟩,⟨Z833,(R u101 Z1891 101),Z2783,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z944 84),(R u101 Z1934 101),Z2833⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u20 20),(R (R Z2217 u105 105) u123 123),(R Z3183 u58 58)⟩,⟨⟨Z529,(R Z4076 u60 60),Z529,Z529⟩,(R u26 Z1511 26),Z2369,Z3388⟩,⟨⟨(R u7 Z714 7),Z4151,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u50 Z1726 50),(R (R u50 Z2565 50) u58 58),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z2023,Z2878⟩,⟨⟨Z387,Z4007,Z387,Z387⟩,Z1224,Z2261,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z573,(R Z4097 u60 60),Z573,Z573⟩,Z1540,Z2392,Z3458⟩,⟨Z771,Z1799,(R u50 Z2648 50),Z3716⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3926,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1077,Z2057,(R Z2907 u116 116)⟩,⟨⟨(R u26 Z454 26),Z4041,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u28 (R u26 Z1299 26) 28),(R u37 Z2287 37),Z3307⟩,⟨⟨Z605,Z4114,Z605,Z605⟩,(R u95 Z1590 95),Z2444,Z3566⟩,⟨Z798,Z1853,(R u50 Z2758 50),Z3778⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3946,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R (R Z2140 u44 44) u58 58),(R u122 Z3090 122)⟩,⟨⟨(R Z491 u90 90),Z4058,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1469 u31 31),Z2343,Z3331⟩,⟨⟨Z657,Z4132,Z657,Z657⟩,(R u95 Z1635 95),Z2486,Z3619⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1898 101),Z2795,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3879,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z950 84),(R u101 Z1939 101),Z2839⟩,⟨⟨(R u7 Z342 7),Z3971,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1208 u20 20),(R (R Z2222 u105 105) u123 123),Z3204⟩,⟨⟨Z538,Z4080,Z538,Z538⟩,Z1515,Z2373,Z3424⟩,⟨⟨(R Z728 u31 31),Z4160,(R Z728 u31 31),(R Z728 u31 31)⟩,(R u50 Z1732 50),Z2600,Z3689⟩⟩,⟨⟨⟨Z87,Z3907,Z87,Z87⟩,Z1032,Z2030,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z405 1),Z4012,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1228,Z2265,Z3294⟩,⟨⟨Z579,Z4101,Z579,Z579⟩,(R Z1549 u90 90),Z2411,Z3500⟩,⟨Z777,Z1818,Z2700,Z3722⟩⟩,⟨⟨⟨Z180,Z3932,Z180,Z180⟩,Z1106,Z2061,(R Z2911 u116 116)⟩,⟨⟨(R u26 Z459 26),Z4046,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R u26 Z1313 26) u58 58),(R u101 Z2311 101),Z3311⟩,⟨⟨(R Z625 u5 5),Z4118,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u95 Z1595 95),(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨Z802,(R Z1867 u116 116),(R u50 Z2765 50),Z3784⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R u71 Z1165 71),(R u122 Z2159 122),(R u57 Z3111 57)⟩,⟨⟨Z503,Z4063,Z503,Z503⟩,(R u95 Z1487 95),Z2348,Z3338⟩,⟨⟨Z685,(R Z4137 u60 60),Z685,Z685⟩,Z1648,(R u57 (R u50 Z2497 50) 57),Z3645⟩,⟨(R u50 (R u26 Z873 26) 50),Z1905,(R Z2805 u114 114),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z891 84),(R u37 Z1910 37),Z2813⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),(R (R Z2193 u44 44) u59 59),(R u57 Z3123 57)⟩,⟨⟨Z515,Z4068,Z515,Z515⟩,Z1504,Z2359,Z3359⟩,⟨⟨Z700,Z4143,Z700,Z700⟩,(R u37 (R u1 Z1677 1) 37),(R u50 Z2548 50),Z3654⟩⟩,⟨⟨⟨Z61,Z3884,Z61,Z61⟩,(R u84 Z999 84),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨(R u71 Z365 71),(R Z3977 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1215 84),Z2254,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,Z1520,Z2381,Z3437⟩,⟨⟨(R u71 Z746 71),(R Z4165 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1762 u114 114),Z2639,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1056,Z2049,Z2889⟩,⟨⟨(R u26 Z443 26),Z4034,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1248 57),Z2270,Z3299⟩,⟨⟨(R Z595 u92 92),Z4106,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u95 Z1582 95),Z2420,Z3531⟩,⟨Z788,(R Z1839 u44 44),(R u37 Z2719 37),Z3758⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,Z1123,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4051,Z473,Z473⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2332,Z3319⟩,⟨⟨Z635,Z4125,Z635,Z635⟩,(R u95 Z1605 95),Z2476,Z3585⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R u50 Z2772 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1931,Z2829⟩,⟨⟨(R u71 Z320 71),Z3961,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1197,Z2203,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z523,Z4072,Z523,Z523⟩,Z1508,Z2366,Z3384⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,Z1712,(R (R u50 Z2562 50) u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1019 84) u116 116),(R u101 (R u71 Z2000 71) 101),Z2866⟩,⟨⟨(R u71 Z369 71),Z4001,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1221 84),Z2258,(R u95 Z3246 95)⟩,⟨⟨(R u28 Z560 28),Z4094,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1534,Z2386,Z3446⟩,⟨Z758,Z1787,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3712⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,(R Z1073 u69 69),Z2054,Z2901⟩,⟨⟨Z451,Z4038,Z451,Z451⟩,(R u28 (R u26 Z1289 26) 28),Z2276,Z3304⟩,⟨⟨Z599,(R Z4111 u60 60),Z599,Z599⟩,(R u95 Z1586 95),Z2435,Z3550⟩,⟨Z795,(R Z1844 u44 44),(R (R Z2748 u113 113) u125 125),Z3763⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,Z1129,Z2126,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z484,Z4055,Z484,Z484⟩,(R u28 (R u26 Z1406 26) 28),Z2340,Z3325⟩,⟨⟨(R Z649 u69 69),Z4129,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u28 Z1623 28),Z2483,Z3596⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),Z2788,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),(R u101 Z1936 101),Z2834⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,(R Z1204 u20 20),(R Z2218 u105 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R u26 Z1512 26),Z2370,Z3390⟩,⟨⟨(R u7 Z716 7),Z4152,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1727,(R (R u50 Z2566 50) u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2025,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4008,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1225 84),Z2262,Z3291⟩,⟨⟨Z574,(R Z4098 u60 60),Z574,Z574⟩,Z1541,Z2394,Z3467⟩,⟨Z772,Z1813,(R u50 Z2650 50),Z3718⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3929,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1098,Z2058,(R Z2908 u116 116)⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,(R u28 (R u26 Z1300 26) 28),(R u37 Z2291 37),Z3308⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,(R u95 Z1591 95),(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨Z799,Z1862,(R u50 Z2760 50),Z3780⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z492 u90 90),Z4060,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1470 u31 31),Z2344,Z3333⟩,⟨⟨Z659,Z4133,Z659,Z659⟩,(R u95 Z1636 95),Z2487,Z3620⟩,⟨Z864,(R u101 Z1899 101),Z2799,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,(R u84 Z952 84),(R u101 Z1940 101),Z2841⟩,⟨⟨(R u7 Z344 7),Z3972,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1209 84),Z2250,(R Z3208 u125 125)⟩,⟨⟨Z540,Z4084,Z540,Z540⟩,Z1516,Z2375,Z3427⟩,⟨⟨(R u71 Z736 71),Z4161,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1734,(R Z2615 u59 59),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1038,Z2031,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4013,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2266,Z3295⟩,⟨⟨Z581,Z4102,Z581,Z581⟩,(R Z1551 u90 90),Z2412,Z3501⟩,⟨Z778,Z1819,(R u37 Z2703 37),Z3724⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3933 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1109,(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z460 26),(R Z4047 u60 60),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1341,(R u101 Z2317 101),Z3314⟩,⟨⟨Z626,Z4119,Z626,Z626⟩,(R u95 Z1597 95),Z2462,Z3574⟩,⟨Z803,(R Z1868 u116 116),(R u50 Z2766 50),Z3786⟩⟩,⟨⟨⟨Z289,Z3951,Z289,Z289⟩,(R u71 Z1167 71),Z2161,(R u57 Z3112 57)⟩,⟨⟨Z506,Z4064,Z506,Z506⟩,(R (R Z1498 u89 89) u125 125),Z2349,Z3339⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,Z1652,(R u57 Z2499 57),Z3647⟩,⟨(R u26 Z881 26),(R u37 Z1906 37),Z2806,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z902 84),(R u37 Z1912 37),Z2815⟩,⟨⟨(R Z298 u69 69),(R Z3957 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u95 (R u71 Z1175 71) 95),(R (R Z2194 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,(R u26 Z1505 26),Z2361,Z3372⟩,⟨⟨Z701,(R Z4144 u60 60),Z701,Z701⟩,(R u37 (R u1 Z1678 1) 37),(R u50 Z2551 50),Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1002 84),(R u101 (R u71 Z1988 71) 101),Z2859⟩,⟨⟨(R u71 Z366 71),Z3978,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1217,Z2255,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z548,Z4089,Z548,Z548⟩,Z1528,Z2382,Z3439⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4166 u60 60),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R Z1763 u114 114),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1058,Z2051,Z2893⟩,⟨⟨Z444,Z4035,Z444,Z444⟩,(R u57 Z1251 57),Z2271,Z3300⟩,⟨⟨(R Z596 u92 92),Z4107,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u95 Z1583 95),Z2430,Z3534⟩,⟨Z790,(R Z1840 u44 44),Z2722,Z3759⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3938,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1124,Z2086,(R u57 Z2928 57)⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,(R u28 (R u26 Z1395 26) 28),Z2333,Z3321⟩,⟨⟨Z637,(R Z4126 u60 60),Z637,Z637⟩,Z1606,Z2477,Z3589⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),Z2773,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u101 Z1932 101),Z2830⟩,⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,Z2205,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,Z1509,Z2367,Z3385⟩,⟨⟨(R u7 Z707 7),Z4149,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1723,(R (R u50 Z2563 50) u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3897,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),Z2011,Z2869⟩,⟨⟨(R u71 Z370 71),Z4002,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,Z2259,(R u95 Z3247 95)⟩,⟨⟨(R u28 Z563 28),Z4095,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1535,Z2388,Z3447⟩,⟨Z762,Z1788,(R (R Z2645 u116 116) u123 123),Z3713⟩⟩,⟨⟨⟨Z156,Z3924,Z156,Z156⟩,(R Z1075 u69 69),Z2055,Z2905⟩,⟨⟨(R u26 Z452 26),Z4039,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u28 (R u26 Z1290 26) 28),(R u37 Z2278 37),Z3305⟩,⟨⟨Z600,Z4112,Z600,Z600⟩,(R u95 Z1588 95),Z2437,Z3551⟩,⟨Z796,Z1848,Z2753,Z3775⟩⟩,⟨⟨⟨Z264,Z3944,Z264,Z264⟩,(R u7 Z1135 7),Z2135,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z489 u90 90),Z4056,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R u28 (R Z1419 u20 20) 28) u60 60),Z2341,Z3327⟩,⟨⟨(R Z651 u69 69),Z4130,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1630 u31 31) u64 64),Z2484,Z3613⟩,⟨(R u65 Z843 65),(R u101 Z1895 101),Z2793,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),(R u101 Z1937 101),Z2836⟩,⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1205 u20 20),(R (R Z2219 u105 105) u123 123),Z3198⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R u26 Z1513 26),Z2371,Z3412⟩,⟨⟨(R u7 Z720 7),Z4158,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u50 Z1728 50),(R (R u50 Z2567 50) u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,Z2028,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4009,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1226 84),Z2263,Z3292⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,Z1542,Z2401,Z3469⟩,⟨Z773,Z1814,Z2653,Z3719⟩⟩,⟨⟨⟨Z178,Z3930,Z178,Z178⟩,Z1101,Z2059,Z2909⟩,⟨⟨(R u26 Z456 26),Z4043,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u28 (R u26 Z1302 26) 28),Z2299,Z3309⟩,⟨⟨Z611,Z4116,Z611,Z611⟩,(R u95 Z1592 95),(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨Z800,(R Z1865 u116 116),Z2762,Z3782⟩⟩,⟨⟨⟨Z284,Z3948,Z284,Z284⟩,(R u71 Z1161 71),(R Z2142 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,Z1472,Z2345,Z3335⟩,⟨⟨Z675,Z4135,Z675,Z675⟩,(R u95 Z1641 95),(R u57 (R u50 Z2490 50) 57),Z3635⟩,⟨(R u26 Z869 26),(R u101 Z1901 101),(R Z2801 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,Z958,(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨(R u71 Z361 71),Z3973,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1210,Z2251,Z3211⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,(R u26 Z1517 26),Z2376,Z3430⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4162 u60 60),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,Z1751,(R Z2616 u59 59),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),Z2033,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4014 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2267,Z3296⟩,⟨⟨Z583,Z4103,Z583,Z583⟩,(R Z1552 u90 90),Z2414,Z3503⟩,⟨Z779,Z1821,(R u37 Z2710 37),Z3733⟩⟩,⟨⟨⟨Z182,(R Z3934 u60 60),Z182,Z182⟩,Z1119,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R u28 Z1349 28),(R (R Z2325 u105 105) u125 125),Z3315⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,(R u95 Z1598 95),Z2463,Z3575⟩,⟨Z804,(R Z1869 u116 116),Z2768,Z3787⟩⟩,⟨⟨⟨Z290,Z3952,Z290,Z290⟩,(R u95 (R u71 Z1169 71) 95),(R Z2165 u105 105),(R u57 Z3116 57)⟩,⟨⟨Z509,Z4065,Z509,Z509⟩,Z1500,Z2353,Z3351⟩,⟨⟨Z696,Z4139,Z696,Z696⟩,(R Z1658 u92 92),(R u57 Z2503 57),Z3651⟩,⟨(R u50 (R u26 Z882 26) 50),(R u37 Z1907 37),Z2807,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z915 u90 90) u114 114),(R u37 Z1913 37),Z2817⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3958,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨Z520,Z4070,Z520,Z520⟩,(R u26 Z1506 26),Z2362,Z3375⟩,⟨⟨Z702,Z4145,Z702,Z702⟩,(R u101 (R u65 Z1692 65) 101),(R u50 Z2557 50),Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z2862⟩,⟨⟨(R u71 Z367 71),Z3979,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1219 84),Z2256,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u28 Z549 28),Z4090,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1529,Z2383,Z3443⟩,⟨⟨(R u71 Z749 71),Z4167,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1765,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),Z2052,Z2894⟩,⟨⟨(R u26 Z446 26),Z4036,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 Z1253 57),Z2272,Z3301⟩,⟨⟨(R Z597 u92 92),Z4109,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u95 Z1584 95),Z2432,Z3545⟩,⟨Z791,(R Z1842 u44 44),(R u101 Z2729 101),Z3760⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3939,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1126,Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,(R u28 (R u26 Z1397 26) 28),Z2335,Z3322⟩,⟨⟨Z638,(R Z4127 u60 60),Z638,Z638⟩,(R u28 Z1617 28),Z2481,Z3591⟩,⟨(R u1 Z830 1),(R u101 Z1890 101),Z2781,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u20 20),(R u101 Z1933 101),Z2832⟩,⟨⟨(R u71 Z330 71),Z3964,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2214,(R Z3182 u64 64)⟩,⟨⟨Z526,Z4075,Z526,Z526⟩,Z1510,Z2368,Z3386⟩,⟨⟨(R u7 Z710 7),(R Z4150 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u50 Z1724 50),(R u50 Z2564 50),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),Z2022,Z2875⟩,⟨⟨Z386,Z4005,Z386,Z386⟩,Z1223,Z2260,(R u95 Z3257 95)⟩,⟨⟨(R Z568 u44 44),Z4096,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1536,Z2389,Z3449⟩,⟨Z768,Z1791,(R (R Z2646 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z1076,Z2056,(R Z2906 u116 116)⟩,⟨⟨Z453,Z4040,Z453,Z453⟩,(R u28 (R u26 Z1291 26) 28),(R u37 Z2281 37),Z3306⟩,⟨⟨Z602,Z4113,Z602,Z602⟩,(R u95 Z1589 95),Z2439,Z3563⟩,⟨Z797,Z1851,(R u50 Z2754 50),Z3776⟩⟩,⟨⟨⟨Z267,Z3945,Z267,Z267⟩,(R u7 Z1139 7),(R (R Z2138 u44 44) u58 58),(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨(R Z490 u90 90),Z4057,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1447,Z2342,Z3328⟩,⟨⟨Z652,Z4131,Z652,Z652⟩,(R u95 Z1634 95),Z2485,Z3616⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z2794,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z948 84),(R u101 Z1938 101),Z2837⟩,⟨⟨(R u7 Z341 7),Z3968,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1207 u20 20),(R (R Z2220 u105 105) u123 123),(R u122 Z3202 122)⟩,⟨⟨Z535,Z4079,Z535,Z535⟩,Z1514,Z2372,Z3415⟩,⟨⟨(R u7 Z723 7),(R Z4159 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u50 Z1729 50),Z2594,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,Z2029,Z2882⟩,⟨⟨(R u1 Z398 1),Z4010,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1227 84),Z2264,Z3293⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,(R Z1548 u90 90),Z2409,Z3486⟩,⟨Z774,Z1817,(R u50 Z2659 50),Z3721⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3931,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1102,Z2060,(R Z2910 u116 116)⟩,⟨⟨(R u26 Z457 26),Z4045,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u26 Z1305 26),(R u101 Z2304 101),Z3310⟩,⟨⟨(R Z621 u5 5),Z4117,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u95 Z1594 95),(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨Z801,Z1866,(R u50 Z2764 50),Z3783⟩⟩,⟨⟨⟨Z285,Z3949,Z285,Z285⟩,(R u95 (R u71 Z1163 71) 95),(R (R Z2143 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨Z497,(R Z4062 u60 60),Z497,Z497⟩,(R Z1473 u31 31),Z2346,Z3337⟩,⟨⟨Z678,Z4136,Z678,Z678⟩,(R u95 Z1642 95),(R u57 (R u50 Z2493 50) 57),Z3644⟩,⟨(R u50 Z871 50),(R u101 (R Z1904 u69 69) 101),(R Z2804 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨(R u71 Z362 71),Z3975,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1212,Z2252,Z3225⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R u26 Z1518 26),Z2377,Z3433⟩,⟨⟨(R u71 Z742 71),Z4163,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1753,(R Z2618 u59 59),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,Z2034,Z2887⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4015,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 (R u26 Z1244 26) 57),Z2268,Z3297⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,(R u95 Z1580 95),Z2415,Z3505⟩,⟨Z785,Z1825,(R u37 Z2712 37),Z3746⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3935,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1120,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨Z467,Z4049,Z467,Z467⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3317⟩,⟨⟨Z631,Z4123,Z631,Z631⟩,(R u95 Z1600 95),Z2469,Z3577⟩,⟨Z808,(R Z1870 u116 116),(R u50 Z2770 50),Z3789⟩⟩,⟨⟨⟨Z293,Z3953,Z293,Z293⟩,(R u71 Z1171 71),Z2170,(R u57 Z3117 57)⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u26 Z1501 26),Z2356,Z3353⟩,⟨⟨Z697,Z4140,Z697,Z697⟩,(R u37 (R u1 Z1666 1) 37),(R u50 Z2542 50),Z3652⟩,⟨(R u50 Z883 50),(R u37 Z1908 37),Z2808,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
