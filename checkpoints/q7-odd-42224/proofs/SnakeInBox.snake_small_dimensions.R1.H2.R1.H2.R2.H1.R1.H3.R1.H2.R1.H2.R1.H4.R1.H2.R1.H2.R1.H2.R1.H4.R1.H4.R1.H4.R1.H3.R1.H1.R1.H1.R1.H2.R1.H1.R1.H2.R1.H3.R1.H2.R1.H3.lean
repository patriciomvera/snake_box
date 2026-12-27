import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2272159 : Store4 := (node (node (node (node (node (lf 155653) (lf 368677) (lf 132505178579089) (lf 3219847)) (node (lf 1695903) (lf 1433767) (lf 69825498701915) (lf 3285391)) (node (lf 100615582834835) (lf 12953559227) (lf 1071984270166769830) (lf 13893025846)) (node (lf 6375596059) (lf 3837283095438648967176) (lf 9372026984762365821102) (lf 6375596059))) (node (node (lf 2483200005) (lf 127005875364007) (lf 6174687300) (lf 3326223)) (node (lf 10805715081) (lf 132504104607919) (lf 122610245099679) (lf 15033491552)) (node (lf 119307817394325) (lf 17114341535) (lf 16175145161) (lf 13087801408)) (node (lf 35736342749209) (lf 1486246157188972620) (lf 132507057660081) (lf 35736342749209))) (node (node (lf 1630343) (lf 1400875) (lf 123709622509769) (lf 3326247)) (node (lf 1220629) (lf 3691405347) (lf 123710025179297) (lf 131951596797976)) (node (lf 87421711769747) (lf 4362469408) (lf 7315742765) (lf 17047249022)) (node (lf 88521357631641) (lf 7315497029) (lf 8523833435) (lf 88521357631641))) (node (node (lf 112711552868493) (lf 8707655931444491223180) (lf 122060556427418) (lf 3293515)) (node (lf 85772108734610) (lf 101167352037526) (lf 7315431461) (lf 102266124582956)) (node (lf 86322065875085) (lf 112163609419970) (lf 69826572574823) (lf 17046683727)) (node (lf 7084274890716363292816) (lf 909391) (lf 17249067247) (lf 7084274890716363292816)))) (node (node (node (lf 1106053) (lf 94569074278532) (lf 132506252353681) (lf 3285391)) (node (lf 2214731789) (lf 62125695688749) (lf 69825498701855) (lf 3187075)) (node (lf 100615985488019) (lf 106115557073053) (lf 860263) (lf 131953610063926)) (node (lf 10805829783) (lf 119311039013063) (lf 62129856946225) (lf 10805829783))) (node (node (lf 11074084997) (lf 15637733541) (lf 6174572564) (lf 3326231)) (node (lf 14027202705) (lf 106114751766673) (lf 9371950412022486253726) (lf 85772107743256)) (node (lf 119309428007049) (lf 17114292399) (lf 8255283307) (lf 117660629778496)) (node (lf 35736342732825) (lf 1925325) (lf 8892402629997261095088) (lf 35736342732825))) (node (node (lf 1188963496839159812) (lf 129204361732267) (lf 123159866687688) (lf 3244337)) (node (lf 1946329107) (lf 3422855189) (lf 9445746397716005191840) (lf 102265050841116)) (node (lf 120407060603027) (lf 17248559281) (lf 7315497005) (lf 123158724870216)) (node (lf 123705863954585) (lf 15906513101) (lf 2105581) (lf 123705863954585))) (node (node (lf 918820095555379332) (lf 1433647) (lf 6510321741) (lf 3342673)) (node (lf 1237015) (lf 12953526425) (lf 59380607778852) (lf 11543371820)) (node (lf 103914386137229) (lf 56630687899719) (lf 69826438291503) (lf 131955757547606)) (node (lf 2885984291) (lf 1958095) (lf 17249067233) (lf 2885984291)))) (node (node (node (lf 1204359) (lf 56628540203047) (lf 8855446076609906966672) (lf 3178761)) (node (lf 3288473609) (lf 62126769446929) (lf 105785658228184424664121374) (lf 11543830572)) (node (lf 1253401) (lf 12953542839) (lf 7047274569) (lf 109963645616186)) (node (lf 1302683) (lf 128107668906181) (lf 508967238281003056) (lf 1302683))) (node (node (lf 13221601413) (lf 15637880997) (lf 51682885648406) (lf 3211553)) (node (lf 1812111379) (lf 16174817457) (lf 53332689952801) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 864793395251757214) (lf 4501501009324950700074) (lf 139650862661696)) (node (lf 53330676293661) (lf 1925315) (lf 1007715) (lf 53330676293661))) (node (node (lf 13490004101) (lf 837765199746654370) (lf 1794139) (lf 3211591)) (node (lf 1677893637) (lf 3355738132) (lf 843875) (lf 10469629980)) (node (lf 120409073868947) (lf 1613893) (lf 15906726061) (lf 14362001487)) (node (lf 123705863938201) (lf 13758931085) (lf 15906611389) (lf 123705863938201))) (node (node (lf 385041) (lf 3154468903) (lf 15101305051) (lf 3211615)) (node (lf 30238650343447) (lf 67074169126954) (lf 495453140528414758) (lf 126455380754476)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 140203907735787) (lf 139653010145376)) (node (lf 11208532131) (lf 53331750395921) (lf 17248952545) (lf 11208532131)))) (node (node (node (lf 1597603) (lf 15503515811) (lf 6107619411) (lf 3211535)) (node (lf 5436219409) (lf 106114751783085) (lf 123710025195679) (lf 13422878792)) (node (lf 17593863929864) (lf 12953510063) (lf 7584161865) (lf 123157785346106)) (node (lf 1318945) (lf 8560226109437932765320) (lf 132507192107217) (lf 1318945))) (node (node (lf 7231862348606289805445) (lf 1044931881714614408) (lf 122060287959190) (lf 3211559)) (node (lf 3025491222364862709779) (lf 483379) (lf 53332488618016) (lf 13892780056)) (node (lf 50031738724379) (lf 1581121) (lf 130857723322538) (lf 14362894422)) (node (lf 53330676293649) (lf 5436448837) (lf 811059) (lf 53330676293649))) (node (node (lf 13490135177) (lf 130303739125901) (lf 4501428942933745877018) (lf 3162443)) (node (lf 237589) (lf 3691397158) (lf 6913024035) (lf 126454307012636)) (node (lf 1286173) (lf 4899512325) (lf 15906480301) (lf 15435874383)) (node (lf 106113677861009) (lf 1695823) (lf 69827176546398) (lf 106113677861009))) (node (node (lf 1302673) (lf 16040468655) (lf 15101304989) (lf 3342687)) (node (lf 47832447049751) (lf 12550758555) (lf 130857454854342) (lf 105565330604086)) (node (lf 2214846491) (lf 1646665) (lf 140203773485287) (lf 2214846491)) (node (lf 1351717) (lf 62128917192721) (lf 1157564758318907584) (lf 1351717))))) (node (node (node (node (lf 286725) (lf 303109) (lf 132506252353737) (lf 3227907)) (node (lf 1695919) (lf 1958063) (lf 53332690034719) (lf 3309935)) (node (lf 118207768879251) (lf 103916399599773) (lf 130857387475110) (lf 117659958689846)) (node (lf 6375596055) (lf 468414498119122952) (lf 9372022478413690945710) (lf 6375596055))) (node (node (lf 4630683653) (lf 8486322024707295297670) (lf 6174687252) (lf 3211543)) (node (lf 14026940553) (lf 12953460909) (lf 140202699612319) (lf 15436144742)) (node (lf 101715094446217) (lf 12550856879) (lf 131957033582792) (lf 109964048269376)) (node (lf 53328528793625) (lf 1695949) (lf 141303419314353) (lf 53328528793625))) (node (node (lf 1122313) (lf 32438613270563) (lf 123709622509721) (lf 3244331)) (node (lf 1677893651) (lf 3691405331) (lf 123709890961617) (lf 139648178307096)) (node (lf 102815008792731) (lf 12953559217) (lf 7584194637) (lf 13422420040)) (node (lf 106113677910173) (lf 7315628109) (lf 8523833403) (lf 106113677910173))) (node (node (lf 95118293049477) (lf 8707709976289488486540) (lf 1810525) (lf 3342667)) (node (lf 83572884127876) (lf 12953526455) (lf 59380608024644) (lf 105564659515436)) (node (lf 121506572230805) (lf 109964384813188) (lf 62129856897071) (lf 17047347326)) (node (lf 8265006124671624773776) (lf 1712335) (lf 17114718431) (lf 8265006124671624773776)))) (node (node (node (lf 1204357) (lf 1368103) (lf 8855446076609906966728) (lf 3293443)) (node (lf 3288473613) (lf 62126769446959) (lf 69825364451415) (lf 3219847)) (node (lf 118209782145171) (lf 12953559213) (lf 7047274569) (lf 139650191573046)) (node (lf 1319071) (lf 128107132035271) (lf 62129856716849) (lf 1319071))) (node (node (lf 13221568645) (lf 12416589991) (lf 1761367) (lf 3195163)) (node (lf 7674638256168252833928) (lf 132504104607917) (lf 1843297) (lf 94568200896536)) (node (lf 6789122479188201341064) (lf 17114292383) (lf 7449960547) (lf 123158187999296)) (node (lf 53328528777241) (lf 1794255) (lf 9445818464107209818288) (lf 53328528777241))) (node (node (lf 1188989885118226436) (lf 102815948431523) (lf 123159866687640) (lf 3260721)) (node (lf 172051) (lf 409636) (lf 9445746397716005126304) (lf 105563585773596)) (node (lf 120409073885339) (lf 9445602263833815416992) (lf 13429734148749316948012) (lf 126457259802696)) (node (lf 123708011454623) (lf 14027432077) (lf 2105565) (lf 123708011454623))) (node (node (lf 918828891648401540) (lf 3288719403) (lf 6510321693) (lf 3178845)) (node (lf 17044108140563) (lf 105565532897432) (lf 1892455) (lf 13892943916)) (node (lf 121506572181645) (lf 1468220762757857351) (lf 110620845065368920025317422) (lf 139652339056726)) (node (lf 3422855203) (lf 1712209) (lf 17249067201) (lf 3422855203)))) (node (node (node (lf 1335431) (lf 1324087980348203042) (lf 712787) (lf 3211529)) (node (lf 5435957257) (lf 11215908654132681342992) (lf 105785658223678075989245982) (lf 12214919222)) (node (lf 18143619768341) (lf 12953542831) (lf 925801) (lf 12482895930)) (node (lf 14966579355) (lf 128107668971721) (lf 508967238012370992) (lf 14966579355))) (node (node (lf 11074183301) (lf 15637880969) (lf 47834259308566) (lf 3244321)) (node (lf 5570207763) (lf 16174686353) (lf 53332622934096) (lf 13087473688)) (node (lf 7969822190145161576584) (lf 1144019870952046750) (lf 16040960235) (lf 13423370312)) (node (lf 35736342700049) (lf 1925339) (lf 1007699) (lf 35736342700049))) (node (node (lf 10268844169) (lf 1053937981860438178) (lf 6376104027) (lf 3227975)) (node (lf 204821) (lf 294932) (lf 876643) (lf 13892812828)) (node (lf 981871590655615122) (lf 5167980613) (lf 16175177933) (lf 14362992726)) (node (lf 106113677893777) (lf 15906611405) (lf 140753327849660) (lf 106113677893777))) (node (node (lf 385055) (lf 7449468971) (lf 123709890977949) (lf 3244383)) (node (lf 47830836387863) (lf 67074169126938) (lf 468430992672604198) (lf 131952938975276)) (node (lf 8117414157133615939724) (lf 7896134315035445444742) (lf 140203907735783) (lf 131956831289446)) (node (lf 11476967587) (lf 62128917192777) (lf 17248952513) (lf 11476967587)))) (node (node (node (lf 873787397950718084) (lf 12282355879) (lf 6241804357) (lf 3244303)) (node (lf 2951695242168969035784) (lf 132503030849709) (lf 140202833862871) (lf 1105999)) (node (lf 119307280507029) (lf 12953510047) (lf 132506789404873) (lf 126456320278586)) (node (lf 18144022470681) (lf 8560262138234951729288) (lf 132507192074449) (lf 18144022470681))) (node (node (lf 1122439) (lf 1044936279761125512) (lf 118761685827734) (lf 3227943)) (node (lf 10403094675) (lf 417827) (lf 123710025212121) (lf 117657945423896)) (node (lf 10404368998033204142098) (lf 532528) (lf 1941613) (lf 15033983072)) (node (lf 87045020344130017658339344) (lf 6241787981) (lf 679987) (lf 87045020344130017658339344))) (node (node (lf 95117487743109) (lf 103915460010125) (lf 14967087323) (lf 3195211)) (node (lf 172037) (lf 3691397142) (lf 7315677221) (lf 131951865233436)) (node (lf 51129505521685) (lf 630853) (lf 1957999) (lf 15436734566)) (node (lf 123705863905425) (lf 663631) (lf 8523825262) (lf 123705863905425))) (node (node (lf 1433745) (lf 11745452199) (lf 14832738461) (lf 3178861)) (node (lf 10256632915856673923090) (lf 103366643761306) (lf 130857454854310) (lf 13087719478)) (node (lf 2214846487) (lf 44535120437257) (lf 140203773485231) (lf 2214846487)) (node (lf 3020202019) (lf 101553901283135817486237712) (lf 3162371) (lf 3020202019))))) (node (node (node (node (lf 286739) (lf 11611185315) (lf 123709085524113) (lf 3252619)) (node (lf 927837191354318982) (lf 1450033) (lf 69825498701911) (lf 3342703)) (node (lf 100615985504407) (lf 12685107373) (lf 1908841) (lf 123157516910646)) (node (lf 423355959239458838) (lf 468418346611163144) (lf 1974385) (lf 423355959239458838))) (node (node (lf 4630814725) (lf 11879637157) (lf 5503483924) (lf 3227927)) (node (lf 11879587985) (lf 11879686289) (lf 8265145767599913156766) (lf 16107233392)) (node (lf 119309428007061) (lf 12550856863) (lf 1925227) (lf 12885549120)) (node (lf 53330676293663) (lf 1679555) (lf 9445818464107210014928) (lf 53330676293663))) (node (node (lf 40133852209157) (lf 10994736874783114616866) (lf 119311441666201) (lf 3309867)) (node (lf 1677893651) (lf 3959840803) (lf 123709622460577) (lf 94568469331996)) (node (lf 120407194837147) (lf 17248559293) (lf 7584194605) (lf 13893173320)) (node (lf 123705863954589) (lf 14027432133) (lf 8255266875) (lf 123705863954589))) (node (node (lf 112710479093893) (lf 8707709974640019669132) (lf 6510321755) (lf 3178833)) (node (lf 85771907383428) (lf 106115288719513) (lf 59380608024612) (lf 13087637548)) (node (lf 121506572230797) (lf 112163408068740) (lf 69826572574767) (lf 123159664394326)) (node (lf 1335331) (lf 1695943) (lf 140754603065566) (lf 1335331)))) (node (node (node (lf 1335429) (lf 30239724199971) (lf 8265082710607389065360) (lf 3326211)) (node (lf 5435957261) (lf 35737416605713) (lf 69825364418591) (lf 10201653272)) (node (lf 6715326495144419672198) (lf 12953559197) (lf 7584161895) (lf 105565599039546)) (node (lf 14966595743) (lf 114912455614601) (lf 62129722499121) (lf 14966595743))) (node (node (lf 10000375941) (lf 12416508041) (lf 52232641372183) (lf 3244315)) (node (lf 1204243) (lf 132503030833297) (lf 53332690051153) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 17114259631) (lf 8255299691) (lf 126456722931776)) (node (lf 35736342732817) (lf 1925327) (lf 9445818464106941382832) (lf 35736342732817))) (node (node (lf 9731907717) (lf 129204227498147) (lf 119311374549144) (lf 3326257)) (node (lf 1946361877) (lf 409620) (lf 9445746397715736690848) (lf 13087506460)) (node (lf 102815008776339) (lf 1614019) (lf 16175177963) (lf 131954818023496)) (node (lf 88521223381137) (lf 14832738501) (lf 2105533) (lf 88521223381137))) (node (node (lf 918828892453707908) (lf 3288719399) (lf 6241755165) (lf 3244381)) (node (lf 30238247673875) (lf 1531963) (lf 61029808136231) (lf 117659287601196)) (node (lf 6936696433977169445004) (lf 1468229558850879559) (lf 110621361578709332567638062) (lf 126458870415456)) (node (lf 2886000675) (lf 53331750395977) (lf 141304358904033) (lf 2886000675)))) (node (node (node (lf 1335443) (lf 1324114368627269666) (lf 745555) (lf 3326217)) (node (lf 3288604689) (lf 11216124826914795126800) (lf 123710025195735) (lf 12483354682)) (node (lf 17593863946260) (lf 12953542815) (lf 7584161865) (lf 13893058618)) (node (lf 1302679) (lf 8560262142083443769540) (lf 508966138500743216) (lf 1302679))) (node (node (lf 13221666949) (lf 828759099600830600) (lf 122060287959238) (lf 3277089)) (node (lf 1812127763) (lf 132504104607889) (lf 53332622934048) (lf 109961363914776)) (node (lf 7969822190145161560200) (lf 1144019870683611294) (lf 15906726059) (lf 1597519)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 1007667) (lf 53328528744465))) (node (node (lf 110511187435657) (lf 1053944579064422562) (lf 8255168603) (lf 3260743)) (node (lf 1946329093) (lf 1499191) (lf 811043) (lf 117658213859356)) (node (lf 981886983952629915) (lf 5167980613) (lf 16175177901) (lf 15033172047)) (node (lf 123705863938193) (lf 14832738445) (lf 2089087) (lf 123705863938193))) (node (node (lf 1216014783430770704) (lf 7449468967) (lf 14832853149) (lf 3277151)) (node (lf 47832447000599) (lf 549471593488007194) (lf 495453140528185382) (lf 139649520484396)) (node (lf 8117414155484147122316) (lf 8486430125394151096454) (lf 132507192058031) (lf 139653412798566)) (node (lf 11476983971) (lf 53331750363153) (lf 17248821441) (lf 11476983971)))) (node (node (node (lf 2483101701) (lf 15503581351) (lf 5570600981) (lf 3260687)) (node (lf 10805715085) (lf 12953460911) (lf 140202833862815) (lf 1695879)) (node (lf 119307817394327) (lf 17114341559) (lf 16175145191) (lf 131953878499386)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 132507192074417) (lf 35736342749213))) (node (node (lf 1237127) (lf 1044936280432230536) (lf 999917878962077846) (lf 3260711)) (node (lf 10403111059) (lf 417811) (lf 123710025212113) (lf 123155503644696)) (node (lf 10404369013426501156891) (lf 532512) (lf 7584194667) (lf 15436636262)) (node (lf 87046200935750735069642768) (lf 7315529805) (lf 67076786634802) (lf 87046200935750735069642768))) (node (node (lf 95118293082253) (lf 6936768500368374268044) (lf 14832853147) (lf 3244363)) (node (lf 86321931657363) (lf 3691298838) (lf 6644342821) (lf 139648446742556)) (node (lf 144131132739452940) (lf 565253) (lf 62129856929895) (lf 16107044943)) (node (lf 123708011454617) (lf 647239) (lf 8523825246) (lf 123708011454617))) (node (node (lf 1695889) (lf 1433771) (lf 1826911) (lf 3211631)) (node (lf 10256777031044749778962) (lf 106115557187757) (lf 1071984270166769830) (lf 109963377180726)) (node (lf 6375612447) (lf 468418346611163204) (lf 140203773452463) (lf 6375612447)) (node (lf 303139) (lf 132505178579145) (lf 3187075) (lf 303139))))) (node (node (node (node (lf 141839281831940) (lf 11611185285) (lf 132505178546321) (lf 3260675)) (node (lf 1187857) (lf 35737416622125) (lf 53332690001951) (lf 3252619)) (node (lf 118209782161559) (lf 12685107357) (lf 7584161895) (lf 126456051843126)) (node (lf 10805829787) (lf 468418346611146760) (lf 62129856946257) (lf 10805829787))) (node (node (lf 10000343173) (lf 11208532105) (lf 50583038361620) (lf 3277079)) (node (lf 14027071633) (lf 16174686381) (lf 9371954918371161129118) (lf 17046757502)) (node (lf 119309428072601) (lf 17114292407) (lf 7449976939) (lf 13893107776)) (node (lf 18143888220177) (lf 1794253) (lf 9445818464107210014896) (lf 18143888220177))) (node (node (lf 40133852274697) (lf 102816082665643) (lf 123709622395033) (lf 3178801)) (node (lf 1946329107) (lf 3959840787) (lf 9445746397716005191888) (lf 100066027552796)) (node (lf 102814874558611) (lf 12953526433) (lf 62129722466349) (lf 117661166649416)) (node (lf 106113677910169) (lf 14832771277) (lf 8255135803) (lf 106113677910169))) (node (node (lf 112711552966797) (lf 8707709976289488437388) (lf 6241869853) (lf 3211601)) (node (lf 85772108734596) (lf 12416639129) (lf 57181181870116) (lf 109962706092076)) (node (lf 121506840682637) (lf 1630279) (lf 69826438324327) (lf 126458199326806)) (node (lf 2617548835) (lf 1827023) (lf 17249067249) (lf 2617548835)))) (node (node (node (lf 1597573) (lf 56628540137507) (lf 8855378520966094717072) (lf 3350935)) (node (lf 2214731785) (lf 62126769446957) (lf 105784551419033653416149022) (lf 10470088732)) (node (lf 7896026205551489900678) (lf 12684992669) (lf 62129454243913) (lf 13087752250)) (node (lf 10671579287) (lf 128107668906183) (lf 508967238281003088) (lf 10671579287))) (node (node (lf 11074117765) (lf 12416491657) (lf 51682885648454) (lf 3178785)) (node (lf 1543675923) (lf 12953460881) (lf 53332690051105) (lf 102264782405656)) (node (lf 7969822190145161576596) (lf 17114259615) (lf 7449960491) (lf 131954281152576)) (node (lf 53328528777233) (lf 1794243) (lf 9445818463007429755056) (lf 53328528777233))) (node (node (lf 10268778629) (lf 129205167038635) (lf 123159866572952) (lf 3350935)) (node (lf 1946361877) (lf 3355738132) (lf 9445746396616225063072) (lf 109961632350236)) (node (lf 120409073901723) (lf 1630403) (lf 132507057873069) (lf 139651399532616)) (node (lf 106113677893785) (lf 15906480325) (lf 1941725) (lf 106113677893785))) (node (node (lf 253969) (lf 7449485359) (lf 12839366271999406604316) (lf 3277149)) (node (lf 47830433718291) (lf 32438948806682) (lf 495453140528414790) (lf 123156845821996)) (node (lf 8117288054694580748428) (lf 1468229559387799623) (lf 132507192090855) (lf 131956428636256)) (node (lf 6644097059) (lf 62128917192781) (lf 141304358904001) (lf 6644097059)))) (node (node (node (lf 1597587) (lf 12282290339) (lf 679955) (lf 3162383)) (node (lf 5436088337) (lf 11879702701) (lf 140202833862875) (lf 12886007872)) (node (lf 13745371906056) (lf 17114341563) (lf 860233) (lf 117660227125306)) (node (lf 1826975) (lf 7969930299079227113608) (lf 132507192107241) (lf 1826975))) (node (node (lf 13221798021) (lf 1044936280432230564) (lf 999917878962077846) (lf 3326241)) (node (lf 3422740499) (lf 450611) (lf 53332622835744) (lf 10201194520)) (node (lf 1269787) (lf 1144016572148727966) (lf 16040943787) (lf 1695939)) (node (lf 53330676293657) (lf 1679437) (lf 811091) (lf 53330676293657))) (node (node (lf 13490069641) (lf 1417261) (lf 6376087579) (lf 3342663)) (node (lf 1946329093) (lf 30239992635415) (lf 7181492323) (lf 123155772080156)) (node (lf 981886983952621714) (lf 598085) (lf 132507057627309) (lf 15034081376)) (node (lf 123708011454621) (lf 15906480269) (lf 69827243663455) (lf 123708011454621))) (node (node (lf 1187975) (lf 1450159) (lf 15101305037) (lf 3318163)) (node (lf 47832446984211) (lf 549471593488007194) (lf 131407143297191) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 8486466157489704943750) (lf 140203907735727) (lf 139654083887216)) (node (lf 93469629776035) (lf 62127843385361) (lf 141303419248833) (lf 93469629776035)))) (node (node (node (lf 4630585349) (lf 15503646887) (lf 6241689621) (lf 3293455)) (node (lf 14026940557) (lf 16174686383) (lf 140202699612375) (lf 14362402902)) (node (lf 119307280507017) (lf 17114341551) (lf 15638257865) (lf 139650460008506)) (node (lf 53328528793629) (lf 8560262142083443753096) (lf 132507057856721) (lf 53328528793629))) (node (node (lf 1368199) (lf 1044936280432214152) (lf 122060220711062) (lf 3309863)) (node (lf 84672462880915) (lf 3959873587) (lf 123710025179345) (lf 126454038577176)) (node (lf 10404369013426501148690) (lf 4362469408) (lf 62129722712109) (lf 16107724912)) (node (lf 87046201075363972919820304) (lf 6241755205) (lf 8523833451) (lf 87046201075363972919820304))) (node (node (lf 112710479126669) (lf 8707709976289488486564) (lf 14967070875) (lf 3260747)) (node (lf 86321931657349) (lf 12282290327) (lf 7046996005) (lf 100067101294636)) (node (lf 103914654638235) (lf 112713432342661) (lf 69826572574827) (lf 16107823216)) (node (lf 123708011454609) (lf 778319) (lf 8523726942) (lf 123708011454609))) (node (node (lf 1302663) (lf 16040452267) (lf 53332690034775) (lf 3244399)) (node (lf 10256777044239291965458) (lf 106115557187741) (lf 127558852591782) (lf 12214460470)) (node (lf 2080595991) (lf 360328107062231048) (lf 8855513644349823500462) (lf 2080595991)) (node (lf 3020201989) (lf 132506252353741) (lf 3195139) (lf 3020201989))))))
set_option maxRecDepth 524288 in
private def p2272159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc4440461d8c3a01d2411c0071046188a48fc0d30c0517fe2ff8006923b013411a491b818205c248cc5610bb5245e126825e8f930adc16c460f842a0e843078640814b02943e4491581a60b32489c5b909c90a6e156829b010923ae02a88ea8f3709340fb467d854a021232dc13b000e1e6c316464b874215ac32d868b0cf90be617c825c8c6b192c34086349223013c099490f82020392486c011007a002401d80e50255242e2bb85aa9213118c4454907820e10da458c7151161241606988709207014c095490185d204aa47fc48d09161ec247ec8d9084123ee1d0860f0c6d23e647c8074837701d40dd88f98c2e1a2431748f783f221e247ac2a9062923ce03d8079066d23c606986c2846708cc1cb443d86e210f230ec6810c3923be10588ed83f208e2475c4070f4523a602e816c91cf034c3544365869a0d92472c51b0ae616b2471c0d90f292386174834a91bf0dc421a48dd832a02fa46dc06304cb081c13248d98b6e107427348d787d20f9428048d5820e04ba469c0e90861234602c8134853b0d2c0ca829c919f0c6c18c8084919b0bfc36348cb893610d2464c0d90d51231e157829c918b0b7c11a48c3865a0cbc04248c1820e04ca45fc12b117b03043ca48bb80a602aa45cc0d910bd22de1f483e30b5922d620984329167087c17048b18d2a0212457c463115b034c43748ab81d211f421c48a98a6e094a453c20504960972452c2050432092c0fb48a3843a15d427d48a18566227e02b823c913b0b7c11e4419883211fc217489b80ba07340bb45fb8d1217ec003489984da0b6244bc26d0b2122562da82cc9127016411e48918ae613e2447c0d9059922361ea806891170364437c86f0599198e33183a091130334166488787ea0e123e3c7c704360b82442c0cd0231220e0698118910301641cd487f89ae13643c8487d86e213e243dc5b3084521e615b82ca90ef03c407687a090eb0d5c42b487387e60e1a438c2cf10df16ec211486d81ea0b6a435c36909e50a66154829901091e2e149878b00e921a614783408c33186403a486789a213ba432c0c10599218e10087ce8327064c0ab48618ab2212242fc4130845217608582e08cbb19741d0485b83520cf242cc4130841215e26884e290ab041c21d451586ae1454274418f836e045205ec0bd031d214606c88508f771eec273485386ae1f02428c46b109f0d5c214484d818205da425c0d30849197e15885ae8c130e84304865e9093019c133484784f607d412a418f831e055a422c5b109c9210e2c9837d0ab60d9c2814841860a093c132483f820e0b8241ec0d305a520ee0c680a5010920e62b888378a9a169241ac56f09f120ce24a84349063066419e482f83f20b2a14fc29f010920b629085ae90570ad415080848cb3101c04245fd8bfa19641d048298ac212142ef482789a21392412c2db05b203dc108820f0f41208e34585fe90430a441fc8594903f0ddc28f8372903b0ae4168481b8a660a0c2c048198122023c19f48178a4e14ac27148158326117c2534813882610c2408c38301260df2407c2cd0b761092406c4d109e1202e2e182f0901316d42ee4807839e074439547f385461fca3ebc1dd0fad201614b82348fe3111c3f8480386460c940424801850208f23ffc5610b1d1ff61b8843e8ff7051c05f47f98cb60e823fbc51f0e591fd6194832b01091fce10282348fe30744096460f8c1e198a18ac31306291fbe24285dc8fbf0bec0c587de8fdb11e40e887eb8806111c26747e98a421f923f3c31f064202123f2c23d03e208fa3f1c29f04791f8622381d102651f7e13e80848fbb0a9c2aa85ae8fb7111c22287c10ec9195634086548fb30dc421d47d78bea0d2a3eac18b06951f4e10b82e08fa30adc16747cf89a2142427347cd80361f2e1a6834f07350c5618a80848f9309dc3e3c18b01090a7614e80848f8b08fc11e81f104111f0e1ce839b078a0d923e0c41308491efe1b884fe8f7b188c315c68b0c551eee2db84248f731ee415182a70e5d1ee637182b10de51ede23584288e1f1c3c34a801a8f6b17a439547b3856216b231ec6810c791ec603a83a10c321a2c32d47af88d606c425a47ad831e02f408647ab843e13fa3d4c0750096185c34486108f4f017413347a58cae188603a860f0c411e8e02e80aa8f33080416547938396077c042467b86a21092302c2b300a608f2301c2b905991806133826303e609522a5c1b7067914a62f285770d321d1429486fd064e0cbc388808505720b2c16681f90f32080406c86e70d9e0acc02e830f04cd14a62f285730e961a643a2873306ea15dc2c282b70a521d1c3c9843e8a530adc28484d108260b6c16c85bd01ee03e4108820f0c0214a416582010406138400384210bf60f0c2fe867b0a95180634c87450e861394271820306b6001c2ff86030c02181430c865d00ea021c042832b0e2217142e383a08f43001c03a85ff0d1618623cfc2b9056e1c4419386fc8f3b001c3cdc6050c051e662aa82010dcd1e5e15c82ca8f2b0adc166479381d20b6a3c8c0070742180c343865c8c1b001c307860c8f1f0a9c2d3478d80ea0a543c5c6170d12191a3c4c1d5038a02123c3c51d043e08f23c2c1f304a60ec61d8801a8f0716e416c47818422158c278477f81f2121c3bec4310b760b6a3bdc5130a121dca3bcc28f0675) (ReplayFast.packedGroup 6 0x28be02b8398945b07f416544918ce21242515c5bb086528a627f8a2784161f22512c1b90681288e0cc812a9443121c23f87b093bb11f44ee4a1f8c32182c2ff873501860b3250ec9130595286e39a85bc943315942af87b0804f009c019823a942f081c031826704ba14d412a4a158ac6164a509c0af01f5284628783690709283e2838a0d8ac2219a505c507124d28262b98502940f12c42c94a0587e612da4fec5bf13f9280e209842e9403202416c49ff85160cfa4b8c53d12e125062b089190bbe16fc4a049fd8b821ec21aac35506f927ee2db84ee93f317042ec493187f224c213cc5af0b4a09e42c149f786d213ba4fac5450b21257624284b281cf0c7c4ae40e181c2002c07349f383a627c6157834a93df0a0c2bf49ed84020b4a4f5c1ab022927764ee85e493d3069419e40e5826604c40e680e493cb09ec4f249e784060b3a4f2c1f504a50a7e159829e93c70dac4f0c61f0cb9277e29e8790858716d42ed42c185820b0c2ff49dd8ab613ba4edc4e30b6e10824ecc0d3084514ae29585bc93af03043e047a78ab61762154c2a90f4d275620b842493a705ec0c184b482f305e419e42c7858e105c2de417982f20bca4e8c4dd0b79273e26984e2939b0afc07882da939715c42f249c98cba13543ce49c7857e0bda0d9c1b30681271614285909387157c2ed49c187b60f7c259467b818219ea4dfc55d09dd26f6031803892eb25a44ba89bb8a86186a075c0c501d604524dcc5430a7a1384331860d082e031421249b788fa17724dac93b0aa61cba4d9c5550ab226c63af8019001e005c00d49af835e12e24a7c595129e0fe430c49ad85720bca4d5c1b1067926a64c48423134f19bc30449a58bd617d43b847b58f6a1cc24d1c9a10eee17c43b849a18bd2179c3b7499f87b60f842c9499d87760ee4214499b8cc6183437dc2c50df526661ed83df096d265e3b085eb0e4926561f78469096519be21183bf08491826304866f08dd19ae4c486170c3a19ac33a848f08261f0421183bf08dd264e2ff863888b317d42f9876e8273105409c8467131211624c8c989091d263e4c787310bce1cba4c7c5eb0be61dda4c6c5c312fe260408a498b8342060c08a4989882a114c21140ff890a03fa4c3c41508ca120422c49858826105c4c1c82301fd25f622b897c9303170c0c185dc92ff05f42ee41bf91f206fa4bec0b50cb525ee2e18979891217724a7c5950b220fbc4a749778b8615942ed497592d213a41ad861a92e7156c27d49718a8619724afc30b12bd25864b083fa92df15842ec496d8176038a4b5c4b70b16177a4b4c53d09a613924b3c41508ca108a4b2c5930962177a4b1c55f0a7a16424b0c6290cd1257e1a5831b053124ee393893a9037003c40d466587f617f4332495d8a6615fa0d4c1b703521b5a4adc7010032003c00b869092b3170c3f749578b8624624aac35709cd254e306895188ca11a433143ed87ea0fb44a0494f8abe186a4a6c36706f9252e305861f06d9252626884f2903f003c40f49478322065c23049458616250e2aa85d29283120424487b0927f1bac37985531257003c495493d882e108a49dc019002e003c34749398abe1e4248dc137123524de2a28514926b14bc499c0750d0615aa498c3ef0f6124be297892d800e1914122492b802e006433b47bd816a04ec3de80fc903f006400b870e9037006400b86868ff3115c32d47a587ba1e941b747418606017412e41238472048c11b473f8eaa1e8239ec3030f4d1cee2bc85388e73092c102821703ed1cde02a840701551cd615d82bd0f391cce02680aa8e43134c2de46fb89aa16f2372c2b705b51b360a883ae8d4b091c12583b50109006e352801a8d671a8437d46998d1a1aca348c6930dc91a3e34b86cc8d171a7c34546898d461a22343c68f0d0d1a0635386808cef1a4433b46618d321982329c3e5103d193e34d864e869f01041a7437787ca0dda1b9c3e506e50dd61f28374876b1a74329436f87ba0dba1b6c3dd06d90dae1ee836a803300641da400f801e0ed200bc0170769006e39f801a8df71cec00d46b38d66006a372c6fb00351b36390801a8d171ce400d46898e7a006a343c6cd00351a063a0801a8cef1b9400d46618e66006a329c7370035193e39a801a875f0ebc00d434f869e006a1d2c3a500350d361a6801a8c9b193c32646418c9e190231bc64f0c6d18a632786288c2b193c30a43a18cee0e8203ac67700e9001e33b80068c0f1a04303463b8d0e18ea312c6870c49187e34386528c371a2c3fc45ff8d1617fa30bc6890c2d0e8633083a080eb187c03a46178c2e01d2305c61b00e9001e30580068c0f181c003429d807a0a72325c3e10c951f2e1f4881a8f871f2c3e148a18a422282420c551108120e62f38838904f1424413481f869e207a494c2bf05b515b61f0856c87f70f6c1fd456b87c215aa249c3df0925123e1ef848e89230f7c24848a38a3a228a41dc3e71075103e1f1840e881b0f8c206441187c61042205c3e30815043601e810c821f00f4087457f87d215fa111c03f0445129e1f384a686c30d341b04363869a0d8a2c0c3e90b0112a61f384a8894b0f9c2524377869e0dda1b9c34f06e5160e1f4858286eb0d3c1ba48a984fe22a240ac3e710291eb601e87ac924f158440649258d52248e15b89149243104c07a84309103)) (q (ReplayFast.packedGroup 6 0x1e72578c2a70b552bbe57485aa95db06e43104aeb8b921d7c1f183e90e4e0ac42f985aa9573081c55c4ae78d3a020403e83b50d4a081412f48b786ae13a22e4c5c9075626ca2e4c5c90dd61d7c1f183e9116e1c9c15885ad0a3a2b9a45bc75f0dd614ec10088270eb6147445b8ae9850a0cea573cae50eb529f62f38a7c95cb14ec571c201104d235e10f88d695c30afc16c4adf88f611d400c45318b2214c42c74add8bea075c23c84ca95b717ac53e4ad995320c8c0424a3f8cfa004c0068085028628fa56bc3570df922ae45585dc95ab032c2ff4ad38bf618424b2c965067d2b4606d80cb1046284a3a0c26304ba14ec0fc84e487170e2c27d83768cfb004c3a0827715a2064433e4ad184960c0c17d4acd856e21b23a0c24b00260c0c102874105f607dc0c88084958715642a8801894db0024009866081ab035439a416781a6279c53682ce818b031449e405f8e02017c0e98693062a1bdc0b382b9128a1e6436f405f82ce251402f870b062e1bdc1e986de80bf2b0c0b38acd02ee017c0b885d50be62afc4ad814b11e52b3e0ff8734959b03044f686de9597145c564c35714e12b0e5618ac9158a1bda564c6930e020c52563c14b02e52b1606086029587059c0b881370d261c043f383150e161bdc4d6c5c313592b06121879c957f15342e94ab980c6099a341c0750d050f4e15c879882cf11e4382847508f6256c29283d30be62ae423186ff157e1c2c0b386df040221bc06d80cb059616ec15d84210c1a0d6c33184811011059e23a83d308f6256c23186930e020aac56081c302ce09241314ac1855617cc1a5886f01a60ba43564abf8d261c042b8831f0bca14e40e18241032e0c5c3f3882b0dee16ac15c809f02da04dc1774ab995721b7c0608463040221c255ec2b106952ad6100881c87a70f4c55a4ab98aaa2ae4155816b04c6099c0f9869101ba1ab455dc1f908c62412118c2310b4d2ae6155816b006615541334ab7848e097255ac475156715344ad4ab18c2a195a47cc8f9037925ce1058972955f052c2304aad84021bd2481c2e9120514c61ed85308cd70f7c33549a987be26a21f6c3df07d928661f08a1892630f6c4984a2187be288247fc3df11fd04e62e3813893c70f7c4f14aa385c62a8a50bc00d142d19662f3865890931d843d847c795261f1a2abc5571091247615c888890eb0a9448e450b8a1621d24c3c5c1130d0aa618482a8927f26cc49f4a438a36290a4d9c55113651ed64d287b4928b17cc4a2492b8dd624aa40fc715103d194e020865286ef01041bb437580820dd2555c30302ee05c403181470d0116363b1800f0b1926fe20a84170c1a195c331836b137d2aa612782fa8a1f0fcc287837c8b1b1d8c00c80170d0114c62c68530954f0c3c2a885d295030c4c17d81f304a505460a8801507662a0417d49fb93f610ca552c0d314ad2476103891c871f10fc1c784388f7f087c28f87be93c7121424089e2954727cc4674a6d83fa29b21b9c04106e529fe2a28a7e9293142c4a449b7936e10fa550c10b087d255628584d112a92a7e1fa81b909712a76181814702e921ae28584d110d52a6e24287ef0b6610ba54cc19505c12a5e0cb843e952b15141008a7e952700f401f82e095230a940268207047d2a3e2038398951b034c1684a8b8ad2176a544c46b09692a1e1e78364950b156c27e4a838e520a3c3764a8184fa094a4bcc9790c3129fe268850709c929f61f483e70bc914ce299858294f7016411f458b80ae08fa298c9310b1614c2135c1b905e207a413587a094f3244c168402b80560d9253bc8510e9d206e369881a8f6717cc3d945018a3e0dc42804a758b6626dc23041f784fa0a040fb491787ca0f9c21f454f8a9e245a539c201143929c62128a6f8b6e138a536c4e1137210542124a65856e1e62530c10105c1297e08d82e09393134c4e44027804e29ac38c4695855e233a013c0270d2a1aba013c0270e1a1e4c37087d78402298a3c9c2e906160a8c3eb4695804e1c342fa87150d2a033416982010dc20b3415b86f705c6257c18c879294a714ec487c4630ba5196651a882b063e1962063c5450dc1009e013871b0a120364529871305a607f41018a60804f297c06380590a3e03640ac8a6b0e32111c16682b714ca1bdc173821f05c2009c4874a6b88d6222a530ca61067529a617381050265299e1738786831304d40c4813094cb1c5434a82b70dee0b9c10f823d014a04d2063c0c714c7036416940c78e22031c19d8a530a2e080c0fe871314c30cf40ce81ad14ba182c3ce873514992976137826d09e1031e10181fd03f21c4c38d833b050a297406380cd0bfe1abc19e819d035a1864145826d0e3a1f2428e86f7043e0b9c11b4a5d859a1cd452e8a5f90b61aba52ec2b70dee087c38982e705c208d419e810500a606740d688b104d2182a52dc0d914b30d5c4074a5786ae109252ac21f05ce20fa448c51d1121294e2dc888e94a317c43ee4a4f83fa080c39a85ff149b031c1664a4b859616e42734a4983fa1e72523c2010529291606c88528387074c0e14a438ade21f2520c56f09f528e638a84751471212615388488387070c0424a3f82e205b41ea806a8cb3239451a8658947b024404985949477073c4704a3988f6207a51bc49b0bda179251ac573032e1792519c093011e12da518c14508c1) (q (ReplayFast.packedGroup 6 0xda4367456994d61b5205bc9e9016e189c4f485df067a15a40dc861c91af00ec46b48e98022051c474808480cb19dc032892a962329ac3434b0f88ea05c2586c28310552c1e23588b891a71ca4242821f11a52956583872b0e6229543948b0b890a0b9c10f82e1161303a440949e18572170c19e897713c1234e3f785b311a60b82583cb0514aa1122582c2e7043e016428f8ae904792c0e0ce81ad0c15293615e8a4c93c305e419d809511f102de50980fb016e0b324a5c3dd12950ee624287ef1536216425985bf0b820db41dc89e096030af407d40d581aa0b2a57fc6d512b21b2257ec6030e1d019623d806502ed23f61ab88fd109d2bee10f851d09fd2bc654983d895df047456f4aeb81ba037c3454ae782ee00e423d836095bf07341f4410b821602fc40a8aa0805300a401b839895bb1f4c3444adb82061fea56cc38310220122561c2010ddd2ac635a835710e52a8e1be838706de2ac402449b5801e00644da48e5880e23920abc05d02ad2a160ec85c894fb0ad42d74a3f843e1a5411e41c783b2071c042478f8a3a1e3a50fc49f0bc926d600b8698935f1d0c524860a92c30734042473b849e1cea4afc29f0f0d237e17388de922315f441548fb855a23ae0e688ea8b4b169405485a691eb23ec0de48df9526143a46bc0550109233e23a858c91670b9c45948cb809e244409880a5006608d2463c20b06ce2a12461c0dd0d1d1f7e22087de90af17a42f2482b8a06194c27d480388ea11ec4ad47f5861a1a923f3c5130a2e1d323efc37111951f1e007801700321a2a3d0c017001e00643594789802e006400786888ec715cc51b475b8882237a3abc0190cc11d4e397854d13691d162a983fd0b491c9e01e804108751c563b884790db9008e0118ade8e03008c56c46eb804628fa369c023118d1ae60118ac28cfb008c33e469580461a52352c0231545070e01181c28cb3008c32c429f80460a7a34ec02312bd003e011800e802f008c00b429980460a622fcc02311e9006601180188b93008c46740a580460292287c0231185117601187f4853b008c14e429b80460a6a1f4c0230f8d0f9e011882a87cb008c3ef43e380461f9a1ecc02310050c560118314810b008c04243bb80461e220abc16d02ee11740ab40a3814602a411e43b586ce0e0a1d6c5f90ba5056e25a83bb096d02061b4850e80470204393802302b61de43758305061e1c54369826b81b2180a0f5c915107a16ec0f58425004a287c0d9c2910365056e0ad875304d61c541da8701075a034c35243ad8046144c1da8701064e1d8c040872706760b341d685b50b72176c2c484e2876b008c04085c90e4d056e135871501021c9c011841307ce036436983d908421de4375851308c6030419d833d050a06640ad817700c60ed457388a50a76215c3ad43d987ce0204393802306760cf4148828b06a2034c35c80cb01b60f941ec83e306ae1d1402c8397088e1d5c0d286190c1617fc39a8a2c87cf104c1358715084a0eb6040872700460f643ca82cd05a60cec19e87010b6a07ac15e802505220a2c193879d0c1625fc3b143ab83720a441a0426b81021c9c3cb82b90c06008406080d901961b4c1f183e706760cf40cc826b0eae11e426581710bd204dc3b182ef8b860bca135c02305160a441ec81a50c3209ac31585ff0b8e04ec0f482ee8103020456d876281070fe44d7408180460f94041808107d217541d68715066e255c1d5875a875b0eb43a983110e021a7437243ad80461e841d6870106221c544ab875b11ae147c3a283e707c62b7452286d2922f036421143ad8f420eb456686b8875b0f9c1f18add0da617d41d6846311711e8601183e507d21d5c4ac88290e2a1d6c18887010f92082c281475f8c1a195a34ec0e9122d0eb61f183e703ba132a1d5c21f0a050e8e1b4842e82b703040cc83ab075a0e8c231815b1036051c18181708b930cec145829110f21e5401083d9067a1b943e480af02f616a60f387a08b47018c0ba418f890a204a06ac0d505a501f603180df02ed008e1f483e30b921d7c01185a915d20ac4393402395d6008c1f185c907d21d7c2f88aee80d311e418385d28047008c3af85c907c60fa45788aeb0ebe008c0348339010602042f3833480d301a43ab891701d2041c35c80d3031d01a6034875f0eae29f43b182d50ea612142d184b5036e01f22d1c75f14fa1d8c0fc850501e712143f788090b620b3c20f84e680fb1d5c3a9848503f212d40dc81a500fa16ec165407d896610c40fc887100fa2162034c3ad07560e8c3af875714fa1d8c57d881f060a0b542e48afd0ea6121403485a30ba6118c25a84b310b2217c209881313b206e40d2807d86ae0d6c4b08a1280d30c142e4807d0746099c079806900161a72079c3050b92097c1258267090a018c1da81470fde177c2d985bf0b8210c407480f30d72037405f40f387b206dc079833f096a12dc13783bb01321ec257ec3e707ca2a8418285c90d391a9648b81070d711a7634e83ab010201f41d683a306760cf414281b104be099c40d80630d492bee1ec8af9857225ec3cb86030b860bcc010833b067a02c413540238dd61d5c28283d907560eb41d18a650e02080416582d30f2e16d42dc8913103e139c2a48541064e008c3b187350cba2bde24085dc944b0a345124af588a61772579c735145a) (ReplayFast.packedGroup 6 0x29ac36e89bd0ed6104c3ba82e7122e062406080df0c061a0438f873913da1bd20c4c2e70d4e04fc09a818901d206640e68433010a0da410d874f0cee1bd43ed823d050a0d0233bc21b0d4e0f6414b871f046a0eb60fc879681e713c42d8896e81cb022c07286770d4203cc3f487650e560eb436b8b05148a1d221d6c21f0d420b9c1d687cb020a23ac4af86390ede1de437747e9843e1a84173805305c2041458680848cef039433b86d70eda1cac3aa80d9059a0b4c2da85bb15161094012873516060cf233bc08b137a03943b2876d0cee01641d681050d420b9c3f480c111d60b4c10b863915851fa639580590f970b9c41881348cef022c07284130e9214441b4843301d20eb4021835707050eb635082e7026204cc06081cd0382180c04283230e310396173808b01ca1a5c1d680f311a50eb6045872d075a1ca433b8b070d9519de2428aff0e46016458482e7122e1f4c09880df0d1d0eb6173808b020e21544de83750d9601640998199087211f454440e581ca0eb404582e7152603cc5858568875b022c072816385ce2a4c079821f10562a6414180850666014c0e6830712be04d43e58581075a14dc0b182fa81e7087c173810710aa21743e988cb069d0396173808b01ca03cc461805914a903ce083885505c20d9c1058a4c81cb022c4de80f3090a0b9c072805916122b7c09940e592b2121417380e5163e1d2c33b835701d20c944eb87e881cb0b9c549881312ca03a41b48711064a0c8c04288fb0fd2014c06e80e481e70b9c549873701e60c8c3a3832506ae02144318053039a19f45758134937b0b9c0a080dd13791fa63f48afd807604c244ec521113929562b48485102603a44188132949b2ca44fdc4d10a1213ca079c2e700b2245c3b3873706460c9404281cd01e604ca431c76710c61bb2461c5691356230a079c0e901e526f61738107028221543e980df069d245e08080dd02611cde3a8873691872c4c54d489d880e0e72417c08707b11fa6098812f064602840424141820e04c409780a107d1042e04c84b68117022c398877114aa042c3ba82e714d6112436e81410236037c06e87d30d011f6e290873f952a1dda31cc205046a18b614b82a5010905763bb8a950de905063988059027e041408082e702821a040ae86f50ef20cec3bb82850fd1057610b82e7040a1ce411a82970665050608280590d4e0b9c0a0815d0eee2a5437a8a91040e021410d823a82bb041402c82e7053e22720a0c52107221ddc54a86f5040e26f209fc2e71641042e22283750ee2041c1738a6b0dba2c9c17381070fa6042c5918680823f050405f411d843608d205bc5c30bb5022e05b872b0eaa29543b682e7023a03a40838105023e1d9431c88130916123441786d701b2293430182cd05a61f6c2da82bb004a2a2c3ce873f0c5a2c0c09f834101160572417c5090e560444417487f867a0cec04a828711f120be0ac8755067a0cec04a88f909a2297231cc7650d421d242888369086627ec2dd85b70ac213cc3b7820b053e20bc11a411d8eaa1db416a811d0eca21fc06086030e3211243ed8413084619bc46188eb0dae293423382cd05a616d42dc82bb004a2a2c3ce85ff0cba18e42b382130a1213c2475c0df11d5230e17383230d42085c39c83250dde02143bc88a10edd21fe173844900b22c821acc961122d047635087550eda0b9c22287d306ea1d2428888c30182180c38c8323064a021404389b7084610943378359023a1b5c5268467067a0cec166887f033a297415d873e823b0474475c0dd0d65230e17387d302162c8c35940b794aa02dc461847d090a1ca4083844506ea10fa461c0b7118603a408388130e51230e05b88eb0d96230c57e4aff86d225964b2842e95fb2c1c3944aef92b21c32475c0b714aa1cb446187290892016434b82e712b220a4386872f0646148447d8325053e021447587c491f7013c06f88fa922f070404248c394aa11141ba85dd136e170c38688c30d9611ac48b48c385ce2a4c1918325010a1f4c4b0811d11852a3e4d586d892cb16cc2ee496180a6073409548fb82561ebe0e08960823b037c58d40b7962202dc01e8101020a295422280e90cee04740794677831e1d9a079c67707be1214079873795f21c5a079c48500b20b9c191808501e61da42868561090a0b9c48c8965165a0a14541820b046a1ce4103868a8cef0b9c33b808510260c8c58e87168cef204c07987690ac2177a079c0590a420a7c39b87e5047e00bc34540b796222954222837700b20b9c0888a9305c2085c14080f30ad22ca424280b7025603043d78aff064a021441487c10db60d442908a8e816f121420982d5033212d423584850da202dc21840f385c20a04549844515de04ac06080dd01be1a2c3448afd08260c940428829084614240798201003623ec33b4b1194aa2c9458880c10892041c1ba8b2b166326dc52b4b2f895e20224dbc5b3136d2cb62d885d709e12c461738449020e0b8410b8a5506ea042c5928b2316212cae53586ce965329ac36c4b258892041c1ba82e7164a2c9e06080dd01be2a4c1708217075e2bf421f8325094d2c96224837516352c8e0278b21906204aa58fc71b163b170c2ee4b1b820e0b9c54982e115de0a040958053152e021258cc0970375205640a8170962f023c47c4b1588f61632589c6d91257)))) (q (q (ReplayFast.packedGroup 6 0x2be4357887905a61ab40608b0301ca1aaa093c001024e29ac473886e824f00044e08af910de030406986af16061aac072820d0d59039618387e90cfa0c9419188310fed02b637280e90f92082c312800105aa0bac16082b70d561aec33e83b901ca07e40fe8127015a105c1ac869909ba0d5c2de86b50b7e0144303823b08fa0e3a072c2b70772189423284690fa2039406080cb083e1ad43fd89c909ce1a64282820700a208ea07fc5bb05760af4552884b06ba17fc3098623009601bc07f8a328fef23a40bb80630d311fa633e847b08ea29544da86990aa2093c46d47d983fa26123c1c5c115ed022e1df886280030004398808b0e161dc43b0877f856e0b344f488790b53008437280af0b510d7e02c835f00711d7e0fd8a248b530cec19e87c9012a09b42d44737833a0352000c08b00021c1415b872b0eaa044437287c906760cf4166826d012a05ec375c0d911f1192e28b881681ab18643058a4f01a9168e4b985da80cb052c23a85a28003192c584800100c919560a5847508c1062628488668253145c47e40658e4a04443e486e500ca12145838a9b0fde03e42ef8189025213b42df82750e4614143af89510c821e0c0f3821480cb1b9407487c902221ca403282b70e4a0ee41da812680cb0adc0f3820f00ca1cb43ec87228c972c24088820d08d20cf40d281b9095e17743e486250bbe09d44fe420d85820adc16680db0419181e23285df04ea181a160c485058228021dac0cb05990b06312848515fe0ed43bf8a9b0bbe06e41b4827515be0b02303c5df0c4a2544303864d137a158419f810b0529181e23485df0c4a254432589bd12d5083631287c90dca24f44e980fd024e189c106861d03720cfc04c84b88773036c4f343b5890a0ee454d85df101213b416c4001961200041da8725056e044421584450e4601941ab81fd04060d6409386e486b3032c4ea41278c1a181c2ff862701fa01cc03789d312f216fc4a840658e4a0b3c06d80cb0a2e0d5c47e891709cd0006032844906f22c2415b800101161f24312820b0caa1f4410183590ad21cdc093867d15d519563e4820b0c4a0de415b80c101b6049c1accaff07721dfc0dc8824824f01642b487370cfa05b4345820700c600e4420839106be08ec3e381270fd10196222842b161200040458a6b0dca1f24074820b0c4a21e410180650d9e2be4187871106b219f40b680df0cc101963e486e504ae044403280cb082e295a032c6250a2e0192312c3e107be177a1acc6cf0e2219f40b68a6d0cc2013c1038677024e20141ac4125840e08e2032c06500e601bc24481a513a61774502833f0b7e0a54326895080cb03f431186270c4a17fc32a820d041e0dbc3058819110d0006584800100ca04941dac4490e522a6c0c4c4850f92177c09484ed0fed04a624287c90bbe0624276872c824b1c9422287230402145c1ab87d1116e139c47e80db0196152423289c881cb0d5c469406581ca112402c80650a422c0c3bc875c81cb044421582b7067a0b340d280db01961b9443c80fd03f6208a032c7c9067621e4105828511d9000658481110dc61ba43e4820b01ca10ac22280650dce058c28b88d303f207f410180010de2049428e86f307e6210c1488aa2824b08ec27f80430769000621586e501d21f2415b84eb09a208441ba8001136e10942de80cb0b7e254a072c4490dda0de42428a9b01ca0ee2032c6e314d61b1458486e915f21b84092812702521f2410583070dca0444215844513ae1b9c0b1851711a607e40fe8203102a1bc403286f307e62a8c40c838680cb1fa418388a30a3a08e452082b30dd6019240ac42b01d213ac1088375000210fc23188148fd30c1c3f448d38a2e234a584c08b0df21a4c37f8a6b16121b1c36f8af9061e1bdc33e816d0d22081c06f80631082200c0bb889b0382021455bc297156d2c2637c86ff160528962ff8a250c312c0e4f4833b067a0a1c146860b0c322c0c23484af13fa1772581c86f01b62b5439a81fb059522ae45586e482a7054c17d4aff890a17742da85b30b7e170416c877f085e177c25b827509da0fc6498856b0c961a141f8862081e715840794aed943227f42ed4ae78bbe17742e08a1895bf177c2ee8565132a27f24b5c96b067d2b6e4fe85bc9287104c20b80fc927b032c49e48c7861e250a0a9c19102a506263e48a9b118e177a0b6c30701ba051c17d824f048e06240b6817100ce11d400b4a898a9a24fa52ac1471552005a526c7c3006e0e6a509c27505b1168e06f85a293af037456d49bd834a2bb2499c14302e1245e26a84d312a5234e3e787828ebf12d458c84b2866b1d7c1b6418983160cd2000ca9f13a6186430581890c4a000407e48c386b62164431c3c309d11fa60a58b0e8fb7025c47c47cb8aa2005c007866082170254085478386ae13a447e84e7078611942d884d309aa1e0c32e85db04ea18ec10a46a78ab6082c27e43b995361fbc1ee836d0b7e17041dc865108d2186a33bc06315cd0b062ee85df0b7e0f8449941898bfe0b0420b82db015e108a0b1c3570dcd039627685de811703940c4877114d61b740458162831303943b88a6b0dba0b9c353876101160b540888775137a1dac2098189008601643a7851106d210bc45a8385090e03a425683f508460304509812f0c4e0d64134861c8313039404587310ee2) (q (ReplayFast.packedGroup 6 0xb0e02481fd15a5084e1b485d704250a3e2a98ab283670afc570880b0bb609d429788670ad61904342416d800a269c06980050366189441284ab0f9503f6161886c80fb11041ba407191ae0e5a002c513104a12ac4d38625000a01c4039828b077a27fa002c825000a12ac4d3862506760cf4148889511f1001641284ab051e269c00286ff13c21bda002c513070a209407e807d0baa0a3c25583390c4a1de41c0829105160adc37287c901d2082c318816d0cfa189c002818301f217742ef868b0b62156c2b0858909c61a241ab85010cc118c610586e50c62060c07c85dd0bbe1bb42d8855b0ac21624378850102c6138a318c6e5056e18940024381904a12ac4d3807d070a1de4312833f112a0e0403883bd8aca06f42ed85910b2618dc2df85c1077a198a1c0c8250956269c2ea828f10ca01f444a862501fa0ce43ed8b170b26156c37287c901d2082c1c0816d0cfa189c1a785030d11189e0e8804f01be081c3f8867687031bc441585030a020d9c373816307010e16289807d104a269c3e486e5056e12ac1c282910516082c3688005030603e42ee85df0daa16c42ad85610b121b64271850106ae1b3a1c2c07d104a269c3e4820b0da212ac19f889512c618c425588650db2225436887db162e164c2ad850310560d9c1b886cf06ae0e0207ec07d104a12ac28982b70dca1f24105838505220a2c07e818301f217742ef86bb0b62156c2b085890d7e138c28083570d6903f628986b7000b01d4310861d0c7e19e431386eb1286085400281e703de03f44618ada870b01f441289a70f92082c28986b709560cfc4b1889510ca1afc1c2863180e215940de85db0b2218c42e089ba870b1adc3ed8b170b26156c27d85030a3e0d9c1c286b480fb1754412828f134e0ce436386ad03a211e418387790dbe05b433e807c912b05ec4bf85b505b5219e15f85c311ce2b820bfc18102fe202416d460f8abe183a213c35b0a86109a375c56112d62462147c8250956269c375833b05220a2c19e81990ef20a3c173889510ce11e418788d50b860ae4301891b05e52356312882509560cf40cc87f711f220240bd8813059a1c5c060844311a9219e31288670d91225631286e110cf170c44a48658c4a158448c85930b22177c2df85c1077a025c0be88f48dd7269c3bc88ed104a0a3c17384ab06760cf414581990c4a1bac4868479064a262c33e832310ca087c582886715260b843808875018203740838661075e0e941d888530f8d219631286a30fee021440488651135262e19d828b05220cf417383390de2087c3fb88f905c205ec08388131505243617386c5121a1b644528323064a021410f887505c2040434346eb8c4a1baa476c307060a1b12147c82509560a3c4c586af0b861adc4bb88958bba1fde19e833b012a23b2147c9a70d520c1c412847909561fdc14786ab064619f444a475f83fe1d7a4dfc413137d22de06d8ad49103145c45b43c98a3e22021e3c3c70792174a4ebc62515d919de187867687e30f841f84615952618524eac2e3147d1f6e1ed87da91d30c0c47448cb8012232a380ca930e01270633e8aaa80cb0c0c03248fb801223ea31cc0130c712206222888087170e2c1b94607860e181a3f4c3050fd1227602b889c92070c0c52a482f83b2240a3fbc6a90ef21aac33e83070646209423c86b709560cfc0cc87f70182270435f821f0cd2176c4bf855b0aca140c47c8041105d27062558669123122563bc86ab0d521adc19d833d05220a2c0cc88f90fee25fc0608894934f189439b499d80a608d24c5c6b70e6d01f603e869092f30af41664973835a0d023e5c6690bba262c3e541eb81a607aa443c6e5067a1e5444388788dd7209425585610bb6177c19d833d0b6a05f4148828b0dd60b324b5c5df141a16d42e082db085a123a499c0e911691fde49987f68cd316fc2e086688f97176c2ee85650cd519a62d986688e6f0cec19e829105161cda3abc017001e1d5a35cc6e70d721f2a4b2c4770ab2174a4a9c55912b5252623c830f0ba5245e238881a91db05f447c48678606219a473c2f111b707b410a48d3877605ca456c05d07c9221e0bd85a8823f148414f858b043608da084c109023d162e290829f0b160212213ca6f084d18f60298134891b0a3c4fa421389a20da420982d50b7a12344a48a8b0576189c31e82128baf16c42eb8964891b104c16a89650b7a22d42468b0090cf226c57848638a76209a421c44310a9175e2eb84ee9063104c1d145a38b462b82412c5d50672024a411c025085119a64d3887a8c2b2a6414f823486ff0dfc1c3851106dd007e3db8119003e012a1bdc5530ba503fe48f870c815b156449d4093815a000439586b101a603fc00088ad0d61012e21484b90232024c4ce837b07f6012c30a866881ff0b343ca8809095e045407f811890330d7439a4815808608e2402c915159e20f23fdc67d0d421e8452a87fb040e0ec23fdc67d0d421e8452a884100c60ec23f4c551049e097a303c475158d0ed61ad8428858311a41f784b8841b16ec15d82bd154a049e2ff86130095039615e83b4815b000405686bd01a60b34169886f0b7619bc42580250e6a03940d4833c81cb19b40ac846f08a62022056c127000229ac2a586a900021adc57c86af041a080405686ab0d5a0394060833d165e0b32106c0010d6e) (ReplayFast.packedGroup 6 0x248646a87070182180c193871a9237152c35f49178de21a8c02e845c91ab27a415b875911a9066e078819b022924460cf84b4921b1a541a548e78e361cb43ac86a3057229ac16582cd0db207e447380c1061e1c1c47a88fd054a143a47ec2e711f21a2450b804f023923e61738217133a237a47ac2e70202258446f48e793d216a246ac8790b520b32419c14b0c6d10c618181c302e50cd62c2877a81df10c421780ef0669202e28d856f0b4d030e06189788877016428f823a87a310d4419849f0001064e22f8192806300c41e8836483d30ae42e185bc8207040c21d41e78696076418a40b1910a008440582f30bb614bc0f480b1125902be442802112522b8440585db015e079c497423384660e520f8c1f1105502b605686e291a7144c53940ad8aa202b2458c1f904021ee411f48ad81a61f4244cc0930e61215e20385ac83030bcc0c085dc8abb27bc42b43858aba0e122fcc24f0bf2098a0e1c3130385215e24b8856912b2284287488585e209cc2ed448b8826219c245865d0f22187c07b836d0865219e2098813085e03dc19a4865886210bc07c894a8c73085c31c484386ae145c3dd80cb01b60bac47e47f1807a2bf23d1c21d12211d8e0c186e48eb7076c0e380008d070da428884f28adb0f84341856c8ea3087c50446a181d21b92251c20314910ef62518a30824f07f409342eb88d2119420f83bc8083010421f869e84db05d404e8170848f26cc49f854d0de506860268207007101f6123807d0ec209b40d0877684db091c03e854b0ee21f2c3a784030a42294416286f4841b0d743c8407d8a9608343ad807d041a0cbc19683270d42247c38e88431162101401382a50d92015c0ea87a2841b09b4106807c84db247c03e83270b0a09b2162c201107909b601382c480fb01f41368acd0dfe0bac0d087f085d709b456686930672044417580d3122a20f442987ed0f3e07e4194832b0b1509b603e8750835309b419d407d8352152c03e875b90ce1dba03ec49b10ae0a0c350875b00f91a8648a85bb154a1e7a03ec88500f90836193891f10c906a62a587630bce1a8406986850a1e021c4378463122a20f41018201041a1bbc46381a88ec7126c3b18a3700fa15dc442c19501d200f4042808701a6245441e81170406083235cc6e70ab21ae243fc407105901f621f807d0871219e3aa81a090cb152c38c48438ef21b82402c6ef0e921fde1008514876b11a41da47f18e122b343b447ed856e0ae437b47eb8f2a1c222ebc49f0bad1f863d0854d0edd07ae0c5833083430cec145833d034207aa3edc2b9064e1c5a3e5c0d314b11e3649186c68ea3248c38146a78bce231a342c9230e0919b61fc84b884ff14dc13f857e8cd71054211464787be18d61ee862f94061d420dbc1b7133118b629b89e488df024444143bd9392139a123c82502da091c42d891f058b1c7436483bb107a08043704243858a090c4054247904a12ac0b6824710b6189419d833d012a068423783bd050e034c316446f82da1bcc40282870c150ef6476862e848f2094255816d04ae0c1442d80d3077a20f448a886f101e009439a83bf0cda11bc22889b3048d18b6334866b0bb90eee23c83ba8acf052c0ba88ad02e10eee2f888c6848f1b6c33e84790956034c3ae86690c5a0bec1238635003600441dd817300ce159c48146358012018c469462d8cfa050c0a3801b001218b455c462f81a612ac2f883bd0d8a1ba423c80690cd22afc317893e877b17c42aa82a70ba62aec1de462f8296159e22880d30bba29d442589d90cde26a41ae846f09a6286c33643818cfa1b7a109c67d0d1106b606d81ff05a501ce1098073104a12ac1c0816d0c4a0cec19e8095035a22542da889911f10e061098073104a12ac312833d112a21fa109c8e300e506b604a85db12fe09bc31a4073835a084c0b688250e121e3436386eb00e61bf214ac4e307861082109c16d104a1ab436085f10d0a1aa423c88c714ca1aaa0d6c7cb104a084c0d6807302da159c14a83808acf0cec31284ab04020a1c16587f7101101ce0b6851706ae0d642558072877b23b44b287e90ba601a448b41ad82da036453182cd06760cf40728a59040608042da81ad033a0a542ed826f135d0e062f886cf07021b9a14ac403088e17c419d833d050a06643f584cd08e211f42ef855b151216aa109c82502da1f2c25583bd04261dcc0728b050fce18c41ab807386760cf4525809503fa080c10085fb0c5e191c0de80730529084e412816d0db6074417386250956084c22380590fc204d4074810701821da420988130cd2159c4d442138a1213ac0b688250c620dd410988430ed10ef60b6862501b20cec19e86a705a60b340d6819d160a08042da83bd0ee51f2e0b6882509561adc36085f10d0a1aa423c88c70d56080443f833d059616d44bf46858d0a209231ac2950c6a06f23d6c01100121a623c6c16d0e12036452c86fd08060b4c100852114a21b7a375c5f10fd91a9e52d86308d0b03640b686c114b21ad420182d30402148452886aa8cef0b6416d8211041e21da320c4851241159e2b385da8c6f1bc433e89030d1114d629a82fa8c6305b43a641a98352221436b4627857e21b22ebc43f0b131eb423043bd92322a2c3c6438589ae13ba16ec0f5145621b207ec0f501fa1a9c16e4037806e0d321c0c5551291))) (q (ReplayFast.packedGroup 6 0xb3406080d90d0e075c03f41138b521b940bd833c80ff248c480868c80ef0d4c1bf40418796103a00ec01d11c600fa00ec01d007e004c00480110d661a3c34d877e803b002400880130d0e0074174801d007e073c01d803d117d007601f82b7025a004c3d6807700120044359807f089e0de401f888301a61f4400e811501da010423e8a33024d010601e804080ff004c3d681e3022601fa0f1c2db007d04b6009812c8327144c2c9412d825a1eb2068c0d113cd01de00980770f5a1c9c34f812d959a00fa092c0f10346045203fc795007d01de01f82b7059a00ec01e80c1025a1fc403f8077024a0ba40f14125807600f4060812d0332004c0048011039e0cf4347403f807e1a4c1718a92807f1a4c01f803d05c2004c00480110d1e1a4c03e8124830301f4039412585ce1a32026c04d0249024605d819280d30604048876d00d21cb435185f504261bc40f383d30e35079e174830103ce0abc18a4213830202443b680690f261cb2034c2ef00d21bc41828181022202443b680730eea17a410987730776155436c89090ba5084e0c0811100e61dd417780690de20c14048876d06061b640e884790426245c0bb43038eb21cda034c0690ef21dca034c0910eda060408880730eea17a417780690db20c9c471870680d302443b680690a760604048876d0dd609943a542ef8e360f4c177877501221db43788303066a15442ac855d0f110cd6177877501221db42f486f10c0603644a486d8860702443b686f1077609ac36c42ef8302044403942a98506160a132c2011101079626e841b0b79060635f807d0e5a248c48f89350e0d039e02c8a85118102be2e180ae8123079435f809108c606043b984ab0ef621bc44586d9048211d423d86f10f120c3c2a880e70002239c31b824f122e0992073c6f1061e0a8c073894b0e3617ac15c877501630b2c2e180b084831e6410085451225039e351855101ce17e20f2c8af0121039e35189208127014c46f409183021dcc3bd81e5012211a4213409183021dec3b980e703ca0bbc0fe820312ce1d640488a7106b2277a048ca6b0db212ac2ea8093061a07e410086f1054621840fe820303021dec04887730eb21a8c1ab84e109ba1d2c12085510f12159c38d81e90606104c35f82ff0ecd090653586d909561754049830d03021dec3b987590d460aa412f831504821c6c2e1897712f60b1c49c85308607170c4bb897b058e08344a781b508dd0bfe0e782e900b2111409a42ef83021dcc4b387bb06b6149a0f2c1810ee61dec53586d901ce12ac2ea8093061a02443ac86a301a6032c06d86bf039e05c40bb8137130e079446c82eb08420d6c4e484e503d2151438d86f111360c520f2c13704020b24378806300ce20cc177871a81cf039c35f877514d61b6404886a303ca0c3417f86f111360f8a17fc3d3062e1c6a0f2ca6b0db207941878307110907960c0877301ce1afc3ba81e505f3151446941e594d61b6404886a30de2239c48b867d02ee2a743d78689040e2ada073c77503021dec53586d900fa1cb418681e50eea01f439680d3061a17ac2e9853b14f208043788aa70ab21e240738a1e841b182c10687b0804b036c407802505a50b0602c82e9047d02460c08773066a0242109c2570d46084c18189170d7e01f439682f908610246060809111a907963b386a300fa1cb418b85eb0e361a9415c886d0e0d02460488775127e079435f807d0e5a0c5c17f41e58182084c47e4091818206043b98967127e095c25587590baa024c488896b090a1d9c0f282c1078212e423586d90a4e07f44bc8707056e024435f82130e36170c4bb8ae10c1e176a048c11902ce16542c78091143125e625588250182259c0c087730eb20b8c188871b057225dc4bc86bf0232059c4a780910f1525e608380dd01be2b72293c75912d21eec32e835d0e6a0b3a1e0c1810ee624440f282c112d603044b383f9095a286443d85da841b128c4b441e5818225ac25784230b7624540c08773018225ac2578429127a12c448884ab104a259c49f87590d7e25e436c821301be037438d868912ee07940dd8095129e164c29383c1041925e6060896b095e10a443d891112ce24fc0d784ab104a095c0c087730eb2176c2b28a190f160f044a7496b922203040c0877312ce24fc4ca896b12ca06d435f8979035e1b624bcc213163d25ae0c08773132a244425b83f915cd244606081810ee6259c49f875912f6122438d899512221b6410986bf034603ac2ee88090b7e0b3c251865c922311ac488493f81821bc4562871b127e0c4438382010fa1259650c85de927f06043b986f10ef21cb246ac6d908d621ba460c44511810be607080bb02860584071829900660be2109c0dd01be084a17fcac50e35070e17f81c306960ad418a41b385d2079a0c0c1810e0e24fc15b88d50e5a0ac42c289150d7e06cc180830b110906ce17486a303ce0d2c38d81d907c61dd42e181b292970c3451d493f91aa17cc396493586221c6a442c71b07a61bc2299c40700f614842d6853310fd060646a872d063a1dd4188871b0b860ae435185c9010e16143ac82f1110a060449a85da9243017418a491b85720bd247ec6030e35235646a84ab06721754000891a91ab1dd448d88d50e0e0c9c19d871b0f2e07e415c8a8f1242235438382850f321bc447a830f11f9) (q (ReplayFast.packedGroup 6 0x41f083db032615bc3ae85130482163c374853b05de0f7c4cc81b10da20c1c55c87c306e218d22b7c5e70ade11720c9c3e107b60a140c9875d06560a7a312c3e107b61d2438986250d6e10c414282b103261d72218c72b0e8615cc39d857502260c042b983df07c20f6c28984b31332163c2318199035614ec2a286d10dd20c5455c850300ba193c0bb80bb0861189619c81b30eba144c4cf82850dd618944cb41b3860217cc15881b28e9315d408985730e561d0c1e986e9061618be19c862f0e771d7423786250ec118be1ef83e107b6144c05b84b30b1e265c52943dd8ae61cac3a183df07ba147431745758c4a15d2396c37100fd15d61ef83dd0c5e1cac3a187610ae615d2395c3dd07b6145c1ab837c8ae7134428485728daf0ac436b457387ba0f84277454b8aa215ca000c0011132152c41286c28a97044c2a588988e4f0a9414b808487cb1a84008426d84da0f940b8471b8a4229ea130c84704c118f60ec863c8e3307641f146bf85de1afa382c2e70b4614c402c83728de3041c29140e785ca039a377c21f05c622842e446d785d2224a366c37102051af601e85e48d0b0c0c09645cb866a14e22d2c3030be60ac42a683350b4d15960e3813288b315941fbc8970f91069e08c8117034e21da0cecae112520854076899281ab13440ce80d514ba0cea15ac585134210ea0cec19d0679044e15a81130e5620943b882cd056e0ae42d24113856a1cac1fb80d90dae11642e5830f0ba611d423d87fb0225172e39588250ee21bbc100879714ca169638c83270e0910ee01e83030875116606c86d701820ad439588250ee2116438c85a50dde172c29d855311a61dba2e5c5cf0dde0c1c2e583b30ef21f822e5c7a1029609b422e45a5860e15442ac87a10b9e159a22cc2ed07a61bbc1878112887717942d385a5032e117413b850f066106560ca810c8707279417d42b5856a1a1421d82b587ee1af422c81e70e320abc15a833907c60e0a22cc94b0dae172c22c438387061dba2e5c6eb0e320ad43b78339063a0e0e3b8895707050ad62e5870505620ad437587190572252c36b80d90d990ad635282b48dd70c040d946a180a617222e5c2b11296238c36b445991c61c1215ac2e506960ad42e4442d8572036c06c80cb125a1fe417b43f78b961cac1fb86bd085a1c1421dc91f087510b61fb89230d790fde2e5872b08b21ed41c18561085a1c1405b87190de21bac39583f70d411bc651387048dd711641518a950ddd1a8639582e9046a07e43e880c101b21b5c40385cd8d4204aa216c5cb0e561ed422c842d070510ee1888718885b0c444ab871887070e0c105821f0f921c121c1c5130e560ba42e6870511ee10ec3a4835707061c6437582a308591bae3778545100910b6174823507ef014c18a438392ee0f4c58e89290dde1d8c151823500860e0c1c3842d07ee1e922e6c2e90b921a54043805305c20c4411a80e9020e1c640fc876512ee25a446188ff1025172e378882513461dc403e86bd0b961734289871b0dae090437786eb022517862f0851e8e3701f435e80d914c6238c52c81f90e0a1d24383c2e7043e10ea378c8250ee2268c03e86bd0eaa172c2e68a950dde044c37587370dad1bae33e88eb11361172089c8250ee201f435e87190c061e5c06080d90226055c36b41138eaa044c38246d991f61b4e082808482af23d419688df0d3e01e40ab46cd86162b0c16846bf8b920154293424b86b2036c4e44153855e22ea00ac015049619f40a9400980122432359c0090fe9079e00481e681cf002407346a580122a120e1c009038506ce00481b28863002421846a380121d6a2b3c0090acd1a7e00487ae8d3b002444a4037801200da2c5c0090b15047e004811e8d2b002434a41c78012071a298c0090a61149e004852688df0024237429f80120a7a34dc0090d391a5e00486cc8533002414c434d80120d321d7c009075d1a4e00487cc876300241d843a580120e922e4c0090b91029600480a48a1f0024287445d8012117214dc00905350f9e00483e68d1b002441d43e580120f921f1c00907c50f6600483d8862b002418a408580120212344c0090f09196600486d287031bdc1c086c680bf1be4363805f0e1118de244897f0969183e06689ea89d714842038a2e855313ac154453389d614ca13fc4eb04fd01a640580688bf3224403445a98f4601a20f8c1f100d110ee21d80688b471d4403445838b4601a22bfca6700d115f641a806881fb03f4034457995f601a22bac7df00d115ce39d80688adf2394034455d8f1e01a2298c95f00d10f261e480688a4f27540344523916601a228fc82b00d110f621e80688a3b1efc034451b8ffa01a2281c8a500d11406280806884f313ac13c44ff945201a227ec87d00d113ee521806889f3290403444f7946a01a2237c65900d1106e451806887971eac0344221844201a210ec21d00d10f0627b806884330864034437186e201a21ddc57500d10dde2be806886eb15e403443358ade01a210fc21f00d10c0e28e806885df147c03442238a3601a2109c4eb0afd078e275822282f7140c034412d89fa01a2093c4fb00d101fe27f8068807f13e4034403d8ae601a201dc4eb06ed00762758522802713ac1ba40118f0e01a2004c009007e1a6c44340098d2e00fc15b801d0076004c004803d0022) (ReplayFast.packedGroup 6 0xf0e06e845d06520cac0e688e8877f132c264840308990db61d383ff0996065c2544005800a2b3435441ef888e2342002c1110006001436d800103de0ce40ee81b305d20ac4046834b06160f4c36241ef80e61b2a002c1110006104c00286cb07b6079c3648957163a24a405b8ae103d225dc07b855f03de26a410a80db132506ee1ab888114a6216204bc097037612d2096c171005a05ca04bc09709690236357870d0e3a1b2415885f3129501d635a8a3b0d9d000e32084850efa1fbc2ef880901f216cc2e085bf0ab60b64217820b04ea0d9c276812d07e21414259808d0c2e01d443286ff0c2218fc1df83870092000c10a408d890a1fbc2e085df0b7e1df407c880905b209d42d9842f09da0fc4105855b06ce04b4282836d14660d5c1c340898112023425b4097812e12ca1b6c06f090a1fbc2ef858d0b6617042df842f07e20db425986510c3e186c33f83c30b2a15aa2c6c48502150d562e187ef0daa177424085db0ab625ec48c821f12ee157c4eb87a507e214041aa86ce8aaf0f6c3b3437b87c21d9a047c115011e045a132c5fd0c21048e1ad872a816700042c2812304ca02cc398830d0ba6118c23c85e904021ee44a588f1109d02ce132812302b20dec2e984630efe11e41ab85e90852080c0fe84210b6616dc20a877501661c7a1bdc30f06f50996091853b0aaa099437a41238e9e048c290877a86f70c1c37a83d30e3d05462018150838701f4398415183a2111c267412380021dfc463815102460c1c1bd858c82471dfc0a883070246174c39881b3038609b41a380e30c0d05462ab871e824700043bf88c70dea0c1c03e86c30ba614ec2a9858d02a2052c1368aaf05f6037c0cb89e5053e080450e88270a0a106c34481228eff11d458a455787a61e5c37a81f9061e231c2ab88ce8ef715343ba871f07a61e5c37a81f9061e0a9c12f85370b4d1dd62a683b307520c1c55f84630eea1bd4153867d12062ae4340477584020be41e98a6502521ddc38f870b0e9e0c943ba876d0b0f0c8c042456d88360212277c36909a20d5c41888b510d613bc285881106fa060c13a88170b0e15b210ec21d0fc5032610f8a990a61008628b835709c62b2427489cf0b6e135401080c908421834233846d0cb91dd6181821f09f1042608080dd12c20424042477381be037434043c5873a0f141cd40b18162180a3b8c29f0b5505e628889f681ab142406a40b3857205e42de80b30cb60bca3b7c1d501091db615985328ecf17240ef80088ecb0c8432c4761854e20b231dc2450c8618ec46d475f84ce097c04e874983161d223aec21f107d072e0e581df01091d6e29085a68eb3100c1ce47558812044a3a8c4090b911d2e20485aa8e9309f404246258a4218923a1c057047109b60a5826c85cb041c17281dd026601542e4473b88be129a2f6c3e103be072c2f64737849a154412f44bb893612ec4e541bf8aa2254a047c08f037d064e0c98886834f064c0d340d583260352125c193049508360c9820c8917064c245472d832625c2332c1930cc918260c9860885d7064c175472b83261e4233bc1930ced1c960c987368cd3064c334471383261d7a37fc19313f91bae0c989bc8377064c0dd46e9832626fa0b3c19302cd1b5e0c9878a8da3064c4a846cd8326250235bc193137106fe0c981be8d47064c3d846798326266a331c19312e90e860c983a08bfb064c2fe461b8326186a32ec1930cc518860c986208c3b064c30e46198326186203ac19300e9185e0c986168c9f064c32e460b8326182a323c19310ed164e0c987a88a6b0ffc267445585960b4c15c80d90d910bd648a86a88533060449d4161880a0e5a071c161005a0f5c07181510a6a005a144c05d062906be1a5831b0531067e355807d0dc5035e0c981af033e12c414486210c1619e4249845512ce115c17a80d701922b02144c5630512164a31ec40503be044a31ac40907c518be26480a7098d189620185ae8bef126c483421984321cb22fac39d07360f1400745f1893617922f6c08507ce0eec2d645e98e56210a1f2c2e907c915d62a287f68ae7148436b456f85d218f2266c4450d99054e0ec815280130b8c00444ab80f61a8a000c5f3000111262558448889f12ac227444b8956112a206c4ab081910462558410881712ac20544a78956129a252c4ab0949044e26681128997132c08944c98992044a263c4c70225133e267811283b7076c08941df83be044a0e2c1c5022507260e481128397072c0894495892a044a239c473022511c6238811283bb077408944c18982044a221c443022511062208112888f111c08944bf897e044a261c4c3022513162628112881310240894405880a044a201c403022512f625e8112893b127408944998932044a24bc4970225126e24d811287ff0ffc089447788ee044a25dc5ed022507460e8811283ab0754089447988f2044a218c4bb02250f862fb811287bf17c408943dd8bd2044a0ebc1d702250f6e2fa8112836f0cd441b40018bce17c400041938aea044c395874303260f6c35b81b70e4a15cc4cc81ab0da20c34225851d0dfe0adc06982cf04021ba4151862f08621c4a1edc4450c8d064e2ba81130ae61cac3a182ef07ba1bfc3128725036e1adc02c81930e260cec14287c911de1e5a0c9c72b0e8615d408986250e4a06dc35b80590ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x29fc37340bd80361c8c318806d80361c8c08880bd018e198403680d791f20acc46f40b1857202c2063c0bd00361c8c088806d05ce013c06386e7054e08d410d82df05ce23ec19386cf04d61c42063c79f0f3102f60fc801b0e460444036879f059501b6039874e805f1444286874d05ce1414017801b0e4606043a78327065e1c4414f83ad047d00be00d872300a6237c0c0874e80371a8417380f3107e035c00d813901d20404017806d017a00cc345818f02d102f600d8319025d01b607982e70636196411e806d0a42035c102802f003604e40748505017a07e4188831d02ba031c0c7876880db035c05e831d005e006c09c80e903f201b408dc9550e8d01b64aa818f0e9d00be00d80f305ce0c6c32c823d017a0774017801d063a054c1f084a908b6172420484ce805f0b9c079831b0cb2035c00d802f040a08f405e852100da039e12d876880db0b9c0ee813501821f041a882e4805f035c00d82e703ba04d40198139020202f401d81f9006e25541eb8660803703cc173802f14c2006a017c6a501e60c6c32c80d7001a08140178573063a11243a883e10b9222ec0f8894b00d900be06b820501e60b9c18d8659047a02f400e8447063a0c441f2815d12b220a438e401b8d4a03cc173831b0cb208f405e80d70036172401783930892102400e401b8d161a9417380bd01ae006c074811b116a0da433081ef0412063c34085eb0d35006e34580bd063a0c44340870f12b2255c073801a81e70b7c079402f805e1cca079c21b038e03cc060822500120c4406b820b03f202f40ec85f306850766188831d01ae07e40ec4225868a0b9c10d81c70d3603cc06b82e70066089411487c486872074505871c818f1584063413985ce04e212dca950dd905a618e868082a707741f087550b9104e618c856481e70b9c18c81c70255039e2e482af01ae0c640e382e70d4204ac019837b07c21d4445d825b02d20db206bc1530816082c05e80d7027203cc0738a0b0e9903ce06b80bd02a603cc205820b14161da209cc0d7017a054c079840b0416144409c89270ed104e605e80d702a61a9421782e70d4204ac06081330816082c1a4800908860c341bc80130a22249c09c86da81af02f40a980f30d4a10bc17386a1025604cc205821706920c743b587770ee61b740738311088614343a7871f07e611ac15c869b096612e406b86f482a71a9421782e70d4204ac0608349063a0c440a9871f05720b4434d8aac82a70b9c05e83490d4a002421786a1026604ac158871b002603041a1815308920c3409c86ce86870b9c18e83490d4a00242058217085e1a84099812b01e60ac42e484430ea22bac27a4153802603045988448827311ac4db842281e704e417386a5085e03cc219815307aa1d320a9c1530d420b9c1a486a500120c74217812b01e60d0c2e4842b0ea213d645d802d03e20c2c036415382720d24352800905ce102c21786a1025603cc2e48217043623ec0b480dd02a61d4400d43d58816082c43580bc86db01b40f8c3d506d904e617386a5085e03cc21986a10692002405e831d081604ac1a1823f0a0a172404383110182085c10589270e9e1dcc38f86dd06d2104c0f883a3070a13d409c866f0306158c42445278b6213c2219c059088e04ca079c0bd06921a94004831d01e610cc2e48311068614cc3bb89590e3910ce215842f0d4a0b9c2e48053089204ca217c2df08170d243528009068615ea079c31d017a102c2bd820b042e172416f80f3105d102e1a486a506860022079c50d08161214079412f838e0b9c2b786d3025d0d261a483da87cb1da43b589570e2d0d261a485f3017a0f9417385c900a6007411f43e585ce0f94158871a87cb0d240738059017a0ce41738111058208d42e4831d06220b7c282820b042e20bc217840b07ca20a44ac81590119102e3b9840a885f1da4505876a88172c1c36e43e5890a03cc58386da85c3116c25241f186d21a0c2db843282df009c36440bd85ce087c34a856b0d42149c28281f9043e0b9c41f831d017a08140f8855b02dd076640e871e82df0c4435f842f0bbe031e2ed88450b86031a05ec21f05ce20fc18e82e1020217240ec807b0a4e14140fc869507ca0c4435f858d006600bc1038733026a0fac2d9855b0b020ea41d9840b017a130c0b785c10b1e177c2a285db0b861b822efc74f126e1bd22e0c74d0ed2291436d45b3843e147a2c6c3b10b02147a217c69507ca10ba2bdc2e70ad71a8411a442f843e0c4438e86f1063a1ddc2e185db0ab6147a172c0590d7e0b9401d83d782c21722140c1db039202120bdc07d0d8205ec0c087770502268a1dec79713d207ec3ce838b850e0cea0bdc07d0d8206043bb817b050329ac36d828114ca0f4c38483270e390a060c987090de60c3c193871d0c0603040ab417b82f610bc06c86db061e0c1c37983d30e39091e22181eb8bca18bc0f584c882f705ec231847911161b6a0bdc77702f6180c38e8193064e1c220bdc5d30a761ddc03e86c10182036436d81d102ee0f5c1de84c9099e127424d8497013e021412389b10af60a04100838b104e05ea1dec0d90db603042e9877700fa1b0422384430e9a1f9c3b484ef0376080437982470b52226c1de8084885f180c4f6871d060a1bca1f8c5e503d7143c22e828303d50a360ed840502250a1e14682870c15) (q (ReplayFast.packedGroup 6 0x5f62c287b90eb505be146845c82d314b4295416185de13f20a9c55b13890536043845c828324f42ff88b710461f4209cc9d305b504d60dc866c81e303c40bf8489030904ce05881930dbd04c61ed85d2825f27cc1f1404784ea145c32583ed070e0df402384ed0f49048620e85bc823b164408e858e81e70794538405580620e7a027c413088e01ec02a804f0cf604d2058c0f3063a1bd418880b10dc1047e1f08624823b026436b411b8bde0c7c0e584ca8207082c406821e81e703cc08183270de9040e0c086e281e71b8c37082b90302067c03e86f505ce00b4215841301e61b9c0b18517084a0d6416580c101b2128c27781f90d8a18cc10f88df012608d404381cd12c20a1409a80e906821124409817d037903ce0cf802d0572104c1dc805901e60b2c0fc81fd0e0e0394268860d0b7a171c2e2865d06b60a52079c5130a121bcc46f82b30afd039e177821881af128c32740a98a4a1caa053c4990995028e10f82ef05c60c6c2e48659113d00a6290829f0b16021401487c4806f148401b4029880e00a204ec49708e2132a027c08511ae076c0b0813306ce24ca01cc66f1312186c248403780b2111c3ac402d85ce00dc01c8445005a004c3ae402d806e00e402782e710ba086c05180c1043e041c21f847d088a00b407988090599013e01b8107087e065c01a82e70fa6013c1d780a7094e1a1c193850f0e1e2b144b0404f806e041c01a802d05ce013c05488fb013a06640d8812b0182060436e8327059a0ae436440a9806e0b9c10d883e814f29ac01a40398072066404ec33d005900e601b810705ce04cc02c8053107e086c10f8039010900d601b810705ce110c41f821b043e00d41f48085086600e60cb8013120d00d602981db026500ce51184b4805b00dc0838523003600dc01c82e7020e1f4c04e868f01be1b2c01a844308d604840198723005a013c0608013087e11f443d85dd09661cc41f583f30a1e1cbc15980aa806b006c01b82e7020e1f4c04e868f0066232c10f801310a900ce173804f118200e401a83c9088a00cc08384d1009e0b9c46580a50316082c10d823f010a1414053839706ce13ca04ec03705ce2174105821f013a1114081836713f5027600d80370072037436582e710ba087c391801310aa2144221403985ce041c3e9801b00721a3c42e81410436087c2228013014500e608382e7009e04ac01c807b07d100e600d82e7020e23ec365801b020e0b9c027813101b21114095883f07d20294255809d064e1c3415c82d103f2080401c86e301ae0d82051c2e70282110c0838109017e2a840c8845f0e760c9c0aa403782720b9c01b821701260c9c38b80a3075a1852051c0a9014600dc10b850909a2046c3768351023a1da2054c037042e046c376813905ce2a6400d87290e0a1da4289812e806f028c09c801b0e520b9c05480e714c2024c01b823b0a0a18543b4812f05ce04e40738a610126028c01b86150ed208ec08f80a305ce04e40738a61069a00d40498037047608d41c880a50269039e10f80a901ce05a208fc5850039039e09c88df00f2028c0738037043e1344054835105ce047c3b48507023b151427140e7843e02a412b80a302720b9c005832f023a0d8c08f80e6823b002c0548257041102a6051813905ce1bb4054832714c2237c38b82a5023a0eb406b411d80160d9206bc3a9079e018413040a98dda028c09c82e7006e0d3405488750a1d02a63768139012602a4051803505ce02f410f80d70daa1a7c0a9813515220e4400e40d78dda04e404980a90ed2087c00d872901aa0a444b980d4815304e400d872905ce0a9c008871b029a0a9c1738235017a0b7c47d40a382720b9c05180a90ed20c0c290816f0dda035c08e8229040e2984345411d8272035c09c85d500361ca417380f3023a024c34586d5017a2bac03181a102a5035e10280d682df028c0548769060614840b4c74702bb08044aa40a982ba02a412d415d803602a437687290146141410f812f8a3e156c24640a98152087c08dc13905ce298404988df153221d431c868a81531614051801d00b2006c394813905ce02a446f80790c72046c097868b00b6068208dcaeb0ad102a62c280a3003a01643298139088e0e5c20288de814704e42ea801b0e520b9c05188df00f2014c054811b0c722a440ae411b815204e446f86ed00a601e43a382e702d21da414f823f03f2046a0b4c5450a1502a61b983ca814704e446f81690ed2016400d872905ce028c10f823d054a0be437640a3810e01641bc803b09a2141c1cd8399088e0fac05480a3047e082c0fc84f109e6158c1b586510cae198c31086eb090612da0b4c13905ce237c34e84eb0076087a0aec0f30d15054e17386d8829b047436a413980361ca40c0876a823b004c08e89ab088617da08ec7db111d0406192808481e701b40178101023a237c09c80f30e3e180c06c86dd029a13bc3b5414d85ce20fc10d810881e703cc05f413f8ef205ea08ec06d00a60404173811d095604ac09cc0c114b104760298327023a04be080813e823b030406e860302dd03ce0a6858680db01b400d872303021d3c3cf82cd0182036447a86ce818f007411d40bd852e0472036c06d0e9a031c05e874f01260b9c00e823f01e60cbc39340f38e9a2a5437340c783f203cc3308207018d03ce0fc8205018f) (ReplayFast.packedGroup 6 0x25ec2e48783010e198c30c423786321ac409483110d5e17ac359823686170c64358822900221b0418c86b10622255c35742378d52036440e412986321ac418886af00221b040948957045104a601081290147146405186b48253087c0fc82e3040202c41518237046a0bbc0218ab080230c6435885f300420b8c18882b10d661abc354846b0616002418e86c30b92170c18d80a10bba1ad4227801108fa121409480130d7607e4462843686170c6435885f30d661aa418886af061602c406c8ab4868712142e1896e863717cc3b686ee86330c643578073064e1b0a18cc0730d86008415c82cd0196036c1de87970162128c0bf86c10bce0c620bfc3ab13d20cec145860a804305fc010429f857e16f20bfc3dd07b61b0c06ac0730d61008606a86c106861ab415b81930d6205fc3618021053e0c6c35d88e30d52075c18685d30a760d8c0608171026e0d9410080b1135a0d842b386ae86cb0adc28983b912d2230c41384e509aa122a1b1c413059e19a44e887c0853f11e414f431b80421ad4220817f0d86064c35888e30d52075c26484cf08fa101458e8289862a1aba010c0d50d8205fc36181930d6215d41ab80b1061600842e9846308f22324214402181aa1b04289857501620d5c15b853b0ab215440108a710a2a26d435480af05121aba0bfc1930d620adc06a86c10a260d942f2828303960b6c07483630d7605fc21f86b506ce004c1ab837d06ea0fac18d84ca86c7064c3588365062e1abc1e980b10616179414181cb07c610ac1b18471013a18bc1b4c40508990d9615b83b903261ac406a86c108fa125c24d86bb06ca02c4185836286cb144c2a28201152a15d427284d510cd0d8e14f836188f22a9c2e9855913690d0e1a186b101aa1b042898241016201cc361850f065a0c9c39286af0d52180c1878479037a0174426434381aa1b0428985570d660c2c35480b101b215141008a7881ab029436180730d6203544a280b106860c041e986ae86870f7c05286c300e61ac406a89450162174c29d82010686100c44086b486870f7c06a85d3014a1b0c03986b1128a02c4100853b104e0f7c06a85d30aa6029436180730d6225140588201157e26d429d830305620dec20d85ed0996065c440845f010a0cdc35a8a8107061d0a06ac4790d52036418d854d08c6029436180730d620f7c1588625109e1ad2052c3df0686029418d8839097a272a052c3df014a14ec2a985550a9a02c44da849715c61af2052c3df014a100c35a80d50d5a299405886a7053f238c35440a587be0d0c2d7829f093a0294265434387be0d0c1aac54d0ae214e44e5827d093a0d16042829f0e950d0e1ef834506aa17942ce85770b2e166c26581bd06861aa447186ac86ab0f7c23e849b092e127435d89b50aa6104c1a4803d0b3a18941d186b486930ffc3b8434588c611e4354831b097622e435d431b88e20c6a1a1c62501aa1ad218cc5550a1e0ab406a887f0d69035618c831d0d62057405885550a1e021c156834301aa1aa21a1c30f00ba099c0fc895486830da40c4431986f20c641b985a2863711dc4da4319807a287c0e2854d0aa626d217ec22309f90bce2a68553053109be2ca826f0b1d044e2018112848f126c12342ab85560c2c2aa875e85130bf40eb847302960a240b942e5818202fa16fc019001e005c1a742d180fa1aea0f1c7e503c50a7623b84791035044e1408112852b154429c827d049e0cc2146c69b01610a161b489dd1061098615580b0808f0ba438c804684b71be439480030e61090e454825104f6049a11fc30b016103c6268835706b61ba2002c00506160f4c05840478eca0d2a002c23f0d8e001436e80470d520afc1e980d101620a8c54681f902661b3c1f182d9010e082c33b82ef0e85011e2f582e907a602c4151871906950016023823f0d8e001436a85d5057e16141768b1d12ae02dc23e855b01e21aa416c820b0a0204cc36740f187b60ba40ee84430992044c23b88f3081e0a7421e4047847e1b1c00285c3057e011c4ab89290f922c744bd8977016e0f4c240855f0f7a0bdc0f6863a808f001436a85c3057e246407882d9163a02dc105855b0a021b3c1ab8046847f0f4c058830b063a155c36e85130b92021c1aa423b923a009a114c31d00361b0c188891f0e3d089606689ec843306042774209890227e20ffca9f07ea114c25b41f1834a06e430c41e588ca10820ecc421082e105439541c589ee00f4181843b0cb2169a0dec1c50edd06c651e80488343144c0c2419f8d86000c35d40998ac20dac30f819f0ffe164404c83ef0d99067e29f854713c627e432740b58b860adc49482f3048617744bd82cb016a115c0ff865a830b080427441638b86160a099c167025f034c56540a983fa02a2063c47f10cd012e0d5846b01a60adc48280f101a207f43db8967018a012c25c86b70f3a137c1fc84590c1502c609986e3018e1bcc2f980b10dbe1ee40cf40c781621b7c09782b702661b8c2c2851305960b340fc820303fa032c069860d0bfe1aac05786570c260ba437081e707b6000c37682d9030a082c373816307e60dfc56c8043018e0dba097c6f502661b8c2f580b10dbe0adc16680d901a61b14355830d05d204ba0cfc8e312461b144a586aa830b04cc37180c101b2034c36282ff0d5505fe220849b0c7a0f8a078c1a301e1))) (q (ReplayFast.packedGroup 6 0x76177805901ce13343494005800a00743638081000a007436381810519020618886ca809b031c395401d8102007453281810dba0134058c00105fe0712026ca270102001453282b7077200740c086dd07ae1b6c0d485e1010201f4354800514ca0adc1dc80b10d9e016400e82ef03021b741eb86db03521b54153816f029a07c440d84ff003a00141e78367140622d423e80e90bca0f0422e82a5047201340fc86870d2e0b9416741f1856e0b6c28983b7078e0c142e98463079a24f41cc8367140610641068a1303770a2c50389fe82df0014223816f08fa125c501881b06ce0f12058c005003a060436e83d70db606a436a8513054e01f4354837910a60d5c065885903e2118c1ee85d3037614ec18281fd0b52273c40d8281016106a600e81810dba01f400286a9067206a4367835706b207c41ee841d048d07c61ab851300fa05341f985e905860e1a0d4c2ef00b211141b883d1078a206a040c0810d9504161a883c88103001418a86e501d21e5406080d3105e1aa2002c6c9003a0ae400286cb00fa060435486dd07a60ee43cb80e503f207f4003863f01021b1c16c81a90429020610f82e711be024c1528234800b1b2415c80050db6098c17a402f8b8a1c8200ec01d0d96064c017403984da1892017c0e5004a00dc2ff802e806f0aec516402f803a1b2c03e86a90d8e03940178037005a10ac01d805905ce188c19e8199034a07c407d8269102612bc258886f10b203041a8812b020a021427586db0a1a0a2c50a4037803a1b2c01780250d8e00dc00086db07561b3c1f98511003a1b2c03e86a9005a24ac0408a1108320e141a98265009100de363801d0d9601f4354802d0d9e1444017801d0d96060436e807d082624ac1d18285116a121c2dc84d915a20b32017c01d0d960604363807d0d520b9c016842b007600bc2238059006e1b6c17c80390502060e534804f809e021201cc323017a07e422a402f803a1b2c03e86a90d8e00b420986dd07ba1b3c495802f07460a1445a818309b2135c5688038851b0c9c36e40b18bf61844228809d0e560fac2078353070e021c024401d803a1b6c2f9843d003a1b6c36482630d520f8417185f305722a340fc820101620a321f0c01d0db6098c3c686a884c70ac436485f300360ba41e982ff06de08fc149834b11e61d241f08263040e223200ec01d000a1b2200ec4490bd61b7428483db1416082c2c2833906221b1c001809906f20d5c4aa850b07e600740fc8545070e0a8c40a4449800a1b2421ec3110d8e079c492443b85060a0221bc4cf099612542264433819a24743ca871f06221c2a217c0130835108619c82b70fda233402f441d88e20a7216dc0f905b5015602a80aa881701f435a41e383c608f21fac4131549025628484d106760cf452e8095148d0aae00c82aa849b093429c4139857e04e21f7c6f900fa1ab21f6c35d01e10fa64b484e90f76139c2a182eb09aa0762155c017001e01f434c429589a20a12058c2ab0161095e14a80b08487095c121402984ae00a205ec0bd016106fe0df80b087870f0c05843e58ec202c21f1c73701610f863af80b087af152c058415782ae02c200ac01501610f5639380b0835f06bc05840e384ae038a026c04d01610f3e28180b08797157405843af8c7202c21d6c79b01610ea655b80b087431a9c058439b955202c21cbc8c701610e4e55c80b08723095c316438f8fd202c2032c06501610e2633e80b087071d04058437f938202c21bec54f01610dbe4a280b086db1ce405843658e7a02c21b1c8a701610a6e14d80b086c3226c058431d908202c218dc7f301610c663ee80b080bb0174058405b80b602c2124c2490161096612c80b0855b0ab40584297852e02c2127c24f0161093612680b0861f1544058406380c602c2185c30f01610a8e15180b080d7095c035425384ae094a128c25704a10c2630080b084c7098c058406780ce02c2030c06101610c162ac80b084bf097c058426784ce02c217fc55501610a9e18280b0840f081c0584205840a02c2152c2a5016109b615380b082f70c2405840b588ea09b203bc0b50d8205ec397801b0e1201dc47186da816b02d40bd872f00ee1b6c06683110fd509d61ae872a84270a0c10940b580ee1b6c38e80b5048b0afc44740b58e120c2c00d86c100ee08ec36d4077861601dc36080d30fd60c4405a407780ee0ba418540b58c061c7203bc077018205ec397801b0fd501de0bd872f039e0c3403b83db08f2252c0b881910cb101de0bd872f061a0a4c3bb81cf02b201dc00d87090b9a02d402983150e3901de0bd872f00361c2418682930eee000c3b482ff0e9a0adc0e7811102b2173437287c90f06010c02983150e3a170c05b897b163a09d43de82f703da14bc1f682450c86191430f807707410c2e0bd872e852717ac023425d84ea1f2211bc25d0161082601686f8833f16fc4e14129882a250c314865c813313442b08a0f0f0208241b580990cae187c326872d0b1e16441fc82928147004435685c3004217540cf80a30d82144c48c8b1d12ee25ec2ed878308fa156c2af893102c21ad42278357129a10d2051c0110d5a170c01085d5033e22ac58e847d0042113c00886ad0b8617540cf89290bb603a42ad838f087e0e243d9401180420c6435880110d820c4435781290616028c11b86c312ee) (q (ReplayFast.packedGroup 6 0x234100883d004101c610088ac808f011c04e800500e20c0407a823b004103d6023801b013a00140388301014b03643f682cc80e30ac41ef854d0ba602940108463013a01c400240a583ba238204ec3df08f20c3455f406186b60d7433c404780c2011c1ff83df008a0ac42d785ab05520c0a030c3df0562011c0308021013a0c0418681ef103d02761ef82b10c4a1d5c2e98463053a033c42740618036252c0e1895a808f0bfc023806114ca0a3a030c553001e006400b834f0af1011e57282fe808b07fc02280470a760bfc0308497013a29ca030c061008a18d408d409d8aa6145c284846f0ead01860ff8061014a11c414e846300e3033c4374061808e17441498044808f03d4022806103ba07fc1ef809d00e211dc00d804712b6299411f407187be011408d849d07ce178c2d54061808a0f7c07a80610396044c08d8071093a0f9c08f4113814a03d41ef804500c2072c04e81ff053a247418b802681eb18d402240718236133c24d844c80c30a84485404587be0114030807108ee0ffc29a811903a205740c6868d0936156c01e8281010a16bc01d889d0a0a07dc26885d501ea13bc39440f582f20b42038c0f500c201140ff83df12760064007801705560d341a7811308fa126c24e87c700e21d5c41881d880e3100c0ae807083b3018415a415d8aee09dc2d5411382320f7c35e81ff01ea003c00c8017069e24ec15580450bca10d42bb81d9022608d43ab4119808a0f7c0f540f5808a0f7c07a406185fe0804431806081eb125c23881ea80c3154c0ff83df0d7a125c00c800f002e0d3c2fc404583fe1614022849700c2154c17f87530032003c00b82ab069e111c3ab815d0bf101861ef8045097e126c03080a5089a034c169820107c9018615a804507be10c42e98061054e0c1c3eb800480c3011425f84c1092e127424d81ff01ea1f1c0f887170aee0ae416580850402018414d88ba81eb0f7c02284470862174c23e88310e220ae41658201061609ac002404583fe0f7c35e804507fe102420184c30a1e03d422185290bca156c2bb8085032211841a087c681eb0f7c07a855b0bc903d61ef804509861af4201801307fe07fc07a893b0e4613440bc85d70e5103d61ef86bd008a100c00984c307fe07fc15585d7008a0f7c26184c5077d01161ef81ff045601ec1208219099606640ed81bd000a02941ef86bd0a12134404380cf048e0c9c1f78115023203d40f887290ab61104278872305ae011433b4247800a029448e870c848308ac1ef86bd03fe01f401084470886076c29484cb03b208d62888294845707fc11a807d0042110c115823788c611c414e88b903b108ae1ef822a846b0f7c0ff821904570fc4265421988e211dc49d41ff87be0d520fbc40b0e4507c60f88497093a0f7c2f881f70f8e154c1a441f787be12742a6853904fa0d120f8c3df0bc9076623884770f8d07461ef855308ee16ac29a82770d19061622e82ad06c905b61ea8207046d054610383a882771be40b6870881930afc24786710c56186c09d852f05ed02363eb8035030207440a881850e46023439784d1044616c401a801d0e52096c242821f0f4e049a046c03503020614391820114ca023200ec44500b2148427d8371003a0f442fa408d83021be4397820905ce0164215808d00760322046c111011a14242bc408d882606040f4808d09ce0d44191832509d602120a8c00503021cbc088847902a21c8c1ab851704020d644aa87bb09ce036c26a85ff0c26299456c86f906ce15e20c2c3570a2e08040c287bb09ce15042a480db049616c426a8af503b107460008076836b074400241a7810e0c520bdc2a3047e0d2a092c17b0009045e0cd816f034e010e51e8592806b00d415b80430599034609282b7059e0344099816703fa05bc08486470b26045a084c1b5147a220a021c8f10212010c39887b503e106e61c4800481e3111400e4043806a010c0c9873081670adc1dc851306b20fa40fe84a30c1a02cc410816f13d2182a059c53d0a861b440ec40498a260d5c2f4887306b207f425185ff0c2601240dc81ff0e5a2082021c0f1000a02cc03b851304321d3c1ab857510e6010c0fb421981e2001401a82b7016601dc1dc851306f201640fb82010e7e15140c282cf12d213941a8835b019613541e4804d0ed507de0e782e9006a1f242e6820b06361dca078c035056e02cc03b83b90a2603642358b070f6e29dc3e884230ed60d440fe80f1079107c601a81e70e3e0f4c151894b0387238c00240b3816629ac0024109832600d60f8803503861b0a01ac70b00361cc401a8a6b000a02cc03b81090e3e180c3cb817f0196128a084c0350e1629ac00280b300ee144c120830b05ce0e24192832307b21dcc1ea810906c21a042e7839283e308a438541ef923a001201ac70b045607c4361801b05ce00d439882350e3e180c3cb80c103f20364002871501660c2c0e8817700ee07bc03185130e9e086410f8a6115320ccc0fb868083e307c441e423584561c2c19183110e6201f436182e7006a0a0411a88530e9e060e2238059030508d606080d9000a1c541bf422b93da036400282f9016601da0f8c2010e1607c4002830b0aae070a0f8c43310b61cc20e2c0d912cd06a60eb800482df09741fb414d88b21b5c2ca40e78a42215a063c3e304560eb2040c2e714bd) (ReplayFast.packedGroup 6 0x5740ab85d283ab118c23581d382ba174a0e8c22310ad073e2e182f712fa17720e6c03d0d09070e17d845f0996027c1b1816d0d2d0706222803a837b0e4412981f30e85001602e8004837711f4074851a835b22240d2c18702be0f4c3864147828e1a3a0b9c15702e506860a3839a82a30b4c16580db05761caa0a1ca21095a09ba028c6470dc900564768143028e052c1ea80150d1e01440a84185840a081c347415180c605440428185080a02aa033c06704cd0636109803482e700e449d40dd81be037434741598236021208bc303007d0336066811682ab05640aa40e182b20382002c173000905d60ba800482e305c40024187861600120c2c1d5000905fe23c800482f30704002405d80ba00120b5c16b0009018e031800481bf037c002417783a600120b4c1cd000905960e7800482bf0c1c002415d861a001206ec0dd0009019e033800482af11ec002414b829600120a4c1650009050e0a18004828f051c00241458baa0cda0a0c5d50b0100d62f28034827b0dd401a4135865600d2096c3210069047e18f803482370cb401a4119865e00d2089c49f006904461bb8034821b0c5c01a41078aee00d207dc571006900f601e803481ef178c01a40f58bde00d2073c5eb0069013e140804e818f16dc37440b9840a031a05ac51910e502ce20a81e4816315140d0409d8566039a04ac3030439024e2a685ca80df09c446d4041813e0102032c01300ed0126139892e806f06f40024033892e00d2012c3dd0069008e011820100460444019893d094600943248077012a02c2019c02314d600140888463074201dc012c0e50219008e0128111004629ac19c8797006621e40324033835a039416582bb0bfe00dc333806f034a21a40ad84b70bd20fea012c111004601f40088049004a118c25a887103320304173802d102603a4049812a804b29ac0028025022201f40088797074201dc289899512d217a4173802d102603a4193871100b2027406080db01960bac019409d92ce01e616787bb1032193a024c02313d2009403e8111002229ac002802d10260c9c024846310be030407a404981d20b54088807d0092180c0838ad0809304445358005074201dc03e801105ce0c9c04e81f9040601243888059017a1a7c47d812b01ba1c3a012c9e901ca06b403e801105aa00dc0fd85ff0c46009201bc2cb0e6a0e2a012c0fb102600b2011c07908fa29ac00281110046009403b800113960c9c51c8397035a1e6419e833b0e6a06941434025804600dc01284b10679009649e81350972069419d828b0c160094579403780fa00442328469095e12b4289802d0826121c19f828b05222884106853d057a05a42c74023822201e45358339006e008c03b877900ca04442ea82b70ec629ac28980b3077202d405c81351042107c27087d081730adc30586190c3a1e7431581410cea105c0658465092604f407b80b8816b09740dd4065800a0c2c37b83ef07020f0c348806508ba06fc02d4023822201e423e8a6b016a008c3e440b58002001419c86f707de0c1c08982d3018202d414785d30bca15c44014113800a1bdc183820105fe0e041e1845d00b61a42011c11108fa000435e821110f21d8c23e879503f200040888a6b000a032c38982ff030a008a088c181006901e623e879701ca01e4086c4a302fd041e03e80110c0603043cb82ed14d600140fd80f58616055a03cc181006a01dc3cb81f9004a03941768a6b000a00041de802386160bfc1d085e50aee15c4011825515d2097a02dc07907aa016c103826681c70ca401a40a7864e00d204ec2e7040a085c47c8a9907a90236127853880e3126c01a406b82ee0012023c5f305fe0c54022c40714f900e623a80048027004c01c8471008a00143eb836e808b0114035803907be11c4009836f074e0c340eb85d300e2100c265845f008e05c40b980e306f623ca038c3df007211c400981d700d60dbc1d38045086e1024023845f029605140a485c9077e0cdc086842f087d01ae00981dd00d60c34174807080d701ac0024071802600e423883df0ba60d2c1f385a1014d01ae1ef803908e2004c1b7820103ce1e5c0134047861a05cc096806a8027004c02280350b0a060437c8047011a03d40e140478026011401a81810df20084023872907ea1c8c08f807105fd011e02280350072060424a80470caa03fa009c013008a00d408d82ff023e0272039c181025e1c8a009c04507be00e423885850042004c04683968027008400980450b0a0014039811f011a0bfa039c03500e61ca45228722802700e424a80130042041c2218438802701140238113007211c424a846107be13242638435037a057c2018013077608842e9859f024d011e088803908e2125423083df023213240c3804682330114089c441006a02760c087cb0e45011e264862f03c100e60228035008e0bcc0238045006a0f7c089829907fe00e42c28303013a0c62089c045008e0f7c01c83350b0a02741e54039808a011c2c2809d023215341ef80390225047e1ef8039023701142c2809c8233044c2018045006a011c1ef82990aa6148413c4113808e011401a81190532154c0894119808a00d42a6811383021c8c022835707be161404e80f5000a036408985d308c610a2089c0d906ae0a9c471870d123a00843e0820881eb0f7c23c8396813b)))) (q (q (ReplayFast.packedGroup 6 0x9423580d9084610a400c87d0804b22f400384d10d620adc1dc80530e46009438680e510f207f4306802b082600bc2de86d10b8e048c42c402b8a260adc1dc80e510f207f43068657094619cc268878106d606241c280490da204e404b849308ae171c48d4025830e06e4015868f00c6081c1af831d127605cc012402b830e068401540078d620adc1dc80530e46001c2358b0701b210a40828728800f1ac4019870d0a260adc1dc80e510f207f425180070c7e1f2410a806f02de0bc42e3872c80b70d6c4ed40538a260d5c2f48359016602d40fe84a30bf61cb430881b08067061c0dc80dd00560c3c019401d803a1ca2027c035032e095a01fc0fb006a04642524033827a0232015c173013a00aa012c14b02e900660fe83ec801b0064006801300ee009417c823e804b269401f8016801b00340098080801b00641748021134a08fc0128071021a04b400b811f068e00cc2e984cb061e027c006823b000a25b40354033821a0ba4010823b02fd00964d2823f05d20084171810d025a005c1a3810f004a009c0708033009e0ba44d2823f021a005c1a3802501c20b8c096810f08e2055411b830f00b602fc05c83b08067005c096810d134a08fc01980f702aa014c2e98305061e06fc31387c680a708fc2e780bf00b608dc12683b0804b05fc012804f8c5e0da4265404194ca017a012c05d000a02440354019803201ec009813e803301ec03e80210032009406c8603014e009a012c02d05ce061c0da817f02320564027805300ba00141d7806b0176030406f8a590cc10066009807700f601f4010802508860064392817e804b01ec009807700fa008409a81930082111c3928025030e06d40bf85d3099200cc0df40418026009437e8853148a03040c381b502fe01ac2e98041037e00cc265413583261c0a08bc20f0e5501b61b9806d02290446140802d05ce060a056c51300ed020617c807680f7004c03b82f900f61ac4040823b014e238c1f74081804a034c00980770a26061c0bf85d30a7602b4187812f14f200cc230818d0e4607e401a814b03220bbc088855b07aa02143a18103066101ee04080d9022e1be41048413084a0d5c391844700b2013c0e48a68809f0b9c0ac807b009d045e4718081802600940c3817f036a174c056830f006611840c680350992132c0a581910222111c020833100d6087c0404115843e073201ec03d079500660128071003210ec26440e392262a32052c3570a2e2b2c12584e2805704d4071802b00d502760b48179013902860bb8016813b038c04240578072015a033c30500cd015e04981770629003e23882a30626072c18a89470386101402b800e810f11c419c83130396024c21b831503360fac043814c801b003412a816c812b117c00280168127052c047c005062901fe130837d04be099c124816b02920174031808511ba0ec203ac17f03a501a6047897f0229015602481ce808b06bc0bb85c8807f077c4f84031855e005a015c05d010900660388034802f04b408f8084801f0964055400b8be6002401e812d07ce047c04281d1006a002c0898373022d002e2f98009007a04b41f3811f010a002c2d282df022d002e2a984010b550026005800902ba0c0437780a48017003c015800900160dc411180130b0a0ce4052805f0006058c38b400f80320bfc00b800900160dc4007801305d2112c15883b30be6088c018814f083602142038057068e0152018c2b1062a0bec03d81bd013900ae17180168033005c004800f0be6088c0228075062a0b8c05240178012088c2f98017008a0c5415885a706960eec0c585c90289005e00580090be60ac41a5818b044600642d6838d012a005a00cc3bb078222840424017880e16843ea80848017002c1748009044600fc1dd800b038e17cc55e400b8012088c01f83bb00fe17cc158800b045a089c3ea858a8017004c0048223001e0e9c01f80170b320064225857905620eec2ad845106f216141cc8a870062002c0ca843f08fa12840428087015606642ec84b702b616fc33240178012088c00785f30026011403a85d303b6118c1f58315002e12e200cc39500560e7200bc1ab01461aba007c009044617cc00c800f00d215f400b40698032002411185f301420f043a282df0a9a024c0228069062a090c13040a18032003c00482230be613e400bc1d9002d006600485f3044606dc00c84f90141006611181f50782024c3a28018836f0024111803f001217cc19a80a183b20062007c0090be6088c050800f09f20792007c2230be606dc20383fd001e0cd42a68093062a169c13d825104c106de11185f3036e075c00741e5801e07661fe81d78aa6076a050c00907620d3c1a683a501420bf41dd857909d603c40428195152d028600987c7000615e44ad400983b2002203ac15d0072174a004c07500120c040ae8603004d00262f981d700ea079418180130b0a0e9c004818b03ce11ac050807b050610343d940a18672071c04286b5014222c448241e782ee15b20f2c01305c60ba437e86b5009600e43e8820106dd002600487950df901d62f982b101b2034c0ae807483c30ba40b2834a83af16940eb41db8606197a0ebc5f3002607643ab855303aa222c0eb41d9802617cc0ec885102ba0c0c15885e903f2080417f831904ce027c20641d9802617cc2a9885103af) (q (ReplayFast.packedGroup 6 0x8406780070a2600bc014823b047e0f6c098804106221ae404386fc808b00a401781dd00170ba4005400d85460032017c02f00ca03643ca8022802f07f400b80068047001c0c080290df2082417388530e4601640888297043602f411e81f905de008c167402f800e060406a80cf00ca1614289891d0e1a0104097807314f229c410181fd06b6033437c8323005e087c02384670089011e49e885f0cd61cac394852502821402022c35b000e030c00b402f800e035401780648083150c29e81670b760aec15e89d91096119c13a402f800e2454011c5b51231007e014800709a215843c0811c803b03ac00bc19f0e55004e009874c80170f6c0bd400980d605c40318146800301dc00381810052002c00488510002007400387cb01a90006428835700ee00a4025853b0002006c0174001841200040c3890f10b100260058029000e06043dc80770012005c023801f003b049401782e30002011200bc0290f7201dc003872301aa0bfc00080d3003e05f4169818700390026003801705d2006c37e80230011005e00380290e461be410482ff0002016429082e7090a05f42bf823d0ab6142410585270bb1002e014800703021ee403b800b10a217a40fc804b0a76010400b812504ce1f2c014805d000e028c144404b8a2e00f200bc8510052010400080168083001c2f481f910a20adc0148001034a174c12f846302e6093c42780af0e19002e003802903021ee400582b700822454023c029000e1ad429080a3008e1aba020c007056e00a439180d5035a0bfc000804b107a05f400ec5d302e607e429b825e8017001c00181810082002c00e4041856e001c1dc8003005206043dc84d1008201342e1824515c202dc163892912f6083c02a404d85d20b5401487b9009a008e02c8022809b06cc38840418a121344003818100521c8c39482ff00020164290844502fa156c0c484f106ce082c5268238807f0d6400385c3005210b41da87bb04061caa01dc2dd06ce03f2014c2f9005100d62e1829e803f033c0d5846b003d00c658e81bb125100a60328a6b0052001c0c08201006229940178201107a0042018c007107a0352014c077002600a403b80070012001c0c0830314ca1be4104821f05ce18143808aee805301dc014801b08421e62017c15d00bd00a60038181000e004c00084d10402209c29d85490a821f3c4aa83510e46148402c802907d600bc104841312ba07a4231870d02be174a017c0070a12016c26882b70fa2032c46c841f0b7a12cc3c181171659003617782c0800f001c535800c802f049415181e0800f001c018800d00da005c00580ad045200bc231803902ae00d4356895b01a624f44828525076a259c06b4035845200bc0ab8039001601dc024800b00ee039c4da82b7077204f4029812d006a1ad40b082e0805f039c0058077024a174c29d8305061e00ec356895b01a604bc084810d14f20ed437e86f70fda080c0fe803f0e06104c077885f005e050a01dc00b00ee012407381250ba60c3c182853b001601dc19c89b502de00f435a803f0d76104c01d847d012a21940cc808907f228cc085809a807705bc01a855b023a03e43724017801a01b40038031024a08a402685850a12134407382a30082005c356805b01a620f41da896703f207f403386b70a16138c37e80c706a2276423181d5061e06fc01d818c802f049402685850a12039c1518041009e118c2e7806f08fa12cc25a83eb0332005c02e80ab045e099a037c4d101ce049401a827f002e01741c1404f81ce142409284d1009a16142e9853b060a0c3c28584e3031a0d440248125054601044da86b50077025408981770076112c2088232809b0a8c073812500ee0bfc1b7811f021a0134184805d002d013609282a3009a010201fc1130b1200fa026c07f01f608c2018c031000e002c040404181420d2a018c031000e0104112801114ca1ab2020c201107a2a540ae833900220102018ca95001a001c026807700622144532804e80db00c4003404d809a001c02c82e900360ac407a85210e36078c0fc810710c6169a026ca9500ed00c6073815d00620782011c521004500a61cf81c10731008e40081e2800f00a40118007058a1ac2014c0070046080400680290e5e02b42a289370e46016454a80b112d21394177835106b60d7426a83c90e52013437c82e7043e08f40a98126809b1f44065804c8053001c011820114ca1be4104842b00521c8c1b98955022900a6173805900da00ec0038119023600a2036c1190a61013e37e806d085600b200ec01d0e45001e00380238046003201fc1130a3500f61ab80b313b611a40524007801a001c03b898f05fe00f401f86b1009e1be403780a7047501be3588187014e174c386846301a605cc15c8a8d00b6259c1da80c50151013e0068007009d00fe03b898f009e1be4104842b160e0bfc0c385d302e600e401f404f80ee0b5453582ff131e061c2e9817301f6013a003c00d00de001a038c46b160e183c3db8905018a274c1ae81fd130501be02486f9014e03fa024c0d30a260342003c00d0d62001c37c8209082600643918025014e0124386405b86ba080c3e740498a26134415c85bd0b8e00bc019c3b901ca0b2c0fe84a30e561cb4234805a805705a40bc8084804b0b9c10f8a61030a1c1a00cc85301b6014a003c513000e) (ReplayFast.packedGroup 5 0x63c39180e900b2002c38683430049002e173836d06460374015812a8013000c008801b0007001c00285130b0a0604014800901aa04ec00182b707721ca4029872301320164177844506e203c452683d100620f140318299063a1c32004c007000a144c01480090b8625dc4bd87830016003c0fc81fd0f2a1ab44ab819f0bba003456b803e801f002440e800b800a144c00387830b86032c06d800b12d2236403083e8801300a40c38009001e07e43ca86f705460e3c033895b0072052c3568165011d003e002851312ce0ed44b4807880130024005c2c90196001c00285130f06128c019872d09a616fc09089ce8013036c0658005000e144c3c1896907d20d6c0a840058052003c00580070302061c0bf806500261be40028021036a00b4004802308261c3406080cb01b607a42e182b912ee05c426984d5125a04dc17b40058016001c0c080130df200a4007818702fe019400b801f0e1a0c8c0138073002a0014080402782ce16ec42584e11079007e003818101a6144c0078669057225dc4c683b9151a059c03481fd14e226144e84017800e060400580d300261be40328513001e066401b888304d20c8c38682b9131a0ee40b381330085004e003818100160194007817f0052005c009802100121c34494801f000e01940cf8981163a25dc2e18513001e00a401389db06b604a437d842d1351009e0038065033e2c7415b8513001e00a4229860906b6022c0578a708013061c0dc80dd0011007e29e8543000e00a42e1892912ee2c744c081290df600d421684db0fa1004e28982b70772034c0b38a71003e0d6c0094017800e144c00582b70772003c0cc81b5006e03541348a8d02ce220c0fe8a3d00a1002e032800f005204942ab800f035200a4005800f0052008400b892302fe06a40928131012606fa00fc00f000e034c07182b70cd203ca00bc0070a26003c0c0801f0b8625dc1ed80750a7624640cf85dd004e276c1ad835d002e034c07189d9131a1f6403440178b862b840ce81ed002d009e00784530c120d6c0698a70803f248c37b4017963a005c22b89c6802f189c4e68929163a02dc07680c8801f0194007804a802719ac06280171209003e0328013008a00840178029047e118c017801f0aae00a40178131061e0c141ed895b001e08ea00fc513019e001c0178463026214ec0c0819b003e009c177803a804f033c003846d08ce00bc0cf861b0ce2264458e8ae7034e009a009c0450042033c020804d109e004a026c0410097011401080cf0a260314214866b084e0d7400b887080830114010846300821f2c0094041808a0084067804114ae16ec0994041808a))) (q (ReplayFast.packedGroup 3 0x1c002851312f625dc3c1818100521b5c4b186a28017001428980070f06002400181810052034c01383b50212038c53881fd04061374188800d1432002c4bb811c801b001c00283b50f06000c0d1801c8017001401480070a2600f43888783001206044b28a19090a04742c8871714ba1472004c003000e00142c28009009204ea004c003000a034c02480710052000c00280490546001c28980d3076a1e0c013810901c629c40fc84dd00121bdc2e1897712f60b1c1064009847e019c1c7805712b5000e0018005000e11ac06c887b0c6e0ed40e280831432176a001c00305aa001c00281810052002406a82090032) (q (ReplayFast.packedGroup 1 0x144c00180290012002c0c080d3076a1e0c2c280270212038c0398a71001e07f410184dd0e1a00341918a1912ca163c08e81030b2212b452e8046801f) (ReplayFast.packedGroup 0 0x140008007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2272159 : (runProg 6 (evenMask 217) (s2272159,get4 s2272159 0) p2272159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h42 h44 h50 h58 h59 h60 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u126 := (R (R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122) u124 124)
  have u62 := (R u126 Z3158 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2272159 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u50 (R u26 Z882 26) 50),Z2053,Z3320⟩,⟨(R u71 Z331 71),(R u95 (R u71 Z1172 71) 95),Z2385,Z3823⟩,⟨Z522,(R u126 Z1530 126),(R Z2645 u123 123),Z4040⟩,⟨(R u7 Z720 7),(R Z1841 u164 164),Z2856,(R u7 Z720 7)⟩⟩,⟨⟨(R u1 Z43 1),Z961,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3390⟩,⟨(R u71 Z365 71),Z1217,Z2421,Z3926⟩,⟨Z585,(R u95 Z1589 95),(R u84 Z2692 84),Z4066⟩,⟨Z764,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2901,Z764⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1023,Z2254,Z3506⟩,⟨Z440,(R u57 Z1250 57),Z2468,Z3956⟩,⟨Z626,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u50 Z2760 50),Z4102⟩,⟨Z785,(R u37 Z1911 37),(R u57 Z3117 57),Z785⟩⟩,⟨⟨Z289,Z1125,(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨(R (R Z489 u90 90) u106 106),(R (R Z1391 u89 89) u123 123),(R u50 Z2560 50),Z4001⟩,⟨Z683,(R (R Z1759 u106 106) u114 114),Z2811,Z4130⟩,⟨Z805,(R u37 (R u7 Z1974 7) 37),(R u95 Z3246 95),Z805⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z915 u90 90) u114 114),Z2057,Z3324⟩,⟨(R u7 Z336 7),Z1186,Z2392,Z3866⟩,⟨Z531,Z1540,(R u60 (R u50 Z2649 50) 60),Z4046⟩,⟨(R u71 Z736 71),Z1849,Z2863,(R u71 Z736 71)⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1000 84),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3430⟩,⟨(R u71 Z370 71),Z1222,Z2434,Z3939⟩,⟨Z592,(R u95 Z1594 95),(R u37 Z2708 37),Z4071⟩,⟨Z770,(R u101 Z1892 101),Z2908,Z770⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1053,(R (R Z2270 u106 106) u124 124),Z3547⟩,⟨(R u42 Z447 42),(R u26 Z1296 26),Z2484,Z3964⟩,⟨Z632,(R u95 Z1641 95),(R u50 Z2772 50),Z4107⟩,⟨Z791,(R u101 Z1934 101),(R u126 (R u122 Z3195 122) 126),Z791⟩⟩,⟨⟨(R Z295 u69 69),Z1129,(R u42 Z2340 42),Z3696⟩,⟨Z493,(R u84 Z1437 84),(R (R (R u50 Z2567 50) u58 58) u178 178),Z4006⟩,⟨Z695,Z1773,Z2824,Z4143⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),(R u126 Z3293 126),(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z935,Z2061,Z3351⟩,⟨(R u7 Z340 7),Z1202,Z2406,Z3902⟩,⟨Z546,(R u95 Z1580 95),(R u60 Z2655 60),Z4053⟩,⟨(R u95 (R u71 Z745 71) 95),Z1858,(R (R Z2881 u64 64) u184 184),(R u95 (R u71 Z745 71) 95)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1011 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u1 Z392 1),(R u84 Z1226 84),Z2444,Z3945⟩,⟨Z596,(R u95 Z1600 95),(R Z2722 u181 181),Z4078⟩,⟨Z774,(R u101 Z1899 101),(R u57 Z2923 57),Z774⟩⟩,⟨⟨(R u84 Z183 84),(R Z1070 u69 69),Z2276,Z3644⟩,⟨(R u26 Z454 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u57 (R u50 Z2490 50) 57),Z3969⟩,⟨Z644,Z1712,(R u126 Z2788 126),Z4116⟩,⟨Z797,(R u101 Z1938 101),(R u126 Z3204 126),Z797⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1141 7),(R u126 Z2358 126),Z3752⟩,⟨Z499,(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R Z2616 u59 59) u179 179),Z4012⟩,⟨Z701,Z1799,Z2834,Z4152⟩,⟨(R u65 Z840 65),Z2026,(R u126 Z3304 126),(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z947 84),(R u57 Z2076 57),Z3384⟩,⟨(R u7 Z344 7),Z1210,Z2412,Z3916⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u95 Z1584 95),(R u60 Z2664 60),Z4058⟩,⟨Z758,Z1867,Z2888,Z758⟩⟩,⟨⟨Z87,(R u84 Z1019 84),(R (R Z2219 u105 105) u123 123),Z3500⟩,⟨(R Z410 u137 137),(R u57 (R u26 Z1242 26) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3950⟩,⟨Z609,Z1606,(R (R Z2748 u113 113) u125 125),Z4088⟩,⟨Z778,(R u37 Z1906 37),(R u57 Z2927 57),Z778⟩⟩,⟨⟨(R u84 Z187 84),Z1112,(R Z2299 u173 173),Z3661⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u57 Z2503 57),Z3975⟩,⟨Z652,(R u42 Z1727 42),(R u126 Z2799 126),Z4122⟩,⟨Z801,Z1958,(R (R (R Z3232 u59 59) u64 64) u191 191),Z801⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1165 71),(R u126 Z2371 126),Z3757⟩,⟨Z512,(R u95 Z1487 95),(R (R Z2641 u113 113) u123 123),Z4035⟩,⟨(R u7 Z707 7),Z1818,Z2843,(R u7 Z707 7)⟩,⟨Z864,Z2031,(R Z3315 u124 124),Z864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u50 (R u26 Z884 26) 50),Z2054,Z3321⟩,⟨(R u71 Z332 71),(R u95 (R u71 Z1175 71) 95),Z2386,Z3824⟩,⟨Z523,Z1534,(R (R Z2646 u113 113) u123 123),Z4042⟩,⟨(R u7 Z723 7),(R (R Z1842 u44 44) u164 164),Z2858,(R u7 Z723 7)⟩⟩,⟨⟨(R u1 Z44 1),Z969,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3424⟩,⟨(R u71 Z367 71),(R u84 Z1219 84),Z2424,Z3930⟩,⟨Z586,(R u95 Z1590 95),(R (R Z2694 u114 114) u124 124),Z4067⟩,⟨Z765,(R u101 Z1889 101),Z2903,Z765⟩⟩,⟨⟨Z141,Z1028,Z2256,Z3521⟩,⟨(R u26 Z443 26),(R u57 Z1251 57),Z2472,Z3959⟩,⟨Z628,(R u95 Z1634 95),(R u50 Z2765 50),Z4103⟩,⟨Z787,(R u37 Z1913 37),(R u57 Z3118 57),Z787⟩⟩,⟨⟨Z290,Z1126,Z2329,Z3670⟩,⟨(R (R Z490 u90 90) u106 106),(R u84 Z1425 84),(R (R (R u50 Z2562 50) u58 58) u178 178),Z4002⟩,⟨Z685,(R (R Z1762 u106 106) u114 114),Z2813,Z4131⟩,⟨Z808,(R u101 (R u71 Z1988 71) 101),(R u95 Z3257 95),Z808⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z917,Z2058,Z3325⟩,⟨(R u7 Z337 7),Z1191,Z2394,Z3868⟩,⟨Z535,(R u126 Z1541 126),(R u50 Z2650 50),Z4049⟩,⟨(R u95 (R u71 Z739 71) 95),Z1850,Z2869,(R u95 (R u71 Z739 71) 95)⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z1001 84),Z2170,Z3443⟩,⟨Z386,Z1223,Z2435,Z3941⟩,⟨Z593,(R u95 Z1595 95),(R u37 Z2712 37),Z4072⟩,⟨Z771,(R u101 Z1895 101),Z2909,Z771⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1054,(R (R Z2272 u106 106) u124 124),Z3548⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2485,Z3965⟩,⟨Z635,Z1658,(R Z2777 u62 62),Z4109⟩,⟨Z794,(R u101 Z1935 101),(R u126 (R u122 Z3196 122) 126),Z794⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1132 7),(R u42 Z2342 42),Z3742⟩,⟨Z494,(R (R Z1443 u90 90) u124 124),Z2594,Z4007⟩,⟨Z696,(R (R Z1787 u3 3) u33 33),Z2829,Z4146⟩,⟨(R u1 Z819 1),Z2011,(R u126 Z3294 126),(R u1 Z819 1)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z938 u3 3) u20 20),(R u57 (R u42 Z2067 42) 57),Z3352⟩,⟨(R u7 Z341 7),(R Z1203 u20 20),Z2408,Z3906⟩,⟨Z547,(R u95 Z1581 95),(R u60 (R u50 Z2658 50) 60),Z4054⟩,⟨(R u71 Z746 71),Z1861,(R (R Z2884 u64 64) u184 184),(R u71 Z746 71)⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1016 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3471⟩,⟨(R u1 Z396 1),(R u84 Z1227 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3947⟩,⟨Z597,(R u95 Z1603 95),(R u101 Z2729 101),Z4080⟩,⟨Z775,(R u101 Z1901 101),(R u57 Z2924 57),Z775⟩⟩,⟨⟨(R u84 Z184 84),(R Z1072 u69 69),(R u37 Z2278 37),Z3645⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 (R u50 Z2493 50) 57),Z3970⟩,⟨(R Z647 u69 69),(R u42 Z1723 42),(R u126 Z2793 126),Z4117⟩,⟨Z798,(R u101 Z1939 101),(R u126 (R Z3208 u125 125) 126),Z798⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1145 7),Z2359,Z3753⟩,⟨Z500,(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R Z2618 u59 59) u179 179),Z4013⟩,⟨Z702,Z1813,Z2837,Z4158⟩,⟨(R u65 Z843 65),Z2028,(R u126 Z3305 126),(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z948 84),(R u42 Z2122 42),Z3385⟩,⟨(R Z360 u136 136),Z1212,Z2414,Z3919⟩,⟨Z576,(R u95 Z1585 95),Z2679,Z4060⟩,⟨Z759,Z1868,Z2891,Z759⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1020 84),(R (R Z2220 u105 105) u123 123),Z3501⟩,⟨(R u65 Z418 65),(R u57 (R u26 Z1244 26) 57),Z2462,Z3952⟩,⟨(R Z621 u5 5),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2753,Z4090⟩,⟨Z779,(R u37 Z1907 37),(R u57 Z2928 57),Z779⟩⟩,⟨⟨Z285,Z1119,(R u101 Z2304 101),Z3663⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u50 Z2548 50),Z3976⟩,⟨Z665,(R u50 (R u42 Z1729 42) 50),Z2806,Z4123⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z802⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1167 71),(R u126 Z2375 126),Z3810⟩,⟨(R Z514 u3 3),(R (R Z1498 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z4037⟩,⟨(R u7 Z710 7),Z1831,Z2847,(R u7 Z710 7)⟩,⟨(R u26 Z869 26),Z2034,Z3317,(R u26 Z869 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z891 84),Z2055,Z3322⟩,⟨(R u71 (R Z333 u69 69) 71),Z1182,Z2388,Z3825⟩,⟨Z525,(R u126 Z1535 126),Z2647,Z4043⟩,⟨(R (R Z728 u31 31) u143 143),(R (R Z1843 u44 44) u164 164),Z2859,(R (R Z728 u31 31) u143 143)⟩⟩,⟨⟨(R u1 Z45 1),(R u84 Z997 84),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3425⟩,⟨(R u71 Z368 71),(R u84 Z1220 84),Z2430,Z3932⟩,⟨Z588,(R u95 Z1591 95),Z2700,Z4068⟩,⟨Z768,(R u101 Z1890 101),Z2906,Z768⟩⟩,⟨⟨Z156,(R Z1046 u5 5),Z2258,Z3524⟩,⟨(R u42 Z444 42),(R u57 Z1253 57),Z2479,Z3961⟩,⟨Z629,(R u95 Z1636 95),(R u50 Z2766 50),Z4104⟩,⟨Z788,(R u101 Z1932 101),(R u57 Z3123 57),Z788⟩⟩,⟨⟨Z291,Z1127,(R u42 Z2330 42),Z3689⟩,⟨(R (R Z491 u90 90) u106 106),Z1426,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4004⟩,⟨Z687,(R (R Z1763 u106 106) u114 114),Z2815,Z4140⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),(R (R Z3258 u123 123) u125 125),Z811⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z928,Z2059,Z3327⟩,⟨(R u7 Z338 7),Z1196,Z2401,Z3896⟩,⟨Z540,(R u126 Z1542 126),(R u60 Z2652 60),Z4050⟩,⟨(R u71 Z740 71),Z1851,Z2875,(R u71 Z740 71)⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1004 84),Z2188,Z3445⟩,⟨Z387,Z1224,Z2437,Z3943⟩,⟨Z594,(R u95 Z1597 95),(R u37 Z2714 37),Z4074⟩,⟨Z772,(R u101 Z1896 101),Z2910,Z772⟩⟩,⟨⟨(R u84 Z179 84),Z1056,(R (R Z2273 u106 106) u124 124),Z3551⟩,⟨(R u26 Z452 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2486,Z3967⟩,⟨Z637,(R u101 (R u65 Z1692 65) 101),(R u126 Z2781 126),Z4110⟩,⟨Z795,(R u101 Z1936 101),(R u126 (R u122 Z3197 122) 126),Z795⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1135 7),(R u42 Z2347 42),Z3745⟩,⟨Z496,Z1447,Z2613,Z4009⟩,⟨Z699,(R (R Z1788 u3 3) u33 33),Z2830,Z4148⟩,⟨(R u1 Z823 1),Z2022,Z3298,(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z940 u3 3) u20 20),(R u57 (R u42 Z2070 42) 57),Z3359⟩,⟨(R u7 Z342 7),(R Z1205 u20 20),Z2409,Z3908⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u95 Z1582 95),(R u50 Z2659 50),Z4055⟩,⟨(R u95 (R u71 Z748 71) 95),Z1865,(R (R Z2885 u64 64) u184 184),(R u95 (R u71 Z748 71) 95)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1017 84),(R (R Z2217 u105 105) u123 123),Z3472⟩,⟨(R u1 Z398 1),Z1228,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3948⟩,⟨Z598,(R u95 Z1604 95),(R u101 Z2736 101),Z4083⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z776⟩⟩,⟨⟨Z185,(R Z1075 u69 69),(R u37 Z2290 37),Z3647⟩,⟨(R u26 Z457 26),Z1341,(R u57 (R u50 Z2497 50) 57),Z3972⟩,⟨(R Z649 u69 69),(R u50 Z1724 50),(R u126 Z2794 126),Z4118⟩,⟨Z799,(R u101 Z1940 101),Z3211,Z799⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1148 7),(R u126 Z2365 126),Z3754⟩,⟨Z503,(R (R Z1472 u30 30) u157 157),(R (R Z2619 u59 59) u179 179),Z4016⟩,⟨Z703,Z1814,Z2839,Z4161⟩,⟨(R u65 Z849 65),Z2029,(R u126 Z3306 126),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z950 84),(R u42 Z2126 42),Z3386⟩,⟨(R u71 Z362 71),(R u84 Z1213 84),Z2418,Z3920⟩,⟨Z579,(R u95 Z1586 95),(R u84 Z2680 84),Z4061⟩,⟨Z761,Z1869,Z2892,Z761⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1021 84),(R Z2221 u123 123),Z3503⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1245 26) 57),Z2463,Z3953⟩,⟨(R Z623 u5 5),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u50 Z2754 50),Z4094⟩,⟨Z780,(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z780⟩⟩,⟨⟨Z287,Z1123,(R u101 Z2311 101),Z3665⟩,⟨Z467,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u50 Z2551 50),Z3979⟩,⟨(R (R Z673 u30 30) u142 142),(R u50 (R u42 Z1732 42) 50),Z2807,Z4124⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z803⟩⟩,⟨⟨(R u71 Z322 71),(R u95 (R u71 Z1169 71) 95),Z2382,Z3820⟩,⟨(R Z515 u3 3),Z1528,(R Z2643 u113 113),Z4038⟩,⟨(R u7 Z714 7),(R (R Z1839 u44 44) u164 164),Z2850,(R u7 Z714 7)⟩,⟨(R u50 (R u26 Z873 26) 50),Z2049,Z3318,(R u50 (R u26 Z873 26) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z902 84),Z2056,Z3323⟩,⟨Z334,Z1184,Z2389,Z3854⟩,⟨Z529,(R u126 Z1536 126),(R u50 Z2648 50),Z4045⟩,⟨(R u71 Z733 71),(R (R Z1844 u44 44) u164 164),Z2862,(R u71 Z733 71)⟩⟩,⟨⟨(R u65 Z63 65),(R u84 Z999 84),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3427⟩,⟨(R u71 Z369 71),(R u84 Z1221 84),Z2432,Z3938⟩,⟨Z591,(R u95 Z1592 95),(R u37 Z2703 37),Z4069⟩,⟨Z769,(R u101 Z1891 101),Z2907,Z769⟩⟩,⟨⟨Z159,Z1051,Z2267,Z3545⟩,⟨(R u26 Z446 26),(R u57 Z1254 57),Z2482,Z3963⟩,⟨Z631,(R u95 Z1638 95),Z2769,Z4106⟩,⟨Z790,(R u101 Z1933 101),(R u57 Z3124 57),Z790⟩⟩,⟨⟨Z293,Z1128,(R u42 Z2336 42),Z3690⟩,⟨(R (R Z492 u90 90) u106 106),(R u84 Z1428 84),(R (R (R u50 Z2565 50) u58 58) u178 178),Z4005⟩,⟨Z693,Z1765,Z2817,Z4142⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),(R u126 Z3292 126),(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z932,Z2060,Z3328⟩,⟨(R u7 Z339 7),Z1197,Z2404,Z3898⟩,⟨Z544,(R u126 Z1546 126),Z2653,Z4052⟩,⟨(R u71 Z742 71),Z1852,(R (R Z2880 u64 64) u184 184),(R u71 Z742 71)⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1010 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3469⟩,⟨(R u1 Z389 1),(R u84 Z1225 84),Z2439,Z3944⟩,⟨Z595,(R u95 Z1598 95),(R u37 Z2716 37),Z4075⟩,⟨Z773,(R u101 Z1898 101),Z2911,Z773⟩⟩,⟨⟨(R u84 Z181 84),Z1058,(R (R Z2275 u106 106) u124 124),Z3613⟩,⟨(R u42 Z453 42),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2487,Z3968⟩,⟨Z641,(R u101 (R u65 Z1698 65) 101),Z2783,Z4113⟩,⟨Z796,(R u101 Z1937 101),(R u126 (R u122 Z3201 122) 126),Z796⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1139 7),(R Z2353 u62 62),Z3746⟩,⟨Z497,(R (R (R Z1468 u30 30) u31 31) u157 157),(R (R Z2615 u59 59) u179 179),Z4010⟩,⟨Z700,(R (R Z1791 u3 3) u33 33),Z2833,Z4149⟩,⟨(R u1 Z827 1),Z2025,Z3299,(R u1 Z827 1)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z945 84),(R u57 (R u42 Z2074 42) 57),Z3382⟩,⟨(R u7 Z343 7),(R u84 Z1209 84),Z2411,Z3910⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u95 Z1583 95),(R u60 (R u50 Z2661 50) 60),Z4057⟩,⟨(R u95 (R u71 Z751 71) 95),Z1866,Z2886,(R u95 (R u71 Z751 71) 95)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1018 84),(R Z2218 u105 105),Z3475⟩,⟨(R u1 Z401 1),(R u57 (R u26 Z1239 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3949⟩,⟨Z599,(R u95 Z1605 95),(R u101 Z2742 101),Z4084⟩,⟨Z777,Z1905,(R u57 Z2926 57),Z777⟩⟩,⟨⟨(R u84 Z186 84),Z1076,(R u37 Z2291 37),Z3651⟩,⟨(R u42 Z458 42),Z1355,(R u57 Z2499 57),Z3973⟩,⟨(R Z651 u69 69),(R u50 (R u42 Z1726 42) 50),Z2795,Z4119⟩,⟨Z800,(R u101 Z1941 101),Z3225,Z800⟩⟩,⟨⟨(R u71 Z319 71),(R u95 (R u71 Z1163 71) 95),(R u126 Z2369 126),Z3756⟩,⟨Z509,(R (R Z1473 u31 31) u157 157),Z2639,Z4034⟩,⟨Z704,Z1817,Z2841,Z4164⟩,⟨(R (R Z859 u89 89) u113 113),Z2030,Z3310,(R (R Z859 u89 89) u113 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z952 84),(R u42 Z2135 42),Z3388⟩,⟨(R u71 Z364 71),(R u84 Z1215 84),Z2420,Z3924⟩,⟨Z581,(R u95 Z1588 95),(R u84 Z2683 84),Z4064⟩,⟨Z762,Z1870,Z2897,Z762⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z1022 84),(R (R Z2222 u105 105) u123 123),Z3505⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1248 57),Z2466,Z3955⟩,⟨(R Z625 u5 5),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2757,Z4096⟩,⟨Z782,(R u37 Z1910 37),(R u57 Z3116 57),Z782⟩⟩,⟨⟨Z288,Z1124,(R u101 Z2317 101),Z3666⟩,⟨Z477,(R u95 Z1384 95),(R u50 Z2557 50),Z4000⟩,⟨Z681,Z1751,Z2808,Z4125⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z804⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1171 71),Z2383,Z3821⟩,⟨(R Z519 u3 3),Z1529,(R (R Z2644 u113 113) u123 123),Z4039⟩,⟨(R u7 Z716 7),(R (R Z1840 u44 44) u164 164),Z2855,(R u7 Z716 7)⟩,⟨(R u26 Z881 26),Z2051,Z3319,(R u26 Z881 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2272159 ok2272159)
