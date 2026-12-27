import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2299557 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 132503030849709) (lf 105180088500219139439820828) (lf 69826438225983)) (node (node (lf 647215) (lf 131956697071716) (lf 647215) (lf 647215)) (lf 680003) (lf 59380608049220) (lf 3227955)) (node (lf 102815008776339) (lf 1794253) (lf 16040943843) (lf 1105987)) (node (lf 15503515811) (lf 1744981) (lf 141303419363561) (lf 1597480))) (node (node (node (lf 1409359877) (lf 13422420040) (lf 1409359877) (lf 1409359877)) (lf 34638710399019) (lf 123710025195735) (lf 141304224686305)) (node (lf 14026940557) (lf 97926681115943859833552900) (lf 131407143526599) (lf 3342661)) (node (lf 87971467575436) (lf 15906480325) (lf 139104396091627) (lf 16107044871)) (node (lf 102816082665643) (lf 52232641372183) (lf 1007699) (lf 1597612))) (node (node (node (lf 1368199) (lf 15435874383) (lf 1368199) (lf 1368199)) (lf 68723570860061) (lf 123710025179345) (lf 3227913)) (node (lf 46731190509587) (lf 98531217821735768159698950) (lf 62129454243881) (lf 3178845)) (node (lf 14966579351) (lf 62128917192781) (lf 69826572574827) (lf 647192)) (node (lf 1062946280693907596) (lf 123709622509769) (lf 7986798679) (lf 109963645616186))) (node (node (node (lf 1207006482650996740) (lf 138552693194836) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819325103) (lf 6778806307) (lf 3277079)) (node (lf 13745439023113) (lf 8560226109437932765320) (lf 132506789404873) (lf 3252619)) (node (lf 1859747) (lf 132506252353681) (lf 140203907735727) (lf 109961632350236)) (node (lf 12819226795) (lf 122060489244826) (lf 2072701) (lf 1695808)))) (node (node (node (node (lf 548883) (lf 15301640259) (lf 548883) (lf 548883)) (lf 131953275011216) (lf 53332690034775) (lf 572024230268092478)) (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 1728707) (lf 15906676933) (lf 3244349)) (node (lf 981886983952621714) (lf 1794243) (lf 1941613) (lf 1105999)) (node (lf 57727649128457) (lf 51132995510293) (lf 141303419117745) (lf 14227767336))) (node (node (node (lf 1122437) (lf 125357748158536) (lf 1122437) (lf 1122437)) (lf 2287666513556575436826) (lf 140202699612375) (lf 141304157569248)) (node (lf 7674638256168252833928) (lf 125908377215173) (lf 9076870068535266394310) (lf 3342663)) (node (lf 2080595991) (lf 1695823) (lf 139104396091621) (lf 16912449543)) (node (lf 129205167038635) (lf 531476438915268630) (lf 679987) (lf 14228488276))) (node (node (node (lf 22541129293829) (lf 983119) (lf 22541129293829) (lf 22541129293829)) (lf 1423205656265465884) (lf 141302345441489) (lf 3326221)) (node (lf 46731190509573) (lf 8486466157489704943750) (lf 66528037642341) (lf 3244383)) (node (lf 88521290514576) (lf 53331750363153) (lf 69826572574767) (lf 15301640216)) (node (lf 4228259887) (lf 123159866687688) (lf 16577781975) (lf 117660227125306))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 140200551866527) (lf 15504023779) (lf 3326235)) (node (lf 1677885448) (lf 647245) (lf 131957033566408) (lf 1105944)) (node (lf 1417379) (lf 5839167571) (lf 9372026984762365821102) (lf 117658213859356)) (node (lf 16040583343) (lf 51133398294557) (lf 68726792364093) (lf 15301640256)))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 1335429) (lf 1335429)) (lf 1564839) (lf 53332690001951) (lf 1153061708850118878)) (node (node (lf 1695919) (lf 16107110512) (lf 1695919) (lf 1695919)) (lf 55530505183301) (lf 61029808365607) (lf 3244351)) (node (lf 270231922305826828) (lf 5436448837) (lf 68727060930661) (lf 14362001415)) (node (lf 468400752277372936) (lf 50583239688212) (lf 9445818464107209818288) (lf 15435874344))) (node (node (node (lf 1613957) (lf 139651399532616) (lf 1613957) (lf 1613957)) (lf 4501284809600976371738) (lf 9371954918371161129118) (lf 3227907)) (node (lf 3422740499) (lf 125908377182341) (lf 9076870068535266164902) (lf 3260747)) (node (lf 6375858207) (lf 909391) (lf 139104396091565) (lf 10469212184)) (node (lf 1053937981860438178) (lf 9076798002144061571270) (lf 1859795) (lf 15436447846))) (node (node (node (lf 40133852274697) (lf 17046683727) (lf 40133852274697) (lf 40133852274697)) (lf 69823350956091) (lf 1153045214564909264) (lf 3260687)) (node (lf 17044108140563) (lf 468414498119122952) (lf 66527500738601) (lf 3178861)) (node (lf 1335331) (lf 101553901283135817486237712) (lf 110620845065368920025317422) (lf 16912449560)) (node (lf 7449468971) (lf 6241869907) (lf 8389615723) (lf 131953878499386))) (node (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 35738356260913) (lf 15772442787) (lf 3195179)) (node (lf 10404368998033204142098) (lf 745551) (lf 7315742763) (lf 1105960)) (node (lf 1876101) (lf 5839151123) (lf 62129856913457) (lf 131951865233436)) (node (lf 62125695688745) (lf 53332555767837) (lf 68726725247036) (lf 16912449600)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 2023575) (lf 69825364451359) (lf 1148553160883421374)) (node (node (lf 5435957257) (lf 17046683768) (lf 5435957257) (lf 5435957257)) (lf 55531042086981) (lf 4353927054535982366758) (lf 3350935)) (node (lf 414364153013239820) (lf 7315497029) (lf 13429734148749317144652) (lf 15301640199)) (node (lf 58827831861283) (lf 14295908548) (lf 974947) (lf 17046683688))) (node (node (node (lf 319495) (lf 15033172047) (lf 319495) (lf 319495)) (lf 12752216218) (lf 53332622934096) (lf 3326211)) (node (lf 14161240211) (lf 1630279) (lf 66527500755045) (lf 3211601)) (node (lf 14966595743) (lf 1958095) (lf 139104127393965) (lf 524312)) (node (lf 15906218155) (lf 9076798002144061472918) (lf 8121147495) (lf 17047060606))) (node (node (node (lf 79791760605864921497911300) (lf 125358553464916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 69823216705567) (lf 1153045214162190496) (lf 3277077)) (node (lf 10671546515) (lf 119311039013061) (lf 62129453998121) (lf 3211631)) (node (lf 6644129827) (lf 123709085556881) (lf 140203907735787) (lf 102265050841116)) (node (lf 11879702695) (lf 4501428942933745877018) (lf 8523833435) (lf 548928))) (node (node (node (lf 647185) (lf 15033368672) (lf 647185) (lf 647185)) (lf 4362567728) (lf 486445941139456068) (lf 3178801)) (node (lf 120407194837147) (lf 876635) (lf 4501501009324950700074) (lf 12483354682)) (node (lf 56627600613411) (lf 14698602707) (lf 508967238281003088) (lf 1409064)) (node (lf 62125695639569) (lf 68725718556749) (lf 2072812) (lf 1597519))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (lf 132503030833297) (lf 105181121531399715726917660) (lf 572024230805094494)) (node (node (lf 9961593105864873607174) (lf 15301804132) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 811075) (lf 15906676963) (lf 3309875)) (node (lf 120409073901723) (lf 1925325) (lf 16040943787) (lf 1597575)) (node (lf 15503581351) (lf 51132995625029) (lf 141303419363537) (lf 13422362664))) (node (node (node (lf 4630585349) (lf 13893173320) (lf 4630585349) (lf 4630585349)) (lf 67624193466427) (lf 140202833862875) (lf 141304291885296)) (node (lf 10805715081) (lf 117111747322053) (lf 131407143526567) (lf 3211591)) (node (lf 10537353356) (lf 13758931085) (lf 132507057873069) (lf 16107233392)) (node (lf 129204361732267) (lf 531476438915366982) (lf 1007667) (lf 13423181896))) (node (node (node (lf 1630343) (lf 15436734566) (lf 1630343) (lf 1630343)) (lf 68723839311901) (lf 123710025179297) (lf 3326217)) (node (lf 15944596496389) (lf 127008023060679) (lf 66527500755017) (lf 3195229)) (node (lf 14966841503) (lf 53331750395921) (lf 62129856929839) (lf 14227767320)) (node (lf 1433647) (lf 123709622493385) (lf 17114783975) (lf 12482895930))) (node (node (node (lf 86321394720901) (lf 139652204838996) (lf 86321394720901) (lf 86321394720901)) (lf 12819325087) (lf 7181492323) (lf 3326231)) (node (lf 1677901844) (lf 8560262138234951729288) (lf 132506789388489) (lf 3187075)) (node (lf 11476983971) (lf 8855378520966094717072) (lf 140203773485287) (lf 10469629980)) (node (lf 16040452267) (lf 53332555817045) (lf 68727732019293) (lf 14227767360)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959840803) (lf 69825498701915) (lf 572022031244836926)) (node (node (lf 1302663) (lf 15436021862) (lf 1302663) (lf 1302663)) (lf 1859779) (lf 1062977070778040516) (lf 3277117)) (node (lf 1286173) (lf 1925339) (lf 62129722712165) (lf 1695879)) (node (lf 26391030841352) (lf 50583239802948) (lf 9445818464107210014928) (lf 14362001448))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 4501284810151336230954) (lf 140202699612319) (lf 3162371)) (node (lf 1204243) (lf 117111478853765) (lf 9076870068535266394278) (lf 3162443)) (node (lf 4228112411) (lf 663631) (lf 132507057823949) (lf 16912539772)) (node (lf 102816082649251) (lf 122610110881943) (lf 549504032302579762) (lf 14362706006))) (node (node (node (lf 22541666164741) (lf 1695864) (lf 22541666164741) (lf 22541666164741)) (lf 1564735) (lf 123709622460577) (lf 3162383)) (node (lf 10182728842672787832836) (lf 1646665) (lf 62129454227529) (lf 3277151)) (node (lf 123156108132508) (lf 62127843385361) (lf 69826438324327) (lf 15435874328)) (node (lf 7449485359) (lf 123159866671304) (lf 2023655) (lf 123157785346106))) (node (node (node (lf 112711552868493) (lf 131955757547606) (lf 112711552868493) (lf 112711552868493)) (lf 17114325167) (lf 15772459235) (lf 3211559)) (node (lf 1269787) (lf 630851) (lf 1925227) (lf 10469212167)) (node (lf 1876131) (lf 6107603027) (lf 1974385) (lf 123155772080156)) (node (lf 8781505959783715651750) (lf 68725718605853) (lf 68727664902236) (lf 15435874368)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (lf 1564823) (lf 69825498701855) (lf 1153061708850118846)) (node (node (lf 927837191354318982) (lf 138554572243056) (lf 927837191354318982) (lf 927837191354318982)) (lf 55531042054213) (lf 4353927054535982596166) (lf 3277119)) (node (lf 414347110381682700) (lf 6241787981) (lf 62129722662989) (lf 14362402902)) (node (lf 57177826205704) (lf 118761551708356) (lf 9445818464106941382832) (lf 16107044904))) (node (node (node (lf 1105927) (lf 14227767375) (lf 1105927) (lf 1105927)) (lf 105015911211163) (lf 9371954918370892693662) (lf 3252619)) (node (lf 3025491222364862709779) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3293515)) (node (lf 10805829787) (lf 1712335) (lf 132507057627309) (lf 327704)) (node (lf 1053944579064422562) (lf 8191327264458147414166) (lf 16510632146) (lf 16107536496))) (node (node (node (lf 40134926016521) (lf 17047347326) (lf 40134926016521) (lf 40134926016521)) (lf 69823350956079) (lf 1013431976446263456) (lf 3293455)) (node (lf 47830433718291) (lf 468418346611163144) (lf 57731139051561) (lf 3195245)) (node (lf 2886000675) (lf 101553901350691461298487312) (lf 110621361578709332567638062) (lf 17046683672)) (node (lf 4228243495) (lf 6241869851) (lf 8389615707) (lf 12483231802))) (node (node (node (lf 918820095555379332) (lf 125359358771296) (lf 918820095555379332) (lf 918820095555379332)) (lf 35738289143856) (lf 8634112179769926238370) (lf 3244331)) (node (lf 10404369013426501148690) (lf 876623) (lf 7449960547) (lf 1409031)) (node (lf 125355869618308) (lf 14430150867) (lf 62129856716849) (lf 10469965852)) (node (lf 62126769446959) (lf 68725987057741) (lf 17181941996) (lf 17046683712)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 135252682260630) (lf 69825364418591) (lf 141304359002353)) (node (node (lf 5436219409) (lf 139654889193596) (lf 5436219409) (lf 5436219409)) (lf 55531042021381) (lf 128108608643271) (lf 3178821)) (node (lf 88521223397517) (lf 7315628109) (lf 13429788193594314408012) (lf 15301927012)) (node (lf 1342104577880973346) (lf 14497259716) (lf 974931) (lf 12483657786))) (node (node (node (lf 581639) (lf 15034081376) (lf 581639) (lf 581639)) (lf 12550750362) (lf 6510329948) (lf 3350935)) (node (lf 115459056910483) (lf 56630687899719) (lf 57731273498697) (lf 3244369)) (node (lf 10671579287) (lf 1712209) (lf 8855504637150434525356) (lf 548888)) (node (lf 130303739125901) (lf 9076798001593970114710) (lf 8121147479) (lf 12482773050))) (node (node (node (lf 79174032212100) (lf 126458065109076) (lf 79174032212100) (lf 79174032212100)) (lf 11732417495893935505438) (lf 1859683) (lf 3326229)) (node (lf 14429642899) (lf 128107668906181) (lf 66527500509225) (lf 3285391)) (node (lf 441380254091886627) (lf 132505178579089) (lf 132507192090799) (lf 10469507100)) (node (lf 12819243183) (lf 14967070931) (lf 8523833403) (lf 1597504))) (node (node (node (lf 253959) (lf 138553498501216) (lf 253959) (lf 253959)) (lf 1597507) (lf 59380608049250) (lf 3309873)) (node (lf 102814874558611) (lf 12175328519692063703106) (lf 16040960235) (lf 524295)) (node (lf 56628003282983) (lf 14430134419) (lf 508967238281003056) (lf 12482723880)) (node (lf 62126769446929) (lf 51132995575837) (lf 17181941996) (lf 1695939))))) (node (node (node (node (node (lf 548869) (lf 15033172035) (lf 548869) (lf 548869)) (lf 97318457409680) (lf 105181121517887267174711324) (lf 572024230805094462)) (node (node (lf 1187975) (lf 138553766936676) (lf 1187975) (lf 1187975)) (lf 1614019) (lf 15369789637) (lf 3178813)) (node (lf 120409073868947) (lf 1794255) (lf 15772442795) (lf 13422878792)) (node (lf 1035923583015338118) (lf 51132995624981) (lf 141303419347177) (lf 647208))) (node (node (node (lf 1409392645) (lf 116561655005256) (lf 1409392645) (lf 1409392645)) (lf 67624059232299) (lf 140202833862871) (lf 141304291885280)) (node (lf 11879587985) (lf 125907840344261) (lf 127008828350631) (lf 3227975)) (node (lf 10738704524) (lf 15906480269) (lf 139104127639781) (lf 983047)) (node (lf 102815948431523) (lf 531476438915366934) (lf 811091) (lf 1409103))) (node (node (node (lf 1122313) (lf 16107044943) (lf 1122313) (lf 1122313)) (lf 1423172670715281436) (lf 141302345490641) (lf 3178765)) (node (lf 46731190542357) (lf 7896134315035445444742) (lf 66527500754985) (lf 3277149)) (node (lf 123705863954589) (lf 62127843418129) (lf 69826572574823) (lf 14362001432)) (node (lf 3288719403) (lf 123159866687700) (lf 17114783959) (lf 13893058618))) (node (node (node (lf 95117487743109) (lf 123159664394326) (lf 95117487743109) (lf 95117487743109)) (lf 17114325179) (lf 6913024035) (lf 3195163)) (node (lf 13745371906056) (lf 8560262142083443769480) (lf 131957033582820) (lf 3219847)) (node (lf 15235080355) (lf 8855446076609906966672) (lf 140203773452463) (lf 13892812828)) (node (lf 12819226791) (lf 68725987057755) (lf 68727732019261) (lf 14362001472)))) (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 3959840787) (lf 53332690034719) (lf 140204310388959)) (node (node (lf 1433735) (lf 138553901154406) (lf 1433735) (lf 1433735)) (lf 1613893) (lf 1892455) (lf 3309885)) (node (lf 51129237069845) (lf 1053962173398220994) (lf 68727060930667) (lf 14227767303)) (node (lf 57177826205734) (lf 50583239802900) (lf 9445818464107210014896) (lf 15033172008))) (node (node (node (lf 1155205) (lf 13422755912) (lf 1155205) (lf 1155205)) (lf 4501284810151336230938) (lf 140202699579551) (lf 3187075)) (node (lf 1543675923) (lf 125908377247941) (lf 8781695141208057757862) (lf 3195211)) (node (lf 4228112407) (lf 647239) (lf 132507057823917) (lf 17046683655)) (node (lf 129205167055019) (lf 122609976631447) (lf 2023651) (lf 15033794656))) (node (node (node (lf 40133852209157) (lf 16912449615) (lf 40133852209157) (lf 40133852209157)) (lf 35738356244527) (lf 141302345441441) (lf 3211535)) (node (lf 10182981046450943836164) (lf 44535120437257) (lf 62129454227497) (lf 3318163)) (node (lf 123156108132496) (lf 62128917192721) (lf 69826438324271) (lf 16107044888)) (node (lf 3154468903) (lf 1794139) (lf 2023639) (lf 125356808634426))) (node (node (node (lf 95118293049477) (lf 14362280022) (lf 95118293049477) (lf 95118293049477)) (lf 17114325151) (lf 15772475619) (lf 3227943)) (node (lf 32437539397651) (lf 745549) (lf 7449976939) (lf 10470088732)) (node (lf 1417349) (lf 5704933395) (lf 62129856946257) (lf 125354795368476)) (node (lf 1450033) (lf 53332555767885) (lf 68727664902204) (lf 16107044928)))) (node (node (node (node (lf 1204359) (lf 983107) (lf 1204359) (lf 1204359)) (lf 2023615) (lf 69825364451415) (lf 1153061708849987774)) (node (node (lf 1187857) (lf 139654083887216) (lf 1187857) (lf 1187857)) (lf 46734143692805) (lf 4353927054535982596134) (lf 3309887)) (node (lf 414364153013288980) (lf 7315529805) (lf 68727060930637) (lf 15033171975)) (node (lf 1400875) (lf 14497259730) (lf 9445818463007429755056) (lf 983080))) (node (node (node (lf 73735) (lf 14228774996) (lf 73735) (lf 73735)) (lf 104466155389082) (lf 1843297) (lf 3285391)) (node (lf 10403111059) (lf 8412670170696942895236) (lf 1908841) (lf 3342667)) (node (lf 10805829783) (lf 1695943) (lf 139104127590605) (lf 1409048)) (node (lf 11879686315) (lf 9076798002144061571222) (lf 2023543) (lf 1409144))) (node (node (node (lf 40134926082057) (lf 117661971955796) (lf 40134926082057) (lf 40134926082057)) (lf 69823350956063) (lf 1153045214564909216) (lf 3326223)) (node (lf 47830836387863) (lf 468418346611146760) (lf 66528037642313) (lf 3309933)) (node (lf 3422871587) (lf 132505178579145) (lf 110621361574202983892762670) (lf 10469310492)) (node (lf 7449468967) (lf 6376087579) (lf 8389615675) (lf 138550948364346))) (node (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362584124) (lf 1876069) (lf 3309867)) (node (lf 87421711769747) (lf 745539) (lf 7449960491) (lf 1409159)) (node (lf 1368103) (lf 14698586323) (lf 62129722695729) (lf 138548935098396)) (node (lf 35737416572945) (lf 53332555702301) (lf 17181941996) (lf 13423370312)))) (node (node (node (node (lf 1597603) (lf 17046683715) (lf 1597603) (lf 1597603)) (lf 1531963) (lf 105784551419033653416149022) (lf 141304359002337)) (node (lf 360314359609655304) (lf 97926090784102505085681668) (lf 128108608643239) (lf 3195205)) (node (lf 87971467575436) (lf 6241755149) (lf 13429788191944845590604) (lf 15435874311)) (node (lf 1342130966160039970) (lf 1761367) (lf 974899) (lf 1409088))) (node (node (node (lf 1122439) (lf 15301640271) (lf 1122439) (lf 1122439)) (lf 35738222026781) (lf 6510329936) (lf 3178761)) (node (lf 15944596496403) (lf 98530627489893313900199942) (lf 57731273498665) (lf 3260753)) (node (lf 12819095707) (lf 53331750395977) (lf 1957999) (lf 1597464)) (node (lf 11879686285) (lf 123709622509781) (lf 8523800679) (lf 12482797626))) (node (node (node (lf 109960357789828) (lf 131955623329876) (lf 109960357789828) (lf 109960357789828)) (lf 11732696719620923834398) (lf 6913040483) (lf 3211543)) (node (lf 14429708439) (lf 8560262142083443769540) (lf 132506789404901) (lf 3309935)) (node (lf 1368227) (lf 132506252353737) (lf 140203907735783) (lf 10469531676)) (node (lf 16040468655) (lf 14967070875) (lf 8255266875) (lf 13422362688))) (node (node (node (lf 385055) (lf 139653010145376) (lf 385055) (lf 385055)) (lf 565315) (lf 57181383442500) (lf 3326257)) (node (lf 120407060603027) (lf 1695949) (lf 15906726115) (lf 1105984)) (node (lf 10847144907794593103878) (lf 14698569875) (lf 508967238012370992) (lf 524328)) (node (lf 11216124826914795094032) (lf 68725718556701) (lf 2089087) (lf 14227767363))))) (node (node (node (node (node (lf 286739) (lf 15033983072) (lf 286739) (lf 286739)) (lf 131953275027628) (lf 1826911) (lf 572024230804963390)) (node (node (lf 1302673) (lf 139653278580836) (lf 1302673) (lf 1302673)) (lf 1630403) (lf 15638241477) (lf 3195197)) (node (lf 981871590655615122) (lf 1925327) (lf 1071986469458690218) (lf 1695751)) (node (lf 26940786663433) (lf 46734814781461) (lf 141303419347153) (lf 1695784))) (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (lf 67624193450027) (lf 140202833862815) (lf 141304291786976)) (node (lf 14027071633) (lf 112713432342661) (lf 131407143297191) (lf 3260743)) (node (lf 1302559) (lf 1062963875027648652) (lf 139104127639725) (lf 1106040)) (node (lf 129204227498147) (lf 531472590289027094) (lf 811059) (lf 1695916))) (node (node (node (lf 13745036271621) (lf 16107823216) (lf 13745036271621) (lf 13745036271621)) (lf 1423205656064114716) (lf 141302345490593) (lf 3195149)) (node (lf 46730922074117) (lf 8486430125394151096454) (lf 57731273269289) (lf 3211615)) (node (lf 123705863938193) (lf 62128917192777) (lf 62129856897071) (lf 15033171992)) (node (lf 3288719399) (lf 119311374647496) (lf 2089207) (lf 116560715481146))) (node (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 140200551866543) (lf 7181459491) (lf 3277083)) (node (lf 1677901832) (lf 8560262142083443753096) (lf 128108541542600) (lf 196615)) (node (lf 15235113123) (lf 1728595) (lf 8855513644349823500462) (lf 116558702215196)) (node (lf 16040452263) (lf 68725718605909) (lf 68727731888189) (lf 15033172032)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 1378133375235407890) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 46734412161093) (lf 61029808365639) (lf 3326269)) (node (lf 51131384569877) (lf 1679437) (lf 68726792478821) (lf 14228185172)) (node (lf 57177356419080) (lf 46734747664404) (lf 8892402629997261095088) (lf 15301640232))) (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (lf 4501275802401721630746) (lf 8265145767599913156766) (lf 3195139)) (node (lf 1812127763) (lf 117111747289221) (lf 9076843046387410583718) (lf 3244363)) (node (lf 6375596055) (lf 778319) (lf 139104396091597) (lf 17046757502)) (node (lf 129205167022243) (lf 122609976533143) (lf 2023635) (lf 15302230116))) (node (node (node (lf 22541666230281) (lf 16913129596) (lf 22541666230281) (lf 22541666230281)) (lf 35738356244511) (lf 141302345375905) (lf 3244303)) (node (lf 1237015) (lf 468418346611163204) (lf 66527500738633) (lf 3342687)) (node (lf 123156108116112) (lf 101553310987325458780586000) (lf 69826438291503) (lf 983064)) (node (lf 4228243499) (lf 6376104027) (lf 8523849851) (lf 126456320278586))) (node (node (node (lf 112710479093893) (lf 138552827412566) (lf 112710479093893) (lf 112710479093893)) (lf 1144019321196232862) (lf 15504007331) (lf 3326247)) (node (lf 50031738724379) (lf 876621) (lf 7315742819) (lf 327687)) (node (lf 1876141) (lf 6107619411) (lf 62129856946225) (lf 126454307012636)) (node (lf 35737416622121) (lf 68725987057749) (lf 68727664771132) (lf 983104)))) (node (node (node (node (lf 1335431) (lf 1597560) (lf 1335431) (lf 1335431)) (lf 1368215) (lf 52232909938719) (lf 1153061708313116862)) (node (node (lf 3288473609) (lf 16912449656) (lf 3288473609) (lf 3288473609)) (lf 55530236715013) (lf 4353900032388126785574) (lf 3326271)) (node (lf 414364153013288972) (lf 6241755205) (lf 68726792429645) (lf 15033491552)) (node (lf 32438747488291) (lf 118761551708356) (lf 1007735) (lf 16912449576))) (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 12752216234) (lf 53332690051153) (lf 3293443)) (node (lf 14161207443) (lf 8412670172895966150788) (lf 62129454243941) (lf 3178833)) (node (lf 12819112095) (lf 1827023) (lf 139104127590573) (lf 12482723864)) (node (lf 11611234445) (lf 9076770979996205891734) (lf 8523817079) (lf 16912842876))) (node (node (node (lf 79791760533807327459983364) (lf 123159530176596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 69823216705583) (lf 1153045214564843680) (lf 3227925)) (node (lf 10256777031044682629126) (lf 119310502125765) (lf 66528037642281) (lf 3342701)) (node (lf 6644097059) (lf 132506252353741) (lf 132507192090855) (lf 11544002588)) (node (lf 7449600047) (lf 6107586587) (lf 8523833451) (lf 139650460008506))) (node (node (node (lf 253969) (lf 131956428636256) (lf 253969) (lf 253969)) (lf 4362584112) (lf 59930162520133) (lf 3326251)) (node (lf 102815008792731) (lf 876611) (lf 7181459499) (lf 12482723847)) (node (lf 25841275035683) (lf 14295916691) (lf 62129722499121) (lf 139648446742556)) (node (lf 62126769446953) (lf 68725987057693) (lf 2097405) (lf 1695811)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 34638710399027) (lf 105785658223678075989245982) (lf 141304358904033)) (node (lf 10805715085) (lf 97926681079912863791333380) (lf 131407277777063) (lf 3227973)) (node (lf 10738704538) (lf 14027432133) (lf 132507057873125) (lf 15436144742)) (node (lf 1342130966965370923) (lf 47834326425623) (lf 1007715) (lf 1409091))) (node (node (node (lf 1237127) (lf 15302516836) (lf 1237127) (lf 1237127)) (lf 68723839311931) (lf 6510313552) (lf 3211529)) (node (lf 46730922074131) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3342673)) (node (lf 14966579355) (lf 62127843418185) (lf 62129856929895) (lf 13422362648)) (node (lf 15906218125) (lf 119311441764553) (lf 8523800663) (lf 13087752250))) (node (node (node (lf 1155085) (lf 14228062292) (lf 1155085) (lf 1155085)) (lf 11732696719070832476190) (lf 7181475939) (lf 3227927)) (node (lf 963857191810515078) (lf 7969930299079227113608) (lf 128108608659657) (lf 3342703)) (node (lf 1400995) (lf 132505178546321) (lf 132507192058031) (lf 13087506460)) (node (lf 11745452199) (lf 14698569883) (lf 8255135803) (lf 647232))) (node (node (node (lf 647199) (lf 126459138850916) (lf 647199) (lf 647199)) (lf 581699) (lf 59380406698052) (lf 3195187)) (node (lf 120409073885339) (lf 1679555) (lf 15906726059) (lf 1597447)) (node (lf 11745419427) (lf 8043744303020015894674) (lf 508966138500743216) (lf 548904)) (node (lf 11216124835161333678096) (lf 68725718491165) (lf 69827243663455) (lf 14228676692))))))
set_option maxRecDepth 524288 in
private def p2299557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc32009c0130619006e00d830c803f204c00f47f5900e007a3edc81b003d1cf639e801e8f43205c00f47818fb6007a3afc803003d1bfe407801e8dcb1d7c00f46e39016007a370c81f003d1b6e3c0801e8da71e8400f46cd8fea007a361c7fb003d1af63fc801e8d331bfc00f43098612007a143c287003d09ee13d801e85130a2400f42ff85fe007a142c285003d0a2e145801e8c731a6431c46978d321a5a347c6990d1d19f634c867c8cef1a6433b466f8d3219ba334c6990cd1198e34c86628cb71a6432d46498d321922321c6990c850bee36682fa81071b34041400b8d9a002a359c6db0d79194e37086528cdb1b84336465f8dc2197a32bc6e10cad1a9637086a48c9f1b94327469d8dca23da317c6e50c5d1a1e37286d28d071b9436146818dca1a7233fc6e50d0d191e37286468c971b8c32542fb8d660bea107c683041d194e340820e8c9f19fc10740838ca6020a325c64b010518de3278082801718dc00546398c72002a4dcc46913711ab619886ac92b70a0c4ad414f8672053a45dc0351175247625c891c914b133c452417d807205f22a9c3310aa50d461958350853f09f414f4551866215422aac3310aa9107e197841e883b0cbc20e42a184fa0a8214ec27d0539016601a805880af00d402b42c180760b0215fc03b057d0af601d82bc869f0cac1a7435386560d4a06bc03701ad2706132892683bb0ce40ee405b807a016a1b1c33306c50d96199836481bf00fc06f4185808206122b3c3390acd10c619b843086ff0a241bf42b3850a0aca15ac285056922be14588ae88e70a2c239442f866e10ba219c33708650b2614382c8858b0a1c16242c7850e0b1a02ec03d00b925d60f1897492270cdc48943b98c2e0ee422b49bf8a8a117424a49bd8cc2194632880829237002c48d865c924f171c30c425b8c0a15ec0f886030af604c40fc892704b518be317800a93770a4c16849b98b9616ca4dbc4d109ae22024dac099032526ce2bc857f0a8207e446649b18a7a12524d7c4070c3126b61f785ea83b702940ed44a7894e086a4d5c2030402024a4d4c0f1045d269e0d282368d5b0bec2a886ad0dca1b624d2c03f00821cbc2e3821a92ef1f144bb49a38b62141a4d0c1a9046d267e2e785ea933b13fc11b499b88361054466499993120e2a4cbc5630c250ee619d853d0af90ece1d985af077126562e482c30771137e3d884df0f5d249e49380828ca31b6c328499380ce04724c8c5330b210ade14282b68b2713842ae8592931f15642918590931b0114172498b86d20e2a4c4c5a5070e11f24c3c53d0c09230629e88c0930b09ac1368092930717bc4c0c5a1071525fe1b483a692fb0d1c2bf497b8b9e17ba4bcc46912dd25de37c809292eb140c0d8497386de10241d149718b9e181a315c6e30c56002a34fc6e10d3d1906370864092df170c2ae84a892db0e641cd8373079125ae2ea896987ee17ba35ac6b505f5259e0ba821a92cb14242fc496386e60efc1ca496187860e6a4afc34905a5257611f88a892b7118c23288aa92b316841c649438526250a4abc179092d255615d84968cf319e4041464d8c9a020a4a9c2bb12a31174249494f896a06324a6c0830d6e1b8c325494b86d20e324a4c0c51271251e1a3843e928b08f413a46af8d5e0bea4a1c45d08f1250614984cb090124fe0ba818c927b11f42d2838e92770a4c1c8493980aa03a249bc109023d1ac6362863585f618d4358493583be058c0d9493380aa0392498c59f08f524be125821a925b0d1c16944df88d2172416184df095d24ae23d859f0bd924a6041825f124f194436d8692924b14442f6492386ea0e62490c55708da12a248fc42106f20ec2355c3750725077605281dd012518b631686ab05f5247622e847a92371b94317491983f60d342bf456984720f7430c44fb8b9e17b20a7c4fb0ad207a40f182368297052c043814e922f025c13b491589da13cc23c4913827e0f74218491186d20e92487c2d101320b3a305c5a9071d182630585970c1124362ce85a30c0d242e42e862110ad242631088dc920f0d9c1da49058b4617ba481c8ff0126240607b8263047123fe0d088f491fb15142bc48fb85860eea47cc0fb11a523de35682fa91eb098411b48f389ee08c2478c61d11df10942e2861491db0dcc1ca48eb881e181a024c239047604dc02448e98b620e52473c76b0eea1ddc472c61d0bed01260f08092808f01240238732891711a424548e38aba184a353c6db0d4d0ede16185c9076d23862ea85ee894f129c30c48df88ba12e423e41db83b604dc04948dd8a6217d246dc375072923661b4838e91af0fc41c846658dca1992338c6e50ce11ffe3ff801e91ab1c3c41a809291a70ddc05d47bf8f7e1be400f48d18c3a1f9a467c13f020d233604182fb0c9a1b9435648cb86e60eda464c3f10875231e0fb88c58a8a15ea461c40f087523062038602917f0dcc1da48bd87fa17ba45dc08300b2192c371863c8cab1aa431dc0830c76195245cc3f7087522de0748045015122d60e0815f036522ce1b084569163003c00c8172915f058423946338016020c31786e50c9918c600586330c6122b614c88ab80160bec31886e10d5d22a62ea85ec8cf3192c3718678914f051c0a28092914b13443c148a38f821f343e388a185260e2a44fc34107ea10fa44ec2a90725) (q (ReplayFast.packedGroup 6 0x299e51b8a830d6a2a0c53586388d8b07c450c8a3715060e3c52e8a6714e61b142d5820b0c6218ac357869b0a8615f42bd83470a160a7a362c1f10d8929ce025819294d705dc0c64a6783e2000410685ab0d8b1b1427984ef0af51b160f8862d0d361b142be857b068e11dc14f46c583e21a160ea818c89ef286451b8a830c9a13dc2d085dd14ba1a7227bca190ca21984365864d01061a54325869b0d0a135c5418a630d8a13dc105862f14c3012c07444f79506135c5318a3709ee0da420f89ff0d3a29f43328a19146e2a0c317819914c2252414f88d694c303c412e823093ff0d041f6843889ef199451b8a83141216ac52e80f10d3a13dc53046c5800e0004106828e83a316dc2ed8a59143229c454181d104a2181c3028a6f128a29a44ff8a070d82153c2a686c5083a1b1c332869d14ba16a41b68a7294bb0e3418b838e8d8b2a0c1b488d9071a0c5c201c6350d8a100a360ca690c96194436086cb083a0da446c838d062e100a503c25114de2a0c5388a1914cd27fe2db85db14b217f42b58a4f0a82189c3268651086a29aa0e8c9ef14ba07443f386210fd907462db8a8314e228642ed8a59146e24e407180e900962a2412b8605140e07442a68a8f046216a4105820d071a18e44ff4a8f946e2a0c05780d70cba199434e80f107da235c188843e95132a0c2ed8a590c9a2a2452c86370d4a19443308a37151e035c1b4840f074616ac301848f057d2a3e3268a83000e0db452f838f0b560a6422f869c951b054c0ff818c94bb16dc5418a711432176c52c85fd149e1934071893901d201140258a5d1513082c106862e94bb1944330864b0d36193426b856b1506189c54680d70c5e252c46c8a8914b92a363ee80cf1506001c1b680d314be0e3c2d587e5051a11741e087eb05860b7c22283b281df0dac07783e914d20f62545ca6908392a265418a4b08c20dac2d54a878bfa2a1621a862695070a0413e838e9503093c13a4a7f9432192c328869b0cc20a7c0008a7d809629ee06b80e494f307bc126827294ef1fcc30d87ec94b71ee450b8886851f135c51b8a571432193431b8a5f0c5e1a9402a8933068e0b54169836d01a60a3c1608a5b0b5529d6363841c94e703c44f14a7184b2038a537c1f504ed29b609780e294d71a74365841d12960c5c46c4a6986d60f3c1c64a6784a2176c52c85fd086a28340718627127203a413b856b009607bc328866101ae001c106836d015e297c2d5845d13c5299653180bf018e29543174a63946e292a530c249045d246e48d80d684b3176c097825894bf192c326869b0c5e0db41c6838f14bb0c5c14f4a5b88c61a7252cc331065e180a52bc281050616aa04ec04f03f20d3404e4a5584162942524c0e301d228dc4f7804b0c9a19443408a4b0cc2292406b4a538bb6104c12c4a5188c226242d54a4f8bb6095c2a48604949728ec525893c949b28ec2408a4b85321a72524c36d071a0e3c1f6829e93d727ac3ca4a438f0e290a523c125148b06fc2fc4a438026007400d86da93d727ac44b4a4186a210f2336c66d02f928fe2a285bd0c0528f621e85730c1128ee2858a3988be11ea51bc36b07c60e3251ac5410a1615ea12cc2590c0d28ce0fb827893d71fbc4f58a31912228b43da4a2f805a05ca516c5310bf127ae3da81f70fa627ac3b98a2b847a09e2514c5bf10d9289e06780e2940b09445024a25899a11ea4f5c9eb0bf1288e50b87b4944314942fc47f980261fe250fc251128928760ba8a1b819e086a4f2c7e113c9275600989d4943300dc01a80e4942f14dc2fc4a1584a6095431b4a1386a2284631686b6941f18e435f4a0d8bb609444754a0b85260b52504c0c507e20e32503c5db11d528162ed89fa94070a3423e4a0187c627fe1f686b493fb0d2419e89f091d716fc47549fb8b7a151430249f98c6e1a9415f49f782ea063a4fac4d3052624f24f9c1610b65275e00989d693a3004c4e849f18816104c46649ef809e03a24f6c05509b2064a4f5c5390a4e212c0b48125023e01b44e880fd0ebd27a63d387b30a5e277e00989de93cf0db41c649e5803a006c009870a93c7176c302823103a213d404186dd0aa127861a088cc9377134c4dd49df8036007436949dd80aa13641a3893905aa0e2421f49db8a1215fa4ecc1f704ed275e00e801b0f7d275600e801b0dc91fe600e87f893a7101c21d49d1803a006c3af49cf865a195416049cd8eae272e11e879a93930fdc08a49c790e613443c649c58f0a1dfc31949c383e6143446648f78ac611b4283481f9342006a40dc0fb0471205e1d983b50b920b1a235c46b0b65204e22a845306ba188a407c8070382202e1918398900f0c841cc480384ca08da3ffc45f0b5516b623085aa89631e3c2888792895b12b42d684b08ff7041418447f980361c0a3fac28507311f6e0d081a50d86024a00fc723003d1e8638b87f48f031cac3ed473d8dd21cf23afc7270f411c2e37e87808e071c3c3ff46ff8e261d7a376c71f0dfd1b9637686e48dc71c6c37146e18e5e1b8236dc6f10db51b4e37a86d28d9b1c14366430d8e160c3235ec7090d791a660198698850f010c143427b8e0209ea164c33505910b1619a82c4858f0cd416346c38e161b0a160c32d05810afe19682be857b0cb415e42c184fe0b0215fc27f057d0af613f82bc861b1c0c186401d803a) (ReplayFast.packedGroup 6 0x1eda55dca1d03210be60a982f90fe12ae605f80c714aa18c2526ca3b149a144c34e49ff817e22aa3fcc0bf01a2038a17cc15305f205bc44242ed85da1fe217cc15313d61d443ea88610ad6188c2fe8629086a298c42688190e5227fc176c36b0bbe0be417681f713da06340c9804b009e12442be834f0d6e29ec325449183aa020c31b86dd0aaa16e424881790b5608343184a9f929a0d3a4ffc1f7147627b40c68193009e1fe63fc85130d3a1ae4326834f13fd1fe62bd8a4d03aa1932202c84f003a004c00d878082a727ac0a985f7080a134426b885915522172202c7c70bf21ea420288630a62217454f87e28d0720d43fc4405906620d4386861d0c361f8c42b885d03ee28cc531823d13b21ea4125824d0bf2171c28485390a4e24642bf857b0c9a0d0429e86830c32101c21d8405079a1fe20a9c1530bed2ade29485f2956b14c429c8ab3908e0074009801b003d2a6e2988a9a956316ec4884aaf86ba115a556c7b30a521eba26fc3c10fc9054e4f5815309be1eea555c12d01c5137e39b84df1556031455687c30dee135c0fb818d04ee064c0e98255009e193413c867f048d2aae5558aad8fa217e4298879a955717f42b58627086a276426b89ef0f861bdc4b2825303ee15fc4de825503ee18ec35f89ed069d137e3eb861d0c361f2c3e8873709ae07dc4ec87c30dee17e428489190af6075c26f80c50eb204940df879a89bf038c096892882a7054c39c84df0e9a28b439a48d1841a0db42d58a5d09e61a7413b81f503de193226fca9f09bd100e52e840289bf1d4c30d874d0e7207dc51587310bf204940df873483a318bc318864d0a861aba0a9c9eb02a6031405f80c703a2234426f8aab0c421dc452387b2955721dc51687ac954b1eb40b7887289bf137c54fc25113b1234654e84d711a207dc5318aa5024a17e454f81bf064a00b404a8074954b1dac30e8776953f17e4284857f0af627b40c9818d0656075401a864d0c96020c35b86dd069e0bac177862f02f215520e8c1d1153e2a9227ac4f504612aa629485f8954f01540c74aa5818a137a551c3e308752a7e2db85db14b2294c05f80c504a228343038a6f13b209dc20581ef1532193432886650cc203c454f81891543035c0734a9f8bb6296454c86370d4a194433080830dba193430280c7017e035c0738055030e0af454f862f05060bdc24b8550953f176c52c820b13c6119424b4a99806e00d407341d1818a074426fc5f90eb61e740df81248493103421d41d194ce031c05f80c50492074426884df14cb013c0fa819289bf031405f80c714ce092454c85f90a12137c2cc859f0506074452a84810c620e2414c829314b71aec4dcc351087d07460e885f889bf17e4284847b03a3074452d861b0f65092626b81f714c6276413c824d0446087c2fc89dd0a1224640c6803902ea19341248a570c5e29940ab817903a216ac3d787b106ce26e2124c5090b3216ec2dc847b03a21e8c26f87aa83a305bc0df81250ed9054e4f581d113de054c54e824911a323443f94a9d952e2254310887c952f187430d88768493135c0fb8a6304922a4e19583310af9298e12789d88493135c0fb82490bf214242bf89bd86260c441c8492d9432038c4ec824d137a298a124c4d7143207dc49c89d9049a192c2fc86b70a120d3c2bf415394ce2a0c51b81530b3a165c2cc859b071e282452e8249125a29dc26b80e3025a04a4116893901d2012c54b86a115261ad2496ca6112592a6e29b8880925b093c4ec8277127203a45368189087a17e41a885090d7611ec34f829e8493054c2cd8a5d071e16ec51b8249125a2a3c54cc72d0c361c82547c93914fb2a2432586510d6e1b2c1a8841f087924b62dd859909ae07dc2fc827712721424126847b14fd0a56144828b0b6509260a9859b14ba28241c785b90b76165c2ce8a7709ae0924539829b052a07c453f424989ae092449681f114f924b650c864b139e1a6c51d829f00aa24b2124c4d7143228dc541869d0d6a193434780e3151e2a54124822c952b07c40e6c1d30319054e51b8a831432073403f893901c603a4096812f01a204a4025843d08760fc41f6815304ee07dc346c3510d761ae4318869d0453082c2ee81990461054e5418a7709ae1a342d1859f0b4217741c786b50c5a1a3c31c869b053e11ec2bb818d0492054c114468d95062a542d48231045a2a5c35a81990492002c3464a978d1e092254aca83071e2a44479820b0c561a6c549ca3b053d23ce47985aa95231ad431686390d3613de10585ad053d07360e684f7151307bc53dc24d04ed13de53380e9009624e40718a1909ee2922533c32b065e10f2524ca371506192c32686510c6e1a6c35b86cb0cc2298c52e8a490bba1a72531c36906da035a524ca3715060e3c52e869d06a20a7c21e845f083e16ac069820b0c6113de074804b1272286454184d703ee17e4284857b0afe0cc41a0864b0c9a292434d8a63053e23620e6ca3715061f7c53b84d709ee07c453e81cd0d3a1b161a083ed0afe0c641c841cd89ae07c450c8a3715061b142d1859f0b42297453986b5039a18e40cbc19702ee056a4ffc1d50af9073651b8a8314ba1ad434784d703e22824071818d049202bc0e681d304511b16363865d03e2135c50c8a370d8a0da41b6841f14f627fc0258a6694fb150c535c9650af5))) (q (ReplayFast.packedGroup 6 0x1e3c2fc85370ef1049e1bc85b2813b171c30a4001800217dc3cb40018f121e5c000807d945a1de2000c0010ef901362e488fa80031ccc3cb8001018a0272000c7930f2e1bbc3c280010bfa16dc2ed8a4f04a22b2450f86270c0e10d4360891701d100063cc861d0f1a049c0f58001049e251404e400180fa03a40718a370efe1bbc3c2864d0ca218ec36585a3000201341a38947087a0fb420f869d06d2034c4e2820b08ce16aa0f5c9651231000631b88bb0cbe0004011815391b2035a093c59b141202763aa8a470ef101f60f98a7a80bf27ac0a982f902a61fc44f581530ea22184112872b0faa213c02f809d018a1dd4110807d00ee049c1278a0703da1edc08f81250d0a03ac0338885012607ac339889b0bb6294c303887b080e0ee422b46738f6e03143ba812500e2047c07581ed0ad619cc43d83b908ae263c21184048ce7213440c86730b3e17742ef847d0532284456642218ea2031c05f884d10321ca4110889b0b6e0944362827684431d4406380bf109a206439482210d1a1b165658ac68d1b1d4406380bf109a20643948a7b04ee092c34285c7110a2b1402784919576039a110c56b0e56213c42687290b6a16642dd85b910de22342ae813d10f608840fa81ef0c961adc3428acf1109088613b824b0c2502764f5815310c2089402f87510faa27bc04e812714da093c5038ac91272038c07481ed113620bc06a8129030e0884563886f127224f414c8491087a21ec1dc866b884a115a248c82f0ad60cec1a885930d762234352845d051f0af424b42218e56213c2dc888d0b260d7c0f58092813b27ac0a98861044a017c3a887d5109a2064394809d04422a242ed82510c0e29a43028a1f13de1944360866101c6283446880d6844327ac0a988610ea2089402f8ac70e5221343ea856b013a088443d889b13de1cac42783b908ae109443788d905360a3c0e181ef14561dd41b187b687730cec1ae882f00aa282a1b1c42701260bb60338124851f213440c87290c7618dc35485a313ea20bc1ae8457080e109443783690746244406982bf0c62117410585aa844327bc071893901d2012c5448a48813b16d42cd85b70b7616e452e888d1272027209ec4251166261430b409d9136157443789ef0ad621343948611084a21ec51b8a7c80bf1d443ea889303ee28ac3ba8a63109a2064394828f017e031c08f812500be1a1444282210f6e019c04e887b027a226c527825114de2b1209ec751018e02fc0fb872b109e213440c8729027a024c0e18ac5009e06440738175019e171c497413d884e04f41dc409d818e02fc0fb809d14f62b12110c5bb10de16dc44d85990b3a16d402f889303ee28ac3ba872b109e1edc038806700da2614110887b084a115c22a83c106c508860fb8a63109a2064394809d146629ec4ec82210c6e2b0c318428f8ea21f5444981f71456298c42688190e5227bc17685b70bb6293c128828f151d0bb63a887d51126213440c872909222b1c14781f713da27bc0fb8a6314760bb40c645a38b4217742ef8a5d0d690a3e4f781f714c61b145198a7b146e2764074892d043e18ec3268223009616ac35a8a4b08ce0a3a248c89b13de07dc531884d10321ca42cb859b0b7621bc53985a310f6109422b845506760f042be857f105e13b402a84910321168e3948819109a166c1c78a5d0b7627bc0fb8a6313ba29ec51b864d149a29fa112c9eb02a6089417cc4d1158d08964f5815310c21f5417c87f10ea219ac34680c50eea047c0758125024e01dc03e88930e56213c1278a070d0a09d40f688850f6e01c4033806d012607ac112889b0c4a176c12c860701ce101c20d805510de20bc1e08812844b1edc07580c50eea031c05f8893109e213440c87290c3e21ec33985a30b3e16842ee85df044a23cc318815102b61e0423d817901fa006c284888d034623da479c6bb0d5e2b341f6838a8ce7031c05f88190e52295431886730d7623cc2d38acf88fa2b3614c8293071226e2479c231033a13c422f88f3070e11e20f5c72b109e16742cb85b70b7208c444d888d032a26142b0818303d51a3603b8893109a20643948ac91136187c43d8a371556038c53687f9127203a4094843b087a012c189868c959316dc5384a07849e09da335c7510cd6281c06280bf018e1dd408f8125158e1dd442688190e522b243f88acb83ea07bc5624ac98e56213c42688190e5216d42ce85990b6e226c3f881f503de1edc325863700ce01b43688631130a2b0c23d847d03322afe14c851a940f224c503884d0e5221ec30f87f1113627bc0f785b70bb6287c1288a8f8d82181a503c84d0e5227bc54787f113de038c0f78a0712722afc074466b8cd62b1e442868582de1eda335c7510d0a1d440628775023e049406380bf0cd62b1c0278192925f24bc5374ac7818e02fc42688190e522b1453d87f0958b18ec31b863108c2295423e85dd0bbe0a6435a466b909a206439485b50b3a16642dc87f104f209dc125824d04421edc0368ac30c6218bc31b866b009e05f40c84ac382a2056c3c08175158302d410d4685912621343948ac110f6187c3f8889b145627bc2db85db04a2181c30286850d812b06426872913de2a3c3f889ef140e038c13b893901d2093455fc04b14912a3e51b884d0e52166c2db85bb14ba2a3c3f84abd80e20c9a17cc15305f2) (q (ReplayFast.packedGroup 6 0xfe43ce83e70d8a0fbc1dc415989ea05643dd87370f8e00041078ac3159727fc3e64ac594661f42561c9cf0f861ef4288850f0a2e1f44561897b0bde260c3eb85d30c3e1a743e586b9159a26e2561c9cf0f861ef437b83ef07ce1f2c30f87d714ff274c528c8cd1497095413a49d383de094c139420f89ea05643dd87370f8e00042f082430bca17a43ac879b13fe1f34288850f0a2e1f4433b812500ce01b402d812500da01c415b811f01d6019c3e380c7017e1f3428487bb0f861ef437b87c50df2002c0a8846114f62a3c4c4847d01ea228c14989ab12ee070c2ad820f0fae18942db835d14a2163c0aa84e1031a1f3c0fa8271092e181c15c89d3082a0b7c1e087c893a71abc35288cd08360af2107c7c50df2187c2e389850f96274c30c400b8f861ef437b87c50df218e400586b5041e0f341b589d707160f6423b84070b5616d42db87d70ab2261430c46778f361f0c3de86f713de0e344d985a90b4a0dac1b686b50cee18e40a88a8f024a047c07a806712ee070c112819f02b603a40718187025a09da4ffc16f0f3513d60ac87c70002292c3e884f509f617c43eb83ef0c3e1f2a27ac15900021f1c3dd87370f861ef437b82430eb21e6c0b787cd0d1a13d42cf85a10bce17442e98479071a009c14c89fe89eb1cdc52587d10f7617ac1f783e707f21f2c30f81cf8fae1f0c3de86f70d1a073c05f80c7071213d20e7c68d0b6e1e6c3e187bd0dee27bc4d989390f82073c35a869d0c7202ac54787f90c9a094c302853d0a9e29fa547c7bf151301b409241cf8f361f0c37b84eb08be29ec54484f90c0618140e78a6d033619c6338864c951314f42a58a7f8f9e29f62708a6294f71f14092811f00da01c43df80fd13ad298e2e5846f030212aa525c7bb03ee09e439b87bb03ee15fc3e187bd0dee292c2d085e70ba2174c1c5838d004e0c4405f86b50d5e18e434f868d0326015414f4a4b8f3617842b586290bd6150c1f387370f7610d43e187bd0dee0346068867382de1f32068c1f70af629cc34680d1017e0e2431c89150d69034634681f714e627bc49c80d101c5056600081590ce61d0a4d9c29b127919ce39c823f0baa17bc1f787470ce61d3430f8a0b0ea519ce17c873882b30004339815910ba20cc3fe870d0baa1f8c11f8a791502273c2f685ef0c760c6c4d986b507ca0f3c42b861f10c616dc524c25112e126ce3f1823f0baa17b428788138f5219a60b7885889bf19ec0ff422b8a32069e17d86d482b3175449787ed0fbe1f6437d81a70bda17bc1fe83ef06360f9c3f3861f0fe616dc26f86b50cd2095c05f80c7070a18e410585ab02b208bc115812b01e1137e28788fa84bb05bc3f441a78df61f643ef87ed0baa1784120879d0eb626cc2f4816f0fd2143c28b81a70fce187c3f985b704ba02fc0638a55023e18e407586b506d60e2c1ec8293080e10543ee84df102509761c6836b04ad069e28486fd0fc21bec3ec87df0fda10d431285fd024a047c033806d00e203ac0d3809303860974523c04f087e026c0c9469586d60e2a12ec9b9018e02fc12e843b087e04bc20680e70d3a015435c8350834f03e407a89e50e1615640d384710a0d09763268ac5010618bc2ce867b0d2a09745468230937328dc4f7893b0d3a1ae44dc49b38f3a1bec3ec87df0fda17542f583ef07ce0fe43f3861f0fe61b140a9c15304af27bc34e86c7159216dc11282571272038c0748607009610741b488d901a62a42362c7df017e031c1c4816f0d89054e37d87d90fbe27bc56485b702a6095c2a6c54d0c09054e32686371272038c07486810cbe012c51c8a5f053e001c0a9492f8baa08fc53c85ed0bde0fbc18d83e7125e2a044d989cf13ba27ac30f8a11940e282e1288274940f1cb440e88cc93d71c8440888cc93bb1c5440288cc939f07d413c49b3866220e442289110c3e2142497c5d509da143c4888917154a24bc0b787b8925f187c0b787b2925b27bc50c859d0b3616ec2dc822b071e093c3258a7f139e1adc02a835305a5245e44088730c3e221a488c5b704a21812339c00105f219cc3f146b18a821812200c6b1080123ee3f4816f0f3923462e385b28d8b1f6437d87e90d1a13d63628478877317542f583e711a22a0c2a183b909e923ce21a86288a870fe428a85ea85030a0413e838a89eb03a4027804b127223cc27a82fb0d3a18b436e86a30d721a6c1a7829f0af215fc1c788d903e2061c2cd85a5057a125c2aa44f581d2013c0718939153213d41058467033213e42a188fb0c961adc1a7857f030e056a47dc12d025208c227ac0e9009e012c0718939153203440f88a5f0ff204b4094862b0d361adc14f834f071e15e42d484f491ef29cc14f48f38b6e293c54c893901d22b240278a9f13650ee62ea85110bd60fbc1f383f90772234619583310af10ee63468a99077202fc063838908f20a0c362c45f11550ee63468a9915060ee2346c46108f519ce3ce816f0f3a1bec3ec87df0baa1fa428885eb07ce0fe40b6816908f628ec4a084810e1616642d2829b01562a421dcc93901c603a4025804f01a207c423d8a3b090216642d288cd0ff22a42068c57f0af60d3c35d86b90d6e18c434e80d10a86192a17cc23f1465089650c8a83119908863d286f30f3e233203ec83d10121c64466400193d6017c3bd80010f2e01f43cb87930992) (ReplayFast.packedGroup 6 0x12242fc41e583ca079c30948c18d460af2456c355064d204e0ef81630361046608a811902560184323864c8e1f0af437cc6a50d5d195624a849302f6195415e46c58096030c074463381aa034c319467d84060d6c4c846778b3e11e2339c5bf081e180a2f3c51112b916761f385ee8ab705c436943d181b60dec1db436387de230a09ec23f0bd9002e00584d1027a2b2a102c37d0b6507661fe897a827b002c26888130002002c268813d0baa0d8c2f385ef09a2135c3d9813d07de0f9c1fc855b0a12175426d84b503b208143ee87f30fce0d7455785b71182162a102c5d5139e29e454082210b3a1ee20ecc509098a136c26884b507a21eb43d885c308d21574255858b0b1a0d840ec82048cd720e44ee45e78002002c26b8363125e1e722f1c3ef0bdd156e268813d11510d8e26884db098a135c09e85d50bde17b41f783e707f214240bf825d06c605bc41e880907a208ac2ce888687a312d4414887f138e0d742ae858a86c724bc12e417f82de22020acc3ef087e0e2c1888350827b08fc47d400b827a1e6c09e87c700021cdc0ac85a106c6178c1c6800b13061f0c3de85d30ba20c64062862d0d6e173c3eb87bb139e05bc3e685110fa205fc56687ca86c704f400081590b9e1f5c00587c70f7617c41fe83ef0f9628cc3e8817f0f35056609e879b027a00043e3800b0bde0fbc3e583fd07f20f9c2f687bb0f861ef437b8159039e1f5c0bf8ac4839f273c53f41598a1e19ca005c13d0e6e1f1c3e187bd0dee00043cd800b0b42179c2e885d30bca0e341c580bf018e05bc3e680d18d1a22b2005c13d01a21f4400087bb0f36090c3ac87370f8e1f1437c815907a21f2c0b787cd039e143c28b85090bd219dc05f80c7024a047c038806701d6002c53d8a8f01ea25dc4d5855b0b220d744c488a2839f04f400087370f8e1d643cd816f0f9a1eec2f583e707f2073c0bfc13d0eb205643e286f90b8e05fc53d81250ab2019c4c2861282ff1f1437c85c702fe22cc4c2861482ff171c00c87c50df21094213836301be09ac0bf821a87a31eec3cd82430eb21cdc3e286f907de10fc2f5833b062a14244ff87cd0a1e19dc05f80c7024a047c038806701d6002c53d8a8f01ea25dc4d5855b0b21002e0a8800a81a304f400087bb0f361cdc3e387c30f7a1bdc0fb83d10afe03442d085e70ba2174c1c6838b017e031c188816f0d6a1f34346863881a304f439b87c70f761f0c3de86f70002150c2f583ef07ce03421e8c511159504f6000813d07a116b6097843a87b3198c36743d18e861ce411f85d50bde0fe41f385ed07a22a043a0873b14f21b9c4e788cc87a3143c3a4815382de1cd209ec15302b200043f182f90fc608fc42e8a81139e29e42ea85ed0bde04f4409420d82de1ea209ec70d1066020c33a86370cae0c6c11f87fd0baa143c46683eb07ca0f441e98857027a115c0ce83d9045e169c10680cd004e11f222bc20b0b590f660ce86c5045d04f638788350b6e16ec2dc886310aa04f442d43c7841a0db42d5425783aa072c0c642018baa090445e41bd83961ab20cbc45f08f1054e00085d502b2054c1e381bd0bde08fc12087ed0eb61e740b787e90a1e145c0cb83cd06d60e2c14987dd024a047c03880eb13ca0f642038aaf0fce102c20487f30fca17140ffc5590c21065e37d87df05021abc32f819703fe01dc02789ef017e031c3188a550b762a820ffc2810fbe1ad433e86af0f3a1bec46681ff14e6080405f8125023e18c403680eb02a2082c52a8461151a056c118870b0b6a05d41258ac084031fb43ef828115921fcc4dc82010fcd065e1408257017e031c318820b08c2065a12bc281071a26cc2d485a506da065c31841bd80020fe41f383ef02a60f1c2ea81bd08ae1f7c3ec86fb0f3a1fcc2db866b04561abc55c82568cd7143c12e459d89da244222bc5d50cd60f1c2f489cf14f22a0422b89330b3919ae198891110a116765408a79139e0fe41f38a10837b00041fc83e707de0ff40a983c702b206f43ef87d90df61fb43ad87e70f3a080405f80c7071205bc3f4850f08fa13d635784610c6106f62f483c7139e29e454081bd08af0fe41f383ef07fa17a42ea87a50de61e7c11086370ca213bc278850f0cce115c05f80c70c6203c449641bd8bd2273c53c8a8109ea0fe41f383fd078e1754499859d071205bc03e866b06560cb44228763059e049441081bd06ba237c2c988408cd705bc335807c931f1bac3ae88cc8cd719ac141847c8cd72a64466459d844a21142ce816f00f916762ce838312791676384832f06520cc4196838f0cd611dc2ce84930746210441b813d8aba04f2335c38f08ee0a4c2d588210b760d74335883692670fe41f383ef07fa17a42ea82f305ee13bc278850f08ae02fc063816f0eda1c6408f86370c6203ac496c20b045d115e50c892d0c6e194433384570b56082c362c20d14c218c227ac3f907ce0fbc41c89dd0a1e2a9222bc5a906da26a21e3c2f90f3a083e288825c82a700042ea81590bda17ac11f824107de0f9c1fc87df0fb21bec3ce875b0fce1b1410787ed0402054c3f942018dfa1f841e3820106760d743ee805505aa0a4c12e420188ae263c1008362878f13d422b845506760d741ab83c70fba27942e2805512660b4c1bc80cf05720eea27ac42313ca0ee60388124841f17542f6823f0bd6)))) (q (q (ReplayFast.packedGroup 6 0xc4c21e46a9953617e2243c37b090d18e601882b28a5b18e4354409181221e1a19cc2bb07450cde28a85f0860f01b40914305926217aa17ec399036b0a342404091836a024441f41b582de1e9a048c091066e1f142ea81b5124a08fc3f04091867208dc0da8337060a024418382fd0fc220ec3b2881b02be14b40d8483b848628ca19cc24b06721f8219bc3370fc1043e087843a866f213c19c87a704960cdc4298307060a0bf412889d7106b092c11b87f7837217e219cc9d903690cde19b8339124d1b0e2b583358c4e17da199c16b02e20ddc14441cf88c2056a0dac7a7066a211c1998339036a163c3f081ed04f21f840e7884f060a0c1c17e823f04861b0a0dac1b5109e073e19a85f8836b06d43f08305060e0bf40e7823f04861e9c361c9d70d861d92243c0fb090e206a361c16d02d21b0c383c0fb0c2f0ca411d4487842602ea194c1b70245073e3c38b570bda17bc243883507ce1e9c41d861710a62d5c2f7831b0fee1c1c194816f107e143c0e744878f4e0bf40b48b5f090d185e19a884706660cdc19c861f0b22185c0f6824b04e506d63f08337067206d4429884b0b8e18645acc24b04e9121e1cc8395090e00c416d82b290970c14183833705fa0ce411f89c113ad210e1f788238526260a0dac4350fc2178419a884706660ce42fe86250b2207b413c8307060a0bf411f89d704861d943d381ed04ee092c0da816902da2d6411a452d82d205b43614335908e14b43d3884b107e211c19a8509096a247442184e10902208c1468b5d106a0e640b48b5f82da0ddc3614b5d8526120219ac84b16ba20fc284833706722d7c429891d10860cd42e182110c312d7e4258b5d107e142448e88430a12211c182878710962d743d38aad164a173c41f84d10fc216dc2f585ed0fee2d7c13886070c0a0f3c23d848108be0c5c0de4b5f927e0cd25aec8470a5b14b43d34b5b830a086a5acc0fb0d852d5e1828307066e0bf419c85d50b9e275c4e0885296ab005c0498b5381ee047a5a8c793136e2242462c7990f2223143c94b4f935614cc0e0466d8cda28525a6c511133d18ae01182cd0c552d2e0e0850908f52d2644188910a22225a5a3c78d03ee21da25bc4b7168e21fc2608880968f12f42668888896f1e3c3c984b70f212d16288848092bf226443c861f1121014e029895e9687047c091809f00e926ce06389b293cf02fc4f340b381a602ca5a0c07103812cfe3878492936b026c4da4b3d85262baa59dc60703ae180a59cc04f01cd2cde04186dc966b03fc11c4b33815a035a598c6510cc2035a597c51707e617c2032c35b00c92cb62e78aed09f617bc28b83e511992cae02a80e6965305a43c0c16d0f012c9e0f2821a964b14cc2918404964703fc09145578352148c2ab8506962b03fc1f04a7b865629ea387c27f0e1d2c46020804309590cd619a8339095908261f7897a840f081c0448208952309f4548425b94b2096a4e1c1fb1385297e5418a5e95fb0cac57e46c1865e1b020e8c33103a12a562668a94961f09f458849fd865e27f2562c5bf161d2abe1988aae93230cac4c8499b865e2b12319c0370c65177e197899a81df177c07749f1865e27c2387c32f0e1d18ae13e862a940f214450349eb908a27aa4c7c763131d271637789c492d709044b54953896e254a4e4c5d30b39250e12189c8897712ec4a14add8b8a2b724f4caad13d12ad62e68b14891714a42454aad8a4e2ad254dca9b1559277e3d389de93af1f144eb49d190962742164c04305910b1e02182c69633214c0098b189643058c0c24b1f89822c760fb818c963706a411d4b1990a6007400d86e095fb15dc57e4b1790be0dcc43643af88ba12ec23d406580ca00c40dc832687570ebc1d582de8e1f103c205870e858b010c1624b1586f6036c1dd4b1381f6048a4aac4bb08ba2552588c291052e22aa587c40f11d616841d14b0d84ca184a585c37f0b65050e3098611028610ba584c2410eb52bee05a8afa8a9f16f4129854f0c092c1e28884fa960b25d430c4b03818a0ff41c64b0186420ada1eac3d501e52bfe2de89be95fb26442b984f895f704ec06f4af988461852015c02b056d27562e789688ecb1d944ea4af7857616fc20784930b3e180a57ac37315e70ef41ca4af1909614bc29089d0824f17140934aef92b217aa576c5d10a1e17b2575c38f0b4a11e2574c5a708f52b9e205843a89eb117c27a4ac987d62b22572c10f087d18ae315869b05392b8e098843c95c3186c471c5c311c5122e26e848a95bf1f4c26b877a95971f4c3bd84d1159525e626e897895bb109430f861095b715742e186110286184a56cc099087903e607c83e095af0fbc21d4ad58f9a2b4e288857a95a302fc063862e959f0f9c4664acd87ca2b262e985ee958b104420488cc83cf079c30b4a8f951e11e2150c2a105a92b0e129825511992b0614683989573143455c49c383e6270c4668ab98ba217b2557c5490a8223324dfc4b7137d254e2df854512a52a3e2cf85ea951b172c0c0821a94ff0d1c21e4a7b8ae626442eb860493bb175c4ee4a1186d20e8a4ffc25303e609da4f6c373072527862a289fb0c12175c4f849dd8bb223324dcc46d0b6526a62ec860293230d344f049338576124a497c139085d07a60f48566925b07dc4f649118f8a149429a89d691f7015416a44898732) (q (ReplayFast.packedGroup 6 0x3c44f1820b01ae2b440714a3d94ce15ac2f0843d06a21ae435b867f0c96294c123484b89d622d2294c439058e0fb413b81f503de09d45338a9902162eac2948413086e18ec1e586051096205444189f109a60a4c48a484b80aa136c49c838905a914a62f085290c0e176c12345298d1e181c1e5c5d717261e7c50042c784ee07d40f782751766299c54c856b021617845f6843b087e18dc328864b0c9a103c19d86a50d161adc12385db058e0d4415e82eb05de0c4418a83cb0a520d0c302452989ba220c25e848089bb13141c8838b15a216944ab43cb83da14a41e584e3130e163a1e5c16f0f450b1e2ed827706760b2c02a83cb058e0cf42ed8a9903ea07bc04186dd0c961b442b585e10c0a137417b88150d8720242a8851b123913762ed860500aa2a640fa81ef0c6e197c20789fd076713cc1e38aa0858f103c13b81ed0a520b1c0b787aa858f101c302853d0b1e13741638b4f0765008612a89ff087610fc4f38947081e0d3450a865f01ae039c0718021117517fe13b81fb1479161e044814c887310e4399452f89da1ab221cc7470d861d3421c824b04a21cdc11c858707e217e439885210a5e2fca2c3c74f0e8e092c1288737046e057c0a987490bee17fc4618745109613841618c05170a161c2fc484b97aa1d2a2ffc74f0e8e0f2c39f8bef0e92230c0b887450e7a173442544398e8e1d3c373873b0e8217840a9874909a22e9c1f8873117821cfc2ff874b087213843a282c3180a0d7e0168b85024604941af813302992f061498bc108fa167c3034ba78e9e054c3a484d10e8e1cec3a085e113321cfc2ff874b087213843a282c3174e30162e4818117121cf25d3cbb5170917fe2ff8ba6980727643994b658c7627c435f8b64980314545574bff8a72279229ac5350bf12ff659a868297f70c6c27683e70cd52fe60ec876a800f297c00380d7081e2364189829e97ef0d6c2c74b9b84fe00245cd80d68cf319e40fe4bf587da0d0421f4a3d93fe09dc5ed841314792fce07f8b7889f327744668aaf08be13e23d3c5390bf10196393885302d2206c4d08239046e1d7c07f80130a7201943d3499394f61812036c993024a01b439e4bc78bb2102c3034317862e2f1a503c1f503de281a5f8c68d08c217942d54951897225425f7c4cf13312fb6209843a94f709dc21f81cb14f52fae13b809b087d2fa6198832f0c112f9e46f87ea97cb090c13a43439322154435686df068618ea5f1c3f717312f863db823f0f352f7e18a81a697bb167c23e4bbf8a8a2efa5edcaaf13ba18125ecc0fb1636006a5ebc389179f13d423e4a7b8136020c53d867b03f92cfe04380748bff117425c840b11be0a4c14c85ff0c0a27ec2a58bce8bff175c2ff8b3e97ab259448e4bd38f6a2f460b4816d0ebd2f3e48e88df0532069e0d3851a974f181c30485d70bb215145d3402f805e0aca296c52d057d2f362e78543155d2f2e188838a97930a644c58bc7863612025e2c0ff023d2b162d9845b08f910e61ce8ac5173623ac19682bf0bae176421c86a307da1a725e1c29b08f92f06209840b052611f44cc859f08be0fb4302869d04ee095c0fa864c977f12542cf8a3e977b0d9c1d141d9848607625ddc12d07490f7e1ef837e9773237c3c74bb7813610f25dac33b087d2ece2058aa297630aec16847f585121fd25d7c6050a9e152c4f84b2183be2c825d6cad903252eae2fc85f70a52189a5d4c16317450ea601b803b07512e9e13b8313087a07d45094993802a03ec4c98092974b197c50a41638436058c11b4ba3843608dc0ef8184974305ac0b8870a8ce305b43d0422d848625a20cec5ab045a08bc22f824d0ce206725cfc43b06260f8c34e4b9d88be13b423d4b9b881e28424fcc32d13f12b1613f8ac510011be601b803b12fe1c4221cc40f11d62b144c584390bae176415f83110df12e66121897a972f18dc50a8b9583de09da5c9c5f70bf214c43134b91837a09da4ccc293133224ea5c7c09501252cee59d86ad0c052e365c5890101252e2e2e5818304c2086a5c4c37b01b602ec4898ab4970f090c11f87730f6a1f4c0b4816d0ebe036c47c484b86f6036c42580ba830311bc0c04b85805200c41704a29945222625c1c06902492de6009801d16f12e0616082d096ff10a430c4b7d836607025bdc7b50a66148c4e84b7980361cf22cbc0130036007437144af8b2e178a0c0c181095d2dde23582ac96eb10bc30c48a18b3622825b9c4ed0379158e30e861088db158c23684b296e3005400686ec96df2dbc2dc85bb10d12dbe43685c111150b5e1ca82d707312db630d85f696d7099410d4b69823e048c09a809f0299286e0c18a1a96cf136c268882896cb0d4421c42ad85620ab41868b63803600741424b618036007400986ec96bf14d42f94b5586ba2d525abc61d0c3e224a5aac55d09c2162a5a7c0cf01cd25be270896e956f186c55b4a9b8ac2024a4d5c12d01cd261657d823891c7238c2ae82110959249e21f83cf083d20fe1b9883e812302445aa490381222d3a009c0910025006e048801a903f024440f401d812200720edc09103b5229e0488984913b02444d5404981220122429c0911205024e0488092909f0244453484b92260ed2423c2af0735155e2368556907f0efc44e47e18146016a3e2c14702491e9e31385fa8f0f0aa41cd43138876) (ReplayFast.packedGroup 6 0x47a4ccc1f7146a2b0a4c9c16d0e0e007a4acc4c103ee2c7c0c9817b11af013c02a8a9e917b00d401c8190902705a45b8816d0dda03ec345cb1301b3047c03380488177036407a80ba8cbb2bc42fa462782c20a2a2ffc243117915ce1b4833887af0f5c1b680f288071de40b681690db5001e010878d0bfa00843d684030042001c2e78bf90c0a14543e5823f12f62a044e989cf17f617b228ac1690ce211fe07d8b69162602ec038837d17b1100e5c9887a800f008443c8021000e0f2e0b787ac800f17f40108381000e21ec3a3825504a6201438a8839138e21cc1e589ef127a0a6420183e7119a117c287847a8807252c4f382ef01c50f2e2fe80210702001c43d874710e6271c4d988050e2a20e405f83cb07f20f9c5eb43cb8bfa00841c0800710f61d1c4e38873131202fc2e782510e2a20e42f7899f071609c423b818d032616ac02781550ca628521dac69f11ed0d8e07f8a42804317f41c0802085df00dc598419f818e2982078c37b01b60ed2010c00701e200840cf41cb8b9622320c5c05509b6064a010ca9904a6095401087970ef21dfc3c285cf07de26b40b7878f06c6279c5d9843f05de145c287809913321aba010c18b07e22f8c54c802083172a640e5818b076709443e987730496206c5e942ef87de173c5d98209119a0b1e28785ea8413145c2f5418b87de173c1298255049608244d6827114b20d8c4f38281176610fc18a82c705de013c59c818b0326033c0ba84c50707086c2e585cd10d10bbe1298255142a18ec32f86bf01ae2cac1a842c78a1a26420e5ca9904a609541288819109a1cac44b87b70eea00843ea83ed07c6072c16389cf04f228cc50a88cd0c76197c35f82ef087a103c56384d108be11f41c4838301c616ac05880d685df0fb4177893906a10b1e123868b0ca2025442941cb8a9a273c4ee419f84a609543a0873b0dce1d443a787330b9e0fbc10489ad04e21cd421f831502de1d2428884d117de143c0c9809916c903c60038625058e2a640cf80f107e22e640e58896833f1e5c3bf87850b9e0fbc303840b033d03c61d9827504ee07b40fa81ef08fe2a645f483cb0c0a14f4078823f08061f42078ca9917d20f2c30384130ca21a2c40c88970396091c1f680f088ff087413b81ef03ea07b413a8a9917d20f2c30286070a7a104c328868b048e11fc201881088ff0fbc303860504ee07bc0fa8a99135a13b44f88439862a10fa201c3ef135a14245da85908797173c40c889703960fb42a643b3953227643cb877f0f0a173c4d686070a2a102c2ff42c78e821cec37387510e9e1ccc2e783ef135a1cd4573860517d62fb460084ed02de1d242688bef0a2e095c5b2419f97da264a032c1e3116901462018958800f001c5c987ac808f14144094007858e0944125819f07e2001c3e987b500ca1dca003c2c704a2067c2fb86270ad60f8c1f683f108722a6412982550bc2299c00383b3008e025c1e580e8808f178421c82c704a209541298a99033e0fc42fb86270ad6299c00383b307da09e412389e30d121a3c34f865f08fe2a0c07180e91402014456c8047081e035c058836d0b560e3c22f829e88ff299c1f683e315320f2e06380bf07122eac23f43b38ca219e4345824704f1001e2fb86270ad610e400381f5009e064c26886a8800f10e40cf83f10bc20b1c1288a9904aa094c53386510d16091c13c863b0796285432f869f07c60fb40fb857301c603a4112893907660624025843d000e103c22f893d01ae0e0c2d4c0b10b5515ce21c819f07e217841638251153209541298a670ca21a2c123827903ee18ec1e58a150cbe0f8c1f680c7017e0e24177843d081e035c073818917562e4c3cf8bcf0f5d0bbe1c28a670c761afc32683e307da10dc1a883b30c06136c073818f1736233456884f302aa16aa0cfc43915320b1c2f0802184aa279c533843b087e103c01080c501c603a406b80991749008621d840f087e279c12a82510042026404d80e704f2035c123867f0cb9008621d840f087e299c4f3828104a609541288a150ca2020c326865f0d1619d406b824701c6039c13c8ad1004219e41d9818705de0c440cf838b0b5216940ad4021946600821d9c63b0d7e19e402a8350858f0ecc16384dd912209dc17bc1f70f290b1e1d982c708721dcc1f880c5087e26f41f8843f17d62fb45d9856b0e4a205442482f712921e521d9c2c70872178454c83b303962ecc5f483f107da1d742ff877083972ecc5f48281087e072c1a085fe876715ac21c8a99058e17840e583f117261d5a0e5cbb317d20a040e58bed087e2fac06288d7137a03a416682f6858f0b1c19a41cb8876103c21f8bed05022fac5d9827717d209d451e86050ae629ec0e58b970c9a1a9432f867f09ba01544fe83b3048d13765f4864d05020bdc177831106860af426e4a3d850216845e5854c88ff2e4c3cf8b930bf21ebc28484f508fd278e2f0854d17261e7a4ccc65f15410b1e1638b930ef115362ed85d70bb2091c34786b48a53134c4cc42f786a21ae435b869d0c96175c2a642c78872299c54c810b0bc209d413b81ef03ea0b1c1f68529147a104c328863b0d160f2c1238bab153215ac2f082f70d872e4c3da42f78c0a299c20980830dba192c36880f105ee1b0a078c60514ce104c32886670c6e197c326840f176627c45d784f3078e))) (q (q (ReplayFast.packedGroup 6 0xe043c583df06d2252c4dc85b314ba0fa40d884690bf214e43c78509148613e40818b8e866b037419a88f70f221514304840714c122f6282816708e512de45e8754866b0cd455f8a39019e03145418a9913fe03743c287910b9a15145d4824b0d8227ec3048a6d14a10cd655f8a3901ba1e2c06a81070b6e2afc0628a83153227fc5b580dd0ad617f43c2878b0f22252c2a284bf07d217e450e8509147e23140fd8a50820f1e5406ec9d9020e16dc2de888b0bfa28a45b58abf0ad6092c12887d301ba0cd21c1c97f01ce015402789f885db213c176410793b209441c185cb096e041c3e944b78706172c1258007157e2dac25b80dd020f135c0fb8abf152606445b585e1127d037611c80dd0ee62cd42fc899d13a21e9c3da40dd8b96042c4a4882d05860f041e8891f020e037409f8994896f092c11c83830b9607dc57d821b02ea12dc26b818c896f0e0c2e58381049608e41ef85b308d22bec10d8175096d0f7e05c83de896f220c2668b1c870709441c187d30dee25643e743b58026007414a438384960e0c2e68ba9019e094455f83b5147206444ac866e876b17345d480db17a50e0e1258237164208e455f81f715f62dc425b847514d2135c37c8a9312b20e0c1b483b5018a1dbc0af817110361bb21dac9ef071e29741da8a1492b3135c0fb8abf04aa001c21a85450af615f418a895894d32dac4458545098217e40fb8a68896f2dc4125823716422afc11c8afb04a2094c12a81f70ad612dc55c8841070621fc51a8b7f018a19ba5bfc36913de29744df89f907452ae655c8b6a96e324b455f4b6b8ad605f42db87950ad605f42db889703ee2dac3e98251047e09ca5b5c56b02fa16dc44b883b0ee617f45148b698f6a121c5e84abf957e16dc3a74b6587d20fec5b24abf8ad62afa4acc32b12b101b60b4806c806b0cac01a4b5d899e2d725b2cbe917b501462e7805086870cc41a148d794ce2e7a01ac03511ad15362e7854c894f171c2534b5f81aa039a5aac32b17bd2d4e2de8bbe89eb0a0c27a4b4f8c4217da2b9c5c10ae527e601d89f892ab17044aa4b318c3e2d52078c5cd01e12cae30e8b5e964b17145bf4b1f8b8e2daa4cbc5c3132d11b62e1846c8303172c0c043238a622c92017c323005d2c1e3a784d70e652afe55f8c0295e3172c4454ae78eda285c3ab4191806a00e437781f709ae0642569c57b0afa0c541a74abf84a21cdc0be824b046e1fdc39a4ab983ee15145354a8983f609e2528c5a114a114763038a6d0a3929a6284857a94a329744ee4a39818a038a50ec369018a236407180e914ba034c1d0802312b6124a0abc1570b55278e10485eb08f20f9c1c4869d14da29d24dfca6d14d20892360c1fb04ed14be0b48727046e206c0d0875f109e2a22036cb5300d901462eb85d900a1147630286070a921b02028c5a100a105f628e817d0f2e224c0fb852f04ee225c446884d0e52172c49fca3304aa094c0fb84d704961244027864d0cfe0944123824b018a038c067862d927e086a297c75102fb14742e7817d0f2620440ec877115e225ec4e984fb07f20f9c316852f0c0918b61288ad28997264c3d941bd841217ac1f38a39037905f6316817d0ef205bc265464384a2150e11f82748997173c2a181d90f0a1dfc377878f096224944cf823f07ce1dec26588f70c0a181c2a085490d6a190c13b81fb0c7629b409780c71333016407348f78eaa092c45ecb3514a505f631685cf0a3a001c21a817d158e29644ec84d708ea07dc1298255117a2a640c985cf0a8607dc027805511ae2e5c2bf857d0d3e17a447b828107160dac5e648c7943a039a45ec25504a6173c2a1897b1572273c1f383b382de08820bec5cf076629644ec85cf0a8620ec1288abf09ae07dc0be43b383ee09dc41d83b28c5b1ccc0a9862c8cdf204c3e7462d8a3a1d3c2e7854303ee26dc52c827703ee1d240beca3504a607dc288899f13c61a342bf83e70d6a19bc0be8191006a02644cc451d800e10d44638475137e22f43cb87291032213444984c103ee15142be857b062a29442eb85d90c5a1b4428e4a518a8a13040fb857b14a215f245ec4750b9e22f4422881103b21dc457885ed15ce13b43d98605132609443e84af1847e2b4e56987b295cf173c2f6897b06360f9c11548bd917a2b660b78778917b15142e78007086a13040fb88bd14b227ec12a854312b215f2567c9cf159e25ea563c16f0f6926fe0a988c7958e231c24684b7000e10d43cb872910322134442889303ee15144d989bf146a15f42bd8179062a29442ec86af0c621fe44ac4a51862a27ec12a8958918f173c46387930e42211440888810f6607643b8854f14a208fc569c9930fa108261fc8208930b26145d14a518b9e17b44bd89cf15da145c1f38a50918f123425b8ad3048608fc4638abf93fa1f32463c5cf091a17f428888c7157e2312463c511118d2b4e5838a330f1d2b1e3a8874d091a12dc2a2873303ee2b4c3a44abf84e227ea550c4fd08e5132e14984cb15d611e405f80c709e92a7e23e84f1157d283e2308a0e94f700c415a4a618eaa294c201837d1629294e3aa8779147a100a327c9cf13a619343278155031d28f6589807117b1204e3b788130f61264e0b48992938b100c23d84810156118414d89c493fb1db43d7816902da1c1c37149e384fa0a0c23c49bd81f6) (ReplayFast.packedGroup 6 0x267c1ae82df0a1e0f0412b86ff14ca177a153c2a70d0b13d423e45bf81f603dc0b6889d06be070428fc06710a50d7e0d082ed0fb5078601085b70b9e18144b8854f0a9600842db85cf14b2001c21a89ef14da19444df86cb07f2252c545415795b20d7c0ab82430d09055e0b785bf004216dc1af817d0eae07840b787570b7e05ac0ab824b02e2206c3694157804216dc1af817d02ae138c003835d02de1edc2e786050a7a163c0f6827682af05bc3d1869502ad0786295851f13be03fc59a823b03c205ac0d84695804209c40c5415780aa008426d816f06be1edc2e787a50f3e1d5c2df85b70c0a05c40b5818b031e095c36981f5090e067c07387ab06d218cc0aa81568b7f0d7c2dec16f17c10d7e01085b7000e2d3c06e835e873f092c13b435f942e1eca0a9c15300db01b43a142a787ce1a52036c06d0b7a03742df406d8ea20e7c03685430e6d01b61af8731004216dc0be85bd0e6a05a41538261095e213c03644af802a003439e42a78e621cd40b4821d092e01c42b88b13054e12ba1cfc74301ba0e7c2de85bf969e1d321cfc39f0b7b00842db80070e850e7e1cf8743004216dc0be82510e6e092c39a835f0e62125c0b480710ae22c4c153c2a70e790e7e1cf874889bb296434e8a7516750e7e1cf875104861d0c128824b004216dc0be84af8e6e1cd4398849714f615c21cfc7430dce1cec3a087510b9e17b44e485170a1e2b0c4e7873286bf07643a84039851a13342404021804200e20c0c43d06260d4201cc4dd007100862df84af10be03744488039004217f41cf8773169e001c2de8a29111613841e882c303020d7a1cfc85f0e9e03141cf8879000e0fc42cd838c873f00e442f80dd073d12be42f80dd112200e4010874f0bfa2d3c00383c50b3616f444584e1058606043ff84af0ee51ffe5a78a0910f112be5c4835f86be1d7a01cc8a1095e225c3da87ff047e090c3e987730072084c47c8bd08fff09d43da88a1095e225c3ff8879049609443e9803913aa1dca450c4af00420efc43687b517a21ffc43c889717c61dcc506847f0fa51ffe25785bf8f6a00841e1839506ee2f42257cac710be225c3ff8879000e16fc3e9823f095d16fe2fe8a2917c616fa3ffc85f0ffe220a40ac2bd12ad1ffe44b879503b20cd43e9823f0b9e21243928815139e274c540863b0bde0f9c1fc8aed0d690cd63b987b50e4e0cd429746c3803e05a43d9466b86ee2ea448080de8867145c33540218866008426ec5fd0d8510ce0108b4f1122037442f8af50042288c2198879004221b42078a3114fe20b2219c0210866188446e87b4886710cc3e9825109b9194e4ec8890886700842fe8a290866220c41682c510da2d3c2fc814f112213a44a9888b15e212a42d886398732201c31c44338042217c06e8007073f2d3c448437189f625ec18d83cf16e50086563802081cb2aec0724039873e194a010c8970042190c3e94021912e220c1b888790f2a20b401c843304ea2e1c42f802107de2282219c79510921c9440a8433048616fe5b487728867094c12a89cf165900e644b888306e221e43da882d109220542fe886d14520f2401c8be3000e16fc445877310be22442ab839f0ca62744131837508662c521cfc16900e2211c1cf437186e21f4c32188968ca7268459a89d0873f2c4c3af4371912e194c1258371073a20b43ca839f10be2c5c579439f8e9e252429743718f2a20b444b8371073e194e13a87b50e4e090c4ac83350ee50e7e441824b12b228cc3a7886d0bfa28a402a84d3123e092c4ac825304aa1d3c10e85cf10921c9440a89cf142a020c36e80e701a60e841cf89950c06000c2a886530ffd265612982550b9e034c319839f08c2193a48fc24b12b21d3c21a88490e4a247a4acc2430a5f1ed42978772923f134c02a8959139e09e40fb891e92b30a44168491f84a6095449f82d286e320b444b888306e2247c42f827504861dcc5e98377162600bc1cc437190da1c943a785fd1452015442482bb08ba134c4aa849302f218042a583a306de0dc458782d0927f192c35b8352923f17f4514886d112e173c393874f02fa17fc3b987b5123e222c2ab893f066b09844278334927f2cd44e8807116262f4248fc29300aa134c5d8464f8c9e16aa19ec463092500e601c833c8b7f134c28881f712f90cf620785bf0b9e12f415d8af70a9610f419e834912e62b0c47540398072255247bc517158519b61e7836f074515c61ab853315791476018828489f3094c336449793422cd45bc44218eba177c3b4403b807600e424b4335937a2f42094c51708f1041e09480af05dd037627c8335020e16dc55f80dd0f0a1bbc3bd82510bb6293c36084210c0a181c05f80c70a8209dc2b785710ef205bc3c7848116ba27144c4829908322a4227cc33501ba287c3bd4421957e28645418420866b041c2db833516d6001c06e87550bee298452984471789108655f85b70d822fa4003843516d61784028851c866b0cd45b581070b6e2afc00380dd018a28e44ff8a991506033c27c86c111ee1de43c585f90a4e108247bc0c501aa2d944a548c58782265227ccb6b049608e411b8255157e041c2db8a39019e2a644ff80c5066a001c06e8b8b151a172c27c8779134210862fc8a170a1214e43c78a4309922bac149842106f201343c144f98de21e140ca80c51506)) (q (ReplayFast.packedGroup 6 0x95454c806b03b22134129827901d2025c3288667012228e40cf807281230fec52e83d7022901ce32586450ca2199c08c806107d2044405780f280d700f401085b7000e0374035807314161e6a039ca0b012101ae03580210b6e001c06e85f70c421eca035c03d004216dc00380dd12121c8442289930f261dc44e789d3018a09d40cf824b04aa08e432680eb0c8e044408a831d00c100f601085b7000e037401e807300d608f44e5809192121f42035c07302ae00842db800701ba2d3c44088450f661e4c5a88835007a0314541824300d501ce010803d1472033c0628a831532090c0ab884d110a1e5c0cf89ef09a20244125825504a609c40c68a5102ea01cc10d8179039502460108157007a090c44284d1109a0314541806b81ba09dc0f7893d053201ac2cf85d70bb2069c23d406b804216dc268893d053227bc3028607173a26fa01ec0210b6e001c06e803d00d61dc43ac823f169e1dd2035c0210b6e001c06e806b169e1ecc0b4806f02da007c07e8075955a17e2037ca45024501ae01e8157004216dc003838102fa2f8403788850e561f5412885db00d603ac59480fd01ea1e5c191889d09a2002c08d884f038206540d18231080a169c1ab8a03064d01ae01085b702ae01bc442879709a200f43ea85db04a2181c20386050a7a1cac4268be102fa001c1c08b2902da095c0558075028e051413b805b113a07d4048882f024606fc03882b700d50246149805505a2039c1d0825905dd01d61c0800080df00f45f08169007a08fc01085b70b9e055c3e682090f7a2b2c37b8a5917c205f400380dd0ef626cc0b687bf002a02ac153828d05261f040378147028a016c44e807512e2181413b84070a7a02cc284806b86ba163c2c884e1089a01aa03ac0210b6e26cc2e78a5904e206ec0c6819308c2013c039406f804208fc3bd8381001501ae16f80f1059100f601085b7000e037401e806b169e1dc2035c03d004216dc00380dd0bee1884265403d807a1d5c01e80210b6e05f4035806f0f6d01ce12a82530c9a285401085b715a213e431880e308ba0db42d4406f81f603fc037807313be049403a86d3004216dc0038357004216dc2e781570f5e1e7c52c80dd0ef20244302827709a200c41938509016724740de4091804213443798271006206340c98327009e1424346891d09f101d601085b7000e005c03a884e80e701bc09280210b6e01bc07d80dd000e1e7c0ab87af00e61b4c048800d04c2213a048c00d004216dc0038237035a213c092407389d616dc2e7820914b2005c0d78471046e092c302853d0a0e14244cf83e7024a1a7442786d9038624742a8406f81f603dc07f811b00e601a403786d3012201d60d588f480e7055c3d789df00e600340318093035a23d2039c4eb004216dc2e782090f3e1bcc52c8007086a1b4c03a81af08e2025411b824b12e21814203853d1166141c2c2850914c61ec422e84b90a9e177c4f1406b807a00842db800700d60034016811d028e0122035c15702e6057c11d403d804216dc0be803d00d6148c299876500e604140b680b280e706e411d406b807a1d5401085b7007a1dd42e781570eda0824375876302fa001c26889b301b205b405980150156040408282a7113a0a34149876106ba01ac0e081a9064e1d92035c01500e601ac47f809280e70d743ba85cf0dd600842db80730eca207c04a809f09d6155c125876f12e2153c20384210782114a06cc0210b6e055c3b684d11366173c10486eb0ec6001c06c835702da02cc0558695054e0a3419341bb804216dc2e7820909a226cc15382710376064c0c68387009e16ac50a81550c6106ee01089ef09a226cc12a825301c6048417740d9963600842db87650472092c4b8840702da02cc1be83e0816705a4372403d804216dc0be803d0a4614cc06c80b306c608d206cc72b080a03fc06c40b38a66148c2848157004216dc00380dd0b9e267c1f383f9037603fc07b80fb0026165c18684d1136622740598605037e05a413d835f1696117c22e8b90816703dc291853301fe0c3444e80fb02d2004c34c827b02ae165c0758509004216dc003843501ba09540df80b3169611e40d087db0712213c1b088b6816729642d385a508be117427a84dd017e02ca0ddc123037608ea01ec169004216dc0be81e1007a08d407d816d0db508d60b483070db6005434541e182d21cac06c80fb0f01036606c8122807b05a40ab80210b6e001c01e824b166a078407d816d0dc6268411a803f00820c3410d85710b960a3415ac8df0dd908d60f080fb01ee0d7c11b41e1865208d2090c4d11506252c31985e90d1900f62e7816902ae00842db800712e21814203853d007a28640f085bf060e048458a85b10b5e0df41448813050e01042594121947a0c1c0b483810dda155c15a83070a3e04840a381450fb622740e045bf804216dc2e786050a7a05a4003838101fe03ec0b686ed0aae16fc15ac30d162215c427082b4807b00f407f86168d2b06dc11d403d818e02fc01085b70b9e181429e8a5902d2055c0038381007a048c183811f00e2019c5ec82b700b62a6413b82870dc607b42688209054e0a4c366835d05be11342c8403d82d203ec0b68699004216dc2e7815701f605a40b686e30412134413d8287018e02fc302897114b2001c2df803d054e0a3414983890d9a) (ReplayFast.packedGroup 6 0x2074428872d0f3207d4028816f110d00260be803d049601ac126824f0012175411f85ef07de09e438a880510721e340fa80511549002611f82790132175411f800901e61be44e485ef0bda0fe40d381fb124a14341d9807c834f211440887b30f2607d4028817e81e716ec06ec86b14661e2a004c0990baa08fc47785ed153200244228a330f0900261ce800701ba07ec0798a330aea15dc325827f000a002413e863d05de0b3c4cc40dd886a20443d9879303ea01440b789168133175411f85c7000e269430f819511de18543098af9080e15742ac8b6f0df208042f6850901ba026413c40dd865a284441b409986c202541c08099028e027c3ae87690ede1d940288573064e1db41528760813302542b5800b0cf101ae2e3817d007a178412580070dee1f0c06e87cb07de01ac565843f15ae101c09886150c3218a429e855d0b7a1f3c3e685b908ba12540ba81d3043624a4067809901cd01ae13c81c900d604c456b406b87de001c03540dd8b8e092c00389a5007a17840d380dd0386075c0e4827904862b2c5f08759035a06ac3e841ad8c3e06543098af900ce080c2ac88b50a66275a0d3c5c702fa00f42f0824b025a04c455887c911de109430f86190fa214f40d3827115962f840d5c16f15a9069e0d187d081bb00f43e186f70b8e092c00389a502fa24a412f80950d221a7c32f81950fa207ec0d18acb034e1f240d580dd0c3214f42be857b068a02641a585e90a2203a44c580c7053d03761c0844701b906ae2e38615080e109c5588093019e2c9a0d3c39d084a186429e857d0af602642f480e713ce035a0d1ca330ef5065630f86150c26109c54d40f3939203cc4e1827882fb001c44c803d04961f4c0be82010ee505f63e985d5047e05f42f1887882fb171c3e985d5047e001c3da817d0bda15ac2f0816f169105f621a895f112218543098af9084e1c9c2b08559109e024c5c189d0807b00f4424803d049605f4533883882fb001c428832d065e055c41b85c505e60bc4174808100fe01e42128619044205f411c876301d6090c06283fd022905f63848239046e03dc0f182ed0125055e2dd8a10823b0f744674063835606bc00e884f1706024a01ec03d0486092c00380630f721ddc4d3881b00f705b43704063849600f411c8063086a090c2f0807b0eae269c2e38ad7080e270430a8629022315740b686e5016a2ea203dc063007a09c4125807b0b8e001c088816d02de269c40d84350bc20a1c37189a510a60a1403381250146029c36d84d109222b5c02a84070d9a270430a82e10b0218a2088c81b17a101ee125823700c6057c11b89751382101c56b4063807a090c1258007046e018c397887d0f721ddc0d481a1166a2c6442783b880c7092c01e82370472090c138821d000e0e0403186eb0eae1dac0d089a500f6171c088876915f60f7c58f8b210eaa02a44e08613080e04fc30f8ab101261dc40b7812d012a1db454a89288223109447789c10c3e14f43b8875509ae15ec288816f0ed9018e40d80630f5a269c3384063846e001c02e81a1134a0bb4429405d846e08e44d2805d073a2bec58f81df109e018a02ecb35046e08e408887ab00ba10940f189c082231eb43d585c5084a18640f18975002e213a054c4a311a101a62e389c10ad2233a031c23901ee206c4d285c702c6024c03186d280bb03dc3d681110f5615ac2e28425134a1864049850312ea277c008835900d2081c22980a907820172031c0630249046e4008711119900f601e85ff0b422c0a035c25f00d61a4a01ec03d00ef072413c405193922bb446683f90a2e17c201ec0511556014410e8007007a27bc50c8928807b0874003825f0d2600f43778650807b025401e40518496014403b813115ae01ea08cc9c9120a056c455407b8a5e21e203bc00700a2087403b8725125101de02889cf0f2901ae4e485ef0be2260c14085d1063218d2028c24b00d601ec03b812d0262031c05f800704f22ac40738ad700a20fe4079898305320462028c9c900a217bc48282810be2174417d86af046e19ec3188195023615ac0fb8ad90961046e08c81fd030e073a028c38900a206243428a33023304440b78867110e245c477887280a31d5401e878d028e0142088c7b90f5a1ecc3d5861f11dd01ae10e800700d62a6449440f387f20cda035c095139e00f63aa87790de2214a003c03d04ea001c128806b0f350376005877a80d7001c128802100d61f5401e897b07f21ef437b825304aa16dc039816f0f9a2bb4567877a800f00f4003827480e729642e7884c80a31d543bc8b35134204940388a42800f00842db803d043a01cc125805100d603642e78a59000d01464e784b6800f00f401085b7000e01ac10e8073049609e402880d909f625ec1c2838907f20f9c2e780c7017e2a641298255086a037433c86510c96193436586d101e6039c0c381890d0a146427784ed0c0612541c1841c81e7092c10e80e101e604443cf87570f5e18bc40d81510ab504460b789fc81e7095401085b709a213d43274051804216dc125821d00e601ac06c80510b9e2962028c021007a25ec1fc85b709f609e4074809715062a641298255000e10d406e80510cf228540cf8939030e1a7c2ce822515da13bc2788a5f053e182c0ad40d98eea02ce3db809190362ca2039c06b03b21e5c01e80c504ea))))) (q (q (q (ReplayFast.packedGroup 6 0x58c361417f883e2974520416789a205fa075c5c710da22443ca87b501d62f440b1c0db0c5903ae2668a1711050376003824b001201d4014804704e22db406e87c90f961f0c37b87d115be1dec0cf81eb01d6055e494811b83ae29aa075cbf50dee1f0c12581310ff22aac21d83e3071217e428486850af61f3429e8b25122103860d68b7481bb092c0148009008e092c0038901103608dc4d285c702be17e414a899d037200b406e81b081230734494407788b616ca023c8f1023500a601480750012225c2dd836900ee21ec5048775073a092c1c085c7008e1f54111821f0b561e5c22d85b30122185430c86290aba16f4446845d110902461ed81a680ef00241ce824b070201dc3ba823d018a28e43ea88d901d2033c11b8239051a01141ef85c704361e5c5908949105e16cc25184a5093a1864309844505c101de21a8009112e16ec03e8369073a213439482710496001c1c085c700ee011c3ea8223043e09342d5879709ae124402a804f0c9618ec35b86df15a614f427986190aaa101c2478156808f171c11b823901222bec1ef821b008e234204cc4d10b7a2212014c075001221bc07580290eea03843db823d0faa092c11b81a1035203142e282710f2e026431481630c321574072ca271751026643785c50132109426b80e3019e039443785c50c3214f404c861f0ace231441784d50afa0b341c783670b6612841dd4163880e1094464887a81c31714004824b11de185443d80b3880e2322014c0eb001221bc03a80e10b8a09c4004824b0f2e00a42b584d70c5210d421286190a7a12442be857b062a02cc3ea824d049e00d2014c5c511262d5c43d802917c2058c2ae85590b7a2ca400c837b08e616ca0b1c7970b8a1cac30c8b25080e10b4191889d165210f406d833b0436163c0ba894e805308dc048802902be25d2014c81b0f2e17143958619080e10f419d8163052a05c40148031110a062c268882f031a0eac4b34163846e058c0b383ad0b65038607580750496002443785c50c2614f430a842d080e23bc43d88190e561ca4138838101c21e5c26b843b087a15ec1f1850901661f545f08001049a093c0ee814d013e2644044884a81c3092c004886f0b8a184c29e8615085a10a420388ef10f62064426872b112615742b08559111a024c20285b9012a0c3c21d843d07c61e5c262849100aa0d4435d86b90d4a1a7415e833c81bb161c092407580ea038406e41658b8e0e74125838111ca05f430a8613080e0624570856102ca033c558416582ca086a0c4c87711921dc20bec3690c362a5c504877081c305f4472818901c106ee3bc816f0f1d06262dd8a89073a1be403e81af04f2299c5fa8a330ef207243bf864d02de1e3c2648a3b022b266c46b40e1873a05f42dd824b0b8e2db437c807d1022211413c81c901c22ac407180e7080e025c30c864d0a7a1e4c568818707060624232849481c323942e38b6d0b762114408839d0df20da4067821b02ea04543c987d1033e273c31987b30c7605bc4408b51031e115c07085a2835b08e411b8b3507be140c0f185b302ce06c43d3819a834f10bc09c890100bd05f60d3817c83370c340dd417d873a092c1c0817d019e22442e38369073a186c570861516de101c1d2417d8b8e086c448861b15c218540f28165830a00640b285b307b60dfa06ec07501d606b406e41278f2e134444240dd8012224c2e385bb073a092c1c08077078a01f413c80dd156225fc07384070572011430a86190b02160c2ae82e5111a0aec41740dd839216ec0048819109a1ca41b4824b000e033c10d879702ea273c0cf89290f6e18cc105816f110a115c11381ce80ef224c2e3872b073a0e040ca8b57011218543098af9080e157455880cf043606140b28019161501d60be807516da037203ac17d00ea01da06cc9470876279c20f82ef024e28da03ac24b049e09340cd80d900e9068e1b5838c81b3092c00389a501b1049e07380c71175036651985f90a12036413c877903f6285c4e2878e81b3171425f84c90f221e3c29a852508d2049c0dd40758496001c4d288f1043a00241c081a30b8a2db406c8075061610a41bc81270bf20f8407e848302c214ec0b6829480eb01d43d941bb80360ed20d5ca970bed066e0cd81a785ee09e20cdc5c51122186c30a84290cb905f6004807701d605f40cd82788347052c000419b80121e5c43785c510322134394824f049a092c0fa80830c9a1edc36a8b290156036c177816f043622140ba84d101c62b44079c20b0d1a118454f815a81d7002444b407780ee03ac0d14003810619d432886cb0c6e19040748a370356107c0cd8a7f00060162075c077034e092c11c80eb035e03cc51984b6835f28cc3c641ad801205f20d5c6510d9628dc0748a83083e10f453f88bb00460e3c2d085a515f9069e004824b023623bc30e817d94661e5a08dc8e510dd01de1258009013201dc44987d1022b001c4d2823901d621dc08a877101e7031407941158b8e206c06c8115166a0ed208ac9a10f6503ce1f8811481b31e9c3d94077801201dc5b687d480ef00241258077018a2db406c407796da001c0048797109a1ca44f78aab00ee24a204ccb5711de21bc5b6886a80fb04b40988ab080d720dc08d403d8a6622745a04009807a001c00487d7049a093c00387b90fae08fc13c87d7047e) (q (ReplayFast.packedGroup 6 0x256014805d00020e043cb89d90e56224c04a814700bd0176004802917c20454000823f0dee1ef43e18acb0ef6055453787cb07de09dc4ec819f13ce07bc090816f0f9a056407385ad02ca192c1b4898b0d6e01720acc1ef07de279c00089d915ae01544c4815907161aec35c86b7053218c4325868d081a143c34e41658b5a0bba090c009047e000413b81ef07de279c56b8a6f0f86038c0908a6d05dd055608a8009005208fc56587c30f7a1bdc2e38be100020e0413b81ed0ef6276453781ef0fa2187c0b287c906d216ec09080bf02de1f340c4868d08c22fc428485e902aa228c1ae8b310b2226c43e741898b76067c31786330d4619340738ab112fe105c0c38055080e0afc5e4861112b626c2090c009047e000413b81ef033e29bc3e180e3024216f43e641658c3e2b74477856104da25dc0a3800a80bb0a4c0ac402980ba171c0b2816d02d2001c13289a5005105962e387ad04ca200c0af89750c32101c56b87b682af048c04f811e80bb01740b4816d0e0e055c2e3829482af00fc0208b1e80bb001c21a826500b9054600a800d002e1b4a0a5caad13d214843d941158f2a04540008b6d0ca5045644b8009047e1f4c121877317a6099440d41038baa2492078c5110be103ae4a4879681c3171c10d8619094e127c17040d9954216ca059c5c70126229c2b28612812b171c453819480fb25944a0407585b6165201ac52b09c6162a014c81b0529002613a8001816609c40008369000e0024014889b113201f403a8095018a28242fc80e914ba1ee454e85090a6e221c26487990afe2a5401a40958052001c3bb8899000202cc2dd807d06d2002444d872f04960e043cc80950fae0934111821f0b561ee42fc853700162e4c443884f08ba223c1c185cb143502563bb824b166a03842fc4001816609c400380090052226c06c85090e5e2144396824b113200043bb823d018a1f5c3dc8239046e267450b8b930a6214e40d08887086a225458c84c90206038c049812d012a2bac59e857f0af60a641a781d71299000600380090052226c03a80d910e21cbc1c080eb00021ee45c985270a7205b4223844d163203c40b4830881d700a400380091136092c59a80e1933a2c6429c87b8816700a40038009113602cc06c40dd81c627bc17740d98052001c00485f9113502ce3cc8a33112a024629887b880eb00a400380090bee226a037c61b11b9011e06283f1129500a6014804700ea0024125838100de038421a814b01ba092c070836901b202cc504875d14ce2a6403e839d000e09c41c0875904722bec1ef85c711a22ea43aa846909ae1db408d8090816703841ce83810ee608f43e9823915f60f7c2e38b1f11a22ea425180b30c310386070823d11ca1daa070c39d070223941e2876b0f96031451c82390f5a236407480cf07be269c1468045163e23442e3878d130a12744a484a505c6209a06cc16516da2242037c5c700ea00a402380070496036403781510b7601f41b4827101c2088c10f824d14ae16ac22d85b301d60f6c2fc86190a1214f40d3857a81d716ec5fa8a67073a1be41c0837f016e086c0d38175031a07ac3bc864d0f4e0454275819a81c30e04125839d11ca03842dd8a670df201f41388acb03d6055a037c5bb06d203ac111821f0b56116c2e3839d07022db42d987b307be01ba075c8e5073a092c1c085f70c3603ac3e840e192022cd40704151873a16ec37c807d000e23941b482710496201441c81ab02a21f2c111821f049a16ac2e381a70f1a067c248804f00aa1934325863b0d6e1b7c56984f30aaa11742328ad114bd0546472839d070203ae11c8b3501ee171c07040d980521ed42e387a70bf2149c0cd8bd1037e03f409140a98afa10f429e89ae812324a412f834d12321a5c21f850b1401011e06c824b001201d401480470702171c04888650ed208f446487c90f56101c11c89a70c322bec1ef89850152086a048c24b00520364004804702960e0404880dd843a0002048c24b005203640038009008e02443e58759018a0fc446480e315560372048c24b00ea00a406c80eb0b8e058c0488189018a23240718407019e186410d8ba9094605442d9418980ea299c125802902c6001c13880090dd61d743aa84d7033e07ac12386890d1e046c49481310ff22aac21d863107122804233847d15cd024607580070496002402382710e2a20e43b5878d018a135c55589ef0121058e2e385f70c3606ac3b880c511921ecc20389a111fe18640718567019e129c1dd815186ce2822075c24b0bee186c004804710f221b43b9823d0f2a1f4c3da8949134223fc41685c71192101c30c856705862ad45e840dd946e279c06b83d9083d0366125800900ea00a4023827101ba0934127824b0b8e2db407580d90e2220dc400886510d61eac3d3816d0f16069c0cf81eb0c9a05a40b786ff10ce06340558a4d02ea18bc1e6821b02f2066c05b89b910d1036600389a50b8e06240d381ad03d603640a8816d02d2058c14a41518b8e069c5498a990c9a1e7c0c681750436033c06d80e315a2054414a81710f5e259434640d995262a6431d86cf0efe1de406c87a7140217e42758509033615ec29e8b24835b2a4c54c85c70f1a1eb424887a7009e015432586b715a614f4592819b0a4e17e20d3c4d7099206ea0c4c5c716da1e4c3d9816d02ce) (ReplayFast.packedGroup 6 0x1852014c00900222f4a004c5c70bf2002403180290a4e13f427f85b310060dcc1bb807d01be016c0188173002e057410d826d011e229a02dc0630bf200a429385c709fa16cc27f880300fa0ddc1b980090bee187402d896c80fb047c092807d005a2cfa014c5c70052066a031c5c7001217dc30e85f9100e0c84192837306ee25b4092805b81c2016a014c5c7001217dc30e85f916da0c041ba89230a7627cc01881bf00520492004c535144200242444011802205ac03140a580aa2ec2031c01102de016400a800d0da501662e3805907320e5423582a905620a1415680fd11a60f8406d8423079101662e3837702e20a52008c5c70bfa004457a805904ca08dc11c881b12022cd409089a50cd6018c57d87f5171a00b43e240598022171c02c816902da02644b082a307860a341ca837706ea0a540cd80f3008211b415a86e281332bd42e380a507320e5404c802f01ba048c0928afb0212051c072844d0886005404981e7043502962e385fd06ee0dd414a808b134a0424072811e80b3004457a843502160e0408887ab0e6a1e743db86f30f3e1e943d787790f3616ec26885d501d617b42878517080229e454089cf06de0f3c1e98457074a067431985a708fa0a3414b89610f45004607c837307320e541df802f0242016400c801105660c0409181250266042202cc0f906e60e6401880f906e604841cc8395077e00bc15980dd0606201c2fe812502e603940a689a50112029402c4121873217f413288d110362694018862681f3171c07c89f301f20e641ca83c905560a8c16d8173003f0e640b480d901ba047c0928067036e200c2e385b302420c2c07e88af16520c2438586e30f7e2c442f3855d003d04862e3842f0212066c00a8501114e186207cc5c706ee0dd407c816902da0a5401f8041010a022c58f814d126d03e62e380f904ca08dc480815f085e2c1207cc0f902232f843ce40f98f3a1de407c81110f6e045657687ae82231eb43db879b1502273c1f983e514f2088207cc7b701d717bc2ea879a81c325841368265029a0e64047c07d02ad016e07089610b8e04d409981390436186430a80eb00b618a42fc812302ba06fc517405b810e15742c18581011e0b84008805a81c3037c4b0814d01c2248c21740e18112171c10d80e102ba0612070c0a701460382075c0df12c20b2407c8111151a03ac1ba892f094d0446021813704ca229c04f89230212048a07cc16b02e20a1a079c16902da0a1a06fc13501bd03ae4b08397077e0362072c26d04d6099407280eb005e0acc18083030642048c08480150032076c5be817281d709b41358265049625b40a3884f11ca25dc39585430df90396135800d0062213c4b640d981b20392047c5c7011e09b409a8b5a81bb022c05d828481b3171c06e80d9072a0e6416c82db054600c414685c70b6600a422d8aa10a021414275880301d603cc4e3847d154903ce07c80f317721e4207cc88511be2232079c0f901e62f9c3f440f98f9e237c3e640f38baa08fc54085ef04f228cc4e78a7907e60f940f6858f13d503ae3f7875f112e220c3e980bb0bce053444880a50b1d036606c85f881bb0374072c3c9072903762e389b9073200c41518029833600a40a6808502ae03f4142409986020acc24285b280fb0ddc1ba810880f70cc459b855280130dd40cd40078a222162001c39907860aca000c00700060004004807b0fae08fc44d8b930f7100060038003001201ec3eb823f113617dc000843500fa2a7203dc00300120004003807b0eee090c44d87b90f322764516889480fb27643cc407b8006001c3dc81690e0e01ea02cc8b500ce024a014c42b01f1000e01488e5022a000400189d90f1a1de40d382770d8207cc02c8bf50dde1e1405f80c702de1e3c083843b087e15dc4e2847b081a13d202cc77f0f0a03a451b8a170f1e17e403e850915d6008c02c8a4d0c7d000e01480030bc2045400081ab16da1f4440888450e421e4c3d9816701ba02fc063816f04ee29bc44081ef01e5000e01480070bee187410e8001013203944ec8755018a1e343c286ef07e2252c07182770d8216b40f9800281cb00040148265013217dc30d817d02c621aa04cc265103602644ec84028133099459a805d829617e2014c0090052017404a87d5047a1dd204ac243047e1d6202ec029000201743ba80c50f6e171c13288ff04721e5c4ec889304ee07b407282650b8e1dd4395855d01d627040348569105e04fc40f832309c22fdc049405d8012000412187570b8e099411c89a70eaa01743b589d915ae1dc4203811113810176000800904861d5c3aa805d13b21dc202ec265134e171c30f88ef0c2615744c24029805201743ea8729103221340048be1022a000404a887b0f2e276404c827714de067c0f780dd017e05bc44280f381e6039c09083690b762d7c31984570c961a342ee86d11792146a079c0bf030e01544c480f3020e10ec21f838b081a0c4427a835108f61aec5aa86310332082c0ad40f38c96193436880f30c5d04860b2810787da0f8c1c4868481bb000413b81ef033e29bc49c80e301ba0da42dd88d901aa18cc52e864b0c761a6c2d184f681bb038c49c800104ee07bc0cf8a6f13b2001c08380dd0ff216b453683ed087a0d4435d86b90c6208a446b40dd946e24e406e86510c960db436586b702fd))) (q (ReplayFast.packedGroup 6 0x4762598088814b12b4044408d89560222045c4a9011102162ae80888087126c04440418946022201fc48d08e500ce2348088802f12341644015891a1392008c3e7034500360c68097031d0026264857c8007023402180090b8e022c3978017002a003438582510bb6173438985cb011216d42d780850e0200cc506854f0c0a181c38b854b095e1bc40008a6f11aa1b4c2ef839502de0c3c001400980860874046808b008200fc00485fd0239002600b800d002a1c2c0528017001a005437080110e16010c020803f0012086c372824b128902960528702823b09bc10d40a580021ba2008c6fd00860874046808b010a010400b800d007e0054257800111aa1c9c10d824b04de00444a286e48087023404580850086010400b800d007e00544bb8b1f0e5e029410d824b0e1600842db811d029a1cac257800111aa0dcc1dd840712e1053608e803f00822c7c00b8015001a1c2c046808b010a010c257800111aa232c1b983bd0776244c218830b172606c411d411d823a1cac01f8041163e05345c986f4829b0474395803f0082086c1258b4f0e461bc400b8015001a2764385411d807e010458f872f002e0054006821b0e1600842e787130b6e092c046808b010a010c257800111aa181429e811d0e3e12b425984b508b616c4234839914061c6a08ec03f00822c7c397821b0496173c00b8015001a1c2c01085b70c0a152c2a78607002e0054006803f0082086c3858b1f0e5e0084125870100660544378816f14de1c6c2ef85171239029610a811d0b9a1c4c39386e90b9602242d7808d0116021400b800d002a1c2c00088d50de213141ca83c307321c1414680a4823b1ba400b800d002a1e840458085011a25dc0a6811d002e00fc0208b1f011a08dc2fc8b93133a06c208ec017002a0034385872b007a1b940a88237036e049200cc6130c2a00644ba82368033006408e8238826f0fbc09ac51115dd04ce1808b2301fe00b45a141198ba60f942f540d18816104c1a186ad07e610fa063c6010a8210ec21e83e5068502263f58133018e1fac445801f0ede022406881191119034606380d111ca21d2044c0c70b8e034443a81350c3a2cac55b85f30a4a02245b04135911a1fac063801f0ede034443a871f06661e4412185c708d628cc13a88890496187c57c82ad0731031e063816f0f61031e09a87eb0e96000442d83771116003c44780d110ea1e44000885b101a0e541e180c70ede0e64159802f064204dc446809b0cdd04de2fd844d0249031e000885b072a0f0c063888d0bf20e6440382b28233031c3c840d18fd62034068874b0232223401e809b0ede1f3c09a843508fe1ec208cc0d1086a17f45c987b081a3223c06885f70fd622343a5800110b600f400f876e81a31fac08c885b003e1dbc068888d007a1d2a068c7eb0232216c3c8801f0ede171c30d88890f6228cc0b780d1047a0ddc3e785b3117a200a01ec03d17c9046608c87ea826b03443d8413390b60466000874a81a305b40b486ec818f090c43f8ac915da1344420880d0e3a031c42d83fd0bfe17c42cf85170d6a19244e7827904ea2f0c0e48061119a04ac08b40c7848628cc063887504ea00f43a540c78f6221fc26880c70486273c5648aed086a2104406871f02d205b449587f50a2e0ddc34e839507321ae41e1828d06a620ac47d874a818f20343b7866f0136007c44740bb874a0e8c069852c80a702ec3f880530fc60fbc37d87df0fb21ce44cf87f3135a16842ea85d10ba61eec57789e70716031c08c87e909a2034205dc0bb0f390466132881b174102ee3f880530fc60fbc37d87df0232136c0b787e90e72210c4d985e513ce02ea08cc7f1041e1fc412e850f0266145c08c413389a2014c3f1829b0e72031c49e411980a61f8c3f8810b0df61f7c3ec873904ba0fbc26889e7054e11dc5238119087e0d4450986b70492192a08cc3ef148e279c09981c5038e10fc1a886bb0d7218c433f815b0416091408c4133948e279c0c681770c62296a05dc20905260a9a029c7f1086a1bec37e87d90e7204d43ce8169026605bc0b687e90e16134400880bb0fe6189417e85090a22143c28b87ed113a04dc3ee839500aa062c1e4818f0b9a036c5c48175038e0ae410d8053049627c44b841378fda01d61ca839905b201d209ac5b7003e1fca099c37702d205b43854121857619b2084c2ab05462d8a083c9b70f1e13245a840eb81d61e7207cc54702f61262079c55d161903ae2938bfe81cb134c4d9852913ea02fc08340e18ba20b1a06cc69f0d75026e128823f0133173c01085b712e2181413984fb0ade0dc2044c08903d22be2047c53f06790226211856280fb13245a2406390c600043a9405b94ee17da02cc6030c1207244ee403d84860fdc4bd827903922a644b588b9087e299c098809b125100a62e78243139e2b2447b85ec803f00240088727003e05ac02c401f8012004400f805b0731007e00480110e4e042c014801f0f6a0cd40b4816d0a3a02641bb83c30729007e0048011007a007c02dc37717a5007e0048011072a0f2415582a305b6007c3da403d86e60e541df802f024900a600480111106225c39387ef00520dcc57a839502420efc3e985e711221ed40b4816d01ba0acc0a6803d060602240d940298012004439385c7005200641bb839501b2110c0a3844d114e) (q (ReplayFast.packedGroup 6 0x1ac153430b80d622aa028c06b00a10c26035893e860f01ac34242ff80d62b0a17ec06b0a990bee035867885df01ac17742f780d62772179c06b09e90676035819c85e301ac59642ed80d62c3a174c06b13c10b8e035863285c301ac32a42c780d62852161c06b119908ae035822a857f01ac20042bd80d62932112c06b0449080e035863483ff01ac34e41a780d61ad20ccc06b0c750626035865082ff01ac326408380d6020a0abc06b0c95050e03586ae811f01ac31b408180d624a200ec0210fdd006e4f280138036007400981ca80ff1cd4000879c80f3107c03586c90d8e1a9434e82bd011d01ce0b3828705b901ae0ab8a6700d601cc4288247058501ce15f82e3109101ae4248079107a01ac268878480d70624035807f04b201cc428407f8102085c3a0807f1041020641b818900d602040d3882081030204422818900d601e441e826100e6214412f814302fe07643d2414388ba050a040c2bf109a01e441e8331065614442bc4079909201e4166882080ff0b1c3c240798f0a0b1c3a04073857e01ca035c2f305e20ba4040807f00f216dc2dd806b10a1062617088210586062442482db05da214446d820303fe05742e284c3033220da170c2c303120b82176c2bf05c716dc03942e184c20a6a16dc2490535069e197832d06560e8c167836705c10626161832d06560a2c10b8849106e1d0441082c5031220f426782da831306240d38784831316ec15f818900e6214216dc2d300aa1e12161c84505b60b0a170c28d07250b6e16d883d0992212216dc2cd104213643c242cd842e1e1a0e6c16703990b2604c80a70535055e0ab87de83331704197832d033101ae12c806a857f1d043c282bf10422124163c32d065606ba161c7df152607dc3c242bf90920b0c1638833057e0b2441b85b7065e0cb45de839485930b1c41982bf11d90b1e3ef80010e810b0e4288a67044217da15fca67042d08a6288822880d3099403442b7842e0e5215ac23d15010ac62e0833881f3130407c403586aa00d2157c4350c490ab621a83c4855310d41e442a5886a0d9214fc435085d026622a80988537114404c429588b202620a2c14501310a2e1de80988513113404c428787820262142c44101310a06225809884ff0d8404c427b88920262137c44f013109861ae809884bf109c04c425d8846026212cc425013109261ab8098848f187c04c4147828e0262118c6210131088630e8098842f0f0c04c4203803a006c00986bc82af055c3a041af89b6015416941a7865a0cac02a84c705a506661d185a50285055e000883282870cb41988492813306642f080990c4a091c0ab87ad02d2050c1bb867082871eb40d78877013205a4110815102ba02140ab8143040607642c481a7014a076c10b8b850c321e8409f88d2834f0b5c0ab4143835e21dc1108151010a0f2c43c89c710e6055c0a1858f0a120b5c0d3819f88b611ea0a1c15702860b641cc4143872a055a04cc199079621cc110878d0f5a20e440287150fce050c43e809b0f9605b4124823115da0264014876a828708840d78877048e05440ab808502ba050c16b819e848f21e43f388270796271c3a3878d00aa08840ab87ad02d205b40aa8249031e1e840ba8377072a0f2406d8b59043508861e58157048e209c3c68873097a06640d788390e2a1d1c02a82490fce08844e7887d0b9e153c27d851712da09d41468255127e0b52123c87310f21e340cc81571072201438a87e7048e0efc432824915da09743e582590ed609d4014822110f909762dc878d0332273c5768839100a1c542ea8a79150217b4326851704421a7443e84151491096628a87ac84931f9c3d68199048608fc3b585150f95091e0ab823b873608d614688de84431e340cc81570f5a171c00f876b048609e413a81ef049608843e5816d0366269c11c80b50f4108860cc878d04862bb456489cf0baa2a0421985ec835f1f9c0cc82210f9608fc0d7422183321e343d6883b0a2a1daa0abc22110ad01260ab8049023d08c63d6816908fe1e820a1c37306ea050a06cc311053a03641a7422184421d1a114c4c91255088600087e6841f05740428612806700cc2d9419990f21f9c3a3878d0332209c43d87ad031628b45a3419990f6083c0cc8221154a0ddc113c399051a237c111c47d00ef055403b42218f5a05a433841998f1a135c0cc8876841f1d1c0008856840f021430841998f1a13144e382a9033108060aa85b283fb171c58641fb83ca08e2084c1550435000e001810883e7000c28e40b3800602ca0dbc003036d07a600187f483cf000c48141e580061fea0f1c00305150786001828883bf000c17f41dd8006205a0edc003114d0766001889c8093000c02441d38006214a049c0030125001e003885c839f0abc1934037806e246a0e6c3bf0761072e39e81c5800600043fa870281e716dc010408981e60222059c0b3011106f649080888373123455041b7971a02220d9c48d175106c65c58088835b26e404441ab932e02220d3c96f0111067e47180888337155c044404d809a02220ccc48b0111065656d8088831325e4044418587a202220c1ca7d011105fe2c9808882fb0edc0444177830602220b3c2c3011105962af808882c711bc044415d8b8602220adc5c90111056624684e682ab172c044415189c202220a6c48d0acd) (ReplayFast.packedGroup 6 0x1d5c40d804480632f940188756806b00d43dc4069839201540fa805d9356020201ac7350f3a01fc3d4801f0eae171c00c87a30f6a00cc3db877909b601545f280e70496033c4fb821a806700643d1807f0f521e7401983750ef21cd4496805c806701fc3d480190f461ed401981550b9a130c3d582bb0e6a1de402a8ac105a100ce03f87a90b6600643d18033091205840dc85f880671ed401987af0732133c1468ac480331e7403f87a9006a00642d781550b8e173410a87b90f56037c3cd823702be044403487b302660e6200cc79d00fe1ea401a8779003205ac3d7815f02c204f400f811510062734519413d8f6a16cc1ba84d10bf214240a5848100d20a3410b839a80331e7403f87a9006a006408880690f6601744918133955222c40f94111842e0e54124839a80d315ac54285f680331de400f8757022a28cc4ec89cb0496200c00c823912ea15a44e08069044204fc14f80b5077e04440c2411596da1eca088c2650365037e5028a0d0f66031e11885f6808b05ac2ad40358f3a1edc03f87a90e6a1e7c3798779006a1d5c01e8243008a1e6c2ea8279128a17bc0f781f5049e0fac1ff82c3059a0452022c243008a1de201ac7790f3a1ed43db807f0f521e7c379801f0f7216dc2e78089006204cc125825304aa034415789630f5619cc20788c30a7a0c4c21e83e50676075c06f80c706861ecc27581510306277c5c2803502e5037e262854b03aa0bfa068c217059d02263da87b70f72173c2db879d0f3e1bcc3cd811104a2026c53c8a81139e13ec4bd86050c0e05fc1e7831b0a9607fa022c0450f5620fc3d787b5007a1e7c379822917ca1ecc12580b90f72091c1974045843a1ed401e82170ef21e7c379839d04f228cc0f781f50f6609845f282cd0f5e02e43dc80810b8e091c4d58089008a005c09e82e48117091c1074031806205ac0b886d306ee03ec18e403181be0ae43d181330f6a1e7c37987af099e022c1b9828b003e1ee42db814f02b606b44ef8807073217e414680310f6e120403e831d0b9e25c4302850f01a203ec12b8402829f1ed4058cac111bd022e15c808b05fa1e8c3da87af099e1eac1cc828d006200bc16988df063a049407b8afb028e06c4049408b85720b143d587af0f4604cc3da85b106ce16bc1bb8403003e1ee405887b70bf214240a5891d0ad613a40a7808a81631ed426785bb0de6173c4b88605082a1cd429e8055031e05d408e845d11be0aec2a581790b560e9c05882ec81bf037c099816b02e21b4c1bb80fb072e234c10c8b7681bf0ae41ca837706e60bf43d587a30f6a1ebc267823b07360a3401782d3024a051c06f81b685fb007c3dc423b8f5e08ec3da42b9803e1ee417e87ab077e0ae217ec10b0f3e0ae410b840f0f3a23ac13a82f986260bf215cc7b502661e1c3d7839507360ddc14681f30006100c0af82b90f6a16dc240847d0a12167c4c389a285a72f7447542cf872a0e6c1bb832b046d0ae626887870f5d04ee09d83e0827b11d446f8015051a04f2150c37703c10a561328b3484930ddc15581e0845b085c1308294840f09842c541d785722ef416b405380a61d6a0eac40f175a103c5db41c193b617e20d5c4ef09da0652007c00f072a0e6410b82b280f70aec22e82930ae625fc4aa84930976243c167812f03aa24542b6807a832b130c499413d84c20b7a003c0070f5102ce0a3809281430974103409d8af6075c0404007800e218409e85090be9001e0b787e30356070409e8509013a1f1c00382a1010a065405981fd0142029c09241ab8ece02743e381ab10ba0be43c441ab838202743e385d5027a14241508085066208b412e825f03fa09fc124868303b606aa150c7fd0136218a0e0c78910be070441284c3013a1f1c11f85d5027a14241ab8a790bde0c6c150876702de2164287816902da1c0c055874306b22a044e780550676039c16982bb05dd0a8609e809d0f8e217c0e08825098616e41ab856b12d60a820e0c09d0f8e08fc2ea813d0e1a1ff43c48a790bde0c6c1aa8767056a273c0e0833486ab02743e3885f0f1204f411f85d50bde0c6c1ab83550a1205bc42c850f06b31f1c11f8a790e1a1ff40058a81139e0b0c13a827907ca09440f68147028a218c2c8856101250d5e3e3823f146621721aac23f0baa17bc53c870d0ffa09844e783e515020cd61618aed0cd10a8611f85d50bde0c6c0e082b50e1a1ff453c89cf02ae0c24161869b15da13b4277849504f21d0c0c386c5054107061208ac880cb01940e0413d827a0cd21a9c23d14650d1623d891d00ed04f604e87c70baa04f43f1409d8fc60cd404e88630e1a1ff40b78859065a0cf63b38789017300a45f2409d8172099404e41fd83b2164205cc0b9066a05bc20387e310c6217c42c85b70e1a1ff43c4897100520cb43b340b983fa183c05c43378a2217ac2cf8a24817308e44d3860d02da1c0c05c80b5066d0ce63b3824314661e2219bc1b3163e01042d943358bee2182199c90b0bed0cc62e38610865f171412c8614865b05a40248a3d02da1c0a07fc31b09da08aa014c24315da00a2024c0ff00910cae0af81f2865305942c743258646218a048c0910bf10c8e00087f2840f0574103431d9686202c09141cd82b60dcc0e64319853a01ae34f814280b301ac02c430d80d6284a072c06b01c900a60358028854f)))) (q (q (ReplayFast.packedGroup 6 0x934127877711ce05743988a7301520d1c1a0834d010605fc36e8681053a259409e408b8eba026c3bb895d0a1229e40af80850eda2bb4097827303ea050c045824704da076c13f81e6828717542f7895d06362a04566898e825f1d7404d87770baa17bc4ae831b14f21bac125824f0116048656689cf058503e63ad80010e6103762048aa281a7091434781a6801312e42dc854515fe03e4090817b001223f40fc81870a16144c17489ab058502461a480290316071c0b1406581220374069889900ca1e641f9843f062a0c440af888709a22a3a06ec12d01ba226a096c18d0bf10376191886311321e640af888709a2143c0cb80d5851a0852069c32301ba15ac44c879900ca04b4431809109a204bc06984110fe61e6401e8a070eee09e413b816902da08fc12586e110361f5a069c799103a10f410a828d01a62ce407380550619034e3cc872d01a603543f98a0714e60c1a097c8990f3213444318091103a15ac032812d04061b2c0a186570d4a05ac0ec805501ce02b409788b9019a0a5c46f8b80825f04bc20f41d990e2258c418416b84061b2c4f7893901c60c340b5812f08790246048889a825b0194048889b07ca2b3421d840910e205a43f9816d007a08fc0e58777090e1f5a034c0d3017a038a032c065018e226a032c7f300ca1ddc1218279064a01a403f887080d31e640f788990486273c5648be5103a1cb42dd8069010206642ea85ef0bda0ffc0d3850f01bb057c44340698f321cb4540812d026201a41d2883106ce0ada032c32511321e6403f815f02d208240b68887042a07a41ca80dd09a20a34007821703a6237c23e830106060c8403881d9058a055422d81e3126a019408e42318ea200044304229898e24ca10cc4d105260a9a0b0c16110b108561cc820982d20822107c16d02d20a841ca420982da0a820b0c1610fd107f602481e283e708fc58441e982d207ca00cc32d0031079e0fe801880cb019400c41e3947a00620cdc19b0031077e3d3801883b3079c00c41d7934e00620eac80f0031074e0ec8018839f268400c41bf91fe0062033c067003106a60d48018837306fc00c41b78a4e00620d2c1a5003101c60388018836714e400c41ad8a4600620d0c53300310636298801882db05b400c41838e9a217400087ec82d305a400c4173834200620b7c5d70d6105ae493843c82c7020c26f415383321afa013c0270e9d045605c8738804f009c39c40f3857a05fa013c733022a1d340fb8027145602e43a98737100602de3fb8018804f01dc013824b0e6604543a681f7160e00640b6816f02d21d2439e818d02ea086c05b80f2822b02e408a413f91ba006203bc5f704421d4c03b8738826f0aec09f411596da1d4a037c67d0031009e39880b90ea601bc39b802700321e9c14a826513422de2013c73101721d4c013801f0e85009e3a8827707de1b9c00c816f0e92032c5f5843f0876009c1b5811502321034149851106a21adc0a98156804f00640b7874907de032c5f5802681970a644c08208804f0fbc21f816f0e9203840b4873b004e24ec09b830c804f1cec0d3865b004e032c055816d0e79009e1f7802717de01f4186415383de1cca037c0b90ea609d413b823f0ea20064037816b0e9904a62fe8129003102e600c80b90ea201dc2fe81298bee17e42988a8481e725941a240b982a602e411f824301e6006205cc5cf00ee054c4b484fb0e62142400c82750496094439b8169166a125c51e807103be04940e780a703a501de05c801900ee1d440a9823f048603ce39b873102d205b438381e8817301dc3a8801902a613ec28480b90e6209d412582510e6e125c0b48049147a01c439e8125108e0a040e740b98e66006403b87510dce1cec05c816f0e9101de03b81710e9101de03b80c70e9901de0a980190bf2149c3d3801b06ea142401084c902e603cc39f821700ee058a079c15306ea0e541e680210992054c1c086e70e7604a40c1859f08be05ac2bd857f0a9203cc19f834b0bbe0bfc30341838042132423d41738042054c1c0845d0972031c3a6801902c6085c09489530e7d05c650b801882d707dc39941638bf21e9c2848527003611e414686aa827f16e44a840f9898215141a3834d0682048407c8b530c12180c0bd859f0b42175c17b849303fe04fc46040f9898215141a3834d0682103c20982e108c627c438780f882c300043a4415f82de00620adc16303c5053e3a2800110a9052e208843c827f10445dd40d78b6e106c303403781ae00dc330846502f21a9c147403189a60a4c4d98031071504f601a857a8267018432481a680e709840a8807282531d0c14587448243102c4d4411587c60e2a059c145016504461a5857e81ff0fdc21f40df85560e5a044c511099219dc2f6407f86e60a2c1ca4023853a009c01180e880b30004036404581c217ac28b81a6806b11e40cb845d0aa900ce2e885d3028500c62d2836d02520a9a014c4db154d00663bc80190f461cd401987b70f3a00d42fe807f0f520224018824b0f521ed4018825304aa015426d85b70f3e1bcc0228029031e062c0ba81f504e20b1c4bd82f115da24e407380cf0cbe0c5c15f80ad0212048406b40458062094c12a87af008a01543da85b70f3e1bcc121803d159220ec4bd84fb139e09e449c80e707fe03fc05e830900b20bbc1d081ae808b) (q (ReplayFast.packedGroup 6 0x2b654385f68013035c0938885000e1d4441787970012026a01dc023090211f4277851a80132064394802102e2094c12a803b081e10f41898009036207d40a9400984aa094c01085b7001207dc1a68a3513f225cc17f403b804220bc40c872910de0efc1b985cd01be00ec004818502b616ca01dc86f04aa008441788190e5216dc449816708ba00ec4f78b3903ea02b453980368077095412980210b6e055c01d86b70c0206020b8c021105e206453789d9112605c443783bf02ce237c14689ec82e300842db8bc7081e05c44754133877e059c11a839681af00842db87971032001c165875101ae24e40998a6f04ee09d40f78209072a0aa41ce81970826181c08782f882670b2c01087510f2e015406b80e7127202b4003825304aa08241ca82a903160e740fa82ee81af00840038797024e1d4444280550e5208241ca80d70516092c1298255125a062c014886f03ea05d40bf80e70d0e033c0848bb1075e0a44099851a81af008409387970ea229bc003888500aa08240b68729072a0a2c496818b10de07bc1cc82cb00420a34159847d05aa0c3c2cf80d70611081e0178124824f049c010420382f606a40ec41e382c605f40f141fd82f607f20eec74f00021fba0a0c16b02f6078a09dc141027505c621e83130bae0c32015c2dd00560b92063c7ed018e1fc2079c373051605f40b1817103b903be52780c501de27bc53880f280cf019c0924071828a051c038420182a2081a0fec0d903b107ee06c806283e703ec38541eb81b208e20f2c1ad03cd048e10b82850b22048c2ca41378a7a04dc0424149832a024a091c1590109042e08581488107048c041411f823e020a0a2c1450105051e0a3808280cf019c04140f781ee020a07ac0f5010503f607e808281f703ec04140638c32018a0f1c61100c5076e30a806283b3184c03141d584be018a0e6c42b00c507061338062835709a403141a984d6018a0cdc26d00c506562b08062832715640314085810a018a0c6c61b00c505760ae806282fb1714031417b8b8e018a0b8c3bf117d02ee1d480ba807700ec170407b8b8201ea065c3f9019504ce2dd81aa824317040ca411b8b8208a2080c27d0631003e1bb800e80b32d9c080400780b2001a059c0070fc50206059808280db097403140498442018a003c20d000e1d0a01acac915da2cbc099401992ba08fc28b850f14f22a04090400790be216402480630032218401a861b000d00d6430804900c600d41108006806b21840c18035099201b412582370352020404181df17f9020602481eb043a1c343c481f7146604c408d8080826304c40878aaa80db27643c4403590c225940248063000e08843e3870d0f12132448c81f704ee15fc2bd897d049e09341a0815703321a6c36f80230069006642c806d030600642f387c68033006419c818281b30994031406d800e01240318247007a020c03687c702d2099440d816d0e0501b611f8275047e2164003804900c6091c3fe870d049e09345768acd165e0b0c4e78788809301242f085fd000e188c2b582af02f605f2024c78910c217f4024819b039a0ccc0e08861004217f4024817110b201b40cd81cd0666063453987fd0e1a05b40b4818b0326072c02780ab01b20d3c507847c831b144c0c6857e839b218400385fd025a2a120d8c18b0326013c0a9419b90c207dc0c3419780aa24e407380ad05dd06361888315090105c60b88860830f04b40c1417d8c861f1a0bdc183018e2184003824702be216403187fd0e1a006419e416b848e018a0b3c3bf06e605440e6816702fa101c067843d01ce0cec4c6416384b2018a050c0631122257c0508b7a810f2244043806312be09fc0f3859502b20212092c1250105054e0a98350820320b426988828093040402487ee8203057c26887e90093018c01084db098a134426b815f009220a2038c1d30652024a024c88100c61aa4442804900e2018c080809b84120ada038c10110122f8c04d80830f9a066c0098003034201c4456404980c604041ba8885056e20245f1809b010601243e6414384621fc209ec56b003a257a097c5950b2205640b241018fd2016442c40ef818a03ba07cc77d00021e22058c7ef00a7014c3be4065842a0a3403e401f8f2e1ccc00f806300ca1dec321877c80cb100c0fe8083007a1df200fc7970efa1ccc000803d0f12007c041406382be1fcc03188310f321d4c032892d1129018e3f9888700c622643a98065112a1e640fb838109a21cb4058889b02d205b40e580ab025e064a058c75300ca17dc54282170bf2077c0db88db1631025612088e081170904454408381f21d9c104877301f21d9c041815f01621db2041c169010604b43aa877501061d6c0808759012a022a080c731033605b4372813d020207ec3b24101847203e43b38209100e05543b980b50202086c0d881d302ea024c014835b0ec208040a880410b1d04f607c876702da1b9410482630426074c469823303ca07543b240838eaa1d6c3b9877101f21bac26b81f702da05a437281930156020c0af876d025f135c288857f0d1a2d1419b83170c55020e3b880830eb607dc3ba816d0bf2077c0db876504ee092c11c81d703c9020e3ad81f70eb228cc0f9877502e21db41cf87590eb628cc0f981f7010609da054c5b7149d020e3b9877503ee135c07c86eb04a2) (ReplayFast.packedGroup 6 0x12d402c84bd010a2574284820f07320b5c15182d9037a02942c789d10422018c0e681d28067003c1048399051a00cc23e4025801e006400187d9016225ac45c87bb080e0044059820902f607ec06c80b70b66075c0ed803f010a23ca008c3f7087e03840628949005e032c00889ef0619006639987510e72000c007873b0dce00940b4816d039602f400c8736804b0fdc1218be51592038413c89cf165e07bc161812b1286045c01280348067116c22e815d0b6500be1fe80c50269000e001805100061df439980f9005e1e540078243006605ac3c980d5011100ce00187950efa00bc121873301f2003c37780330f260264025878b0ef609e42ea85ef128a07b40e483ff07d6093c17d80690116025c28480e901860854104807505e60a34452847c806715ac02081030ef5006e0db8a42800701bc01c801b006600bc001804902d6224c04680d901a224b44174003801e021c0378039003600cc01785f70126224c04c886f00da04dc001808280db01bc019802f003617dc01c809300da224a049c5f70ad60104046c3530fa9021e03780db112d01be019800f00de01de0bd84d1041216cc22d8a03073101060bd80d903fa05b41048239039e04040eb81c50b6602d40a68041021101be017801b1076257c0178033001e224404c886d00ee1174036853d0006046c416406d82f607640d4819b012609fc037806d028101de4af889102f60284042820103b2066c0d481d3010e024a025c17b01b207f4104808503ae012a02bc151011900ce00d802f001e02cc000803900ee1d343a7816b0066006c0598001001e00bc03b874d007205ac0be816317ca092c0ed4033848613441fe882300021b9c39d814f1296262c2f780c101920a642e985d50ba200cc18587370c82273c02b818f03fa05e40424077800201dc01c40838bee20ba03bc24307fa03c200dc077001e00bc041816b0199000e1308003042e0a6a001c22d04c204e4085806d013e01bc0c9801b000606841934083801e1ce401780830166034c051809982c603cc1b9828b05b603dc00d813b01320b2408540f78326078a051c0d3001e00bc39c8083016603dc10b8261045a0a6c09c806d0216028c0378193010a000c00b82de80df0794037801a81ef00bc0078739010602cc06987e50fde1f7416280fb01ee04dc0a040f783aa01b40e98123035a03da07dc7dd00aa1fbc07d840705360cec0d783a101cd03ee3ee817b072a23a41b382b1010a047410881d881ef068400d40d3801e00bc066c7ed0fde1ce40418065016502e60d280d9046d020e1fe80c512961f940b1817d0df600c43ee828712961f94071838d019e241a028c0db0f2d00be01787330f2a03e400780db00a21e5c032879280ef036c3f8405182d6083c02e8209042e0a040a281470c7205240f3403980ee1d42017c00f007202e402880b3041e017410a821702f605140a3828d005e07a4049808311be02d40d48177043501461c0800100ee1cec373814300ce05140a380930386040439b823f04ea09e412781f500a102e606d80390fe203340b580f70166083c069805d041202e207bc16b0702019c0a281470126065410140f58b76134448e868d0175034e0b5822d04c2085c0a281470536024c036819503ca079c0d089e4819b003c01c84d10fda03340598215051a2d12066c7390fb21bec03e40678016019c069407d89a2144406683e70d1a032c4d9838100fa28ec49582bd0712069c185868f048a08740058145028e03a43fc8093009e070c0bf40cd819a17c201cc0db03ba00e4059813d041e0174104821701730a040a281470c7202e201cc00f03ba02cc10a8891169200e206dc0490bed034e08080f70125033654785eb01c20a642e985d501a502de06c81ce801f003c3f4405d841e085410b8206809716cc0ec8193007d003e05b805d02d205b40e5804b001e173c2ea87cd017b03ec0f5404b8f1e22044ec8a33049608fc3e680fb0471003e0b082090ad60e543a4800f02c201740b4816d039602ac3c78381016e1c6405e82cb077e219c06d88d3019e084c07380e31672012c066865901ea08fc11c87cc81eb1acc13a85ef04f207241f9818906a2052a06dc161016e202407d80fd0f9a08fc4ae85ef159a0c6c11584eb0006085205ec7490f1e220c41482a9073a036c46980fb03161f340f781f5047e2a040cb400f82c201740b4816d039608243a4878f041e08540078217005e201c18f8829017a020c092892d01ea051c44080b98126074c097405d82c204343a480b7007a090c3c788090e3209e40f781f517ca083c10b882900aa02e402e410d8e9202dc01e8161021a01fc433410d816e1754441803d04861e3c0b088090e3216ec13c8945146617bc0f681ef03ea09441278881122e0ffc1f5808f058617b436284ef09e201a42848631041616ac1178367021a01d449c882881ef06ac07b41018382040205bc153110a00240938881037628cc4ec823d049602dc3e64153910a17e444281b3036e165c0b0892303d206e409fc0fd0105049e0c6813e81ef03dc11c410182e608da06fc311020102f61cc8395005e0a2409240098012001c0b681df01be0acc10a40b98496008405c80550d8a00a40c5893901ce05d40fa80bd019e042416381790c6102de05b823681bf037c04d800681bf04a400440d78ad6))) (q (q (ReplayFast.packedGroup 5 0x3bc3dd4023800a000408a80070efa001405983fd0002031400386fb0fb216dc00784d1005e252c4cf81830fca143c28b89b30062279c0d183910fba0bcc0ff830b051a1a8c40a8072800b000400e8005001e1344104822680432474007401b83f20442002c001001e00143be800900ca008200cc125023e00b40f940058136003c3ca8783099e00141048215051a088a002c7930f2a1e0c00780050efa01fc3c5845d02b2048429e820f003600640f681d304f2090c0a2805c8037082431c40198b1a09ec2c7401780020056003877c80270b043518ad1127100160008009018d000e26880ff11720fdc04a86c5127227bc07185ad006a145c1a886b90c8e19940308113015e0f52000c001004a1e54002800f024e041c2fc879501f2142400183750689000e0d9801a8003009401180050bc2000c007801500b600040598127002620440ef817b002e1f440b680b7017203640e28ab3020a08e200bca99047a29e45408945139e066412586a10dae006200ac0250006008c00784d1000a00544ec81f704f2064400b8131047a17e428489190139005e0028025002a000400980b2802b008c0078005002a134401340158fb2008c0128003001e13440598015113e03144a4804707e2282451b80e30fba1f9421d83670b36033c2d6840700f2013200ac005001e008c26880150bf214240758379068900560078005004a008c00180b30df613442b582ad0fca00a400a807b002e1f74001856b00ce077c01580a7054900a605983690b761bec3ec84d113662fd406e85f90a121a3401481f103f228ec072899b01e900a61b4857b0afe0d1c1a680bb086e10444f381d08047001401480230bed00a60128005001e13343f780010166009e2fc85090071004e0ef82150bf206dc0dc81e9027e004a012c00502f6009a011c18d112100160018005003d006626886c500020064011803b07ea10e2011c055118e00a200cc4d1047a29e415a817f12622ba4346847b004618ba002c0050286003c03b8896800b00640128005007a000a011c5990b4a03b40ce40058032009400080b30006003c01984d1153208240b4817b02da071405580bd007e008c002827d05d60bd4183402389a22a6400080230a22143c28b804104f209d44e78acd03de0c3457182c28083000426880230a2e143c288823f0bd21f443e0843f0876291c099830d08121f2201fc00f09a20b2c02a80290316083c0738175038e07d415480cf04360e74125819704ea16b42f48039836a085201ac119087e038406f8a8e80470464182848108f60fcc22f806b004500ce00080b3001e08240bd8bd3017a1f4c2f388910066) (ReplayFast.packedGroup 4 0x3c05887d900220452006c381002d002e0028001021e2b9420589b5061900160008005000e1fbc00280b30046002c0008005000e05a40df801880170054002800b00020014003801b0306004c007801509a204542db87bb0fb21bec01180cb0bb626cc04081c300421f74006899f0d1a067c012845d08f20f1c1c4863114e203a4027808e804b05540bb816500ad00360008005000e003c00a87d90df6045426885b71366004c06580210fba008c04081c30036060c3dd85db0a12143c012845d078e0034185863113920dac2d5821f121a106420a808f006e2ce2006c0010bb6003c26885b702f2115c52a800d06d629c4112402584c205440384021843202fc49c401b8002001400387d9001e005408a86fb0026008c03e40138002001400387bb001e0054268811513661bec3ec80c70fe202a402f85f7051209bc0b687e10bf214240758b010d1a00840aa80130fba0b7c17380430b6608140b481e08027015400d89bb01ce0b8c00940158002001400a401981020062011c0050002001c3be8001022a0014059800f000e008c06380c513de13244d987f10df61f642db8025043a17e428480eb0d1a2bac1e68299004e03142db8aab0ff205bc18540278df61f64557825b0af607c417b402580020454059800f0992001c37d87d90b6e)) (q (ReplayFast.packedGroup 3 0x4b43f84003800204543be800f0002001400883f701fe267c0708315001e0014000801113aa13441fb800d000e000c21f8a9917da0244005401180020074008828304fa003c3bf84d108f9004600280010252004400780070166005c2688038802300540098001002e04540008005153200642f488c30876102c008825317290066000800f000a2a644e989cf14960bc200bc01f0009005602980048027000400487f08023003c00080050b9e17ac28b8bed01c20114161866316722ccc4f7400d80022d34007400780020e04003800d0fe2061c00080050ad600341c08007015a1fc2006c00d0bc200041c08007000a) (ReplayFast.packedGroup 1 0x57c000801d000a1f640014005800a00040088be30011000e002800100061fc406b87ed0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2299557 : (runProg 6 (evenMask 217) (s2299557,get4 s2299557 0) p2299557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h22 h44 h58 h64 h74 h90 h91 h92 h94 h110 h122 h125 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2299557 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4087,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1212,Z2351,Z3231⟩,⟨⟨(R u7 Z316 7),Z4154,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3557⟩,⟨Z637,(R u101 Z1891 101),(R u101 Z2738 101),Z3913⟩,⟨(R u91 Z958 91),Z2117,Z2890,(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1449,Z2409,Z3304⟩,⟨(R u71 Z364 71),Z1737,Z2632,Z3641⟩,⟨(R (R Z702 u94 94) u110 110),(R u101 Z1937 101),Z2781,Z3931⟩,⟨Z1051,Z2188,(R u57 Z2924 57),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4122,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1510,Z2466,Z3353⟩,⟨Z447,Z1791,Z2654,Z3742⟩,⟨(R u71 Z749 71),Z2025,Z2808,(R Z3949 u76 76)⟩,⟨(R Z1126 u94 94),Z2254,(R u57 Z3013 57),Z4053⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4138,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u91 Z1590 91),(R u57 Z2497 57),Z3427⟩,⟨Z548,Z1867,Z2679,Z3854⟩,⟨(R u82 (R u65 Z847 65) 82),Z2057,Z2841,Z3968⟩,⟨(R u71 Z1169 71),(R (R Z2325 u110 110) u125 125),Z3158,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1234 u84 84) u96 96),Z2383,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u82 Z2586 82),Z3601⟩,⟨(R Z651 u69 69),(R u101 Z1898 101),Z2753,Z3919⟩,⟨Z989,Z2135,Z2905,(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4108,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R Z1468 u157 157),Z2420,(R (R Z3316 u96 96) u124 124)⟩,⟨Z386,Z1752,Z2641,Z3651⟩,⟨(R u7 Z716 7),Z1958,Z2790,Z3935⟩,⟨Z1058,(R (R Z2195 u44 44) u171 171),(R u57 Z2928 57),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z153,(R Z4126 u124 124),Z153,Z153⟩,(R (R Z1526 u22 22) u26 26),Z2478,Z3380⟩,⟨Z458,Z1817,Z2658,Z3753⟩,⟨(R (R Z805 u76 76) u96 96),Z2029,Z2815,(R Z3954 u76 76)⟩,⟨(R u7 Z1137 7),(R (R Z2274 u76 76) u124 124),(R u121 Z3039 121),Z4057⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,Z1595,(R u121 Z2516 121),Z3449⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u37 Z1873 37),(R (R Z2699 u84 84) u124 124),(R Z3896 u76 76)⟩,⟨(R u90 (R u82 Z895 82) 90),(R u57 Z2067 57),Z2856,Z3972⟩,⟨(R u71 Z1175 71),Z2336,Z3178,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u91 Z1372 91) 92),Z2389,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z332 71),(R Z4162 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1724,Z2607,Z3609⟩,⟨(R (R Z673 u16 16) u142 142),(R u37 Z1906 37),Z2764,Z3923⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2909,(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4113,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R Z1473 u157 157),Z2432,Z3321⟩,⟨(R u1 Z401 1),Z1758,Z2645,Z3666⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1974 7) 37),Z2794,(R Z3939 u76 76)⟩,⟨(R Z1072 u69 69),Z2217,(R u121 Z2942 121),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,Z1557,(R Z2482 u110 110),Z3386⟩,⟨Z494,(R (R Z1842 u44 44) u164 164),Z2662,Z3810⟩,⟨Z811,Z2034,Z2829,(R Z3958 u76 76)⟩,⟨(R u7 Z1145 7),(R u37 Z2281 37),(R u57 Z3110 57),Z4061⟩⟩,⟨⟨⟨Z293,Z4146,Z293,Z293⟩,Z1608,(R u121 Z2532 121),Z3519⟩,⟨(R Z621 u5 5),(R u37 Z1879 37),(R u37 Z2710 37),(R Z3900 u84 84)⟩,⟨(R u90 (R u82 Z910 82) 90),(R u57 Z2080 57),Z2866,Z3976⟩,⟨Z1189,Z2342,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u91 Z1377 91) 92),Z2398,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4166 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1729,(R Z2619 u179 179),Z3613⟩,⟨(R (R Z678 u16 16) u142 142),(R u37 Z1911 37),(R Z2776 u22 22),Z3927⟩,⟨Z1041,(R (R (R Z2168 u74 74) u110 110) u122 122),(R u57 Z2920 57),(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u65 Z431 65),Z1765,Z2649,Z3690⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),Z2799,(R (R Z3945 u76 76) u96 96)⟩,⟨(R u82 Z1109 82),Z2221,(R u57 Z3001 57),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z164,Z4134,Z164,Z164⟩,Z1569,(R Z2487 u110 110),Z3417⟩,⟨(R u91 Z531 91),Z1855,Z2666,Z3820⟩,⟨(R u1 Z830 1),Z2052,Z2834,Z3964⟩,⟨(R u71 Z1161 71),(R Z2299 u173 173),(R u57 Z3117 57),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4150 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3545⟩,⟨Z629,(R u37 Z1885 37),(R Z2722 u181 181),Z3908⟩,⟨Z921,(R u121 Z2102 121),(R (R Z2880 u64 64) u184 184),(R (R Z3980 u22 22) u84 84)⟩,⟨Z1201,Z2346,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4088,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1224,Z2353,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4155 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u82 Z2574 82),Z3560⟩,⟨Z641,(R u101 Z1892 101),(R u101 Z2742 101),Z3914⟩,⟨(R u91 Z961 91),Z2122,Z2893,(R Z3987 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1451,Z2411,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u71 Z365 71),Z1749,Z2633,Z3644⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u101 Z1938 101),Z2783,Z3932⟩,⟨Z1053,(R (R Z2191 u44 44) u171 171),(R u57 Z2925 57),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4123,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1516,Z2468,Z3359⟩,⟨Z451,Z1799,Z2655,Z3743⟩,⟨(R u71 Z751 71),Z2026,Z2810,(R Z3951 u76 76)⟩,⟨Z1129,Z2260,(R u121 Z3036 121),Z4054⟩⟩,⟨⟨⟨Z284,Z4139,Z284,Z284⟩,(R u91 Z1591 91),(R u57 Z2499 57),Z3430⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z1868,Z2685,Z3866⟩,⟨(R u65 Z849 65),Z2060,Z2843,Z3969⟩,⟨(R u71 Z1171 71),Z2330,Z3166,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1253 57),Z2385,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R u71 Z327 71),(R Z4159 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3602⟩,⟨Z652,(R u101 Z1901 101),Z2754,Z3920⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2906,(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4109,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1469 u157 157),Z2424,Z3317⟩,⟨Z387,Z1753,Z2642,Z3661⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1962 7) 37),Z2791,Z3936⟩,⟨Z1060,Z2203,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z155,(R Z4127 u124 124),Z155,Z155⟩,Z1553,Z2479,Z3382⟩,⟨(R Z461 u26 26),Z1818,Z2659,Z3754⟩,⟨(R (R Z807 u76 76) u96 96),Z2030,Z2817,(R Z3955 u76 76)⟩,⟨(R u7 Z1139 7),(R (R Z2275 u76 76) u124 124),(R u121 (R u91 Z3040 91) 121),Z4058⟩⟩,⟨⟨⟨Z289,Z4143,Z289,Z289⟩,(R u91 Z1597 91),(R u121 Z2519 121),Z3500⟩,⟨Z599,(R u37 Z1874 37),Z2700,Z3897⟩,⟨(R u90 (R u82 Z899 82) 90),(R u57 Z2070 57),Z2859,Z3973⟩,⟨Z1177,Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u91 Z1373 91) 92),Z2392,(R Z3259 u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4163,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1726,(R Z2615 u179 179),Z3610⟩,⟨(R (R Z674 u16 16) u142 142),(R u37 Z1907 37),Z2765,Z3924⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R (R Z2164 u110 110) u122 122),Z2910,(R Z3995 u84 84)⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1487,Z2433,Z3322⟩,⟨(R Z410 u137 137),Z1761,Z2646,Z3668⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1988 71) 101),Z2795,(R (R Z3940 u76 76) u84 84)⟩,⟨(R Z1075 u69 69),Z2218,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z160,Z4131,Z160,Z160⟩,Z1562,(R Z2483 u110 110),Z3388⟩,⟨Z497,(R (R Z1843 u44 44) u164 164),Z2663,Z3811⟩,⟨(R u1 Z823 1),Z2035,Z2830,(R Z3959 u76 76)⟩,⟨(R u7 Z1146 7),(R u37 Z2285 37),(R u57 Z3111 57),(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4147,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2537,Z3521⟩,⟨(R Z625 u5 5),(R u37 Z1880 37),(R u37 Z2712 37),(R Z3901 u22 22)⟩,⟨(R (R u82 Z913 82) u84 84),(R u121 Z2093 121),Z2869,(R Z3977 u124 124)⟩,⟨Z1191,Z2343,(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 (R Z1393 u89 89) 91),Z2401,Z3292⟩,⟨⟨(R u7 Z344 7),Z4167,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1732,Z2623,Z3632⟩,⟨Z680,(R u37 Z1913 37),(R Z2777 u22 22),Z3928⟩,⟨(R (R Z1044 u5 5) u22 22),(R (R (R Z2169 u74 74) u110 110) u122 122),(R u57 Z2921 57),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4119,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3328⟩,⟨(R (R Z436 u74 74) u89 89),Z1773,Z2650,Z3691⟩,⟨(R u71 Z742 71),Z2011,Z2802,(R Z3946 u76 76)⟩,⟨Z1112,Z2222,(R u57 Z3002 57),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4135,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R Z1574 u27 27),Z2488,Z3420⟩,⟨(R u91 Z535 91),Z1858,Z2667,Z3823⟩,⟨(R (R Z833 u18 18) u145 145),Z2053,Z2836,(R Z3965 u96 96)⟩,⟨(R u71 Z1163 71),(R u101 Z2313 101),(R u57 Z3118 57),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4151,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1659,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3550⟩,⟨Z631,(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101),(R Z3909 u96 96)⟩,⟨Z924,(R u121 Z2106 121),(R (R Z2881 u64 64) u184 184),(R Z3983 u84 84)⟩,⟨Z1202,Z2347,(R (R (R Z3210 u94 94) u110 110) u122 122),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1229 u84 84) u96 96),Z2354,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),Z4156,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u82 Z2577 82),Z3598⟩,⟨Z644,(R u101 Z1895 101),(R u101 Z2745 101),Z3916⟩,⟨(R Z966 u84 84),Z2124,Z2896,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4105,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1456,Z2414,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u71 Z368 71),Z1750,Z2636,Z3645⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u101 Z1941 101),Z2784,(R Z3933 u124 124)⟩,⟨Z1054,(R (R Z2193 u44 44) u171 171),(R u57 Z2926 57),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R (R Z1521 u22 22) u26 26),Z2469,Z3372⟩,⟨Z453,Z1813,Z2656,Z3746⟩,⟨Z788,Z2027,Z2811,(R Z3952 u76 76)⟩,⟨(R u7 Z1132 7),(R (R Z2272 u76 76) u124 124),(R u121 Z3037 121),Z4055⟩⟩,⟨⟨⟨Z285,Z4140,Z285,Z285⟩,(R u91 Z1592 91),(R u57 Z2503 57),Z3443⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1869,(R (R Z2695 u84 84) u124 124),Z3868⟩,⟨(R u65 Z853 65),Z2061,Z2850,Z3970⟩,⟨(R u71 Z1172 71),Z2332,Z3167,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1254 57),Z2386,Z3254⟩,⟨⟨(R u71 Z328 71),Z4160,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1712,Z2594,Z3603⟩,⟨Z659,(R u101 (R Z1904 u69 69) 101),Z2755,Z3921⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2907,(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4111 u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R Z1470 u157 157),Z2427,Z3318⟩,⟨(R u1 Z389 1),Z1755,Z2643,Z3663⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),Z2792,Z3937⟩,⟨Z1064,Z2209,(R u121 Z2936 121),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z156,Z4128,Z156,Z156⟩,Z1555,Z2480,Z3384⟩,⟨(R Z465 u26 26),Z1831,Z2660,Z3756⟩,⟨(R (R Z809 u76 76) u96 96),Z2031,Z2821,(R Z3956 u76 76)⟩,⟨(R u7 Z1141 7),Z2276,(R u121 (R u91 Z3041 91) 121),Z4059⟩⟩,⟨⟨⟨Z290,(R Z4144 u124 124),Z290,Z290⟩,(R u91 Z1598 91),(R u121 Z2525 121),Z3501⟩,⟨Z605,(R u37 Z1875 37),(R u37 Z2703 37),Z3898⟩,⟨(R u90 (R u82 Z907 82) 90),(R u57 Z2074 57),Z2862,Z3974⟩,⟨Z1182,Z2340,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4097 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u91 Z1374 91) 92),Z2394,(R Z3260 u125 125)⟩,⟨⟨Z334,Z4164,Z334,Z334⟩,Z1727,(R Z2616 u179 179),Z3611⟩,⟨(R (R Z675 u16 16) u142 142),(R u37 Z1908 37),Z2767,Z3925⟩,⟨Z1023,(R (R (R Z2166 u74 74) u110 110) u122 122),Z2911,(R (R Z3996 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1494 u89 89) u94 94),Z2435,Z3324⟩,⟨(R u65 Z424 65),Z1762,Z2647,Z3670⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),Z2796,(R (R Z3941 u22 22) u76 76)⟩,⟨(R u82 Z1103 82),Z2219,Z2999,(R (R Z4014 u22 22) u124 124)⟩⟩,⟨⟨⟨Z161,Z4132,Z161,Z161⟩,Z1563,(R Z2484 u110 110),Z3390⟩,⟨Z500,(R (R Z1844 u44 44) u164 164),Z2664,Z3816⟩,⟨(R u1 Z825 1),Z2049,Z2832,(R Z3960 u84 84)⟩,⟨(R u7 Z1148 7),(R u37 Z2291 37),(R u57 Z3112 57),Z4063⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2541,Z3524⟩,⟨Z626,(R u37 Z1882 37),(R u37 Z2716 37),(R Z3902 u22 22)⟩,⟨Z917,(R u121 Z2096 121),Z2872,Z3978⟩,⟨Z1199,Z2344,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1447,Z2404,Z3293⟩,⟨(R (R Z360 u16 16) u136 136),Z1734,Z2624,Z3633⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 Z1914 37),(R Z2778 u22 22),Z3929⟩,⟨(R (R Z1046 u5 5) u22 22),Z2170,(R u57 Z2922 57),(R (R Z4002 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4120,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1503,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3351⟩,⟨Z441,Z1787,Z2651,Z3692⟩,⟨(R u71 Z745 71),Z2022,Z2806,(R Z3947 u76 76)⟩,⟨(R u82 Z1114 82),Z2250,(R u57 Z3010 57),Z4051⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4136,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R Z1578 u27 27),(R u57 Z2490 57),Z3424⟩,⟨(R u91 Z538 91),Z1865,Z2674,Z3824⟩,⟨(R u82 (R u65 Z840 65) 82),Z2054,Z2837,Z3966⟩,⟨(R u71 Z1165 71),(R u101 Z2317 101),(R u57 Z3123 57),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4152,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3551⟩,⟨Z632,(R u101 Z1889 101),(R u101 Z2732 101),(R Z3910 u96 96)⟩,⟨(R Z943 u27 27),(R u121 Z2109 121),(R (R Z2884 u64 64) u184 184),(R (R Z3984 u84 84) u96 96)⟩,⟨(R Z1205 u22 22),Z2348,Z3211,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1230 u84 84) u96 96),Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),Z4157,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u82 Z2583 82),Z3599⟩,⟨(R Z647 u69 69),(R u101 Z1896 101),(R Z2748 u125 125),Z3918⟩,⟨Z976,Z2126,Z2899,(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1462,Z2418,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u71 Z369 71),Z1751,Z2639,Z3647⟩,⟨Z705,(R Z1957 u110 110),Z2788,(R Z3934 u124 124)⟩,⟨Z1056,(R (R Z2194 u44 44) u171 171),(R u57 Z2927 57),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z152,Z4125,Z152,Z152⟩,(R (R Z1525 u22 22) u26 26),Z2471,Z3373⟩,⟨Z455,Z1814,Z2657,Z3752⟩,⟨Z799,Z2028,Z2813,(R Z3953 u76 76)⟩,⟨(R u7 Z1135 7),(R (R Z2273 u76 76) u124 124),(R u121 (R u91 Z3038 91) 121),Z4056⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,Z1594,(R u57 Z2506 57),Z3446⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),Z1870,(R (R Z2697 u84 84) u124 124),(R Z3895 u76 76)⟩,⟨(R u65 Z856 65),Z2064,Z2855,Z3971⟩,⟨(R u71 Z1174 71),Z2335,Z3168,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1256 u26 26) u27 27),Z2388,Z3257⟩,⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1723,Z2606,Z3604⟩,⟨Z671,Z1905,Z2758,Z3922⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2908,(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1472 u157 157),Z2430,Z3319⟩,⟨(R u1 Z398 1),Z1756,Z2644,Z3665⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1973 7) 37),Z2793,Z3938⟩,⟨Z1067,Z2214,(R u121 Z2937 121),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,Z1556,Z2481,Z3385⟩,⟨Z493,(R (R Z1839 u44 44) u164 164),Z2661,Z3757⟩,⟨(R (R Z810 u76 76) u96 96),Z2033,Z2824,(R (R Z3957 u76 76) u124 124)⟩,⟨(R u7 Z1143 7),(R u37 Z2278 37),(R u57 Z3106 57),Z4060⟩⟩,⟨⟨⟨Z291,Z4145,Z291,Z291⟩,(R Z1603 u96 96),(R u121 Z2529 121),Z3506⟩,⟨Z609,(R u37 Z1876 37),(R u37 Z2706 37),(R Z3899 u84 84)⟩,⟨(R u90 (R u82 Z908 82) 90),(R u57 Z2076 57),Z2863,Z3975⟩,⟨Z1187,Z2341,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z4076 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4098 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u91 Z1375 91) 92),Z2395,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4165 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1728,(R Z2618 u179 179),Z3612⟩,⟨(R (R Z676 u16 16) u142 142),(R u37 Z1910 37),Z2770,Z3926⟩,⟨Z1034,(R (R Z2167 u74 74) u122 122),(R u57 Z2919 57),(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2437,Z3325⟩,⟨(R u65 Z428 65),Z1763,Z2648,Z3689⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),Z2797,(R Z3944 u76 76)⟩,⟨(R u82 Z1108 82),Z2220,(R u57 Z3000 57),(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z163,Z4133,Z163,Z163⟩,Z1568,(R Z2485 u110 110),Z3415⟩,⟨(R Z519 u27 27),Z1846,Z2665,Z3817⟩,⟨(R u1 Z827 1),Z2051,Z2833,(R Z3961 u22 22)⟩,⟨(R u7 Z1149 7),(R u37 Z2294 37),(R u57 Z3116 57),Z4064⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4149,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2547,Z3525⟩,⟨Z628,(R u37 Z1883 37),(R u37 Z2719 37),Z3907⟩,⟨Z918,(R u121 Z2100 121),Z2875,Z3979⟩,⟨Z1200,Z2345,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1448,Z2408,Z3298⟩,⟨(R u71 Z362 71),Z1735,Z2627,Z3635⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u101 Z1932 101),Z2780,Z3930⟩,⟨(R (R Z1047 u5 5) u22 22),Z2185,(R u57 Z2923 57),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4121,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1504,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3352⟩,⟨Z444,Z1788,Z2652,Z3696⟩,⟨(R u71 Z746 71),Z2023,Z2807,(R Z3948 u76 76)⟩,⟨(R u82 Z1121 82),Z2251,(R u57 Z3011 57),Z4052⟩⟩,⟨⟨⟨Z247,(R Z4137 u124 124),Z247,Z247⟩,(R Z1579 u27 27),(R u57 Z2493 57),Z3425⟩,⟨(R Z541 u76 76),Z1866,Z2676,Z3825⟩,⟨(R u82 (R u65 Z843 65) 82),Z2056,Z2839,Z3967⟩,⟨(R u71 Z1167 71),(R u101 Z2320 101),(R u57 Z3124 57),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4153,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3555⟩,⟨Z635,(R u101 Z1890 101),(R u101 Z2736 101),Z3912⟩,⟨(R u91 Z954 91),Z2112,(R (R Z2885 u64 64) u184 184),(R Z3985 u84 84)⟩,⟨(R Z1206 u22 22),Z2349,Z3225,Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2299557 ok2299557)
