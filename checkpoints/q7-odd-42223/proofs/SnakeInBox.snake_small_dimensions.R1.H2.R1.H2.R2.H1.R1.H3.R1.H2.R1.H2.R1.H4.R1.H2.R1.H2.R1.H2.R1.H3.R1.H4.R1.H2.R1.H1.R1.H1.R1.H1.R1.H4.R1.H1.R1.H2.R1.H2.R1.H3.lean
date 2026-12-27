import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2481024 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 1053944579064422562) (lf 53332220182560) (lf 13893025846)) (node (lf 1433759) (lf 34088551759894) (lf 17248886993) (lf 1433759)) (node (lf 7969714099905612644488) (lf 12027736546106405347334) (lf 3309887) (lf 7969714099905612644488)) (node (lf 55528088969251) (lf 720916) (lf 13087473688) (lf 55528088969251))) (node (node (lf 10000343173) (lf 11745452199) (lf 1099005867797004452) (lf 13087801408)) (node (lf 1543675923) (lf 106115288703129) (lf 1108019663920054450) (lf 1543675923)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 3211615) (lf 6375596055)) (node (lf 125905692565667) (lf 6510288983) (lf 10469629980) (lf 125905692565667))) (node (node (lf 1630343) (lf 12953460911) (lf 7047274597) (lf 125357748158536)) (node (lf 3556941829) (lf 105565599989916) (lf 17248821441) (lf 3556941829)) (node (lf 35736342700049) (lf 630853) (lf 11275395112) (lf 35736342700049)) (node (lf 30239724216359) (lf 5973286937) (lf 117659019165736) (lf 30239724216359))) (node (node (lf 9887797112474236461060) (lf 12282388643) (lf 128108474212521) (lf 17047486560)) (node (lf 118209782161559) (lf 1728707) (lf 3260687) (lf 118209782161559)) (node (lf 106113677861009) (lf 1712209) (lf 14362402902) (lf 106113677861009)) (node (lf 468400752277356552) (lf 123160135041180) (lf 17047060524) (lf 468400752277356552)))) (node (node (node (lf 1597573) (lf 216197523944275980) (lf 9445746397716005191840) (lf 126456051843126)) (node (lf 3288473609) (lf 1107986675685277862) (lf 140753461969072) (lf 3288473609)) (node (lf 7969822190145161560200) (lf 8486466157489704943750) (lf 3227973) (lf 7969822190145161560200)) (node (lf 24741763391493) (lf 1761367) (lf 123155503644696) (lf 24741763391493))) (node (node (lf 11074183301) (lf 35737416622125) (lf 1099005867796758692) (lf 123158187999296)) (node (lf 29138736029715) (lf 864792845361676440) (lf 17114783927) (lf 29138736029715)) (node (lf 14966595743) (lf 22146564172) (lf 3211631) (lf 14966595743)) (node (lf 125905692598437) (lf 53332287348809) (lf 125354795368476) (lf 125905692598437))) (node (node (lf 40134926082057) (lf 12953460909) (lf 7047274537) (lf 15033172047)) (node (lf 86321931657349) (lf 35738356211743) (lf 3227907) (lf 86321931657349)) (node (lf 87046200935750735069642768) (lf 13758931085) (lf 12080701492) (lf 87046200935750735069642768)) (node (lf 100616656707747) (lf 123709622395033) (lf 17047027752) (lf 100616656707747))) (node (node (lf 112711552868493) (lf 434212) (lf 827469) (lf 112711552868493)) (node (lf 18143619768341) (lf 6778593349) (lf 3227925) (lf 18143619768341)) (node (lf 8265006124671624773776) (lf 123709085556937) (lf 15301927012) (lf 8265006124671624773776)) (node (lf 128104447402121) (lf 1576312102153994270) (lf 13087703092) (lf 128104447402121)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 15504023779) (lf 13423296584)) (node (lf 5436219409) (lf 1107986125593821334) (lf 2007267) (lf 5436219409)) (node (lf 1286173) (lf 44535120437257) (lf 3162443) (lf 1286173)) (node (lf 55528088969221) (lf 48384350666774) (lf 92369446043676) (lf 55528088969221))) (node (node (lf 1105927) (lf 35737416605713) (lf 57181517430822) (lf 13423370312)) (node (lf 3556941843) (lf 12953542813) (lf 1153061708850118878) (lf 3556941843)) (node (lf 35736342749213) (lf 1794255) (lf 3252619) (lf 35736342749213)) (node (lf 99517413499013) (lf 48934106505241) (lf 98967321215016) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 11879653521) (lf 15638257893) (lf 15436734566)) (node (lf 30238247673875) (lf 35738356162593) (lf 3350935) (lf 30238247673875)) (node (lf 106113677910169) (lf 663631) (lf 1523847) (lf 106113677910169)) (node (lf 100617059360931) (lf 123159866572952) (lf 105564659515436) (lf 100617059360931))) (node (node (lf 253959) (lf 12416622757) (lf 1957999) (lf 253959)) (node (lf 396334361072549896) (lf 11953940561512800755716) (lf 3326231) (lf 396334361072549896)) (node (lf 11476967587) (lf 123709085524113) (lf 2080903) (lf 11476967587)) (node (lf 8560118005452542083208) (lf 140202833862815) (lf 117659824472116) (lf 8560118005452542083208)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 7047258181) (lf 15033909344)) (node (lf 11879587985) (lf 106115288719529) (lf 2023635) (lf 11879587985)) (node (lf 2214846487) (lf 3837319128084159971336) (lf 3293515) (lf 2214846487)) (node (lf 95119098552483) (lf 9076770979996205891734) (lf 12483526684) (lf 95119098552483))) (node (node (lf 581639) (lf 97318524526761) (lf 9076843046387410583718) (lf 15436636262)) (node (lf 3556974613) (lf 12953493677) (lf 140204243271902) (lf 3556974613)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 10201653272) (lf 35736342732825)) (node (lf 8412490009117514285188) (lf 729161) (lf 13087604776) (lf 8412490009117514285188))) (node (node (lf 110511187435657) (lf 12550840499) (lf 15638257833) (lf 126458199326806)) (node (lf 84023517438318590189256710) (lf 17248559281) (lf 3326221) (lf 84023517438318590189256710)) (node (lf 106113677893785) (lf 1712335) (lf 13422878792) (lf 106113677893785)) (node (lf 216195324652584968) (lf 123709890977949) (lf 117659287601196) (lf 216195324652584968))) (node (node (lf 1302673) (lf 34638307581975) (lf 17114718383) (lf 1302673)) (node (lf 88520954929289) (lf 1026932878448541828) (lf 3178801) (lf 88520954929289)) (node (lf 8338730055520019054755) (lf 14698602707) (lf 98966247473176) (lf 8338730055520019054755)) (node (lf 129204361732267) (lf 1843297) (lf 17047126068) (lf 129204361732267))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 123710025212113) (lf 117659958689846)) (node (lf 927837191354318982) (lf 100617327796375) (lf 140753462165712) (lf 927837191354318982)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3326271) (lf 7969822190145161576596)) (node (lf 29140078338083) (lf 5906137108) (lf 109961363914776) (lf 29140078338083))) (node (node (lf 11074084997) (lf 16040452263) (lf 1044961022799544484) (lf 109964048269376)) (node (lf 14161240211) (lf 101716973658265) (lf 16443547829) (lf 14161240211)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 3277151) (lf 6375858207)) (node (lf 125906229436579) (lf 5973401673) (lf 13892812828) (lf 125906229436579))) (node (node (lf 1122313) (lf 106114751766697) (lf 57731273498697) (lf 126457259802696)) (node (lf 83417800140907063963435012) (lf 105565599924380) (lf 141304291655872) (lf 83417800140907063963435012)) (node (lf 53328528744465) (lf 14027432133) (lf 11543085063) (lf 53328528744465)) (node (lf 56628540153895) (lf 123709622509769) (lf 123156577386536) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 12282388627) (lf 15638012073) (lf 126459138850916)) (node (lf 118209782145171) (lf 1859779) (lf 3293455) (lf 118209782145171)) (node (lf 123705863905425) (lf 53331750395977) (lf 15033171975) (lf 123705863905425)) (node (lf 97318121824421) (lf 1826911) (lf 100067638165556) (lf 97318121824421)))) (node (node (node (lf 1204359) (lf 792728653582860428) (lf 9445746397716005126304) (lf 17047142454)) (node (lf 5435957257) (lf 1107986675685277846) (lf 1153052362061512880) (lf 5435957257)) (node (lf 1269787) (lf 1646665) (lf 3211591) (lf 1269787)) (node (lf 55528357437477) (lf 52232641372183) (lf 125354526933016) (lf 55528357437477))) (node (node (lf 13221666949) (lf 35737416622121) (lf 1892455) (lf 125357211287616)) (node (lf 1677893651) (lf 102816283967642) (lf 16577781975) (lf 1677893651)) (node (lf 14966579355) (lf 1695949) (lf 3244399) (lf 14966579355)) (node (lf 99517145063557) (lf 6510288983) (lf 126454307012636) (lf 99517145063557))) (node (node (lf 79791760533807327459983364) (lf 11879686289) (lf 57731273269289) (lf 15034081376)) (node (lf 99516339658901) (lf 1432179870104141854) (lf 3252619) (lf 99516339658901)) (node (lf 88521357631641) (lf 14832738445) (lf 12214255623) (lf 88521357631641)) (node (lf 100617059377319) (lf 123159866687688) (lf 98967589650476) (lf 100617059377319))) (node (node (lf 95118293049477) (lf 434196) (lf 827437) (lf 95118293049477)) (node (lf 18143619768329) (lf 4899512325) (lf 3277077) (lf 18143619768329)) (node (lf 2617548835) (lf 14027432137) (lf 15435874311) (lf 2617548835)) (node (lf 6789194545579406164104) (lf 140202833862875) (lf 109963242962996) (lf 6789194545579406164104)))) (node (node (node (lf 1597603) (lf 7449485359) (lf 15772459235) (lf 1523791)) (node (lf 11879456909) (lf 106115288719541) (lf 2007251) (lf 11879456909)) (node (lf 17594132414476) (lf 57729259970569) (lf 3195211) (lf 17594132414476)) (node (lf 29140078338053) (lf 423386749323493398) (lf 94568469331996) (lf 29140078338053))) (node (node (lf 73735) (lf 35737416572945) (lf 9076870068535266394310) (lf 14362894422)) (node (lf 29139004497941) (lf 12550840493) (lf 140754603131118) (lf 29139004497941)) (node (lf 35736342749209) (lf 1925327) (lf 3187075) (lf 35736342749209)) (node (lf 125906229502117) (lf 6510288969) (lf 100066832859176) (lf 125906229502117))) (node (node (lf 110511187370117) (lf 12953460881) (lf 128108608659657) (lf 2080847)) (node (lf 30238650343447) (lf 4362584112) (lf 3211529) (lf 30238650343447)) (node (lf 123705863954585) (lf 647239) (lf 12885426183) (lf 123705863954585)) (node (lf 8486285992611741450374) (lf 14967087323) (lf 13087637548) (lf 8486285992611741450374))) (node (node (lf 385031) (lf 12148056213) (lf 201218077605934) (lf 385031)) (node (lf 396334361072533512) (lf 125907840344261) (lf 3178785) (lf 396334361072533512)) (node (lf 12013838499) (lf 14027399313) (lf 85772107743256) (lf 12013838499)) (node (lf 8560118009301034123400) (lf 140202699579551) (lf 123157382692916) (lf 8560118009301034123400)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 6778560549) (lf 15302344804)) (node (lf 14027202705) (lf 106115288719513) (lf 2023603) (lf 14027202705)) (node (lf 4228128799) (lf 114912455614661) (lf 3342667) (lf 4228128799)) (node (lf 99517145063587) (lf 9076798002144061472918) (lf 105563585773596) (lf 99517145063587))) (node (node (lf 1122439) (lf 11879702701) (lf 9076870068535266164902) (lf 2080963)) (node (lf 29139004465157) (lf 12953493661) (lf 17249067233) (lf 29139004465157)) (node (lf 53328528777241) (lf 5436448837) (lf 10469212167) (lf 53328528777241)) (node (lf 1368103) (lf 729113) (lf 109962437656616) (lf 1368103))) (node (node (lf 110512261177481) (lf 12148170915) (lf 128108608430249) (lf 17047404630)) (node (lf 87421443301523) (lf 1153027619828400288) (lf 3162383) (lf 87421443301523)) (node (lf 123705863938201) (lf 1695943) (lf 1695751) (lf 123705863938201)) (node (lf 468400752277372964) (lf 123709890863261) (lf 123156845821996) (lf 468400752277372964))) (node (node (lf 1433745) (lf 4161200166) (lf 140203773452463) (lf 1433745)) (node (lf 119307280507017) (lf 1630279) (lf 3309873) (lf 119307280507017)) (node (lf 1351717) (lf 14430134419) (lf 100065759117336) (lf 1351717)) (node (lf 102815948431523) (lf 53332622901328) (lf 12483739702) (lf 102815948431523))))) (node (node (node (node (lf 1204357) (lf 3288703019) (lf 123710025113761) (lf 123157516910646)) (node (lf 1187857) (lf 135801968320663) (lf 140753462165680) (lf 1187857)) (node (lf 7969822186296669536392) (lf 7896134315035445444742) (lf 3350935) (lf 7969822186296669536392)) (node (lf 55528894275619) (lf 557076) (lf 13892780056) (lf 55528894275619))) (node (node (lf 10000375941) (lf 1450033) (lf 9003056068993060733092) (lf 13893107776)) (node (lf 7748434236364146507923) (lf 106115288604825) (lf 17114783975) (lf 7748434236364146507923)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 3318163) (lf 10805829787)) (node (lf 99517413531813) (lf 729175) (lf 117658213859356) (lf 99517413531813))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 57731273498665) (lf 17047289928)) (node (lf 86321931657363) (lf 102266662387868) (lf 3187075) (lf 86321931657363)) (node (lf 53330676293657) (lf 14832771277) (lf 11543830572) (lf 53330676293657)) (node (lf 88859811120685952419553286) (lf 123709622509721) (lf 125355600674856) (lf 88859811120685952419553286))) (node (node (lf 95118293082253) (lf 12550824099) (lf 16040943787) (lf 17047519332)) (node (lf 118209782210711) (lf 1613893) (lf 3326223) (lf 118209782210711)) (node (lf 123708011454617) (lf 53331750363153) (lf 15033491552) (lf 123708011454617)) (node (lf 92919941079177) (lf 53332690001951) (lf 12483723316) (lf 92919941079177)))) (node (node (node (lf 1335431) (lf 1433647) (lf 9445746397715736690848) (lf 12886425664)) (node (lf 3288604689) (lf 9076626847213796245654) (lf 140753059315888) (lf 3288604689)) (node (lf 102815008792731) (lf 44535120453701) (lf 3227975) (lf 102815008792731)) (node (lf 29139809902597) (lf 51682952798278) (lf 126454038577176) (lf 29139809902597))) (node (node (lf 13221798021) (lf 35737416605737) (lf 60480119693382) (lf 126456722931776)) (node (lf 29139004465171) (lf 12953542837) (lf 16577781943) (lf 29139004465171)) (node (lf 999887088878043286) (lf 1794253) (lf 3285391) (lf 999887088878043286)) (node (lf 125906229469349) (lf 53332287348761) (lf 17046929436) (lf 125906229469349))) (node (node (lf 79791760605864921497911300) (lf 106114751733905) (lf 7047258153) (lf 15302516836)) (node (lf 99516071190661) (lf 1432179319744348190) (lf 3285391) (lf 99516071190661)) (node (lf 106113677910173) (lf 990906280989720716) (lf 12214919222) (lf 106113677910173)) (node (lf 127005338443943) (lf 123159866687640) (lf 100067101294636) (lf 127005338443943))) (node (node (lf 918828892453707908) (lf 3557064724) (lf 630829) (lf 918828892453707908)) (node (lf 18143619751945) (lf 6778626117) (lf 3211543) (lf 18143619751945)) (node (lf 23092294615075) (lf 15101206733) (lf 15436144742) (lf 23092294615075)) (node (lf 8560118009301034123428) (lf 140202833862871) (lf 12080242740) (lf 8560118009301034123428)))) (node (node (node (lf 873787397950718084) (lf 4228243499) (lf 15369789603) (lf 1695930)) (node (lf 10805715081) (lf 101717107974313) (lf 2007219) (lf 10805715081)) (node (lf 121506572181645) (lf 3837319128084159971396) (lf 3244363) (lf 121506572181645)) (node (lf 55528894341157) (lf 8191327264458147414166) (lf 98966515908636) (lf 55528894341157))) (node (node (lf 188423) (lf 11215841098488869093392) (lf 9076870068535266394278) (lf 15033983072)) (node (lf 1946361877) (lf 12550840477) (lf 140754603131102) (lf 1946361877)) (node (lf 53328528793625) (lf 1925315) (lf 3219847) (lf 53328528793625)) (node (lf 125905692565637) (lf 794713) (lf 12483625000) (lf 125905692565637))) (node (node (lf 110512261111941) (lf 7084346957107568115856) (lf 128108608659625) (lf 2080975)) (node (lf 47832447000599) (lf 4362584096) (lf 3227913) (lf 47832447000599)) (node (lf 123708011454623) (lf 778319) (lf 12886007872) (lf 123708011454623)) (node (lf 8486322024707295297670) (lf 14967070875) (lf 109962706092076) (lf 8486322024707295297670))) (node (node (lf 9961593105864873607174) (lf 9002839869819446395028) (lf 17114718443) (lf 9961593105864873607174)) (node (lf 84122774184073) (lf 125907571875973) (lf 3309863) (lf 84122774184073)) (node (lf 11476983971) (lf 15101206673) (lf 92369177608216) (lf 11476983971)) (node (lf 8560118009301034107016) (lf 8265145767599913156766) (lf 125356405981236) (lf 8560118009301034107016)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 57181383196708) (lf 15436562534)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 1859763) (lf 7674638256168252833928)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 3178833) (lf 6375612447)) (node (lf 125905424130211) (lf 9076798001593970114710) (lf 13087506460) (lf 125905424130211))) (node (node (lf 1237127) (lf 106114751783081) (lf 9076870067985174806694) (lf 13893173320)) (node (lf 1946329093) (lf 12953428125) (lf 17249067201) (lf 1946329093)) (node (lf 35736342732817) (lf 663629) (lf 10470088732) (lf 35736342732817)) (node (lf 30239321546787) (lf 6510288969) (lf 11274936360) (lf 30239321546787))) (node (node (lf 110512261243017) (lf 12148170899) (lf 15638241481) (lf 125359358771296)) (node (lf 100615582834835) (lf 1614019) (lf 3211535) (lf 100615582834835)) (node (lf 106113677893777) (lf 1827023) (lf 1105999) (lf 106113677893777)) (node (lf 468396903785332744) (lf 123160135155868) (lf 125355869110316) (lf 468396903785332744))) (node (node (lf 1302663) (lf 4161200150) (lf 17248936169) (lf 1302663)) (node (lf 88520954912905) (lf 56630687899719) (lf 3211583) (lf 88520954912905)) (node (lf 24741763391523) (lf 981902380672499858) (lf 12483493912) (lf 24741763391523)) (node (lf 102816082649251) (lf 53332622901280) (lf 105565330604086) (lf 102816082649251))))) (node (node (node (node (lf 1335429) (lf 3288703013) (lf 123709890896033) (lf 125356540198966)) (node (lf 2214731785) (lf 828762948696850582) (lf 130857454665904) (lf 2214731785)) (node (lf 7969822190145161576584) (lf 8486430125394151096454) (lf 3178821) (lf 7969822190145161576584)) (node (lf 29140078370853) (lf 5906137108) (lf 117657945423896) (lf 29140078370853))) (node (node (lf 13221601413) (lf 26941189365801) (lf 1099004218327990436) (lf 117660629778496)) (node (lf 1220629) (lf 864792845495992488) (lf 17114783959) (lf 1220629)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 3178861) (lf 10805829783)) (node (lf 95119098552453) (lf 5973401625) (lf 123155772080156) (lf 95119098552453))) (node (node (lf 22541666230281) (lf 11879686313) (lf 7047274569) (lf 14362001487)) (node (lf 99516071190675) (lf 35738356211759) (lf 3195139) (lf 99516071190675)) (node (lf 53330676293649) (lf 14832738501) (lf 12080021511) (lf 53330676293649)) (node (lf 96218610196643) (lf 119311441666201) (lf 126455112319016) (lf 96218610196643))) (node (node (lf 112710479126669) (lf 1482805) (lf 130857656139946) (lf 17047535718)) (node (lf 1253401) (lf 5167980613) (lf 3195157) (lf 1253401)) (node (lf 123708011454609) (lf 12396576851988690042896) (lf 15301640199) (lf 123708011454609)) (node (lf 128104447402149) (lf 1576312652513787934) (lf 105565196386356) (lf 128104447402149)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 9445746396616225063072) (lf 1597626)) (node (lf 5436088337) (lf 1107986675685179542) (lf 2023669) (lf 5436088337)) (node (lf 102815008776339) (lf 40136939708425) (lf 3342663) (lf 102815008776339)) (node (lf 55528894308389) (lf 51682952798230) (lf 17046896664) (lf 55528894308389))) (node (node (lf 7231862348606289805445) (lf 26941055115281) (lf 60480119693350) (lf 17047224384)) (node (lf 1946329107) (lf 12953542829) (lf 16577650871) (lf 1946329107)) (node (lf 1318945) (lf 1925325) (lf 3309935) (lf 1318945)) (node (lf 125905424130181) (lf 5973401673) (lf 94569274638376) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 12953460905) (lf 7047028777) (lf 15435874383)) (node (lf 1237015) (lf 1581121) (lf 3326211) (lf 1237015)) (node (lf 123705863954589) (lf 1695823) (lf 1523719) (lf 123705863954589)) (node (lf 127005875314855) (lf 119311374549144) (lf 12483657772) (lf 127005875314855))) (node (node (lf 385041) (lf 3557064724) (lf 200117827764268) (lf 385041)) (node (lf 396334361072549908) (lf 6778560517) (lf 3277079) (lf 396334361072549908)) (node (lf 11208532131) (lf 15101206729) (lf 2080775) (lf 11208532131)) (node (lf 8560081976655523119240) (lf 123710025162911) (lf 13893009460) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 1876069) (lf 14362820694)) (node (lf 11879456905) (lf 101717107974297) (lf 2023651) (lf 11879456905)) (node (lf 1302559) (lf 3837319124235667931144) (lf 3260747) (lf 1302559)) (node (lf 55528894275589) (lf 9076798002144061571222) (lf 100066027552796) (lf 55528894275589))) (node (node (lf 319495) (lf 11215908654132681342992) (lf 8781695141208057757862) (lf 15302418532)) (node (lf 29138736029701) (lf 12550774941) (lf 140754603065566) (lf 29138736029701)) (node (lf 53330676293663) (lf 1925339) (lf 10200743943) (lf 53330676293663)) (node (lf 125906229436549) (lf 6510288921) (lf 105564391079976) (lf 125906229436549))) (node (node (lf 92919001391241) (lf 12282405043) (lf 15638257865) (lf 125358687682646)) (node (lf 84022336846697872777953286) (lf 4362469408) (lf 3326217) (lf 84022336846697872777953286)) (node (lf 88521223381137) (lf 909391) (lf 13422362631) (lf 88521223381137)) (node (lf 1384489) (lf 14698569883) (lf 13892943916) (lf 1384489))) (node (node (lf 1187975) (lf 1499191) (lf 17114718439) (lf 1187975)) (node (lf 119307280507029) (lf 918844288368394372) (lf 3309867) (lf 119307280507029)) (node (lf 15235080355) (lf 8265082710607389065360) (lf 94568200896536) (lf 15235080355)) (node (lf 163830319906859) (lf 9371954918371161129118) (lf 126455917625396) (lf 163830319906859)))) (node (node (node (lf 4630683653) (lf 16040468655) (lf 1099005867797004484) (lf 2080954)) (node (lf 1204243) (lf 106115288703145) (lf 1728691) (lf 1204243)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 3342673) (lf 4228112407)) (node (lf 99517413499043) (lf 1777753) (lf 109961632350236) (lf 99517413499043))) (node (node (lf 1368199) (lf 11879702697) (lf 1908841) (lf 117661166649416)) (node (lf 3557007381) (lf 12148121757) (lf 141304358772929) (lf 3557007381)) (node (lf 53330676293661) (lf 5436448781) (lf 11274616839) (lf 53330676293661)) (node (lf 56627600613411) (lf 6510288921) (lf 13892911144) (lf 56627600613411))) (node (node (lf 7379382255801213173892) (lf 12550856883) (lf 15638241449) (lf 126458870415456)) (node (lf 100615985504407) (lf 1630403) (lf 3244303) (lf 100615985504407)) (node (lf 123705863938193) (lf 1958095) (lf 14362001415) (lf 123705863938193)) (node (lf 468400752277372936) (lf 121510666272924) (lf 126455380754476) (lf 468400752277372936))) (node (node (lf 1433735) (lf 3691298838) (lf 17248936113) (lf 1433735)) (node (lf 6789122479188201341064) (lf 12027664488512367419398) (lf 3277119) (lf 6789122479188201341064)) (node (lf 29139809902627) (lf 720964) (lf 105563317338136) (lf 29139809902627)) (node (lf 1053937981860438178) (lf 436900846807679008) (lf 12214460470) (lf 1053937981860438178))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c40ff83350029 0x11640e781f282e3 0x66c0d58014866b 0x57c0a780828cd3) (w 0x426884ce8cd7 0x19be15182748cdb 0xca426485310a29 0xde41ce46718002)) (q (w 0x426584c88ce7 0x131c29a84dc8993 0x6e2265c00100ea 0xb520dcc005001e) (w 0x51416a4675827e 0x19e60c782688cef 0x19ee128805703e5 0x9ea33ec1b30841))) (q (q (w 0x5d40ea467f8386 0x6560ca82688d03 0x1392341c18704d1 0x1902268c07509a2) (w 0xe941c0468588be 0x1a2613a80a70d0f 0x20a345c4490c85 0x5ec0fa468d82c6)) (q (w 0xf6419c468f84d2 0x4e416b469187b6 0x1a5609f83fc8d27 0x137434bc5350a25) (w 0x16da34cc0750652 0x16ea34dc2a10546 0x154400a46858d0a 0x1564334469d8c1e)))) (q (q (q (w 0x110420e46698c62 0xa9412181ea8d3f 0xc8c1a182f88d43 0x8f40414343864a) (w 0x72413082868d47 0xa1c24d828e8d4b 0xc8a354c1cb0d4f 0xa32355c2dd05be)) (q (w 0x7c2356c1c904c2 0x12a414546af839e 0x69412381f48d63 0x1ad6208841e8d67) (w 0x20a35bc19d03e1 0x5bc0fa46b98396 0xda420746bb83e6 0xa1e0e5828686d3))) (q (q (w 0xfb435ec4a70969 0x1b060d682748d7f 0x1082289c5130651 0x12bc14546c3882a) (w 0x88c10f81f28d8b 0xc5c0458314843f 0x4ac1ea83f6862b 0xc2422d8304862f)) (q (w 0x131428883288d8f 0x14442998506898b 0x904041450785e2 0x73c21a46c984a6) (w 0x104c20f46cb88ee 0x1b3e11f80828d9b 0x1b46270852d09fd 0xb6a369c075059a))))) (q (q (q (q (w 0x2e413746d5854a 0x70c22581dc8daf 0xd401b827e8db3 0xc0c22984388db7) (w 0xa32229c4110956 0x54c34646dd81c2 0x1b7e0d784208d1b 0x802212c2f50849)) (q (w 0x145a100c22102ea 0x782266c329099a 0x72414445178312 0x3e607c81ea8dc3) (w 0xa2a371c0b90705 0x1b9e07086e5853a 0xe62374c0e10515 0x145419446eb81c2))) (q (q (w 0x1bb609f82d68a2b 0xb5a377c1cf0511 0x137403a46f1845a 0x1bce17e843089bb) (w 0x77a37ac0d504f9 0x34426546f78376 0x10c37b46f981a6 0x1bee05c80f28def)) (q (w 0x187a37ec0b301e5 0x1c062d686ff856a 0x16b2381c48f0511 0x3cc37f858f016a) (w 0x1c1609780430b1e 0x1c1e05983bf01e5 0x4bc02183bb0df9 0xcf428f83668e13)))) (q (q (q (w 0x1d427284010a0a 0xed416b82330456 0x5442e486610c5e 0x1c242c7805d0d1a) (w 0x15bc32985710caa 0xc2c08b8081025e 0x4bc02186fa8e13 0x163c0a78661077e)) (q (w 0x17e438485ad0296 0x1bec1dd87048df7 0x146c19446fb8b1e 0x1004282833d0e13) (w 0x8cc115807509ca 0x198431783b505ae 0x17434681510b92 0x194c2b886550df6))) (q (q (w 0x45c040812f0ade 0x163c346866089cb 0x15c432a83c1077a 0x1c1437e85f88d1b) (w 0x1a342c7812f0086 0x20433585ad0c8a 0x13942b881530caa 0x1bee02187068cd7)) (q (w 0x163c37d87050bf1 0x4bc0a681510b5a 0x20427286450d1a 0x9aa37dc66b0cc2) (w 0xd9434c46fd817e 0xb54200821106c6 0x198437d862f05ae 0x15bc329868d0cd6)))))) (q (q (q (q (q (w 0x191408b8081025e 0x3f402f411789ca 0xfda02fc0950042 0x3f61cc839b06f2) (w 0x10ca1b1c2990d51 0x13521bcc4a508ee 0x1740f943f78a62 0x1396298850889ab)) (q (w 0x20a284c0b904d5 0x93c16d45518aa2 0x1a3620883788cd7 0xcb61f0832d07b9) (w 0xf7619682b10c31 0x122422e834506ed 0xdde0418479090a 0x108a1eec3dd0c51))) (q (q (w 0x18aa1f0c4290922 0xa943354423832a 0x56423585c50853 0x124625e8683065a) (w 0x124437dc1950b15 0xdda211c5090846 0x15d429c8585049e 0xcb40ae814d02b2)) (q (w 0xac42be414d897a 0xdde25e842882bb 0x124628d846d0651 0x60c00084cf0a0a) (w 0x9ac13480c10162 0x1a0c29f85bd099f 0x5340ae83770a37 0xf820a6c683065a)))) (q (q (q (w 0xdfc0aec17b05ca 0x5342db845f04d2 0xf741da86830846 0x123c258414d8a12) (w 0x104c24184210806 0x6540bd862b08be 0xce423a84bb04d2 0x189431083db07b2)) (q (w 0x1bf42cd4377829a 0xee41c0437786ee 0xce41ec8573017e 0x16042c184b708ea) (w 0x101c1b684030daa 0x93c25d835906de 0x123422f86fa87bb 0xf761ee824f0976))) (q (q (w 0x1b52203c0570139 0xddc12783dd02ca 0xdde0a685090976 0x41a1eec2fd0721) (w 0x29c1c0442381c2 0x16f612686a28b0b 0x1a8e1af835d096d 0x1b561bb86830b6d)) (q (w 0x171a345c68b0b75 0x1a2e345844f088e 0x1a0c2dc86910b21 0x1bee1af84750dfa) (w 0x100c1f886c90911 0x1504201c4b7097e 0x1bec25f86830b7e 0x5360a686d506ee))))) (q (q (q (q (w 0xc721bbc3ed0969 0x3fa1a2c347068a 0xa2236ac391019e 0x93c34746fb8396) (w 0x1a0c2e482a500ba 0x11ac2c7866508ba 0x1c1615885ac8d1f 0xa2c14480df0d71)) (q (w 0xe0405f87048d73 0x1a3c32283b90c3e 0x536284814d0c5e 0xdfa347c2b70c19) (w 0x4441ef4705874a 0x183c348859887bf 0x1c1e37e85928c1f 0xcb217cc2dd05f1))) (q (q (w 0xac42e7470b857a 0xed41dd85888e1b 0x9e613c83908e1f 0x1d2270c52d09c1) (w 0xca2296c2cb0da2 0x33c08145078a0e 0xe5424c839a8da3 0xe6e1728704872b)) (q (w 0xf82388c6fd0b31 0x1a3c19647138352 0x136c29984f28e2b 0x1c660de816c8e2f) (w 0xe52385c70b0e29 0xe3238ac56107c6 0x1d238dc3fb061a 0x11dc24247178e2e)))) (q (q (q (w 0x1c342e8471d897a 0xcb6385832d029a 0x1c2e37e868f0b35 0x1c4615782bd0e21) (w 0x11d4201470b8e16 0x15142e884c10bc2 0x1c2c2eb85d30d22 0x1c2c383832d029a)) (q (w 0x18542a8414d829a 0x100e0708394865b 0xfc2b884a90521 0x3941454551807a) (w 0xeec2c34691895e 0x94036471f874a 0x15c20381090696 0x1744386870680db))) (q (q (w 0x8ec041434b8e16 0x149c237424b8496 0x101e19485110a66 0x5e2237c0e30515) (w 0xf8c25c4511882a 0x1c1e0e181dc8a4f 0x1482000c4c70001 0x12e2263c3290d2e)) (q (w 0x138403a46978952 0x1c2e06a838e89c3 0x10ce25583030865 0xc5a255c4bd05b5) (w 0xec02f431786ba 0xc1e16f830680bf 0xc22182c2df0609 0xd741fa430985be))))))) (q (q (q (q (q (q (w 0xb86170837c87eb 0x74a0eac03f03a9 0x88434041d3807e 0xbde16e82f686fb) (w 0x36233ec4a30cf9 0xe417f40d9806a 0xc0601c830085ff 0x132025c0330095)) (q (w 0xd541f3404d8066 0xfa61aa83e887cf 0x11ca1b3c35106cd 0xdc0e2447386ae) (w 0x35e01a80d6838b 0x1b1a143c25f050d 0x1854307468185be 0x1b1e1d3870a8c1f))) (q (q (w 0x1be21a1c6ab0685 0xa7435c46ab806a 0xea61d4871a8d73 0x1d226fc4df00e9) (w 0x138c03a44db89b6 0xca628c832880eb 0x139a26dc53309b5 0x14d400044e38a6a)) (q (w 0x139e29a85128003 0x13a2286c5310a19 0x149403a44e98a62 0xca6292832880eb) (w 0x136226bc50509ad 0x141427844d98a0a 0x140e282850289e3 0x52171c2e30029)))) (q (q (q (w 0xb7c00a42dd85ba 0x1416318801485bf 0x52289c5d30029 0x18ec00a45198b72) (w 0x14c631b80148a4b 0x52299c59d0029 0x18cc00a45358c72 0x16e62f480148b3b)) (q (w 0x522e9c6210029 0x18d400a45818b02 0x460088338802b 0xce2004c0090671) (w 0xd4c17f40138026 0xc061a9830085ff 0xc12183c35b060d 0xd6c184430586b6))) (q (q (w 0xce601f837c8613 0x1a0216fc04105bd 0x1564282437d86b6 0x144e2a285128a0b) (w 0x149228cc5410a31 0x15a429845258ae2 0x14ce29e85328a63 0x167229ac56d0a69)) (q (w 0x15242dc453d8ac2 0x16e62aa85d28b3b 0x522c0c5390b01 0x125c21d40158aca) (w 0xdcc04e4437886e 0x97c155443b80b2 0xefc1de85828ba7 0x18f41de864a8bd3))))) (q (q (q (q (w 0x5e424b82888c43 0x97c0fd81990392 0xdd425d848c8c63 0x6f40be81dc8c67) (w 0x7040de86aa8c6b 0x4c00885328c6f 0x4c008869c8c73 0x1a0611682d28c77)) (q (w 0x4c00880090b71 0x44004859c8df3 0x2431d470b8026 0x70c22284308c77) (w 0x1c6e174841c888b 0xedc390c0b50701 0x1c2e2f7870a8e47 0x14761b384c50a39))) (q (q (w 0x1be231cc0090c71 0x4428c46f98c4a 0x1c962df80090026 0xffe1a8835507fd) (w 0x3c2393c33b070d 0xb5a394c0350066 0xdbc205472b828a 0x1cbe0dd842e8e5b)) (q (w 0x1cc612b82930511 0x77a399c13b01dd 0x10c239ac1e102d6 0x18dc13e473785fe) (w 0x6f40ed473984f6 0x11428b473b82fa 0x152a022c73b0992 0xd541fd45178db6)))) (q (q (q (w 0x12418c435186a2 0x3b607687348e77 0x1cd609a80d301e1 0x107211bc4fb046d) (w 0x76a0c8c2ef0322 0xb5a27dc2190426 0xafc2e7822d01da 0x2ac38485990cda)) (q (w 0xe041a0801f016a 0x184c2a7860d06fe 0x1662076c57d0776 0xeec07682bb0e42) (w 0x14242f240ed8afa 0x19f2076c57d01da 0xc6c241466d8822 0x1c14172841e8637))) (q (q (w 0x10441bc83030c2e 0x19f6308861f0946 0x185c136815d0e09 0x187c20883790606) (w 0x187433e85e50172 0x11242be861b0c22 0x3b421f844d089e 0x5761d3838081db)) (q (w 0x77c0c4822f0d55 0x70c36c863504fe 0x1662136c0490896 0xa5c14643798576) (w 0x97c14543a784ae 0x1b66172831e8cfb 0x7fa367c2510d9d 0xb520bac22102ea)))))) (q (q (q (q (q (w 0x10e20ffc2c9026e 0xcf434c42218822 0x1cfe17e842c8e7b 0x1d062f2818f0c35) (w 0xe6407e849f0d21 0xe661f286d281fb 0xff206bc0a101ad 0x11c439747438276)) (q (w 0x1d161f286988e5f 0xb5a3a3c12f01fd 0x1a623a4c233028e 0x7fc163874b828e) (w 0x1a623a6c2d305ae 0xedc1fe474f8676 0x96c12e869c8ea3 0x3541d883dc84b7))) (q (q (w 0x7040de84ca8763 0x1d4e29083e68383 0x13e434c846d0469 0x8d616382c909b6) (w 0x3b226dc2470909 0x129425944f98792 0x11b43a6475588ee 0x1a36228868c8eaf)) (q (w 0x1d66127829f03d9 0x1322336c4510cd9 0x2b4135475b830a 0x84c107842e8ebb) (w 0x42409381048ebf 0x1abe14e86ae824f 0x2b426484690a29 0x9a40c2819704d6)))) (q (q (q (w 0xdfa0c2c54f0c26 0x1d8e1dc876185d2 0xa3a059c0b304d5 0x93411e808301be) (w 0x168c31c424d854a 0x67416f8438851f 0x7c22d1c411035e 0xb7a04bc1ed012e)) (q (w 0x84083463984c2 0xfac25a40218206 0x1d9e02d81f48ecb 0x12ca3b4c05d03e9) (w 0xd841fd476b88f2 0x66c0d585248edb 0x1dc60d781f48edf 0xbd4190477380aa))) (q (q (w 0x984370405580aa 0x1dd60d381f48dc3 0x1dde0f6802303e5 0x1de601e803f0519) (w 0x1bca3bdc13f0801 0x51c20046f38886 0x38c1ce477d86ca 0x97c37d477f86f6)) (q (w 0x1a4634880828f03 0xe72182c0410609 0x8823c1c49f0506 0x73c256822188aa) (w 0x125c24784208f0b 0x3541d687328f0f 0x45e08b8168875b 0x1cce06681ab04e9))))) (q (q (q (q (w 0xc1a221c4430e35 0x10418443078082 0xdf6020837c8613 0x18ea12dc25904b5) (w 0x12bc3bf46158c2a 0x1c6e1d2838e8c77 0x1bea375c4af0dd5 0x12f43b5477f8952)) (q (w 0x1dce23087728ed7 0x1e0a02ac46100a9 0x11542d147838936 0x25604a81168b47) (w 0x70208bc29d0c61 0xd543a241c1806e 0xe661aa83988c63 0xa2a38bc7170291))) (q (q (w 0x5fc26447458536 0x1d4297417f831a 0x2ae0558380831b 0x9fa3c4c0b90701) (w 0x8c434c478b81a2 0x8d611882348f1b 0x19523c7c0a104fd 0x1a5e1ae835f0d2e)) (q (w 0x1952351c4bd0d45 0x1a8c32a4791897a 0x70c14046a38c4a 0x1a643af874c8f27) (w 0x156c1a7877d08d2 0x188434b860103fe 0x118c32686510c7a 0xfe421f845f08b2)))) (q (q (q (w 0x1a34234864c8c43 0x51c11586510d32 0xd3c16a82d30cfe 0xd6e0ff855b06b6) (w 0x134231ec14709a1 0x1d3438482c70466 0xed41bf834106b6 0x156c1a7860103fe)) (q (w 0x1a8c32a86210b7e 0x12ec25b435b8d2e 0x192c32a835d06be 0x24434c435b86b6) (w 0x194625786e88c43 0xcac15f86ed051d 0xa3e11283310666 0x12e2146c0dd0519))) (q (q (w 0x1e1a195c35d06be 0x19e4134864d02f6 0xa3c325432b8656 0xcac2f782490c4a) (w 0x92412384c30b7e 0xd641af84870906 0xd3c3ab428f86b6 0x175c32582250ab6)) (q (w 0xcac3c886248657 0x121c34b8601051e 0xd7c1ac835b0906 0x95c14b8274851f) (w 0xa3c25d86548657 0xd7c1ac835b0906 0xcc60bf8514851f 0xe320b5c16b0995)))))))) (q (q (q (q (q (q (q (w 0xc3c216433385fa 0x12bc12f86e6861f 0x20e1478082869f 0x92a1acc28f0d91) (w 0xa3c35c424b851e 0x4e147801286b7 0x22008c28f0021 0xa3c3674009851e)) (q (w 0x3f614780fc86bb 0x9321afc28f0d21 0xa3c2de424d851e 0x121e0dd86a6851f) (w 0x1a9a261c11f01e1 0x20a265c03d007e 0x4c282455b88f2 0x44009853c8b7b))) (q (q (w 0xf0c20645bf8012 0x17be13186388baf 0xa42300c1cb0105 0x1ddc2f7429184be) (w 0x10e624e81cf0872 0x10de22c8477086d 0xdf621e837d0869 0x10d614e81cf0d4d)) (q (w 0x20a21ec3f50971 0x72435b462580b2 0x192e3bc835a8c73 0xcd21bec47b06f9) (w 0x55c041447b86ba 0x195600885808c9b 0x20a26dc45909b5 0x12320a8c16102a2)))) (q (q (q (w 0x73c126469184a6 0x1a5e06f86b0849b 0x1952351c0e10869 0xc8232ac0090026) (w 0xa2235bc023005a 0x1ae614a81cf04ae 0x17840cf81b10a49 0x1b260bd81e1045a)) (q (w 0x38c05283170c75 0x32429e40e386f6 0x63c20e4317818a 0xb9c203437b85d2) (w 0x113c1bd837f0d06 0xe442af437b8c8a 0x9a22afc0350072 0xcc605883410662))) (q (q (w 0x194c2e4826b06fe 0x18ee2fc839f0ade 0x9a2367c17f04d1 0x116c35786e782f6) (w 0x1a8c1e5445b80ba 0x3242ce445b88b6 0x18ec22d85f88eaf 0xa5c12b86e888b7)) (q (w 0x1c6a31dc45b095a 0x1bfc22d46e9819e 0x8cc115873c8ebf 0xff416b840107ca) (w 0x4fc329856f073e 0x1d7c2e4865b0b5a 0x4f4268463b8c76 0x1cf637887090262))))) (q (q (q (q (w 0x1bbc317863b0cc1 0x12b422d8257052e 0x189601d862488b7 0x18ee2d582fd0b3d) (w 0xdea3afc0870e2d 0xdee1e3839f0ca6 0x1c123a5c74b0de1 0x194c32d826b0662)) (q (w 0x17241bd839f0abe 0x95c32843318bf2 0x1de6198837b852e 0x1e460db81a30029) (w 0xb5c10882330731 0x16b409f83fd05aa 0x1de432d86ff0f2b 0xe7c2b7833104ee))) (q (q (w 0xcc62e4862f0cc2 0x1de607084af0dc9 0x98412fc25f0d39 0x1b1606280c90d8a) (w 0x132e26586010d4d 0x1932071c26301c5 0x55c07f46018296 0x52c041464d80ae)) (q (w 0x32432680ff0f2f 0x95c3bc479980a2 0x3fc0a584ca8ef3 0x19343cb414b8c9a) (w 0x66c0d580148f2f 0x118c1ae81f48f37 0x1e7e0e581ea8f3b 0x1e643d0c0810995)))) (q (q (q (w 0x15c4071864d0a4a 0xa7425780e10d5a 0x17e437e85ad0d8a 0xc1c3bc80e1053a) (w 0xa740a540e3878e 0x1adc1b9835a8297 0xd740f981f50506 0x118c06f805d053a)) (q (w 0x1b84292435b8ae2 0x52c06e829d06b6 0xd740f9435b80ba 0x20a35bc57108c6) (w 0x6640f58239048a 0xd6c14286b68d8b 0x17414e814b01be 0x1bf41e585ad0b0a))) (q (q (w 0x116c19880e30612 0x95c145414b873e 0xcc414e814b0bf2 0x100419f851c850b) (w 0x4940b480850226 0x9d43b780a50216 0x16b4142848f0932 0xe7c07f812f0dfe)) (q (w 0xf2c02e830b0ca6 0x116c071866104ae 0xcc40a585f9053a 0x37c3b7879c8217) (w 0x1742b8810b01ba 0xa7422d80e30796 0x1614198814b0bf2 0x17bc37540e3873e)))))) (q (q (q (q (q (w 0x14c2f7410b893e 0x3f43288105060e 0x1b3a089c4af01c2 0xea438241258eba) (w 0xa161eb82e08297 0xa2a170c11f071d 0x38407e433181ba 0xcfe1b9832481fb)) (q (w 0xb7a1adc3a10d29 0x44c07e86ad0192 0xcfa07ec29d01c2 0xec082433f88c6) (w 0x44c06280fc8753 0x1bf42d440fd853a 0x168c35741138bea 0xf5e0e784ad08aa))) (q (q (w 0x41207ec4af01f9 0x1bba22dc0c701ba 0xadc30f45a3895a 0x1abe058826a8bdf) (w 0x17be2d685ef0bc1 0x1ade2e486830dfa 0xc341b0831f0c89 0x4bc1c8840105f6)) (q (w 0xb940828109019e 0x77c10b874a861b 0xf942f0822d05a6 0x113c0a582e7057e) (w 0x52e38286530ade 0x1784235846d0a0d 0x7c329814b057e 0x1e541da83810e0a)))) (q (q (q (w 0x1c14053830d0086 0xa5c1bd865b0702 0x9dc2e486b70bf2 0xed4317856f01c6) (w 0x29c186414b8cc2 0xa741da87050702 0x16b407e865b061b 0x38c0a586610dfa)) (q (w 0x1e5c10684e08a0f 0x29c06b810309de 0xf9406783650702 0xbf41c683910632) (w 0x10c02e8645088e 0x199c07e865b0a0e 0x15bc071827701ce 0x52c14e85710ca6))) (q (q (w 0x19841da86fd0b5a 0x196c186866081fb 0x38c0a580fd0d46 0x19941748704861b) (w 0x17432283050442 0x73c351865b061a 0x3f60a580fd095a 0x20c13a81cb0e05)) (q (w 0x424093876f02ae 0x95c14e857108b6 0x138c27641578196 0x28400f80d70186) (w 0xe341c0837f0242 0x1ae2110c2fd0722 0x884186c667095a 0x196c0ab805d0c8a))))) (q (q (q (q (w 0x9dc07381110ca2 0x17e412b829d076a 0x1d8c231864482af 0x128c04c866503ea) (w 0x424093827502d2 0x1dbc330815704ae 0x52c071829d08b6 0xed42c280fd0bf2)) (q (w 0x29c36840998cc2 0x196c17e83810722 0x191418683b50ca2 0x55c04c805d012a) (w 0xa7407e85f904ae 0x25633080e30296 0x146204cc4430cc9 0x1752071c1b70346))) (q (q (w 0x1c1207ec5dd05d2 0x4dc31e412785da 0x55e10c827a8297 0x8860d181b70a69) (w 0xc361a1802d0645 0xc660e18449085d 0x9aa1a1c0b10701 0x60c1344365814e)) (q (w 0x2c6058838288b7 0x9d2270c0910801 0x5aa12ec25d018e 0xb5413d808d041e) (w 0x334292416b85a6 0x138426e44e3818e 0x139c3a682c705a2 0x7fc060834102d6)))) (q (q (q (w 0x1abc135826906fe 0x18bc1da86530ade 0xb1c1a0874a89df 0xed4340837f03fe) (w 0x141c11a874c8a0f 0x16b42f083410cea 0x15bc15a82b306fe 0x17e430f83b50ca6)) (q (w 0x254305866109de 0x2840b540958c5e 0x1d320b5c01d04fa 0x8a411ac1ff0f1a) (w 0x61c20344ef8e9a 0x135c28f4507831e 0x1c9c1888367009a 0xe1c20080f30116))) (q (q (w 0x85c217404d876e 0x3cc00d804c8117 0x1360d186c28037 0x1e32079c14109b9) (w 0x67c28c43118452 0x144a1b3c5af0362 0xd9c0d2819b0356 0x15f4159857686cf)) (q (w 0x38e0d680e2876f 0x18fa199c3a30665 0x1d5a26bc3070806 0x15c0844519818a) (w 0xd743b380828a3f 0x72c0f6463d88c6 0x1986231835d0c7a 0x77a351c04903bd))))))) (q (q (q (q (q (q (w 0x1c5a35bc033006e 0x242de46b9823a 0x4cc07945bd8022 0x1b3e25786dc81e7) (w 0x164a019c0330ebd 0xe42368c2b50566 0x4f416b46dd819e 0xf407280828ddf)) (q (w 0x1bfe02b81ea81cb 0xa4233ec4a90cf9 0x75c34547038952 0x136251804c8e2f) (w 0x1462387c3f90e1d 0xa8c39945198196 0xcfe02d833e8e4f 0x93221cc49b0871))) (q (q (w 0xa74325424d895a 0x1b1600686c48c97 0x1d82399c0030f31 0xed41c043b38766) (w 0x1d5e254864a8e97 0xb54169808d0d71 0x1ae6312831e811b 0xc1a051c0a30509)) (q (w 0xdc21842858786 0xafc2d540378072 0x6dc13a475f8bbe 0xb416e41b7819a) (w 0x1bbe11986ee8ecf 0x172a3b7c4130841 0x1e363688595056e 0x1e5630b82b50b49)))) (q (q (q (w 0x1aca3cbc2b70b2d 0xc2c046b380ba 0x118c35947998016 0xbcc1f046b38546) (w 0x116e22d84c88f3b 0x17320c9c19304dd 0x71c0bc426f8f2e 0x71e02d809c82f3)) (q (w 0xdfa3cbc4bb0d7d 0xd0426647a385da 0x5b433847a586fe 0x1e9e234869882db) (w 0x13fa3d4c21105ad 0x1c8227fc2cd0f4a 0x1eb636887ab8776 0x1ca41bf83410621))) (q (q (w 0x13f23d7c3bb0592 0x169a3d8c2cd09ce 0xad43ca85ad0f2e 0x11cc189830e8f67) (w 0x14bc27282f1038a 0x145400c816d09ea 0x3c407780ab0652 0x1ec41bf8071023e)) (q (w 0x11b42358207040a 0x1eb411687af0776 0xf9a00cc7a905ae 0x2ae16486c7098e) (w 0x1eca077c46502e9 0x3c600c81450272 0xb940e98177084d 0x1a342518271052a))))) (q (q (q (q (w 0x16a433e87030706 0x11ac06780e905f6 0x14841f3871b071a 0xad42d6859709ce) (w 0x11b405586d3041a 0x4e407883890abe 0x640a281410266 0x6409c86d10776)) (q (w 0xe343cb86468033 0x194c1a983550776 0x19240a283fe8157 0x6600c83bb0156) (w 0xcb2055c35d038d 0x1844396814f02be 0x11d430e860f0762 0x12d425b84a508f2))) (q (q (w 0x166436383e30976 0x642fd86170e42 0x1d3a078c3bb0f2e 0x1004395837f0122) (w 0xb240a0c1450776 0x184c2fd8619058e 0x3c607880190a9e 0x12d425983f10ab5)) (q (w 0x1b4c042816d8976 0x12a412b855104ee 0x64309854f01e2 0x1c6c3cb861682ef) (w 0x71600c811f0246 0x184407680ab0b69 0x166417e8067025e 0xe3430e861505ae)))) (q (q (q (w 0xf8c23b84750d26 0x1d9403c83750c2e 0x5b435f84b50966 0x15441dd80e70976) (w 0x5dc10884a904ae 0x3b60788019038a 0x1d420bbc3bb09fd 0x1cac10881770246)) (q (w 0x3b430c8177828a 0x3c413b80190c26 0x17d200cc0190c3e 0x3b62f685470f4e) (w 0x148a078c5090bc5 0x35438d83e70f4a 0x17b425d86bf0be2 0xeec00c82c90a12))) (q (q (w 0x71600c80f107f2 0x17b42a381410be5 0x3c416382c90a12 0x18ca078c019038a) (w 0x89410880ed08ba 0x19f427c4085810a 0xda405585b10552 0x4bc2ca83db00ce)) (q (w 0x17ac04282d70d26 0x1c2c067811f05fa 0x11d41c6871b0bee 0xdd42f883e308ee) (w 0x1afc25a84b300f2 0x39c25d816d0eca 0x152407884a9059e 0x19e28483bb0032)))))) (q (q (q (q (q (w 0x17b4078827702ed 0x142400c80670be6 0x4ac1ea83f480cf 0x2ae28485f8810b) (w 0x149a00cc0670032 0x11b4188406788e2 0x19da078c2d301db 0x6416a41418032)) (q (w 0x7160a0861882ef 0xad40e287970f29 0x17fc07685cc838b 0xb5416981330dea) (w 0xafc0e283890abe 0x1e320e2c3bb0032 0xb54099859901e2 0x7140e3c53b0b42))) (q (q (w 0x120a0e2c2670032 0x12ec1bb420588ba 0x50425486190f2a 0x3b42e74141856a) (w 0xb5416981330c26 0x640a083890abe 0x71c15f82b50776 0x5060e282670032)) (q (w 0x177a0e2c67d0bc9 0xfb42eb41c7856e 0x1792103c4bb06de 0x4cc07682718f1a) (w 0x17b42a382d505a6 0x5060a085090032 0xe5a02dc05b0641 0x4e40bb4285850a)))) (q (q (q (w 0xe720a0c1410273 0x2d40ae4285850a 0x124c24782848553 0x198c25185f6850b) (w 0x5dc09980f0861f 0x504329856f0032 0x4e42d682bf0bc2 0x660a080ab0282)) (q (w 0xbe02781a7005d 0xa1200dc01b070d 0x65c3ad404f87da 0x3c60ce81ec8157) (w 0x10da099c63b0725 0x98c2374139839e 0x4ce09985a48283 0x5de163822905a5))) (q (q (w 0x6361ab818d08e5 0x10c20cbc11b0985 0x2520f6c2fd088e 0xa22114c16302a2) (w 0x7d2142c16f02e6 0xd5e0d6831388be 0xdf21b4c46b0c35 0xf41d441cd839a)) (q (w 0xcf4091862086ef 0x1ca43a1840107fe 0x5141df872b0422 0x12a422c86ca867b) (w 0xe0e22f848c86fb 0xeb21c3c1c90d89 0x12a414443a9816a 0x95c14a86c0875b))))) (q (q (q (q (w 0xf9e15a859a852b 0x3621ffc44b0d45 0x36613f827b023e 0x109e22c84390b45) (w 0xd26013834905f1 0x116c21bc46d0a29 0xe361d2838c8873 0x19c2232c68f0ba1)) (q (w 0x61c232446f8d5e 0x2a4135446584d2 0x124e053874a8153 0x11942f382b50c19) (w 0x49415985f688cb 0x15ac30e84690a2a 0x177a092c6630c9e 0x198c09284c388d6))) (q (q (w 0x46c10b8032824b 0xce16981db03c2 0x67e0d8819f0a69 0x1d5a0b5c1ff02d5) (w 0xa7406e82630c9a 0x72437f87568363 0x14d2263c29d04c2 0xcc227ac7270336)) (q (w 0x198a27cc29704ae 0x67c2ef846b0442 0x494235875e833f 0x13fe13384a3061e) (w 0x67c27f858504e9 0x12a412b85c709f2 0x642c68297076a 0xacc30e45218c5a)))) (q (q (q (w 0xd5c33184c30a6b 0x1d5c02b829704a2 0x18b400c858d04ae 0xcf433a45218a42) (w 0x95c27f8274867b 0x148433344ff833e 0x88409285c68a43 0x1a1c053827509ea)) (q (w 0x19f41bd80dd0cb2 0x199c12b85ab0c3a 0x18b400c858d052e 0x9d427c819e8443) (w 0x12a412b82210196 0x642c682970cce 0xc2419f419f8c5a 0xcfe3b086428443))) (q (q (w 0x199c12b87570442 0x67c18780190b1a 0x19641d2862d04ce 0x16ac06584fe8443) (w 0x12a42e384f9024a 0x642c682970cce 0x496316819f0946 0x49411083c9067d)) (q (w 0x148432f8659074a 0x67c18780190b1a 0x13a092c62d04ce 0x16340cf812501c2) (w 0x148432f86670032 0xab430e404f8c5a 0x198a027c04f024b 0x18b20cfc1a50986))))))))) (q (q (q (q (q (q (q (q (w 0x16aa110c1250dda 0x1874110833f856a 0x177c0ff80ec8443 0x193c2b582210a6a) (w 0x494316804f0c12 0xe9435f865881db 0x3b432f86670976 0xacc261830e81db)) (q (w 0x187412c826704ea 0x8840d6819e8443 0xa8c0768381014e 0x49431680190b1a) (w 0x67e0bb873c81db 0x193c2b5822188da 0xacc2ef804f0c12 0x18b407685c70c3a))) (q (q (w 0x13e30e833f024a 0x106c2378183080d 0xdfc134801d0682 0x17dc327856b0702) (w 0x64a076c3b5009e 0x72407840b7816e 0x496028877081e3 0x12ac254876b02a1)) (q (w 0x108a0c1c299049e 0x2ac28a4193878e 0x17415281f48533 0x1abc21c85de861f) (w 0x17dc327856b057a 0x304135433f809e 0x108e37b86a68183 0x163402785090bed)))) (q (q (q (w 0x13c37e85f688df 0xcc16b44ab8b56 0xe6e1cd831c8067 0xdbc10383090cb2) (w 0xcc21f87170792 0x56c08880e70c9e 0x3b432f846f0956 0x13c2fb8187045a)) (q (w 0xce2e384ab038e 0x81e255846b038d 0xd74319855b0909 0x6bc0b844c38976) (w 0x126c3c380db0556 0xfc4086816d025a 0x80c261808100f2 0x81c331845f038e))) (q (q (w 0x12ac0ad856d0066 0x199c076865f08de 0x1abc21c40338c3a 0x1bf419f85aa81b7) (w 0x17dc06080330c5a 0x1c0c2b84033809e 0xcb42a6803d007e 0x13e03e807700fe)) (q (w 0x15c2076c6fd0a65 0x1594086c39507da 0xf41d283b50ac2 0x1512096c39f0082) (w 0xa8c2a082bf0de2 0x4bc0b4851906ee 0x16e4133807d00ee 0x5b600680030016))))) (q (q (q (q (w 0xf8c34383950ac1 0x29c28c85330d2a 0xf42dc816d0202 0x5409680410076) (w 0x99c006800b0006 0x1a1c38a83fc82db 0x5c60968041007a 0x41c1bb812f014e)) (q (w 0xec01e816d0542 0x340058003002a 0x5b41b2854882db 0x1c4c2778544838f) (w 0x1564174856908be 0x1c14172833b063e 0x5642b085b9054e 0xf8c1b08533072a))) (q (q (w 0x5c41fe8401017e 0xf409781c706ee 0x10401d855d0062 0x5b42a4801504ee) (w 0x13c006800b0006 0x4b41c0416d825a 0xf40b68101014e 0x12f425a41018076)) (q (w 0x6415d855482db 0x14cc0ae80b90a92 0xc005804f0752 0xc0058015001a) (w 0x2e600681010f32 0x2c0aec2ad0d39 0x15540b8c00d0006 0xf8c1fe8145038f)))) (q (q (q (w 0x4b4020803d072a 0x3400a81010f32 0x1522103c0030016 0x2e42b082070f12) (w 0x4b400681010f32 0x2e41c483cc8173 0x85c0a2852c8203 0x4d42ae81430062)) (q (w 0xc00580150f32 0x13c13e827f001a 0x81c074826a840f 0x15b2074c00d0f32) (w 0x7ca153c56908a6 0xec14f824f08c6 0x114c2b442bb807e 0x70c31b856d0322))) (q (q (w 0x13c01f855d03ba 0x113422482a68677 0x143c39b42a7807e 0x70c0ef821109a2) (w 0x13c2ae80310cfe 0x1aac10881de867f 0x6440c081c10e72 0xcfc2b684530ad2)) (q (w 0xaec2a082a70676 0x158401f855d0616 0x155409a81430202 0xc0058015028a) (w 0x81c075804f01a2 0x3a42a4800d0f32 0x1c1a05cc0b907a2 0x129c1ce40d18092)))))) (q (q (q (q (q (w 0x2c1fe83e30a4a 0x1040068003007a 0x12640b640e9825a 0x1d4407483e30a4a) (w 0x155400680030016 0x2e408085610032 0xc00580150f32 0xacc19640b9801a)) (q (w 0xc00586f10a26 0x1fc03e8077001a 0xfc01d86a080ff 0x76c04481dc807f) (w 0x146415080fe8113 0xec006803d0a92 0x5ac13440e982b2 0x16e42ae803104d6))) (q (q (w 0x13c006800b0006 0x30c3d284ea81d7 0xe04073855d0142 0x4d6096837e8203) (w 0x4d4080801f0701 0x4b405c80eb04fa 0x34001800b002a 0xb4427040eb809e)) (q (w 0x4d41a0874d0d32 0x16e407582c70592 0x4b4027855d0062 0x34001800b002a) (w 0xfc0bf854081d7 0xd040bd85130a2a 0x3041bf826901b6 0x3a41a1855d0062)))) (q (q (q (w 0xc05c853301d6 0xfe096800d0016 0x3fc151807f0a81 0x1dc0b4803b007a) (w 0x29c09f807d0222 0x1bf42a4812d0702 0xc00a803f0b72 0x5c405c800d0016)) (q (w 0x1dc37e854880ef 0xdbc36c403f807e 0x10401d83c906fe 0x150201dc0190a72) (w 0x67c25180e30cde 0xba417384070ad2 0x1a1c12d80a70e0a 0x157401880030016))) (q (q (w 0x6429c803b0ab2 0xee096803f009e 0xec29982b50d39 0xee00680030016) (w 0x2c01d815d0aa9 0x43201dc00d0006 0x71c00c8539078a 0x10401e803b0ac2)) (q (w 0x2c34e403b807e 0x3b201ec00d0006 0x152400680030016 0xc406d40038076) (w 0x7415b85450aba 0xf4001826b04d2 0xe0a001c03b0a92 0x1144019400b849e))))) (q (q (q (q (w 0x7619a8032801b 0xc22018c42b060d 0x1044019403b8856 0xfe23b8032807b) (w 0x74a020c42b03a9 0x10ac19c404f8856 0x1f622b803280ef 0xca03fc4ad0065)) (q (w 0x116401940b988aa 0x36e25280328183 0xca071c1cf0065 0x10ac34540e98606) (w 0x40638e803281d7 0xca086c68d0065 0x10cc019412d8eaa 0x5163368032826b))) (q (q (w 0xca0aec4350065 0x11ec019416b8d6a 0x5c626d803282db 0xca0cfc24d0065) (w 0x10ac26b41c187ae 0x73e3c28032838f 0x4ca0e9c5a30065 0x4e401941338856)) (q (w 0x7561be80328273 0xca103c4270065 0xdcc02d4033839a 0x642c0405b88c6) (w 0x84613785fa839b 0xd62041c0030105 0xc125424d8006 0x96e00182e28497)))) (q (q (q (w 0xd72137c00305b9 0xc1af427d8006 0xa3e001828e8543 0x5420b6c00302d9) (w 0xc0cf41518006 0xa9e0018660833f 0x1d9a15dc0030c79 0xc30042d18006)) (q (w 0x8a6001822885bb 0x5e2001c0030305 0x20a0bcc26503fa 0x7f6399818381be) (w 0x1a9a0e9c29d03a5 0xa94147826581be 0xb9e0a8810685c7 0xe9a181c057020d))) (q (q (w 0xc1e0ed81bb0dd2 0x6de14b8257036d 0x96a184c2a509a9 0x158c267425b882a) (w 0x11ca196c5db0c92 0x6431443358436 0xcee235865c8673 0x4e40b6805d0609)) (q (w 0xab430c4139853a 0xcfe19685f302db 0x5d407783370879 0x11ac026865c82eb) (w 0x17cc2ed81d7009e 0x15c0fa404d865a 0x20c02685c30f36 0x11f423f8479007e))))))) (q (q (q (q (q (q (w 0x174c04284b50972 0xdec06e80df02ea 0x1864254867d075a 0x17cc12b8297012a) (w 0x1862026c33f065a 0x21619685f3056a 0x176c32485630441 0x13602686050b86)) (q (w 0x136026816d0c51 0xcb42f980850b4e 0x2560b0851e810b 0x10820b0c4610849) (w 0x6b413a849d08be 0x17cc04282a30946 0x2162ed833b065a 0x1320b6c46b0bb5))) (q (q (w 0x32c2d3842108be 0x197420a87910946 0x334063801502da 0x5619685f3010a) (w 0x13612b829304e9 0x1140ef804709bd 0x11e25e812c808b 0x542c4833f0671)) (q (w 0x216131828c802b 0x1da20b6c2010415 0x37433e417588c6 0x72c07c83628403) (w 0x8e404140f982a2 0xacc30c4221848a 0xa3637e85f3002a 0x169c30c82b70029)))) (q (q (q (w 0xa642034015851a 0xff40488630851b 0xed41a842998802 0xcde1e0873a865b) (w 0xcda184c24f0611 0x12fc00a4337889e 0xcee26080148673 0x520afc15f0029)) (q (w 0x12ec00a415b82b6 0xd0e1ed8014867f 0x521a8c36d0029 0xfac00a435987da) (w 0xd7e1f8801486bb 0x521b6c3ef0029 0xdc400a436f86de 0xdde202801486e3))) (q (q (w 0x521bac3750029 0xf0c00a437d8792 0xe761e28014872b 0x520b2c1650029) (w 0x55400a43a787b2 0x54e0a9801482ab 0x520a7c14f0029 0x58c00a416782ce)) (q (w 0xea6207801482c7 0x521e0c4090029 0x103400a43c38816 0xf161fc83f4802b) (w 0xf2a0b4c3f902d1 0x117c38943c987f2 0x8a603d82288797 0x252102c36b0409))))) (q (q (q (q (w 0x118c1844095854a 0x81e15282068613 0x34207cc2a501f1 0x5941d440d18896) (w 0xdbc246436b86fa 0xf461ac8652879b 0xf5e196833f0ca5 0x191a12ec1ad04b9)) (q (w 0x6b421043d9871a 0x2e6251803d0172 0x3a607483950639 0x194a1cac36f063d) (w 0xf641e883d70d7a 0xcb6196835306aa 0x17421a9c2ad0bf5 0xc7a1aac5770032))) (q (q (w 0x5bc027437186e2 0xf5e19686d287a3 0x137a1ecc32d0d55 0xcb428a43db865a) (w 0x1d6196807487d7 0x13421f6c32d09b9 0xcb438443ef865a 0xfd619684e687e3)) (q (w 0x13121fcc32d0999 0xcb41944405865a 0x101e19684068653 0x9b2204c32d0d31) (w 0xcb4296426d865a 0x1036196874c8817 0x1cf20a5c32d0295 0xcb411a440f865a)))) (q (q (q (w 0x10461968506846b 0x232188c32d0621 0xcb4079408d865a 0x1056196867081e7) (w 0x1472212c32d0921 0xcb421b4427865a 0x10ce19684ce8857 0xa32022c32d0089)) (q (w 0x13941f5428d865a 0x129c1ac84b4865b 0xf3623183cc886b 0xf6221bc16505b5) (w 0x18d40c48227045e 0x70c02480d107fe 0xc961b783248873 0x59e0aa81670105))) (q (q (w 0x1ac221ec24b0911 0x4bc16b444b81ba 0x114e12b869688a3 0x5560aa836d0029) (w 0x434006831b02d5 0x121c0ee416b807e 0x21c0c6842e8637 0x1a040bb81df0592)) (q (w 0x8b422481c305ae 0x115e0af808288ab 0x70222cc4470e7d 0xa320e0c15d01ba) (w 0xdfc1a082690866 0x314292446f8d5e 0x15bc23740c58192 0x11de14e82a68193)))))) (q (q (q (q (q (w 0x97223dc56f0865 0x32212ec4a30546 0x8fc020447d876a 0x14409281b703e2) (w 0x6b425182a3000e 0x1c3618524800f 0x2e412e81ad0946 0x1d8433240b988be)) (q (w 0x178223fc3b90172 0xc9a248c46b0d66 0x1992193c46306de 0x11fc32280b90922) (w 0x48410c818c8173 0xe44379842d062a 0x48617e82e90666 0x18bc18ac2ad0c3d))) (q (q (w 0x2e42c7847f8032 0x12460d6876e8173 0xa8625786fb0541 0xea2252c05d0c89) (w 0x12ae1b7815b06fa 0x60626481810e31 0x6f40fb821504f5 0xfac20a84f70302)) (q (w 0x1cda0c0c4690652 0x35406983db0a1a 0x7de1a882f6837b 0xfea17bc33b086d) (w 0x582047c3fd011e 0x8f40a84161835e 0xde61bc860c847b 0xde61bc82ad07cd)))) (q (q (q (w 0x120a1f3c4650b35 0xdbc1d443fb86de 0xf041b783ce886f 0xed423743c18786) (w 0x58c0a98082879f 0x67e0cf820688cb 0x98c130805104bd 0xa7424982f6840f)) (q (w 0x7ac07c828301fe 0x81e14e8207049e 0x194416c83c905ed 0xb640ba8207053a) (w 0x5e430f4283853a 0x37406f80830a4a 0x1d5c32586a7092e 0xb8c0f5805100ae))) (q (q (w 0x40a0bcc207053a 0x54414e80950306 0x15c150863e812b 0xf7216cc29d00ba) (w 0x48433242e3875e 0x15c0f4864b0f0e 0xd406786b1020e 0xa7422383af05c6)) (q (w 0x5e40e58151040e 0x41a0f4c19f0506 0x125e14e86b1094a 0xa7406f828f02e9) (w 0x81c0a881e9092e 0x125e14181790396 0x125c322874b0671 0x72c04a80a703d2))))) (q (q (q (q (w 0xa820f4c28302f2 0xa8614e80e10606 0xa840f484bd0cb5 0xa0c0bc81cb02a2) (w 0x8f407c4179840e 0x3e414e866a81f3 0x117c2fa40f982f2 0xa740f286a682f3)) (q (w 0x54407f41e981f2 0xb9a103c29d06c6 0x864239423d86c6 0x1b603683a88507) (w 0xf2211ec29d0479 0x11f417b42a180b6 0x17e414e80f903c6 0x9ce07c820704e6))) (q (q (w 0xa40e4826304bd 0x1ac4139425f81f2 0x81e103829d04be 0x141212fc2a105ed) (w 0xa4139c53d05c6 0x33c0f38323012a 0xec0e480dd05a2 0x72c103819f01c2)) (q (w 0x20c01d825f01f2 0x37406f80e105a2 0x72c0e481e3040e 0x25607c819f053a) (w 0x7cc17b84630791 0x25414e8265051e 0x99414782f683c7 0x1912103c095053a)))) (q (q (q (w 0xc0bd80998132 0x118c07c819d033e 0xa74132828f03e6 0xc04c425f812a) (w 0x67c07c817b0612 0x3b42ce4003812a 0x56400181ad035e 0x37414e80f90212)) (q (w 0x161412f81e3047a 0x1a9a001c207076a 0xa7404a800301c2 0x174139819e8007) (w 0x38406e80cf0046 0x8e07c800303d2 0xe941c882fd0c89 0xb642218656812b))) (q (q (w 0x20c3bf817b012a 0x5cc0ce81e504ca 0x38407c80570046 0xc02e81e9019e) (w 0x9f2001c29d033e 0xa740e480f104ca 0x2560e580828047 0x98c04cc7570c89)) (q (w 0x15c02880230a0a 0x374358864481db 0x111c078c29d04c6 0xae01583e081f3) (w 0x37c015845101fd 0x6bc092822504fa 0x8c07680f90a0a 0x111c22086230c82)))))))) (q (q (q (q (q (q (q (w 0x3b6001829d087e 0x191207cc46b0ba9 0x1dd20b9c6110cfa 0x37c0b9419f80a2) (w 0x98404c4173853a 0x20c0e587770a0a 0x26614e817304fa 0x6bc0d380f90c81)) (q (w 0x9440fa86bb0a0a 0x26614e809900ae 0xa7407cc67d0c21 0x1c6c033842e82e7) (w 0x5cc06780e10c7e 0x123c14481bb0172 0x95c076829d04ea 0x2e40e483ac80cf))) (q (q (w 0xa7403380cd0a0a 0x17aa033c66904ae 0xd62033c0670dce 0xe9431f81c7076a) (w 0x38407c41c7873e 0x149c1c740f9853a 0x11c42548173019e 0x3e431f81bb085e)) (q (w 0x91c0f580ed038e 0xa74028846b0baa 0x75c04c86850c8a 0x45c308406780ce) (w 0x1d5a07cc46b0baa 0x45e13084c704a2 0x1a1403380f90a09 0x1d5a033c1d70132)))) (q (q (q (w 0x8e43cf409984c2 0x19e078806681f3 0x3c608782870105 0x8a4083839f0191) (w 0x98c14e80570d62 0x126414540c981ba 0x187c13180f1014a 0x374064875706ca)) (q (w 0x1b52052c29d04c6 0xe641c940c9853a 0x8341438231019e 0xb740ad82d705aa) (w 0x3c614e8277025e 0x14429286dd0d49 0x187c078829d0192 0x17bc1b2856f075e))) (q (q (w 0x1e82064c5ad05fa 0x149406287330c9a 0x196c07084af0d5a 0x1bf414e85ad0192) (w 0x15c04c853c818b 0x26c02a409980a2 0x94418940558ee6 0x26e0d78051053a)) (q (w 0x32624a849d0dbd 0x322078c29d03f9 0x26c32d875708be 0x32618b81b08137) (w 0x14f412e80a50be1 0x12a414e86e10136 0x874078409b8cb6 0x5ec2d281f503e2))))) (q (q (q (q (w 0xec02d82690dfa 0x9840ea85f10a7a 0xa7424e825704c6 0x38a087c05d0cb6) (w 0x1d5c1d6805b0076 0x43e32d829d021e 0x5ce12b81950be1 0x67a0cac09b0cae)) (q (w 0xa740ca85d9048e 0x65613182610a7a 0x196c3ab80790271 0x195c221863e8363) (w 0x9f40fa817b0136 0x1d5c02b8079053a 0x43c0ca81b10cb6 0x326064865a821f))) (q (q (w 0x195a0cac063005d 0x45a0d8c09b08d6 0xbc07841178332 0x169407c831700d6) (w 0x29437e80990a7a 0x652017c65b053a 0x80430b406b819a 0x95c3ab806b0a7a)) (q (w 0x45c14e802f0be2 0x21429e402f8cb6 0x45c01781e7034e 0xa7408781b10bb2) (w 0x12ca017c65b0952 0xb74078809d0902 0xa740fa80f90952 0xacc30b406b848e)))) (q (q (q (w 0x1ac2d286fd0be2 0x3b40dd842f08e2 0x91c00e817503d6 0xbc013865b053a) (w 0x9bc2ec865b0132 0x5b200ec02f05a2 0xbe2034c32f00d2 0x694160406b800a)) (q (w 0x1d5c122806b00d2 0x98c10080850192 0xc14e85d9003a 0xbc04d865b0952) (w 0x196c131844a803b 0xb4423b4069853a 0x1d5c03c802f00d2 0xdd404e40698cb6))) (q (q (w 0xbc172837e80d7 0x5cc034863f0772 0x1b8400e809b0cae 0x7632d84a9053a) (w 0x2fc017c74b0739 0x14408287790bce 0xa7407087330b36 0x38414e86a90006)) (q (w 0x1a40a085b880d3 0x12bc07086ad0006 0xa740a04069853a 0xa9a04cc01d095e) (w 0x194424f83970252 0xf1c01484af01c2 0xa74028819300d2 0x127c01886ea8053)))))) (q (q (q (q (q (w 0x38414e865102ba 0x1ab404c85b90052 0x7414e84af01c2 0x1a4053802f0006) (w 0x1a542cc4029803a 0xbc399869c805f 0x1ab4018878307c6 0x19441a784af0282)) (q (w 0x57414e86a70396 0xbe014801d01c2 0xb7408581610225 0xdec02e8193078e) (w 0x72c3288495093a 0x74070829d0d4e 0x19c1de802e80d3 0x74070815d00d2))) (q (q (w 0x15c3a383fc805f 0x9ac1f980a70996 0xe7c2578141018a 0xf1c033878307c6) (w 0x127c21882fb0dd6 0x1a9c0dd80290ca2 0x3840ae8441053a 0x1652034c02f003a)) (q (w 0x1a54034859d0e66 0x1bac3c1839f07c6 0xbc220843105f6 0x5041bd80290d5a) (w 0x6ec328849f095e 0x57414e86a70396 0x132a014c01d01c2 0xe5c010836d02c6)))) (q (q (q (w 0x127c014839d0216 0x12bc070829d0ca2 0x58c083401d803a 0x7142fc402180ae) (w 0x1e042f24029853a 0xbe14e85f90952 0x73a034c4a90bf1 0xe2418285eb07ba)) (q (w 0x15404a81f08133 0x18e401d859d035e 0x26402e84610382 0x33c00e8389053a) (w 0x20a02ac0df01ba 0xbe01480df005e 0x17ac02d802d0575 0x4e401d84410242))) (q (q (w 0x37c2a38389053a 0xe8402a85f90bea 0xbc03d8029003a 0x37414e86e10b3a) (w 0x1672014c02900d2 0xa7413e8023024a 0x67404b8756805b 0x16740bc829d04c2)) (q (w 0x17e42548417010a 0x98c1984055853a 0x12a402a81c90b3a 0xc9202ac29d0bf2) (w 0x3fa034c05d06fa 0xb406f81530056 0x105c014829d02f2 0x1540d78051000a))))) (q (q (q (q (w 0xb61fa87528057 0x1562fc8029067d 0x42403681150751 0x1b60b18057013a) (w 0x1ab42ce81bb0109 0xa7407b80250de6 0x1b436a8025803a 0x16c2f583a305fa)) (q (w 0xdd401d809d0692 0xe2414e813904fa 0x17e4254801d0bea 0x15c03c80550056) (w 0x156014802f02c6 0x3742ce806300d5 0x1e41c3822102c6 0x27202dc057053a))) (q (q (w 0x3fc09c8375004a 0xa741be85eb00b6 0x12a400e85f50712 0x58c02b802b0bf2) (w 0x1e402a82210052 0x16c0104025805e 0xa40178055004a 0xcc0c14021853a)) (q (w 0xa743ab849d0d4e 0x38c03f801d0712 0x1fc1e88688804b 0x1a9c145865b091e) (w 0x37c040825706f6 0x1072014c29708a6 0xae174817b089a 0x1022017c07d0c89)))) (q (q (q (w 0xdcc041820d0e92 0xbc34f82e5063e 0xe441f282fb061a 0x196c021871b024e) (w 0x33c06e80e10d92 0x19140bd84170ade 0xed422680290056 0x8a40b440338b92)) (q (w 0x15608281070196 0x6e408182bf02d1 0x10c02c86c9018e 0xa414b82cf00aa) (w 0xcc2e4844d082e 0xce2e4802b0c8a 0x1b3c02bc6870cb5 0x95c05384e302de))) (q (q (w 0xacc30f4059852e 0x41402186c90372 0x113420b829700b2 0xb941ca405b8b92) (w 0x10c186802f0d3e 0xe941c886c905f6 0x33c06e80e10cb6 0x113420b803300b6)) (q (w 0x1724015864502f6 0x10c07d831a805f 0xafc23585e08067 0x16407f822902d2) (w 0xfd42694059852e 0x1b243a4805b8096 0x644019805901ba 0xdf41e3865b024e))))))) (q (q (q (q (q (q (w 0x5ec0158645005e 0xa414b80e7059e 0xd6a015c5c9089a 0xafc2d686750732) (w 0x8b411582330bc2 0x32c13a402f8ade 0xc1c1ad848f0b5a 0xb4a019c29704ae)) (q (w 0x1d240198631042e 0xbc2b7812703b6 0x19141be83c70cb6 0x16b2019c277089a) (w 0x178415f80598dda 0x196c01780330316 0x9dc322837d078e 0x1b72019c39f0ec2))) (q (q (w 0x58c1b8810705f6 0x9d2031c0830c4a 0x3d41ca406b89c6 0xa5c12b848f04ea) (w 0x1494029839480db 0xbec036828903a2 0x95c06780dd0722 0x1aa029c3a5052e)) (q (w 0x1a9c14581d1091e 0xdfc172806300a6 0x19141bd865b074a 0xcc14b82570ec6) (w 0x14e01485c90056 0x15614b842300a9 0xafc1b0877b0b59 0x62c02185e1063e)))) (q (q (q (w 0xb9422681db03be 0x9d4065805880d7 0x1ac0dd8289091e 0x154067839105f6) (w 0xdfc01787630c8a 0xb3c13b837b0cb6 0xed4226829704ae 0xa4015803300a6)) (q (w 0xdec02b40298b92 0xa5c12b8275014e 0x10c24381d88057 0x37416b812f01fe) (w 0x17842718525045a 0xac0bd81b30346 0x128c0db85c9052e 0x144a014c0290cca))) (q (q (w 0xae0db81b30346 0xa32017c46300d1 0x59c16d403388d2 0x11840fa40538676) (w 0x15e32885d880ab 0x95c1aa8297074a 0x95c344805680b3 0xdfa02bc355052e)) (q (w 0xee42e584a301fa 0xac07e40698baa 0x444161837f0402 0x15c2f08355052e) (w 0x173a02bc5d50772 0x1a402b806b8f1a 0xcfc09640578b96 0xae251802a80d3))))) (q (q (q (q (w 0x18c1f182230971 0xdf41bf82e50e36 0x33c144845300b2 0x178425482970516) (w 0xd541bd85d904ae 0x128c249827480c7 0x772036c29704ae 0x5c22682ed00b6)) (q (w 0x144c3a485dd06fe 0x5ec14283670056 0xa240dd830b0032 0x12a414b828b01ba) (w 0xc0200bc2570bc2 0x12e42868471085e 0xe441f183eb0832 0x17741bf82ed0e36))) (q (q (w 0xc2c031801700da 0x33c14481bb00b2 0x178425482970516 0xdec2ec82570ba2) (w 0x5e2e5805706aa 0x1762015c33f0869 0xed41d2833f086a 0x5c2a1846f0bc2)) (q (w 0x15e19d83cc802f 0x164a02cc2ad0b9d 0x9ac00b80bf0e1a 0x16c02c85ca80b7) (w 0x8940ef4017802e 0x18e133806a80b7 0x4fc163829907d1 0x19d434a86ed03fe)))) (q (q (q (w 0xc9a036c3f90a46 0x3f402e806d06fa 0xd041728407082e 0x17441aa806306fe) (w 0x5c2e6854300b2 0xd040c0840680b3 0x150c05e80af06fe 0x1ac00b85cd0702)) (q (w 0x5e13380590b5e 0x5c2e5854308dd 0x16619682f0802f 0x152031c3b5002d) (w 0x55a02ac2a300ba 0xe9400b406b858e 0xac2f040178bb2 0x109a00bc01700c6))) (q (q (w 0x4ac1e240638122 0xdbc0fb406d87aa 0x1ee0a7845680f3 0xfb203fc21b0115) (w 0x15e2042c137028e 0x1f4074408b8042 0xabc00b409186de 0x25e1248016812b)) (q (w 0x17aa04cc0190af1 0x642bc802f08b2 0xec22a84710b62 0xcfc2f8812d0966) (w 0x26e247854706b2 0x5dc052c46d0469 0x12d2062c547017f 0x3142fc833f091e)))))) (q (q (q (q (q (w 0x179c06285f90136 0x31623280148137 0x17c2063c33f0969 0x151c05285f90056) (w 0xc42052c5e702ee 0x32616a82d70592 0xec22a802f0b61 0xcfc079816b0af2)) (q (w 0x11b42fa83f50192 0x26c0bb85f908d6 0x151c05280bf0712 0x9e40f6409b8bce) (w 0xcfc09682fd075e 0x2fc04d85eb0bf2 0x3262a385e7014a 0x8c4066c3ef0849))) (q (q (w 0x4641c740e185a6 0x32416a80e1023a 0x26c2f583af02ee 0x26e2a385e7014a) (w 0x102052c3e505c1 0x6a400b40418d76 0x3a600c85868193 0x5a078c0190b15)) (q (w 0xdbc1b540f38342 0x3de156861081eb 0x3e623081a9061d 0x162062c36f0189) (w 0xdfc1c08341003e 0x3ee03e813480b3 0x3f619f8359096d 0x8da07fc3b90b05)))) (q (q (q (w 0x12ac311407580ea 0x1232081c14d0b36 0x5a082c36f08ba 0xae400b41078566) (w 0x42e15b80168213 0x43e10c821b04f5 0x23604681230059 0x44e236845b07d5)) (q (w 0x89c264819707b5 0x18d40c48793045e 0x124068843907fe 0x8bc02240d18386) (w 0x86c13f80d307b2 0x5f40e1878b0312 0x10c406a82fe808b 0x428580450502))) (q (q (w 0x70c3c5818902fa 0x13ec0de827e8003 0xeec06880010112 0x70c224878b0632) (w 0x12c11581e08003 0xfd41fb8401010a 0xfac213841b05de 0x1e8c1d9837f0e92)) (q (w 0xe040578180808b 0xb240c640898322 0x1ae18c867f00d6 0x5a068c2bf002d) (w 0x91c00b40d3857a 0x4560da801681ab 0xb0a08bc2030589 0x82c00b41198406))))) (w 0x4861018254823b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3800277001905436303366),(1,106115154387097),(3,70126146961678702662951015),(4,128657491853445),(5,1153047412648452265),(6,15638241382),(8,128657491853459),(9,128657491853475),(10,9445732883617782431840),(11,1409068),(12,532505),(13,3579064689059241861140),(14,100616656592982),(16,824257699197952052),(17,8560320675132556468377),(18,9408663729242681507942),(20,9371770247693338878017),(21,17114521696),(22,52782934097950),(23,905332388095271008),(24,13423403111),(25,3726481017861319049222),(27,6980165639),(29,14362927207),(30,15369789542),(31,17114718310),(32,4705974644994263388395753490677863),(34,257522057127369069369420349446),(35,17114341478),(37,9740205143287027277828),(38,9002880403315805683860),(39,783718705347706983),(41,869295894964846688),(42,69218419579303452411723929),(43,905329639786094688),(44,6711607368),(45,797194311400996872),(47,109961968525449),(49,44535321788465),(51,7379521881134630494280),(52,17113596000),(53,3800322043399268073478),(54,122609909063777),(58,19344621101943064459608070),(59,100067035111527),(60,114912186630240),(61,95668317429856),(62,15638012006),(63,57181517373487),(65,11678236816),(66,14462684238689358585862),(68,257522056795179045710073143302),(69,824257699197124632),(70,237713202335206718693808734214),(71,53332622901265),(72,968384433957421152),(74,12953542700),(75,12953460780),(76,98966247579700),(77,864790088193048621),(81,14363025563),(82,436897548205547551),(84,3556974611),(85,14647169687227289714694),(88,48383075459091),(89,3557007385),(91,29140078239749),(92,17047134377),(95,436884901674196998),(96,15637749862),(98,77379443782593026330927200),(99,140204243140704),(100,125905424130092),(102,207190323884064774),(104,12147990572),(105,12953296940),(106,11879653420),(107,10256632915856673923093),(108,10256777044789584658450),(109,17114783846),(112,2398355978050926264326),(113,100616656707686),(114,968374536876777616),(116,117657945423937),(117,109962437927015),(118,7379521881134630510695),(119,131403183644839),(120,125354526933057),(121,125905155678252),(122,9445723868171183792224),(123,109964116271176),(124,69218419633346648208646297),(125,1071980970558169190),(126,140203706212448),(127,109961364054040),(128,1148545461281751142),(129,633883334198592274654801862684),(130,1153047412178550880),(131,12550840364),(132,12953493548),(133,12550643756),(134,140203102093414),(135,7449534511),(137,238715520470269956),(138,125905155432492),(139,102266662256685),(140,105565599793197),(142,792727003912568876),(144,7084346957107299483693),(153,529898788860971562557512056854),(162,125906229502054),(165,15089873537195483340806),(167,88521357631584),(168,106114550341785),(170,77379222417164391754752096),(173,88521223381088),(175,88521223315552),(178,106113677860960),(184,1153052358101770342),(187,35737819275309),(191,14646953507848106164230),(192,30527406285298419512688644),(194,102261359812637),(198,499924849418960902),(200,57181382975493),(207,70124486732196270763614341),(219,9003042532902390931589),(230,729666712316706881),(233,824256599686324326),(246,56630687899686),(255,53330676473887),(258,1153052361860161737),(264,100059182366748),(271,8818588603513530818696),(293,11879686302),(294,12953460894),(301,125909316288644),(302,1031423831812808851),(306,828762947891486873),(310,31132533327434734136270873),(311,108312768168068),(312,98959536521244),(318,11879653534),(321,24562753575),(328,1107988324952621206),(330,9003042532902391062676),(340,5838708761),(349,7416419875631530279070),(367,109412279795844),(369,56630687899670),(379,869295894964674656),(383,179226167279687),(386,14362935495),(388,905329639316308121),(392,2804197860120685953030),(394,17047232693),(396,60480052191273),(404,3317836),(405,9002835366218879410324),(409,56631157776457),(410,24562753599),(411,360328107062009881),(413,17248559200),(414,53330676260889),(415,17249067104),(417,121509793472608),(418,8560284664479895593158),(420,15302434957),(421,4295401516),(424,14027432032),(425,106115087376438),(427,8449437547608025669768),(428,140202699579488),(430,140202699612256),(431,140202699120736),(436,15302344749),(439,14027399264),(442,14026940512),(443,122609573568608),(444,12147228700),(445,118209782390937),(446,119310501748832),(449,1153047412648313001),(454,6308945990),(461,8560262142083443769431),(462,119311441272928),(467,121510732996704),(468,9445723876418527690848),(472,463918595274367001),(473,6778789961),(475,99516003221528),(480,77379443800614570726457440),(481,9445732885816805687392),(485,125907236135081),(486,1153032017337983072),(487,6509993990),(488,783718705347731559),(491,2324532972958062346246),(494,463919145969852438),(495,121510666272797),(496,127558718357668),(499,105557411569692),(501,3244108),(503,1841997538375368710),(504,3342412),(506,3219532),(507,3252489),(509,1153052362061455456),(511,3800358068347996520473),(513,8191327264457341984921),(514,3186764),(515,6711509036),(517,2361466993502127783942),(518,3579010659609152454662),(519,22971988856597861183496198),(520,41784998961189),(522,342292264585838596),(530,3342381),(532,1153027618821636249),(533,3244077),(537,3557138438),(538,140754602877024),(539,9445723876418057928800),(541,7416383839136856023180),(542,1153052360450613406),(545,56631627423780),(546,463926291654434857),(556,60480052453449),(562,95668317397088),(567,5906014214),(569,24562753582),(573,17046085677),(575,17047134233),(584,9003069581441411489961),(585,1220705),(620,3350797),(624,436897545655156753),(626,3252549),(628,3252501),(632,3350807),(636,1107986125795041427),(641,3350847),(644,434201),(646,3252551),(648,8449410519962276364451),(651,1490951),(653,11274723373),(664,1026909785281298532),(665,729668911339962396),(718,810737003167514676),(732,864780198695960640),(734,1053962173263970376),(735,1053962173935091798),(756,109961364119641),(759,17046011932),(786,905319193217540233),(810,1053962173263577112),(825,9076798003793328914582),(828,6778429481),(829,8560118005452541993105),(831,56629010030633),(832,35738289020969),(833,3557138473),(835,712724),(840,1153049061915893905),(845,833265447134036008),(846,102265454215300),(855,434195),(857,905323042515001497),(859,57177826205703),(860,534852968530387177594783252633),(870,1099007517265797316),(875,3557064729),(877,450567),(881,48383075459097),(882,9076622340864785719446),(886,53330676416541),(887,35736879603729),(888,35737148137504),(892,1053962173263904832),(894,434205),(896,17047134236),(898,712772),(903,10201342041),(904,12953428021),(909,6308945942),(911,14362542169),(912,5905817625),(913,6509797401),(914,1053962173263708200),(919,131402847551591),(920,1107991623487627430),(922,3579064697305511960584),(923,12027745567050494967846),(928,1026922981701787685),(929,436900846807261209),(930,9076667379610442473622),(932,53330676359185),(933,794644),(940,8560158544446459527332),(942,3557007379),(945,827465),(950,114905475432536),(958,436897547266039825),(960,9076640358562769789097),(963,135805257162916),(967,30239120072723),(974,1044961021390299300),(977,6778716237),(981,237593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2481024,get4 s2481024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2481024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5a091c243002d 0x8ec00b412583f6 0x4a60fc8016824f 0x5a032c065002d) (w 0x1acc00b412b8496 0x3be10180ee825b 0x5a097c3cb002d 0x51400b413582e2)) (q (w 0x50638880168273 0x5a0a2c43d002d 0x3e400b4147833e 0x3c6078862a802f) (w 0x3e600880090399 0x5362fe80190af5 0x54e08381090c19 0x14fa07cc01301f1))) (q (q (w 0x55e29b854b003a 0x160a020c04103e5 0x52c212415d8032 0x142423f85f882c3) (w 0x59e084862e82c7 0x16620b4c46b0211 0x41c30680d1067a 0x2cc2f3416b8212)) (q (w 0x5ae0b5801907ce 0x1842080c00d0201 0x50c200416d812a 0x1cd4109803900ea) (w 0x5b402483ff066e 0x1224242836108ba 0x40418c81c308e2 0x5ac16784bd012e)))) (q (q (q (w 0x1b5a024c3bf02c6 0x42404a85e50e82 0x2542cc40498092 0x166203ac53b0866) (w 0x1d603a8595055a 0x14ca04bc2cf06f1 0xcec07a41018346 0x23421a813281eb)) (q (w 0x14ec05f8177067e 0x1d42cd85ad0032 0x6dc080832a811b 0x27c050808d0b2e) (w 0x13a4053830b0186 0xfac1c0805905d6 0x166c00c857306fe 0x16a4251826700ea))) (q (q (w 0x1662046c46b08da 0x236046809f820e 0x14ec046846f0b29 0xed41ac80c6811b) (w 0xe942d285ad094e 0xcd433f408d811a 0x3541e640a18632 0xf3c03485ac8187)) (q (w 0x406046853b018f 0x3ec2d283a500b1 0x2342d6803f0b3e 0x3f405f859681f7) (w 0x3ec185830506f6 0x4e42d6803f021a 0x23429d8417007a 0x11207dc0190ae6))))) (q (q (q (q (w 0x1162268019076a 0x2342d6853b00d2 0x4042ca80fb0b52 0x11c2d640fb8b36) (w 0x92023c08d01f6 0x9606080e30cf6 0x942cb80bf013d 0x15cc151808d0a76)) (q (w 0x164403a859b0032 0x2342d68069008e 0x940638594804b 0x5a012c08d0a76) (w 0x2dc08940178246 0xa0c22c40478152 0x16c203ac10d03da 0x23616782a50d36))) (q (q (w 0x6142da829f0bc9 0x2a60b1858e813f 0x11205bc46b0cc9 0x30605c85c90ade) (w 0xb9417f84450121 0xfac32d83850a1a 0x60423483a5015e 0x42c01280890322)) (q (w 0x11342b7861f0182 0xa430585c90616 0x2dc05c80190b1e 0x11ac0b340918cca) (w 0x1992048c6650122 0x42c01240b782d2 0x187c23580890183 0x113404886450772)))) (q (q (q (w 0x15bc05c85c90cca 0x58c2c780290c16 0x24605c80b70c5e 0x2de378817702c1) (w 0x4e40bb846d081d 0x2442b786ef00d6 0xc5431780b90b92 0xa405440918e02)) (q (w 0xc5431780910c16 0x1bf42fc40298172 0x11ec2fc40918052 0xa604885ef0052) (w 0x92048c0d30049 0x4c407040a982b6 0xa205cc17705aa 0xab42da40c780d2))) (q (q (w 0xc1403a40d38b6e 0x11ac2e280590616 0xfd429483890052 0x16d203ac3a508da) (w 0x1d603a80e1820e 0x16ca015c0bf0055 0x14fc070802b06f6 0x34c00c85750052)) (q (w 0xc42015c0750b82 0x2e416482d708da 0x2e600c85b680eb 0x178a069c3e70b6d) (w 0x159c219409b8136 0x179c2a9843281c7 0x3f629b843281f7 0xba080c15d0c45)))))) (q (q (q (q (q (w 0x4407c872505be 0x178a004c0130012 0x11242e240118dfa 0x4a423340138882) (w 0x180c154857a805f 0x4361b986908217 0x21e0c6808703bd 0x1a418c81c30026)) (q (w 0x5dc16481d70ace 0xa411686f105a6 0x502009c567016e 0xa2034c269030e) (w 0xcfc01440b786b2 0xfe01f80288247 0x472094c2b50049 0x83c042411d80ee))) (q (q (w 0x178a099c6db04f6 0x8ac1e785b10116 0x55a045c019010a 0x151c1c882690822) (w 0x4cc06b808b0072 0xb4c1fa813709da 0xdfc1c0834105aa 0x101a01cc3b50032)) (q (w 0xdfc1a0822d008a 0x341f0408b876a 0x113c104842f02f6 0x1142fa8059080e) (w 0x7c09f806105ca 0x1d241f884d90702 0x21410d8215042e 0xfd42a3808b05ae)))) (q (q (q (w 0xe41da837f0682 0x642bc80210b62 0x52c27083ee80b3 0x178c0ff82c7081a) (w 0xfc401c854700b2 0x1661da837f0682 0x1c403986db0599 0xfd427e8059079e)) (q (w 0xed41bf83410072 0x1661ae80288073 0xa52030c07b0049 0x128c0db40718946) (w 0x1ee14d826480e7 0xe0a042c45d0f39 0x117c248408b81aa 0x15e127805681af))) (q (q (w 0x8a02ac1ad00a9 0x3b4075402388be 0x1e22f800681db 0xa2062c37d0189) (w 0x129c01441338952 0x36e06d80288273 0xa20a1c4bd0051 0x11e4014414b88ea)) (q (w 0x56e1f9802882af 0xa20b0c35f0051 0x12cc0144163896e 0x5a625a802882cf) (w 0x92014c4b10051 0xac401240cb8196 0x5660ac802482d7 0x92032c0650049))))) (q (q (q (q (w 0xd0c012416d874e 0x57e0af802482df 0x920a7c14f0049 0x44408b402581a2) (w 0x446088811881a3 0xf0a08bc15702cd 0x1be208cc15f02da 0xccc313415f82de)) (q (w 0x2720b8c3e3016e 0xf3c063406580ca 0x63c36b409d8aa6 0x1f603e83fa82e7) (w 0x12341e1814f0255 0x5d60998168829f 0x1be20bcc1330051 0x48c0bc40f981f2))) (q (q (w 0x3fe1dd80fe82f3 0xa20bdc13302cd 0x18aa014c0b70272 0x59a009c6070026) (w 0xb6a0bec03f0286 0x5a20c0c2530286 0x93c02a4183816e 0x36e06d817c80ab)) (q (w 0x1cdc28784f101b1 0x36622481c30f1e 0x5f60b2833b0029 0xa220c3c1070c35) (w 0x4a430d40ef81de 0x6ac0cd85308313 0x636099828a8317 0x4fc098846d0059)))) (q (q (q (w 0x33c32b871b05ae 0x4c14b818d06f6 0xb3c0788187045a 0x1902009c2590312) (w 0x37c0c582e30576 0x740e980cf01ba 0x9640998781031a 0x3c400985c50546)) (q (w 0x4c40664013859e 0x181c03a8177027a 0x6240c385670026 0x1b2009c18706d2) (w 0x1b60b181670272 0x1d62388319007d 0x4c31582ad0c35 0x33602c81748027))) (q (q (w 0x186a078c47102f5 0x4c2fa80e30182 0x61e05b840281c7 0x4c2fa86fd01c5) (w 0x38e0b080c48027 0xf0a093c1270256 0x110c04e418982c2 0x4c2db8623031e)) (q (w 0x2741858102813b 0x942f3409d8246 0x4a04ec09d0207 0x27604e818b88d6) (w 0xdfa0c8c26904e1 0x63c20d85eb0772 0x63e01280130322 0x55c31280650105))))))) (q (q (q (q (q (q (w 0x540b0812b028a 0x48c0c7837d06de 0x2c405540658152 0x9429f85b104d2) (w 0xba41dc87a307d6 0x2ae03280130b76 0x5bc004814b0289 0x541d4816100b2)) (q (w 0x2ac1be812306de 0x11ac04e80a900ca 0x55c0a240098026 0x15fc0b98012802b) (w 0x15e2032c1030012 0x19400c8679004a 0x4c23580090026 0x27605c857480cb))) (q (q (w 0x10da004c00900ca 0x19e42f3406586fa 0x2dc03a81628153 0x2ac1bd85fc8157) (w 0x38a054c0130152 0xec35c40818102 0x2040a28157007e 0x11ac311837d06de)) (q (w 0xe941bf82e505d2 0x48c00980a90c4e 0x2ae3d5857e8153 0x312054c0090152) (w 0x561b78081002a 0x314058c15702c5 0x5ec07782aa8173 0xbec35c40c58266)))) (q (q (q (w 0xf8c0a2838d02ae 0xb9400a836f0102 0x1d8c2f887050bd6 0x1d8c2f540e38cf2) (w 0x38a077c37d0cf2 0x38e00980ef08d6 0x1d8c2f5846b0029 0x38c05b80130cf2)) (q (w 0x41c30840e38246 0x5ce3b1846b01df 0x10ea03ec03f00f9 0x20c17d831f0692) (w 0x55c232842d0c4a 0x11ac095814508e2 0xdf41b7808100fa 0x38c009844d02e6))) (q (q (w 0x6fc01f40e38246 0x12c08581dd02f6 0x10541fb80890dde 0x2f4176841b07d6) (w 0x1c7c3438705015e 0x1d8c00c853701d2 0x4e40c1404b889a 0x11ac02540898246)) (q (w 0x4c07181230112 0x192004c0a90012 0x1c9423286b9068e 0x1640a581570076) (w 0x4ac00a8489016e 0xdf41b7808100fa 0x48c00987630b76 0x11ac004809d0012))))) (q (q (q (q (w 0xcc13440098026 0xce0618622802b 0xca01fc03f0269 0x48c00480130ec6) (w 0x20413e83cc8067 0xce0c580328097 0x5628b86af0029 0x1d8c00a83cd0bd5)) (q (w 0x4b4077401581aa 0xfa00ac763002a 0x543b180c300ce 0x1d8c061815c802b) (w 0x240198123002a 0x244004c18b0026 0x25403485e4802b 0x1bf42d840338012))) (q (q (w 0x42400a8033007f 0x1d1200ac18b0012 0x37c03d804f04c2 0x19615485f08067) (w 0x252033c1850bc9 0x75c04f406988d6 0x24048801300d2 0x1a6009801508d6)) (q (w 0x55c0b183770911 0x93c034805305b6 0x2600a80090676 0x562f386fd01a5) (w 0x153c02240538072 0x542358152808b 0x41c01c40158026 0x24009846b008a)))) (q (q (q (w 0x11ac0704045802a 0x2400980450072 0x154c1e74015802a 0x1d8c31140458bce) (w 0x1162bf8045025a 0x6a034c34b0205 0x1a409d80b5077e 0x114004801503ae)) (q (w 0x5600a80090026 0x4fc37680630801 0x11a41d98025076a 0x5400480130072) (w 0x56010809a8013 0x5a2004c18b0011 0xcc041401b82b6 0xa6c09981510302))) (q (q (w 0x4cc0a181170043 0x11612082da8067 0x93c3ac872f0909 0x62c048800880c7) (w 0x1f60ab848480f7 0x240c5809500cd 0x62c084807b0026 0x4e20b80098012)) (q (w 0x22033c33b0199 0xbcc004407b88c2 0x27625180088103 0x2204fc1ad0011) (w 0x104c00440a988be 0x2d61f08008815f 0x22061c4210011 0x4c17840cd883e)))))) (q (q (q (q (q (w 0x38617a800881bf 0x22071c45d0011 0x4c20340e98346 0x40e3c380088027) (w 0x22085c12f0011 0x22c004412d840a 0x4be1ab80088117 0x22038c0710011)) (q (w 0x3400441358a22 0xf601e8008801b 0x22039c0730011 0x974004413b8d9a) (w 0x35e06b8008827f 0x22003c0070011 0x3cc00440238046 0x416082800881e7))) (q (q (w 0x2200bc0170011 0x45400440c98192 0x2e0058008822b 0x22042c0850011) (w 0x154004415384b6 0x15628b84328013 0x33206fc4e501bd 0xf41bf82e5001a)) (q (w 0x1a2006c3b5013a 0x179c2a984330dfa 0x36c034c039007b 0x142407e400d801a) (w 0x26604c85e6819b 0x31a06dc24f05ed 0x45405a400d801a 0x3740c640c781c2)))) (q (q (q (w 0x1792070c29704ae 0x179208ac5170866 0x33604880cd02d6 0x1f6126807d0105) (w 0x4520adc0970199 0x50c022411582d6 0x3414d80030042 0x2440ac81150043)) (q (w 0x25e04b815b008b 0x3401d839b0be1 0x206040834c822b 0x56637e87ab0af1) (w 0x1c3c390415b812e 0x574156857c82bb 0x25a0aec09702b6 0x45c02041738e42))) (q (q (w 0xa94001824f0286 0x6c03e4117801a 0x50c0718139021a 0xb2c281850e8037) (w 0x10c403f811f05fe 0x340e1867f04fe 0x1f600684490022 0x34410f806d0555)) (q (w 0x45c03b80410936 0x1ec184824f0286 0x57400b805d054a 0x25c01f800d012e) (w 0x102c1c5808e802f 0xeac10d80a50862 0x1f428b867f04fe 0x340e183190892))))) (q (q (q (q (w 0xc2c00b8011059e 0xc0194011812e 0x5740088003801a 0x180c06c874a8023) (w 0x2f406f4017801a 0x11b43a5837f0856 0x39c00b83ab0212 0x4400480330056)) (q (w 0x25c00d815d0616 0x9340824009801a 0x25c03285788023 0x5e04b801b0dfa) (w 0x15a008c1550021 0x1c7c0b940338012 0x37c215403f8036 0x16c245404188da))) (q (q (w 0x3422480750386 0xf44111812c80af 0x19c02687310caa 0x10c02b857b0266) (w 0x29c172813b0642 0x161c2ba868706fe 0xdbc19d809d007e 0xcc38f80e30012)) (q (w 0x5c006801b0076 0xdbc19d8010802f 0xf7a008c00906fa 0x38c1a2817d07a6) (w 0xdf404b80f506de 0x34008803b0012 0x2cc2ba4009802e 0x1d0c1f181688023)))) (q (q (q (w 0x24200bc5790286 0xec42f8401b82b2 0x15e42f180170272 0xce00680090bd6) (w 0x1d7413580bb0225 0x334019803f8a2e 0xce00d80090bd2 0x5d400583e30ed9)) (q (w 0x5c0a186830022 0x6c0198133019a 0x10a2005c0090bd2 0x1a0c2da40118286) (w 0x55c0a8401782d6 0x2a41278011090a 0x2842d840118286 0x11b41fa85290022))) (q (q (w 0x342f185e5012a 0x14ac08784728037 0x16d4006817f0632 0x2b413480950bf6) (w 0x114008826b0a2e 0x6c01f800b0036 0x2c001800b008a 0x2e04680da8007)) (q (w 0x3401a83dd0aad 0x6e01485f08023 0x32005c1d70015 0x1d400d803383da) (w 0xcec00585b10386 0x342f180090bd6 0x59419d84288017 0xbe057802e8037)))))))) (q (q (q (q (q (q (w 0xbc2df40358b7a 0xd4404180350066 0x2dc0b0814506ea 0xc64238816300b2) (w 0x5a017c00d0386 0x2c00d81410dfa 0x82005c00302b6 0xc0ad800b02ca)) (q (w 0x2e0a980c28007 0x27c04e80a9000e 0x34001802b027e 0xc00480f6802f) (w 0x27c05480628037 0xac00681430006 0x34001801b088e 0x124109826c8043))) (q (q (w 0x340e1831907fe 0x161c09c8166806b 0x50c0198035007f 0xc6423881c30036) (w 0xa01ac00d0042 0x40844043855a 0x3400180430a9e 0xcec18c8471007e)) (q (w 0xd400d8033001a 0x6e00680210386 0x5c00d80430bf5 0x47c10d82ca802f) (w 0x109413f867f0a06 0xb3c18c81c30212 0xd4c00680170006 0x40c0b440178006)))) (q (q (q (w 0x1c402f82da8037 0xa4c004824f025e 0x10ba010c003002e 0x50c01080eb01e2) (w 0x4cc39881bb0012 0xe0068003002e 0xc2a980470bcd 0xb9437185e68013)) (q (w 0x15fc1dd810b004a 0x58409540178006 0x38c1b78105029e 0x5c06940218246) (w 0x5e00180ab0006 0x8fc13e80610311 0x1c8c1bc8008804b 0x2600180170afe))) (q (q (w 0xdbc24681230049 0x14242f340258246 0x3e201ac0030afe 0xc012808502da) (w 0x5c404f801a804b 0x35c04f80250202 0x48c0548035013a 0x6e001800d0012)) (q (w 0x202012c0590231 0x24c01286f902de 0x120c0a581570242 0xdbc0718123020a) (w 0x52c0bc40258006 0xc0b6815e806b 0x39433980f8807f 0xf0c1e0837506a2))))) (q (q (q (q (w 0x2c40308035007e 0x94080803102e2 0x16dc00085fd0266 0x15fc00b85530036) (w 0x3400180090246 0xc2bf83bb0e42 0x5bc0a586548003 0x84071848302da)) (q (w 0x11ba004c12306de 0x3f429b800901fe 0x401c80190132 0xc04c86fd0006) (w 0x3403f83d68013 0x1bc43408137002f 0x111c3be80710aea 0x41c05f8041029a))) (q (q (w 0xdfc1c080a7003e 0x6429b80090afa 0x6e001800d0002 0x400c83b70011) (w 0x2a417280b4803f 0x26004809f06fe 0xcd403783190599 0x1014279801b0292)) (q (w 0x11b4194852f0a02 0x7c37886810236 0x400c80090aea 0x1ac00b401b801a) (w 0x1a0408d801b0dde 0x242ba84490de2 0x400c8537003e 0x22438f4001801a)))) (q (q (q (w 0x16c2000c0010e1e 0x260018001002a 0x16e200ac0a10019 0x1cc19580e101d2) (w 0xca429780150bfa 0xc306810708da 0x70c01940158002 0x5dc0434019801a)) (q (w 0x46c35b83190386 0x34116844905a6 0x7e00180688037 0x144013811d03dd) (w 0x86000800d0192 0x8403c81230115 0x2a406a810b003e 0x860018052803f))) (q (q (w 0x302012c0e3018d 0x9e2d885b50dfa 0x120a017c123005d 0x1d4017836f01c6) (w 0x1bf4108402f8246 0x84013802f0bc6 0x51c137401f803e 0x354085829d0046)) (q (w 0x1a72011c0010152 0x9e2ce86fd0182 0xbe000839d030d 0x2c402782910bc9) (w 0xbf41c883e3019e 0x17ac1dc85f10666 0xc401781330246 0xee42374033801a)))))) (q (q (q (q (q (w 0x1bf406080370c22 0xd6000800d01da 0x9c01280338066 0x9600f80230042) (w 0x4940bd872f0269 0x1794006826101e6 0x8409185b10892 0x49c0824027801a)) (q (w 0xd401bc0010246 0x8c0108025004e 0x48c0254021803e 0x15404d40238002) (w 0x9e0018021004b 0xd600180fb0041 0x38c05c80b70229 0x4091836f06fa))) (q (q (w 0xbc19985f0807f 0xb401f80310bd6 0xb5c340846d0236 0x3401c8009045a) (w 0xe9400884328013 0x146c000801d0046 0xe401380210012 0xc01e4011806a)) (q (w 0x42c03c808a803b 0xc012801e8043 0xdc0108032803f 0x4400780050246) (w 0x1600f801d0072 0x146c00081330dc9 0x37413180050012 0x4008801d003e)))) (q (q (q (w 0x260018622800b 0x2007c4490019 0xc2fe4011852e 0x7e00185b6803b) (w 0x189a010c0030c19 0xdec00040238006 0x9e01d800c804b 0x2016c4f90001)) (q (w 0xdf4000402f80e6 0xce09f80008063 0x1e00080070019 0x2006c3190019) (w 0x32c00040358656 0xe00181108073 0x4a000c0e10001 0x3ba009c37f0682))) (q (q (w 0x4c1da83b9006e 0x1c0054013800a 0x274019809f0152 0x4a40024007800a) (w 0x16d2010c0210017 0x6c2fd4033800e 0x4c00580330de2 0xb434e400b8042)) (q (w 0xd407481290266 0x27401c800b005e 0x124c00a400b800a 0x1c00f8005013a) (w 0xdbc018831c802b 0xdfc00482e501c6 0x9c01183a50032 0x48c00684710052))))) (q (q (w 0x9405184a08013 0x4cc0a98003018a 0x4412b802f0002 0x540918009003a) (w 0x4c002809d003e 0x5a000c00b000e 0x4f400d86810d6e 0x3c11686f10262)) (w 0xac000800b0026 0x7000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h42 h46 h56 h58 h60 h62 h64 h94 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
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
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have good : Claims4 f s2481024 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z1075 u69 69),(R (R (R Z2461 u46 46) u64 64) u176 176),Z4040⟩,⟨(R u71 Z330 71),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2902 120),(R u71 Z330 71)⟩,⟨Z594,(R Z1788 u33 33),Z3611,Z594⟩,⟨Z868,(R (R (R (R u42 (R Z2140 u41 41) 42) u46 46) u58 58) u170 170),Z3947,Z868⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1167 71),(R Z2589 u118 118),Z4066⟩,⟨(R u1 Z389 1),Z1432,(R (R u121 Z2945 121) u125 125),(R u1 Z389 1)⟩,⟨(R u7 Z723 7),Z1867,Z3752,(R u7 Z723 7)⟩,⟨Z897,(R u42 Z2224 42),Z3969,Z897⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z1217 120),(R u60 Z2649 60),Z4108⟩,⟨(R u42 Z460 42),(R (R u94 Z1549 94) u126 126),(R u120 Z3310 120),(R u42 Z460 42)⟩,⟨Z775,(R u54 (R u37 Z1911 37) 54),Z3900,Z775⟩,⟨Z922,(R u60 Z2243 60),Z3991,Z922⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1276 121),Z2689,(R Z4152 u63 63)⟩,⟨Z529,(R u101 (R u65 Z1703 65) 101),Z3386,Z529⟩,⟨Z801,Z2011,Z3924,Z801⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2381 u106 106) u126 126),(R Z4016 u63 63),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1097 u30 30) u150 150),Z2484,Z4045⟩,⟨(R u7 Z340 7),(R Z1389 u95 95),(R u120 (R Z2909 u118 118) 120),(R u7 Z340 7)⟩,⟨Z598,Z1817,Z3635,Z598⟩,⟨Z876,Z2170,Z3953,Z876⟩⟩,⟨⟨(R u65 Z69 65),Z1184,(R Z2593 u118 118),Z4072⟩,⟨Z443,(R Z1446 u124 124),(R u121 Z3038 121),Z443⟩,⟨(R u71 Z740 71),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3820,(R u71 Z740 71)⟩,⟨Z903,Z2228,Z3974,Z903⟩⟩,⟨⟨Z161,(R u120 Z1223 120),(R u60 Z2656 60),Z4118⟩,⟨Z477,Z1559,Z3321,Z477⟩,⟨Z780,(R u101 Z1938 101),Z3904,Z780⟩,⟨Z945,Z2267,(R Z3998 u63 63),Z945⟩⟩,⟨⟨Z289,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u62 (R u54 Z2770 54) 62),Z289⟩,⟨Z547,(R u42 Z1726 42),Z3415,Z547⟩,⟨Z808,Z2048,Z3928,Z808⟩,⟨Z1006,(R (R Z2408 u45 45) u63 63),Z4021,Z1006⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1137 7),(R u121 Z2516 121),(R Z4053 u29 29)⟩,⟨(R u7 Z344 7),(R Z1393 u95 95),(R u121 Z2932 121),(R u7 Z344 7)⟩,⟨Z652,Z1831,Z3661,Z652⟩,⟨Z880,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3960,Z880⟩⟩,⟨⟨Z88,Z1196,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4080⟩,⟨(R u42 Z450 42),(R u94 Z1529 94),(R Z3258 u125 125),(R u42 Z450 42)⟩,⟨Z761,(R u101 Z1895 101),Z3854,Z761⟩,⟨Z907,Z2232,Z3981,Z907⟩⟩,⟨⟨Z181,(R u120 Z1227 120),(R u120 Z2674 120),Z4123⟩,⟨Z496,Z1614,Z3328,Z496⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),(R Z3908 u29 29),Z790⟩,⟨Z954,(R (R Z2275 u106 106) u124 124),Z4002,Z954⟩⟩,⟨⟨(R u7 Z311 7),(R u94 Z1325 94),Z2806,(R u7 Z311 7)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1735 u33 33),Z3430,(R (R Z571 u28 28) u140 140)⟩,⟨(R u65 Z843 65),Z2055,(R Z3938 u63 63),(R u65 Z843 65)⟩,⟨Z1020,Z2418,Z4026,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1148 7),(R u54 Z2553 54),(R Z4058 u29 29)⟩,⟨(R u71 Z368 71),Z1425,(R u121 Z2937 121),(R u71 Z368 71)⟩,⟨(R u7 Z710 7),(R Z1843 u164 164),Z3668,(R u7 Z710 7)⟩,⟨Z891,Z2220,(R Z3964 u29 29),Z891⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1209,Z2644,Z4094⟩,⟨(R u42 Z456 42),(R u94 Z1537 94),(R (R Z3263 u95 95) u125 125),(R u42 Z456 42)⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),Z3896,Z770⟩,⟨Z913,(R u60 (R u42 Z2237 42) 60),Z3986,Z913⟩⟩,⟨⟨Z185,(R u121 Z1268 121),(R u120 Z2680 120),Z4142⟩,⟨Z515,(R u94 Z1647 94),Z3380,Z515⟩,⟨Z796,(R u101 (R u71 Z1988 71) 101),Z3916,Z796⟩,⟨(R (R Z991 u28 28) u148 148),Z2359,Z4009,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),Z1358,(R u120 Z2841 120),(R u71 Z320 71)⟩,⟨Z577,(R Z1763 u106 106),Z3545,Z577⟩,⟨Z859,(R u121 Z2102 121),Z3942,Z859⟩,⟨Z1053,Z2435,(R Z4033 u63 63),Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,Z2463,Z4042⟩,⟨(R u71 (R Z333 u69 69) 71),Z1381,(R u120 (R Z2906 u118 118) 120),(R u71 (R Z333 u69 69) 71)⟩,⟨Z595,Z1799,Z3612,Z595⟩,⟨Z869,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z3948,Z869⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1174 71),(R Z2590 u118 118),Z4067⟩,⟨(R u65 Z431 65),Z1434,(R u121 Z2981 121),(R u65 Z431 65)⟩,⟨(R u7 Z725 7),Z1868,Z3754,(R u7 Z725 7)⟩,⟨Z899,(R u42 Z2225 42),Z3970,Z899⟩⟩,⟨⟨Z141,Z1219,Z2650,Z4109⟩,⟨Z461,(R (R u94 Z1550 94) u126 126),(R (R Z3313 u124 124) u126 126),Z461⟩,⟨Z776,(R u101 Z1932 101),Z3901,Z776⟩,⟨Z926,Z2254,Z3992,Z926⟩⟩,⟨⟨Z285,(R u121 Z1277 121),(R u120 Z2692 120),Z4153⟩,⟨Z535,(R u101 (R u65 Z1704 65) 101),Z3388,Z535⟩,⟨Z802,Z2022,Z3925,Z802⟩,⟨Z997,Z2382,Z4017,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1125 u118 118),Z2485,(R Z4049 u63 63)⟩,⟨(R u7 Z341 7),(R Z1390 u95 95),(R u120 Z2910 120),(R u7 Z341 7)⟩,⟨Z599,Z1818,Z3644,Z599⟩,⟨Z877,Z2188,Z3954,Z877⟩⟩,⟨⟨(R u65 Z70 65),Z1187,Z2594,Z4073⟩,⟨(R u42 Z444 42),(R (R Z1499 u95 95) u125 125),(R u121 Z3039 121),(R u42 Z444 42)⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z3821,(R u71 Z746 71)⟩,⟨Z904,(R u60 Z2229 60),Z3975,Z904⟩⟩,⟨⟨Z163,(R u120 Z1224 120),Z2657,Z4119⟩,⟨Z478,(R (R Z1577 u29 29) u63 63),Z3322,Z478⟩,⟨Z785,(R u101 Z1940 101),Z3905,Z785⟩,⟨Z948,(R (R Z2270 u106 106) u124 124),Z3999,Z948⟩⟩,⟨⟨Z290,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R u62 (R u54 Z2771 54) 62),Z290⟩,⟨Z551,(R u42 Z1727 42),Z3417,Z551⟩,⟨(R u1 Z814 1),(R u120 Z2049 120),Z3929,(R u1 Z814 1)⟩,⟨Z1017,Z2411,Z4022,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1139 7),(R u121 Z2519 121),(R Z4054 u29 29)⟩,⟨(R u71 Z363 71),Z1421,(R u121 Z2933 121),(R u71 Z363 71)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1834,Z3663,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z881,(R (R Z2195 u59 59) u171 171),Z3961,Z881⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1199,Z2641,Z4088⟩,⟨Z452,(R u94 Z1531 94),(R (R Z3259 u95 95) u125 125),Z452⟩,⟨Z764,(R u101 Z1896 101),Z3866,Z764⟩,⟨Z908,(R u42 Z2234 42),Z3982,Z908⟩⟩,⟨⟨Z182,(R u120 Z1228 120),Z2676,(R Z4130 u63 63)⟩,⟨Z499,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3352,Z499⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),Z3909,Z791⟩,⟨Z966,(R u101 Z2304 101),Z4004,Z966⟩⟩,⟨⟨(R u7 Z312 7),(R u94 Z1331 94),(R (R (R Z2830 u53 53) u56 56) u63 63),(R u7 Z312 7)⟩,⟨(R (R Z572 u28 28) u140 140),Z1750,Z3469,(R (R Z572 u28 28) u140 140)⟩,⟨(R u65 Z845 65),(R u120 Z2056 120),Z3939,(R u65 Z845 65)⟩,⟨Z1021,Z2427,Z4027,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1149 7),(R u54 Z2560 54),(R Z4059 u29 29)⟩,⟨(R u71 Z370 71),Z1426,(R u121 Z2938 121),(R u71 Z370 71)⟩,⟨(R u7 Z713 7),Z1845,Z3670,(R u7 Z713 7)⟩,⟨Z892,Z2221,Z3965,Z892⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1212 120),Z2645,(R Z4102 u63 63)⟩,⟨Z457,(R u94 Z1538 94),(R u120 Z3298 120),Z457⟩,⟨Z771,(R u37 Z1906 37),Z3897,Z771⟩,⟨Z917,(R u60 (R u42 Z2239 42) 60),Z3987,Z917⟩⟩,⟨⟨Z186,(R u121 Z1270 121),Z2683,(R Z4146 u63 63)⟩,⟨Z520,(R Z1657 u95 95),Z3382,Z520⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),Z3918,Z797⟩,⟨(R (R Z992 u28 28) u148 148),Z2370,Z4010,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2850,(R u71 Z321 71)⟩,⟨Z581,Z1765,Z3550,Z581⟩,⟨Z864,(R u121 Z2106 121),Z3943,Z864⟩,⟨Z1054,(R (R (R Z2456 u46 46) u64 64) u176 176),(R Z4034 u29 29),Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z1080 54),Z2470,Z4043⟩,⟨Z334,Z1387,(R u120 (R Z2907 u118 118) 120),Z334⟩,⟨Z596,Z1813,Z3613,Z596⟩,⟨Z873,(R (R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58) u170 170),Z3950,Z873⟩⟩,⟨⟨(R u65 Z66 65),Z1182,Z2591,Z4069⟩,⟨Z436,Z1437,(R u121 Z3036 121),Z436⟩,⟨(R u71 Z733 71),Z1869,Z3756,(R u71 Z733 71)⟩,⟨Z901,(R u60 (R u42 Z2226 42) 60),Z3972,Z901⟩⟩,⟨⟨Z155,Z1220,Z2651,(R Z4113 u63 63)⟩,⟨Z467,(R (R u94 Z1551 94) u126 126),Z3318,Z467⟩,⟨Z777,(R u101 Z1933 101),Z3902,Z777⟩,⟨Z942,Z2256,Z3993,Z942⟩⟩,⟨⟨Z287,(R u121 Z1279 121),(R u101 Z2742 101),(R Z4157 u63 63)⟩,⟨Z538,Z1712,Z3390,Z538⟩,⟨Z803,Z2029,Z3926,Z803⟩,⟨Z999,Z2389,(R Z4018 u29 29),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,Z2486,(R Z4050 u29 29)⟩,⟨(R u7 Z342 7),Z1391,(R u120 (R Z2911 u118 118) 120),(R u7 Z342 7)⟩,⟨Z628,Z1819,Z3645,Z628⟩,⟨Z878,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3955,Z878⟩⟩,⟨⟨(R u65 Z71 65),Z1193,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4074⟩,⟨Z446,(R u94 Z1527 94),(R u121 Z3040 121),Z446⟩,⟨(R Z754 u95 95),(R u101 Z1891 101),Z3823,(R Z754 u95 95)⟩,⟨Z905,Z2230,(R Z3979 u63 63),Z905⟩⟩,⟨⟨Z164,Z1225,(R u60 Z2662 60),Z4121⟩,⟨Z480,(R (R Z1579 u29 29) u63 63),Z3324,Z480⟩,⟨Z787,(R Z1957 u118 118),Z3906,Z787⟩,⟨Z950,(R (R Z2272 u106 106) u124 124),Z4000,Z950⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u62 (R u54 Z2773 54) 62),(R Z298 u69 69)⟩,⟨Z557,(R u42 Z1729 42),Z3424,Z557⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),(R u120 Z2051 120),Z3930,(R (R (R Z833 u25 25) u49 49) u145 145)⟩,⟨Z1018,Z2414,Z4023,Z1018⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1143 7),(R u121 Z2523 121),(R Z4055 u29 29)⟩,⟨(R u71 Z365 71),Z1422,(R u121 Z2934 121),(R u71 Z365 71)⟩,⟨Z696,(R Z1839 u164 164),Z3665,Z696⟩,⟨Z882,Z2218,Z3962,Z882⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1205 u56 56),Z2642,Z4090⟩,⟨(R u42 Z453 42),(R u94 Z1532 94),(R (R Z3260 u95 95) u125 125),(R u42 Z453 42)⟩,⟨Z765,(R u101 Z1899 101),Z3868,Z765⟩,⟨Z909,(R u60 (R u42 Z2235 42) 60),(R Z3983 u29 29),Z909⟩⟩,⟨⟨Z183,Z1229,Z2677,(R Z4131 u63 63)⟩,⟨Z503,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3353,Z503⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),Z3910,Z794⟩,⟨Z969,(R u101 Z2317 101),Z4005,Z969⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1338,(R u120 Z2834 120),(R u7 (R Z317 u5 5) 7)⟩,⟨Z574,Z1754,Z3505,Z574⟩,⟨(R u65 Z849 65),(R u120 Z2057 120),Z3940,(R u65 Z849 65)⟩,⟨Z1022,Z2430,Z4028,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1161 71),(R (R (R Z2565 u49 49) u58 58) u178 178),(R Z4060 u29 29)⟩,⟨Z386,Z1428,(R u121 Z2943 121),Z386⟩,⟨(R u7 Z714 7),Z1865,Z3689,(R u7 Z714 7)⟩,⟨Z894,Z2222,Z3967,Z894⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1213,Z2646,Z4104⟩,⟨(R u42 Z458 42),(R u94 Z1540 94),(R u120 Z3299 120),(R u42 Z458 42)⟩,⟨Z772,(R u54 (R u37 Z1908 37) 54),Z3898,Z772⟩,⟨Z919,(R u60 Z2240 60),Z3988,Z919⟩⟩,⟨⟨Z187,(R u121 Z1271 121),(R u120 Z2685 120),Z4147⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),Z3384,Z522⟩,⟨Z798,(R u101 (R u71 Z1999 71) 101),Z3919,Z798⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2378 u106 106) u126 126),Z4011,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u120 Z2890 120),(R u71 Z327 71)⟩,⟨Z583,Z1773,Z3608,Z583⟩,⟨Z865,(R Z2112 u106 106),(R Z3944 u29 29),Z865⟩,⟨Z1060,(R (R (R Z2458 u46 46) u64 64) u176 176),Z4035,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z1089 54),Z2476,Z4044⟩,⟨(R u7 Z339 7),(R Z1388 u95 95),(R u120 (R Z2908 u118 118) 120),(R u7 Z339 7)⟩,⟨Z597,Z1814,Z3632,Z597⟩,⟨Z875,(R (R (R (R u42 Z2143 42) u46 46) u58 58) u170 170),Z3952,Z875⟩⟩,⟨⟨(R u65 Z68 65),Z1183,(R Z2592 u118 118),Z4071⟩,⟨Z440,(R Z1442 u124 124),(R u121 Z3037 121),Z440⟩,⟨(R u71 Z736 71),Z1870,Z3810,(R u71 Z736 71)⟩,⟨Z902,(R u42 Z2227 42),Z3973,Z902⟩⟩,⟨⟨Z158,(R u120 Z1221 120),(R u60 Z2655 60),Z4116⟩,⟨Z469,Z1558,Z3319,Z469⟩,⟨Z778,(R u101 Z1936 101),Z3903,Z778⟩,⟨Z944,Z2258,Z3994,Z944⟩⟩,⟨⟨Z288,Z1288,(R (R Z2748 u118 118) u125 125),(R Z4161 u63 63)⟩,⟨Z546,(R u42 Z1723 42),Z3413,Z546⟩,⟨Z804,(R Z2034 u56 56),Z3927,Z804⟩,⟨Z1000,(R (R Z2406 u45 45) u63 63),Z4019,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1135 7),Z2487,(R Z4052 u29 29)⟩,⟨(R u7 Z343 7),(R Z1392 u95 95),(R u121 Z2930 121),(R u7 Z343 7)⟩,⟨Z637,Z1822,Z3651,Z637⟩,⟨Z879,(R (R (R Z2193 u41 41) u59 59) u171 171),(R Z3959 u63 63),Z879⟩⟩,⟨⟨Z87,Z1194,(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z4078 u63 63)⟩,⟨(R u42 Z447 42),(R u94 Z1528 94),(R u121 Z3041 121),(R u42 Z447 42)⟩,⟨Z758,(R u101 Z1892 101),Z3824,Z758⟩,⟨Z906,(R u60 Z2231 60),Z3980,Z906⟩⟩,⟨⟨Z179,(R u120 Z1226 120),(R u60 Z2667 60),Z4122⟩,⟨Z493,Z1606,Z3327,Z493⟩,⟨Z788,Z1958,(R Z3907 u29 29),Z788⟩,⟨Z952,(R (R Z2273 u106 106) u124 124),(R Z4001 u29 29),Z952⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R u54 (R Z2776 u53 53) 54) u56 56),(R u7 Z305 7)⟩,⟨(R (R Z569 u28 28) u140 140),(R u42 Z1732 42),Z3427,(R (R Z569 u28 28) u140 140)⟩,⟨(R u65 Z840 65),(R u120 Z2054 120),(R Z3937 u63 63),(R u65 Z840 65)⟩,⟨Z1019,Z2415,Z4024,Z1019⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1146 7),Z2541,(R Z4057 u29 29)⟩,⟨(R u71 Z366 71),Z1423,(R u121 Z2936 121),(R u71 Z366 71)⟩,⟨Z705,(R Z1842 u164 164),Z3666,Z705⟩,⟨Z884,Z2219,Z3963,Z884⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1206 u56 56),Z2643,Z4092⟩,⟨Z454,(R u94 Z1534 94),(R (R Z3261 u95 95) u125 125),Z454⟩,⟨Z768,(R u101 Z1901 101),Z3895,Z768⟩,⟨Z910,(R u42 Z2236 42),Z3984,Z910⟩⟩,⟨⟨Z184,(R u121 Z1265 121),(R u120 Z2679 120),Z4141⟩,⟨Z514,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3359,Z514⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),Z3915,Z795⟩,⟨Z970,(R u101 Z2320 101),Z4007,Z970⟩⟩,⟨⟨(R u71 Z319 71),Z1341,(R u120 Z2837 120),(R u71 Z319 71)⟩,⟨Z576,(R Z1760 u106 106),Z3524,Z576⟩,⟨(R u65 Z853 65),Z2059,Z3941,(R u65 Z853 65)⟩,⟨(R (R (R Z1047 u5 5) u29 29) u53 53),Z2432,Z4029,(R (R (R Z1047 u5 5) u29 29) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1165 71),(R Z2588 u118 118),(R (R Z4064 u29 29) u63 63)⟩,⟨Z387,Z1431,(R u121 Z2944 121),Z387⟩,⟨(R u7 Z722 7),Z1866,Z3696,(R u7 Z722 7)⟩,⟨Z895,Z2223,Z3968,Z895⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1215 120),Z2647,Z4106⟩,⟨(R u42 Z459 42),(R u94 Z1543 94),Z3300,(R u42 Z459 42)⟩,⟨Z774,(R u37 Z1909 37),Z3899,Z774⟩,⟨Z921,(R u60 Z2242 60),Z3989,Z921⟩⟩,⟨⟨Z189,(R u121 Z1274 121),(R u120 Z2686 120),Z4148⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),Z3385,Z525⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),Z3923,Z799⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2380 u106 106) u126 126),Z4012,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u120 Z2894 120),(R u71 Z328 71)⟩,⟨Z593,(R Z1787 u33 33),Z3610,Z593⟩,⟨Z866,(R (R (R (R u42 (R Z2138 u41 41) 42) u46 46) u58 58) u170 170),Z3945,Z866⟩,⟨(R Z1072 u69 69),(R (R Z2460 u64 64) u176 176),Z4039,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
