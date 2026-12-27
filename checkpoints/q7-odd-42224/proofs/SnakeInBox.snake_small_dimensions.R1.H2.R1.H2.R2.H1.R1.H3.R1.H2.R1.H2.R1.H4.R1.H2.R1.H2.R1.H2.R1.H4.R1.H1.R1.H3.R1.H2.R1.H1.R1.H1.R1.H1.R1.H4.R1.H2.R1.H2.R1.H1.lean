import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2296210 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973658265) (lf 139104396091565) (lf 123155772080156)) (node (lf 46732801155093) (lf 46734143692805) (lf 3326211) (lf 117660629778496)) (node (lf 18144022470681) (lf 8855446076609906966672) (lf 3408193) (lf 18144022470681)) (node (lf 3288703013) (lf 68725718556749) (lf 3539315) (lf 3288703013))) (node (node (lf 581639) (lf 12550750362) (lf 679987) (lf 16644374568)) (node (lf 5838725143) (lf 1646665) (lf 3277077) (lf 16644636744)) (node (lf 106113677893777) (lf 120960574849172) (lf 3391821) (lf 106113677893777)) (node (lf 7449600047) (lf 69825498701855) (lf 3506559) (lf 7449600047))) (node (node (lf 112160656195725) (lf 8388976669) (lf 69827243663455) (lf 139649520484396)) (node (lf 7969822190145161576584) (lf 1925325) (lf 3391779) (lf 126458065109076)) (node (lf 95119098552483) (lf 136903762043093) (lf 3473751) (lf 95119098552483)) (node (lf 106114751783085) (lf 23891640356) (lf 1695879) (lf 106114751783085))) (node (node (lf 5436088337) (lf 140200686117051) (lf 16980517089) (lf 109963645616186)) (node (lf 990879889489084564) (lf 15906611405) (lf 3506485) (lf 16913465468)) (node (lf 10920688686960707141640) (lf 9150593986187708924056) (lf 3539301) (lf 10920688686960707141640)) (node (lf 3557187621) (lf 136905372803241) (lf 105563317338136) (lf 3557187621)))) (node (node (node (lf 9518817198302440767492) (lf 136902151184553) (lf 1957999) (lf 138548935098396)) (node (lf 83417800140907063963435012) (lf 117111747322053) (lf 3514795) (lf 16644571200)) (node (lf 35736342732825) (lf 102157552558725185994768402) (lf 3547567) (lf 35736342732825)) (node (lf 130303739125925) (lf 139103053766813) (lf 3219847) (lf 130303739125925))) (node (node (lf 1122313) (lf 8389140539) (lf 16711884985) (lf 102266124582956)) (node (lf 1253401) (lf 1477224663142154308) (lf 3375385) (lf 15034081376)) (node (lf 11208532131) (lf 1540282755446358038) (lf 3244369) (lf 11208532131)) (node (lf 12819226795) (lf 1843297) (lf 10470088732) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 4362592315) (lf 1720444884831944766) (lf 109963242962996)) (node (lf 10404369013426501148690) (lf 1679437) (lf 3424553) (lf 16107880534)) (node (lf 94569275629730) (lf 119311441666201) (lf 3375457) (lf 94569275629730)) (node (lf 106114751766673) (lf 195720318058532) (lf 15436144742) (lf 106114751766673))) (node (node (lf 1543675923) (lf 4362592289) (lf 16711950529) (lf 117660227125306)) (node (lf 4228128799) (lf 647239) (lf 3424567) (lf 4228128799)) (node (lf 1333091880732508168) (lf 14967070875) (lf 3457383) (lf 1333091880732508168)) (node (lf 12349513892) (lf 7449976939) (lf 16644243480) (lf 12349513892)))) (node (node (node (lf 4630585349) (lf 1116998273120764072) (lf 13503516619794991923246) (lf 102265856147496)) (node (lf 117110136348821) (lf 56630687899719) (lf 3326217) (lf 14362001475)) (node (lf 53330676293661) (lf 51132995510293) (lf 3408201) (lf 53330676293661)) (node (lf 1062946280693907596) (lf 121510330736797) (lf 3441021) (lf 1062946280693907596))) (node (node (lf 40134926016521) (lf 4362510381) (lf 8389615707) (lf 13892943916)) (node (lf 1261025489527685128) (lf 8560262142083443769540) (lf 3490073) (lf 2031695)) (node (lf 1400995) (lf 122060287959238) (lf 3391829) (lf 1400995)) (node (lf 35737416622121) (lf 1585320401457250336) (lf 12080021511) (lf 35737416622121))) (node (node (lf 1433759) (lf 69823350956079) (lf 17114800369) (lf 123157382692916)) (node (lf 119857371906203) (lf 5436448781) (lf 3309867) (lf 16644833376)) (node (lf 3154452519) (lf 123709622493337) (lf 3490145) (lf 3154452519)) (node (lf 8855301943827497287824) (lf 196819494158374) (lf 2031751) (lf 8855301943827497287824))) (node (node (lf 1220629) (lf 869299194036617376) (lf 1144050660901912768) (lf 16644522042)) (node (lf 4228112407) (lf 1695943) (lf 3359035) (lf 4228112407)) (node (lf 32438747488291) (lf 68725987057755) (lf 3285391) (lf 32438747488291)) (node (lf 3422871575) (lf 1941613) (lf 98966515908636) (lf 3422871575)))) (node (node (node (lf 1105927) (lf 94905178124557991190806554) (lf 16175177937) (lf 116559507521576)) (node (lf 1677910035) (lf 127008023060679) (lf 3260687) (lf 16912449603)) (node (lf 53330676293649) (lf 1531274456545656852) (lf 3195211) (lf 53330676293649)) (node (lf 3288719399) (lf 1826911) (lf 3383707) (lf 3288719399))) (node (node (lf 110511187435657) (lf 8389140525) (lf 2072701) (lf 126455380754476)) (node (lf 101715094446217) (lf 876621) (lf 3277083) (lf 17046683727)) (node (lf 3020234789) (lf 999917878962077846) (lf 3539285) (lf 3020234789)) (node (lf 35737416572945) (lf 1892515) (lf 12885426183) (lf 35737416572945))) (node (node (lf 1187857) (lf 8523341871) (lf 17114734785) (lf 138550545711156)) (node (lf 85837127537679366701088780) (lf 15906513101) (lf 3309873) (lf 138553901154406)) (node (lf 1384489) (lf 136904298930329) (lf 3391845) (lf 1384489)) (node (lf 483379) (lf 132506789404873) (lf 85772107743256) (lf 483379))) (node (node (lf 46732801122323) (lf 1613893) (lf 3227907) (lf 109964048269376)) (node (lf 10671579287) (lf 53331750395977) (lf 3277117) (lf 10671579287)) (node (lf 129205167038635) (lf 68725987057749) (lf 3359091) (lf 129205167038635)) (node (lf 170428463366166) (lf 139104396091627) (lf 109961632350236) (lf 170428463366166))))) (node (node (node (node (lf 155655) (lf 136901614280873) (lf 132507057627309) (lf 126454307012636)) (node (lf 46731190509573) (lf 4899512325) (lf 3350935) (lf 123158187999296)) (node (lf 53328528793625) (lf 5839167571) (lf 3440961) (lf 53328528793625)) (node (lf 3288702989) (lf 123709890978005) (lf 3252619) (lf 3288702989))) (node (node (lf 1122439) (lf 4362559541) (lf 203417839091762) (lf 138549740404776)) (node (lf 84023517438318590189256710) (lf 44535120453701) (lf 3211543) (lf 138551887888456)) (node (lf 1335331) (lf 1761367) (lf 3457357) (lf 1335331)) (node (lf 91277957943850287122169894) (lf 69825364418591) (lf 3539327) (lf 91277957943850287122169894))) (node (node (lf 112161729937549) (lf 11658630516849915559964) (lf 69827243663423) (lf 102266661453876)) (node (lf 10404224882845128286226) (lf 1794255) (lf 3211559) (lf 16107864148)) (node (lf 99517145063587) (lf 119311441764505) (lf 3490135) (lf 99517145063587)) (node (lf 132503030849709) (lf 195720318058532) (lf 14228185172) (lf 132503030849709))) (node (node (lf 5436219409) (lf 1144019871287591070) (lf 16980517057) (lf 12482895930)) (node (lf 990879889489084556) (lf 14832738445) (lf 3522869) (lf 17047683198)) (node (lf 1333091880732508196) (lf 104576584825608357357961242) (lf 3359079) (lf 1333091880732508196)) (node (lf 1387137825643986964) (lf 132506789159081) (lf 13892780056) (lf 1387137825643986964)))) (node (node (node (lf 1335431) (lf 136902151184537) (lf 69826438324327) (lf 139648446742556)) (node (lf 99516339658901) (lf 13691846853) (lf 3522821) (lf 138551351017536)) (node (lf 53328528777241) (lf 1744981) (lf 3211591) (lf 53328528777241)) (node (lf 792728653582860428) (lf 139103322218709) (lf 3375485) (lf 792728653582860428))) (node (node (lf 22541666164741) (lf 3959857197) (lf 136904768684216) (lf 105564659515436)) (node (lf 13745439023113) (lf 1477220814650114056) (lf 3408153) (lf 15436734566)) (node (lf 11476967587) (lf 1540278906820018198) (lf 3342673) (lf 11476967587)) (node (lf 8781505959783715651750) (lf 53332689952801) (lf 11275395112) (lf 8781505959783715651750))) (node (node (lf 1302673) (lf 69823350956091) (lf 1720444884026638398) (lf 13893009460)) (node (lf 102815008792731) (lf 5436448837) (lf 3457321) (lf 16644751446)) (node (lf 1368103) (lf 136903762043033) (lf 3408225) (lf 1368103)) (node (lf 132504104607917) (lf 1892455) (lf 1966087) (lf 132504104607917))) (node (node (lf 1812111379) (lf 4362477601) (lf 16175079617) (lf 123157785346106)) (node (lf 6375612447) (lf 778319) (lf 3473719) (lf 6375612447)) (node (lf 1333091880732491784) (lf 122060556427418) (lf 3506535) (lf 1333091880732491784)) (node (lf 12349513876) (lf 7315742763) (lf 138548666662936) (lf 12349513876)))) (node (node (node (lf 4630683653) (lf 1116998273120665752) (lf 140203907735783) (lf 105564391079976)) (node (lf 116558702772373) (lf 98530627489893313900199942) (lf 3162383) (lf 15435874371)) (node (lf 35736342700049) (lf 1531274456545771588) (lf 3424585) (lf 35736342700049)) (node (lf 1062944631225090188) (lf 139103053717661) (lf 3473789) (lf 1062944631225090188))) (node (node (lf 40134926082057) (lf 4362510365) (lf 8523833451) (lf 116559775957036)) (node (lf 1261025489527668744) (lf 8560262138234951729288) (lf 3522841) (lf 2031823)) (node (lf 1351717) (lf 999917878962077846) (lf 3424597) (lf 1351717)) (node (lf 35737416605737) (lf 1585320401323032608) (lf 12080701492) (lf 35737416605737))) (node (node (lf 1695903) (lf 69823350956063) (lf 17114800353) (lf 126455917625396)) (node (lf 1286173) (lf 7315497029) (lf 3326251) (lf 138553498501216)) (node (lf 6912548903) (lf 136903762026697) (lf 3514795) (lf 6912548903)) (node (lf 434227) (lf 1612349146650951718) (lf 16912449543) (lf 434227))) (node (node (lf 15944596496403) (lf 565315) (lf 3187075) (lf 138550948364346)) (node (lf 6375596055) (lf 1827023) (lf 3391803) (lf 6375596055)) (node (lf 10994736874783114616866) (lf 53332555816989) (lf 3309935) (lf 10994736874783114616866)) (node (lf 170428463464486) (lf 8389501035) (lf 102265050841116) (lf 170428463464486)))) (node (node (node (lf 73735) (lf 104466155389082) (lf 8892402629997261095088) (lf 117659019165736)) (node (lf 2080579607) (lf 963883583378350214) (lf 3293455) (lf 13893173320)) (node (lf 87045020344130017658339344) (lf 120960776315076) (lf 3244363) (lf 87045020344130017658339344)) (node (lf 7449485359) (lf 69825498701915) (lf 3408255) (lf 7449485359))) (node (node (lf 110512261243017) (lf 8389140509) (lf 1711436586065690716) (lf 16107536428)) (node (lf 119309428007061) (lf 876611) (lf 3522845) (lf 17047347326)) (node (lf 3557105701) (lf 122060220711062) (lf 3359063) (lf 3557105701)) (node (lf 11215841098488869093392) (lf 1925283) (lf 12886007872) (lf 11215841098488869093392))) (node (node (lf 2214731785) (lf 8523341855) (lf 16980582641) (lf 139650057355316)) (node (lf 121506572230805) (lf 14832738501) (lf 3375413) (lf 2031856)) (node (lf 26940786663461) (lf 136903761928345) (lf 3424613) (lf 26940786663461)) (node (lf 417827) (lf 132506789404841) (lf 94568200896536) (lf 417827))) (node (node (lf 15944596496389) (lf 46734412161093) (lf 3252619) (lf 12885549120)) (node (lf 12819095707) (lf 53331750395921) (lf 3326269) (lf 12819095707)) (node (lf 1053937981860438178) (lf 53332555767837) (lf 3391859) (lf 1053937981860438178)) (node (lf 106115288703145) (lf 132507057873069) (lf 10469629980) (lf 106115288703145))))) (node (node (node (node (lf 286727) (lf 136901614280857) (lf 139104127393965) (lf 16107405340)) (node (lf 46732801187861) (lf 5704884293) (lf 3449251) (lf 126456722931776)) (node (lf 53330676293663) (lf 6107603027) (lf 3506497) (lf 53330676293663)) (node (lf 7315267629) (lf 139103053766869) (lf 3449251) (lf 7315267629))) (node (node (lf 1237127) (lf 4362559533) (lf 16712016089) (lf 139649252048936)) (node (lf 86871620378758) (lf 44535120453641) (lf 3277079) (lf 14228774996)) (node (lf 2617548835) (lf 47834326425623) (lf 3178833) (lf 2617548835)) (node (lf 12819243183) (lf 123710025195679) (lf 10201653272) (lf 12819243183))) (node (node (lf 139271) (lf 11658900732827557789724) (lf 1720444884832075870) (lf 105565196386356)) (node (lf 10404368998033204142098) (lf 1925327) (lf 3375401) (lf 16644735060)) (node (lf 99517413499043) (lf 136904298930391) (lf 3359067) (lf 99517413499043)) (node (lf 97318390276241) (lf 23891312676) (lf 14362402902) (lf 97318390276241))) (node (node (lf 11879587985) (lf 1581121) (lf 16712081633) (lf 13893058618)) (node (lf 990879889489035404) (lf 15906480269) (lf 3359031) (lf 139654889193596)) (node (lf 10920688686960707141640) (lf 14967087323) (lf 3408231) (lf 10920688686960707141640)) (node (lf 101716973625493) (lf 136904835670185) (lf 116558433779736) (lf 101716973625493)))) (node (node (node (lf 1327238) (lf 136901614182553) (lf 69826438324271) (lf 94569274638376)) (node (lf 117108525703317) (lf 14228750533) (lf 3547567) (lf 139650862661696)) (node (lf 35736342732817) (lf 51132995624981) (lf 3227975) (lf 35736342732817)) (node (lf 1062946280693907620) (lf 123709890928797) (lf 3391869) (lf 1062946280693907620))) (node (node (lf 40134925950981) (lf 8389091381) (lf 8523849851) (lf 11543273516)) (node (lf 1261025489527685140) (lf 1477224663142137864) (lf 3424537) (lf 1966159)) (node (lf 1351843) (lf 1540282755446259734) (lf 3277139) (lf 1351843)) (node (lf 1450033) (lf 1585320401457348688) (lf 11543085063) (lf 1450033))) (node (node (lf 1433745) (lf 4362592287) (lf 17114833145) (lf 116560312827956)) (node (lf 120409073885339) (lf 6241787981) (lf 3506473) (lf 138552827412566)) (node (lf 2751782947) (lf 123709622493385) (lf 3440993) (lf 2751782947)) (node (lf 132503030833297) (lf 196819964190790) (lf 1966215) (lf 132503030833297))) (node (node (lf 1812127763) (lf 1441187619047604256) (lf 1144052860462039232) (lf 126456320278586)) (node (lf 2080595991) (lf 909391) (lf 3506487) (lf 2080595991)) (node (lf 8560118009301034123428) (lf 1810525) (lf 3539303) (lf 8560118009301034123428)) (node (lf 101167217803412) (lf 7449960491) (lf 92369446043676) (lf 101167217803412)))) (node (node (node (lf 4630814725) (lf 1531963) (lf 9372026984762366017742) (lf 109962437656616)) (node (lf 116560313385109) (lf 98531217785703672605851654) (lf 3211535) (lf 1966147)) (node (lf 53328528744465) (lf 1531274456545771540) (lf 3457353) (lf 53328528744465)) (node (lf 1062946280693858444) (lf 139103053652125) (lf 3539325) (lf 1062946280693858444))) (node (node (lf 79791760605864921497911300) (lf 8389140533) (lf 8523833435) (lf 117659287601196)) (node (lf 101715094462601) (lf 8560262142083443769480) (lf 3195163) (lf 16912449615)) (node (lf 2751766563) (lf 122060287959190) (lf 3473749) (lf 2751766563)) (node (lf 26941055115281) (lf 15101321437) (lf 12482723847) (lf 26941055115281))) (node (node (lf 1695919) (lf 4228341807) (lf 17114800321) (lf 16107601972)) (node (lf 2214830101) (lf 100344827939109294114897932) (lf 3359023) (lf 16108011622)) (node (lf 88859811084653856798556166) (lf 119311307448473) (lf 3539297) (lf 88859811084653856798556166)) (node (lf 3557187619) (lf 1071984270166769830) (lf 16912539772) (lf 3557187619))) (node (node (lf 46730922074131) (lf 581699) (lf 3195139) (lf 139650460008506)) (node (lf 86441664369572614550798358) (lf 1958095) (lf 3195197) (lf 86441664369572614550798358)) (node (lf 10994736881380318609451) (lf 68725718605909) (lf 3342703) (lf 10994736881380318609451)) (node (lf 170428463464470) (lf 8389501005) (lf 105563585773596) (lf 170428463464470)))) (node (node (node (lf 188423) (lf 12752216234) (lf 1007699) (lf 123156577386536)) (node (lf 5838675991) (lf 1035941177416278150) (lf 3326223) (lf 126457259802696)) (node (lf 106113677910173) (lf 120960776315028) (lf 3260747) (lf 106113677910173)) (node (lf 7449468971) (lf 69825498701911) (lf 3441023) (lf 7449468971))) (node (node (lf 756688309946753158) (lf 8389042221) (lf 16980476124) (lf 16644407340)) (node (lf 119309428072601) (lf 12175328519692063703106) (lf 3522847) (lf 117661971955796)) (node (lf 2751766533) (lf 123709622509781) (lf 3408215) (lf 2751766533)) (node (lf 11215908654132681342992) (lf 7315431461) (lf 1105987) (lf 11215908654132681342992))) (node (node (lf 3288473609) (lf 106115691405487) (lf 16980582625) (lf 105565599039546)) (node (lf 121506572181645) (lf 15906480325) (lf 3391797) (lf 16913399932)) (node (lf 26940786663433) (lf 9150593986187843240136) (lf 3457381) (lf 26940786663433)) (node (lf 417811) (lf 136904835915945) (lf 98966247473176) (lf 417811))) (node (node (lf 46731190542357) (lf 5167980613) (lf 3260675) (lf 13893107776)) (node (lf 14966579355) (lf 53331750363153) (lf 3350935) (lf 14966579355)) (node (lf 1053944579064422562) (lf 68725987057741) (lf 3424627) (lf 1053944579064422562)) (node (lf 106115288703129) (lf 139104127639725) (lf 116558702215196) (lf 106115288703129))))) (node (node (node (node (lf 548899) (lf 106115288604825) (lf 1135037413930401964) (lf 16644276252)) (node (lf 46732801122309) (lf 5704818693) (lf 3482023) (lf 16107700288)) (node (lf 18143888220177) (lf 5704933395) (lf 3522881) (lf 18143888220177)) (node (lf 95119232770189) (lf 121510733455517) (lf 3187075) (lf 95119232770189))) (node (node (lf 1630343) (lf 4362559517) (lf 16712016057) (lf 98967589650476)) (node (lf 117658348609670) (lf 44535120437257) (lf 3326231) (lf 14362992726)) (node (lf 10699336765825203077155) (lf 1540282755446358086) (lf 3211601) (lf 10699336765825203077155)) (node (lf 11745452199) (lf 9371954918371161129118) (lf 10469212167) (lf 11745452199))) (node (node (lf 385041) (lf 1564735) (lf 1720444884832075838) (lf 12080144436)) (node (lf 10404369013426501156891) (lf 128657491869900) (lf 3408169) (lf 138552693194836)) (node (lf 99517413531813) (lf 136903762043081) (lf 3318163) (lf 99517413531813)) (node (lf 132503030833321) (lf 195720318058532) (lf 15033491552) (lf 132503030833321))) (node (node (lf 7674638256168252833928) (lf 4362592305) (lf 16712081601) (lf 116560715481146)) (node (lf 2214846487) (lf 663631) (lf 3408183) (lf 2214846487)) (node (lf 1333088032240467976) (lf 14832853147) (lf 3424615) (lf 1333088032240467976)) (node (lf 101167217803412) (lf 1925227) (lf 16107372568) (lf 101167217803412)))) (node (node (node (lf 2483101701) (lf 864792845361676440) (lf 69826438291503) (lf 98967321215016)) (node (lf 117110136316053) (lf 1630279) (lf 3227913) (lf 13422362691)) (node (lf 53328528777233) (lf 46734814781461) (lf 3342663) (lf 53328528777233)) (node (lf 8707655931444491223180) (lf 139103053717709) (lf 3416479) (lf 8707655931444491223180))) (node (node (lf 22541666230281) (lf 8389091357) (lf 8389615723) (lf 109962706092076)) (node (lf 1261021641035644936) (lf 114912455614661) (lf 3473689) (lf 1966287)) (node (lf 11476983971) (lf 12617996332616565440534) (lf 3375445) (lf 11476983971)) (node (lf 35737416622125) (lf 1585320401457348640) (lf 11543830572) (lf 35737416622125))) (node (node (lf 1695889) (lf 8523358271) (lf 17114833137) (lf 117659824472116)) (node (lf 120409073901723) (lf 7315529805) (lf 3522857) (lf 16107962464)) (node (lf 56627600613411) (lf 136904298930389) (lf 3473761) (lf 56627600613411)) (node (lf 132504104607913) (lf 196819964190758) (lf 2031623) (lf 132504104607913))) (node (node (lf 82814444134824463330082835) (lf 12953526433) (lf 1144052859925168320) (lf 16107651130)) (node (lf 6375596059) (lf 1712335) (lf 3522871) (lf 6375596059)) (node (lf 8560081976655523119240) (lf 53332555817045) (lf 3211631) (lf 8560081976655523119240)) (node (lf 12148048020) (lf 16040943787) (lf 94568469331996) (lf 12148048020)))) (node (node (node (lf 78582687194285503361908741) (lf 4228341803) (lf 16175177961) (lf 13892911144)) (node (lf 1237015) (lf 98531217821735768159698950) (lf 3244303) (lf 2031683)) (node (lf 53330676293657) (lf 1531270608053633044) (lf 3162443) (lf 53330676293657)) (node (lf 1433647) (lf 9298167940976811278492) (lf 3359103) (lf 1433647))) (node (node (lf 92919001391241) (lf 4362444829) (lf 8523833403) (lf 123156845821996)) (node (lf 119309428007063) (lf 630851) (lf 3244315) (lf 16913129596)) (node (lf 3557072931) (lf 118761685827734) (lf 3490133) (lf 3557072931)) (node (lf 35737416605713) (lf 1925351) (lf 12483354682) (lf 35737416605713))) (node (node (lf 927837191354318982) (lf 8523341883) (lf 17114734817) (lf 16644472884)) (node (lf 6241361941) (lf 14027432133) (lf 3178801) (lf 16644882534)) (node (lf 127004935774371) (lf 136903762026649) (lf 3375461) (lf 127004935774371)) (node (lf 3557187603) (lf 136905372803303) (lf 17046757502) (lf 3557187603))) (node (node (lf 46731190509587) (lf 680003) (lf 3219847) (lf 12885450816)) (node (lf 12819112095) (lf 1712209) (lf 3244349) (lf 12819112095)) (node (lf 102815948431523) (lf 53332555767885) (lf 3482023) (lf 102815948431523)) (node (lf 170427658059798) (lf 8389500973) (lf 10469531676) (lf 170427658059798)))) (node (node (node (lf 319495) (lf 12752216218) (lf 1007667) (lf 16107503656)) (node (lf 5838659603) (lf 1035945575865442438) (lf 3358995) (lf 16107765832)) (node (lf 88521223381137) (lf 118761551593620) (lf 3342667) (lf 88521223381137)) (node (lf 7449468967) (lf 53332690001951) (lf 3473791) (lf 7449468967))) (node (node (lf 112711552966797) (lf 8389042205) (lf 2089087) (lf 138550008840236)) (node (lf 7969822186296669536392) (lf 1695949) (lf 3178785) (lf 123159530176596)) (node (lf 3557072901) (lf 119311441764553) (lf 3424599) (lf 3557072901)) (node (lf 97318524526761) (lf 23891640388) (lf 1105999) (lf 97318524526761))) (node (node (lf 5435957257) (lf 106115691405471) (lf 16980582593) (lf 12482797626)) (node (lf 720662262378037388) (lf 13758931085) (lf 3473717) (lf 17047617662)) (node (lf 26940786647049) (lf 9150593986187843141784) (lf 3506533) (lf 26940786647049)) (node (lf 1482805) (lf 136905372803273) (lf 102264782405656) (lf 1482805))) (node (node (lf 46730922074117) (lf 5704851525) (lf 3285391) (lf 116561118134336)) (node (lf 14966579351) (lf 12396576851988690042896) (lf 3375425) (lf 14966579351)) (node (lf 1417261) (lf 68725987057693) (lf 3506547) (lf 1417261)) (node (lf 136902151184565) (lf 139104396091597) (lf 117658213859356) (lf 136902151184565))))))
set_option maxRecDepth 524288 in
private def p2296210 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ba10dc25d0436015a2bfc1d303e915f60e981f28af706441fd82c68aef171c00645718baa00322b4c5a50019154e2e1800c8a8f171400645458b5200322a1c5d7001914b62d5800c8a4716fc006401980320032290c027001914562de800c853f0bc414f429b85e20a6a14ec2f1053913f62e0800c852b0ba414a429385d20a4a051c2e901450a5613a8294852709d414940a384ea028a27dc4fd09f5134e27e84d2894f13f4253449189fa1242024c547009100262b880088a1b160c28645098b121dea23ac58908e913d62c484f48917161c24540f58a1203d200bc509002d133e28484ce8937161424d45138b0a144a24bc58f092d124e2c78492824f163c09344f38b1e13ca26ac5530a850b562bb82d4898315dc2b444bd8aee14521b1c59906c5068e2cc81a280df166403744238afe108a24fc5810845126e2be8422892f15ec21143638a8a0d8a184c52d06110b5629182d48927148416a41a389aa068a093c4c1024d03d625e80f480df127c037404989360122245c493009111f624b8048802f122c00b400988fa00223d8c01d0f610af617682bc8f2b0d1c3ad478387fa1e52208c1d90f05055600f8154861309dc18442ff85ce0bfa14bc2ed082100d600d8034852b008414b429380420a52051c021052500f600e80a28047008c01e430185de0c02053c025014d029601280a4882b0bd420a40fd85e603f207cc02501f11d56181809d0651126624c804888ef054423b447588ea00222bcc27f055513c61de8318839b1664278406580ca1d520e1c1cd0386015a2b7c5990af114662cc83050af10af615e84110a3216242b746eb87320cc2171c2e105c60642130c261043911de23b80488a631f3418944bf8b1e14c437542a3875a0a8c193411b8092046c2498587097d1f5620e86ea8deb166437a433985320ce224cc57109311f4e0a5840907a91f460e9879286cf0d9c10f47cf8cd619d41ce86688f9b0c3c1e247cb86060c522e4c5c900191f26147827905611f1e04b87c587320cd23e1c14102ee062a3e0c59108751efe21684488f7b06640f9453f813202ba247c583091d12161d784850a7d147e28f82bc8e1f10ac1ef846e89bb02041bc80b30e1e13723ddc78f0f431e841e043ef87de106a3dcc07101651ede2a683b285670d6c1f2803b05651ed61bc83148f67107418a47b18136026423d47af82761d623d6c27f077d137626e85310f57078c210831486770e6419d414f829e0f423d4c09d03e9086e065821a8b270a441e8455d82160eca259c43b0b261572256c5850959123624684b2892b125402447a7812207aa265c03f0325121e24384ca8993161426447a580fa1e62380c16b04da1c04264451b8a360af23d1c0b30e1e14c23d0c559098d1e7e08b80ac8f3b0dec3cdc27f06311e66085851d806602ca23fc2bd08fe147212ac15104aa07ca3cbc15307a112c62a984b08f2b05e40c9479382a607ca3c8c01d003e07da3c7c15302c51e360a981668a77166429d478b8b52145e1dc800c88e70fe41ff82c6874f0a64198436988e6145c15e405b80ba016c13640fd81fa0da41d3478986060ca23c3c41f08911e1609d86568a671614299478384ae07d23c0c17704391dfe1f8843c8efb0a6419d477b8a320af23b2c0910ec91de636982390c6d1dde10081ea8eeb05dc110425f811a1d9212ec25d04bd1dce1ce84488ee306fc02b476f84021db604581ea8ddf0f94377476b846a17aa3b4c17703191d9e11882350c7d1d961c9831c87770eec16347638cae08d43704761846218f23afc14503dd1d760a281e88eb70a6419b45938aee164a3acc1d303c51d5e0c5818d05ca010212fc25f00ad1d0632b85d10e811d560d280f700ad1d4e17782f1056912ee24684ba8ab3163c2ac4751828607a23a0c6f10e811d3e1ad842a8e9b0ad415982d705191216242854c8e970c0c18b44b58b1212d23a4c5cd00191d1e2dd86f08e8b1744006471f8e3e14c23a1c14703d916ce2d9800c8b5f137c243855d07890e962d7800c86d70e941b54741840207a2103c201040e191239fc20d0402195a39ec35b06aa1b1239dc20d040e1a2239cc5bb0019156e2c2855a8e6f16dc0064735890a14cc18c473386b60d2436547318b2e1522397c70309891cb616d828a8e57003409681e88e5302b4272c4e50b3212a2393c049057a12542c48518871b0e3418e472587160c72391c5050aa3154c2a8472186ae10aa38fc58f0a95159e2c285668e3b023c0f544ef891a13ba38dc37b02220eba2cbc5990b2d1c66098800c81f303e40524717819a0daa38ac39d075d1c4e2ce84e98b0a13a2388c59d0b0a14fa271c48d09c51c3e2c784aa8e1b122427045798af2108a385c09103dd127628784838092120c24e470986fe0eba29bc07103d5122624485368b1b163c2c647078272054c1e083cf0e0b155c2b1c5990ac51c0e2cc84e48e031614281447b8012012423a8589092911e6004847b08f11bfe2bb855c8a0f123428346fd8b1e14c237dc07103dd1be600482bd08f2160c28d44818012120c24046f7819a088237ac4e503e9135e2c784dc837701240dd84930b0e135a379c14703d11bc60a1800c8ddf080c21546ed8cc2199c375c27f062511de24a847708ea0534004439f82a60f3a126c0a1073e0934374c329084207d2373c2250c79) (q (ReplayFast.packedGroup 6 0xd140a581530cda0f5420484130cea10b422385a3091a133c057816b0b4a190a140c66f041600cc2c286730cbe198c3a5866708ca19ac08b83791096140428185050dfa12b426485130aa20a04058816907660bf423d474b841600cc2c286730682114423286750cd6045c42584ff0a06165c25687bf0f8e02c21a2c1690e5e07e2140c20b00fe0a0405782ab068a1d2c04b828f108d21e603a807f08e921de4398875847617ca439c091071921c6232866a90df093c228867490db20b40fb486b8b0a19cc213859890d31144337486387ba10aa105c5df0b0a19cc431820b040a219e321865c90c3218432e48658b0a166433948638b0a19cc43085990cb92186233866e90bf13041e8436b86d602ca1a2c5850ce61d2c18c866906f20d14335485d84f20c82384c10b0e11216e1ee83d4904f209c156484d909a152a151c55105460c4a3a7c3d708551ca6102874e882f105c21e40ff8e5215fa052c337066203fc052485189da13a426a859d10a11c7e38f831290b310cc42c432786060c9a42cc4350e4d215e24a84f50489215621a844490a70274194c7a908420ca2428c329083a1dca427c42110291c8e391826c909b1bf418a484b822e09b2424c3fd058d211e19b8668908b042c05648438b2e1dca2b5c2910ad51cb6396831c9083158c1e84643846a08a432145998452166241fc70303e520f61a08330834f080c379412f834e04ba41dc13f03c504be097817a907308cc34548378146143428d4835898213aa419c28b063520c6015807b016520be20f8446905b076c0ee84748ad7054c1e8856d0ad613bc26a879308420c9a242c4850ea918a6256854c8b3308d411c86430b3218a2415c3f7070520a626a84ec81e70de4079843a904f12f429a47d984ae07643ec87130f511cd60a2873881e71cd42c840e781ce03cc1d7482583360af212ac1d904a9208e3fa83c48747146c28687270746028a410c559103f0a1c09e83c489b308a41168644837b13640de481d860a0c4a40dc40d088d2066081809b01610b9e17382eb0759205e13b8273062520560f9847b03e9204e05183d0902300ac09e816a901f095c223480d8d6e0b1a405c1b502d5041e01781070165202620084050d5e0b1a403c02f02d5201612d82590929200e09d83c0900304d41e0409381a6024a3ffc13302c51ff60ec856e8ff7066c22347f986de0eba3fbc01d003602c23fac13303dd1fce16682cb06311fc617382eb07611fbe3c98248822706e4089826c86c70c141b7839b06c503ae07480eb08911fb613b856e8fd70c1c2b7406b80d6188c31087e988b6187a3f3c75f0a59104620884e50f3d1f7e04e839d0fbd1f9631f81450ae11f162ac87c48fc70c141b7831483a3100421e405180a2012c0e84029805202ca3f0c67d058d0f3600e801b015d072628681c90146078c1e684c109bd094e128825308f90da617f83690a491e9603e837b0f4a12ac37e879a849710dc12587728213045c08486008fbf0c0c3cf83290a7612a23eec6fd06311f6e03e837b06291f6621b87728f6f0dbc1bb851e8b130bf417c879080d701ac2c487b6852711f428682928faf04ec3e2c27f07891ede370868b08ce1b722c4c06b0b121346344821988c61b6a0b9c0490932134425c8173018a08623c8c39b07421c9a3bdc02f022a02ca373c75f0e89162603585888b8700ac0b3406f860e026403745ab860e0c522c4c45f0ae7116c343406b80d619c4111806b0ce21b9c035865704ca1622035c06b0ae615e611186728ae7088c2c2406b8af219cc32c806b044a18fa035c06b0d8d0fb61dc8570849310dc2238219033a0fb40248573052d01ae03582270c1101ae03584290eba15c2035c17f0bd601ac3bd824903b21e4c36c87a90d9a1ad434c85d30822025c3ca86a30b5609242088097086e045c2e1826d09fe165c3e284488b8700cc0ec824903e60544208809b0f261ea40dc849d052a01fc2e1406b80d61dee37284510db901ae03585ab8da6160e23286dc80d713a42ce8249086e1124223870309fe13b425884e709e6034c0ec85eb0d6a174c08b83a1073609b40dc81b10092126426884b900d608641f68173024615c22bcc5ab0b0616142bc873788b6179a2bcc45b0af210a432a85c78eba1d222e2c75d0aed15e622d844d08ba05fc2bc84e709da1c0c27484f3096213fc2ce86df049207640698437088e112417686cf022e0e841cd826d037206c42e580490932134425c806b04320fb40b981230e9101ae062806b013202b22bcc45b089a1b7c12481d90f261ea422d845d086e10440f98791012e026c0a886c30af21b3c08b826d0372057414a86ad0d2a1b2436a847b0f2a01fc34f85c381660a042e0c4af0b7f12f4155457988b613fc28185970a2611241cc86c90daa1e54199869f051e00cc2bc45838b0616aa2dec13303d116ae22d85ab0cdd075e3d481f503ae19a22d5c2250c7516a614e83b90a41169609986fa893b095c0ec849d082116663ae87368b1f1d742a2458384ca160c32b85898426161e3ae87448b07160c339858588b619ba2c1c2270b031824291c45b0c0912760f9847b82a205343d8438382720f021b5c4ad0f6d0a56174849d0529075e04b879483ab1454291847a839307540eb8478819f033c1c1836a838307040e4821a86130e6c1ce847f0612) (ReplayFast.packedGroup 6 0x1b0c34380510bce01c443f86db1092114e22986ce90930de442443bb90ee0eea397c6d50e5e19520f3c08b03cd212642583b50a0105960cf819b02c91eae0408379087616542c884e30a661eaa3bac36d09651dae01f817710ee1dd4441876a8eeb21dc3ba88490db9038e17080e291171c343d74887810217a2397c78f0e5e1f42441c84907451dd60bb803f0ed51dc600587c3038a1dc202bc0570af61b6a144c61f0276195202bc05706a60a22265c2350ca9015e02b834f0995015e02b8357099515ee0bb821d044203ec01f800b10ee070c2bd405780ae1e023b5c12d03250696216877280af002c443877501f6070c0d28057038a05dc0e081ad048e22444418881111a01c4447876b1115223e341888f0d0122461a082888ed71dac28184ad0c3e179c2a0869e911f179c32a8687013a045c07f476b8ed609b2446c00b110e019401f887701ca0e441dd488b8da61944444c2350d051dae08b876b0bb9221e01f888582ee04b40c5403f90ee00fa441c877072610f4424c405109100fe01f83ba8af70644201857a91030514385428990ee132c14483ba90ff06940e08262899705dc39684cb0636036c11044cb82ee0a2c16e812d09950a261448391063521f61a5835b0535115e37186d108ae1b6a43dc25703e521de06687748b5701d42d54875819a038a222c3790631068622481a10889213e08a802f01610ed637e858d076920de37e87aa901b0dfc088839d0a25159e0a983d10ada159c277859d0fdb1e1c3c943fb816213940fc43178a72158418b85a507890e8e20183fb10190c263f6830884eb09d41d1458984ea20da037c07500dd0c26175830887470bac1d1427d84e609f223bc2eb0b1109de00f847683ab09dc4274019803207523c8c2eb0f2120de175883690e30564035406f83ba01ba1b1c43506c50a560108294856311a4158486f8122154a435c08b0ad120261fe8808853f1acc1634027804e0a7a14ec02705392116277849e8227155c1e240c1813a2112053c153022500de0258037014e0302434c50304d920de1ce839b106d219e0128027066d21961b6843c8537009c14d4827904e0c4a430c28b0641217e17e81190765213617e83b084fb09f414186f8908f1d442b8472d8e5a0c7a420c22f0be90946128840f088d16d6088837b0b691d1e3a381e890731d442bb483383d2050c1d240938616024a3e7c5910f47156c1e3474b8da61bb622d86ce8ce31b7422686de8cd3116c3a4466388b61b0a330c66108ce117c36e46618d0e116c345465f8b0a1a34228868688d31194234868684e309c40d5811c8be71ce423387488b83201424a85b7874211222dac84d075d161622a84670dbd0ac634184670d9d0a3615f82ef05e20a341584541822e1472239c23f10710ffe19e838b10650f563598472876b1ecc21d437386e60e6c1d7432f887a0fc41df432b815e19c2157c13708f1073e1ca83ff08790476090811c82db073c0fd816c823b047402b4281883e1ea2107c3410855082e1a0831c83af075c2cc40af90c2219405786110b0a19cc104820310cd075e1018642815f02bc4304113813a0a44089832b084207dc41a83d08227217c2a040af850202bc330820b0b0a19cc2da865f0cc616dc147820f0cce19bc4348675085a119433583d5022e0de4334851305320e8433682af022609b40d88495090614ac19781d709ce13b42c6855108760ecc16782fe865f10840ed882d10f200ac3d187b4855f054c42041d783ae082a107c20f0e95075e3c981d70cd9083e10582af0b0a19cc43580af0cc20d4c0ac80a904ca10ac107843f065e21dc3e742af865e1614339842d076a056410580a904ca16dc057866106a621ac215820f0b6a197c33182990cda0cd40a9809703f219bc273870309d211942c684ff0b3a19ac089844707420e6c42584090816103c39381ad04760df42f9843b01220fc418f82af08350cbe2c28673085a16dc14780af0cc2082c22485a30b4213bc26a832f0cd20a64376866c865f02743d48421065d0ed61cc8159041602a413285b7015e19841a9886b0856083c2c286730dda19b414c866910d219d41ea83b50b820c72376c6ed0e95210642084fe8ddb054c2db828f0b0a19cc216844910be167a2dbc20b01521bb433484130cce21a433a85850ce610b43768669041602bc330834706620e6422485a10aa2211c2db866a908f045c1bc83ae8ddb1bb43a5c8690ce91cc641684948ddb0f542dbc4650cdd0f562c28673085a10fc105809d064619ac3e783298ee6168c2d084ef09aa0ca2057c20b0b0a19cc019866f015e19a404e828108a219d4216887104cf045c3b980b1091a168a057c0af04ce19bc43582650416056405485850ce60f541a08465085619ac228820f022e19d42168413051e16dc2e0c09110e916de019831f063a09e41b6851307320cd404b85c10161144e2248731075d104e1a080a487ab02bc33781b90362082c2c28673082619b4232866b022e190c1ea80330956131c05985a50f19104e1058667064600cc2da83cb04fe1194335811707aa12ac28880b10556026c14a43d58b0a19cc333837904160a842da865f0cc61bf42ac879b0dda1eb403f8075060a1f341fa834587e604d437c40af815e0a06437866e815f19bc1058033054221ac2c286730b6e0a04334829b013a))) (q (q (ReplayFast.packedGroup 6 0x208e3fa803086770cec34440318d621a5c2e786c504fe0f142ab85610e06158c2cb84cf0f260e7c3c681db03ba1e1c207802d0062212219dc33b0c411ffe2ac882286770a8414e824f0d8a09fc19d855710450cee38185970f260cec3c346f182a609b428184c90ffe07ba0f6c511055502fe05f803b112d02fe04780bf03da0094378488991121b4a44cc5c50c6d225e047872c8e9f08cc302467d846219f2237c74f08dd225617785f0912716cc01187288d771aec1788728912318e401c85c8911f06ac32b488d83a218f23fcc39b0ff1185e1ce83030c2e18122a9c1430aa5221611d86cc87a706641e944cb8996193215fc2bf0c9d220e223825108161e42220c441079d21fe113832a90f71db430048778aee1d7411b863690cb07ac04785530bfa1d7411b863290a317fc2a382370eba18d2426c60706ae17f2424c4750742125208dc1a1075e0eb40758061023509a613483ae82fb09b40be83b103720da2421c2310c69203611886328f970dec04287ca821f043c42647e18c6e1f0c33547d78c6e1f0e0118576864f0ebc0be836f0a110ba61ce832685270ba4149479d86f61bf43ce871700ee020c3b8c13508f1094e23e8253036209b2163c385058d1dae1b6872e8ecf008c2a9475387261cbe21e840108e11ca63b386590472189a38bc27f0ab21bf4298879a8dff04141d746c18c86136432c46bb8b6608d42b846b78e3a1b12359c23b0d8d1abe36386ab885a203229bc5370b691aa611985fc8ccb186c30c85ed073a1992353c6590d4b116c32a42a38606166c2d086fd09aa0a8a34ec2310c191a6e11180ae8cfb0b8431f46738046151a332c3030c2d192e1ea843c8c63050c3a246258ea21d1220cc4190879185e04285b48bc715643eb42a9852a0aa21c7c2f10aed0b1e1c783b7058d177e17885468af718f40e886068af30edc1ca445388a2114a27ec08d0e590f761ee83e50539137e11982350462088c2ec85db0bbe136e178856889b3077c26d84d9046a197226dc5790d15132e33f82350d8d12ce33f82230ccd109e11a82330462088c303863d082b0cac203c2f10e890e561c48395053d0f2638b880884c308f4130863c87770bfc1d643318c0e0cac198863c8747219c0064391859a08d411187670ce60e1e02b85708663015c3a242f5853a0cc2179c0230a5901462a180238046014201cc02300710bc6011876a80af008c02b42c780460b1a177c02300a20032171c02300a21ce2170c02300a215c216cc7670d1608f431542cd88e6182411a85f4858b008c30580510a850b0e1c2838f053d0afe11a86cc851b088c195428984461842138c2dd0879098611f822d0c0e09760e8832a845708fc2fa838707220edc3f0421b8e1a078a0e8c02300a21d120e1c3b90e9107061dc8576835708cc3034193876e0a7a0c8c4b90189061e362860707261b820bec3af059a0ec20bdc3e907810506370863d03a21b6a098c39d10a1048643283ae81af0d2c19840d581ae03541d740f186060e742da40df825a0522065c84b09fe1c0c29d885280471acc06f80230bc6081432580f10cfa0484357402381be1acc17882f30852032c01186af05de0bd435980df084e106c0d684510d76116c35b842d08ca1aa4078867d049e04c4425412188b608d435b40f18d66119c35740df8d661abc09080df02821ada06fc0f10472037c31841418d66116c3574131908613fa071c1470319037e3ae84fc817304642414095830e037a029c15303f1013e0ec887a80471acc3578023058a0afc22d84068047014c35782c310120e8c05c83f101c6056404a864b08ce19f4098869b07be1ca423285e30d52045c01186a5051a0de41a386a7073a1212011c04f06a6008c3a9413181c6119c33e842d05e20bcc09886a5107a1a9c14884650d520e741278566826304c423286a882630de4094c4b30f590486233867c81c7114435d40538d5e0b0c30b805310120e8c35980e3034e192a071c6b3012b119c04a40b98d560ee427e4095846a19f2029c0530c2d01560e9824f03e5014e3188053058a0afc20340538d5e02e4029866500aa089433e40558cca08ac325809509f9014e231821d00aa014c22782628173015416280b9026205ea05cc0e3017104760ee809903ed03c611a864a81c705dc27e40cb86621a9a05cc055058a04c40be409583f61d42033c3890e2d0196101875080a30ee401c403f81e202b201cc3bb05821dac02b800b02ee00fc02881c104c21f0c0c8818b05c60fc420182d90266051420a80b9048e0974090806701ca01c404a803900ca19543d784db09be1c0c37f87d107921b0413f869c817305dc01f800b0382062c0a281290776064416c82e300ae09c40d5821b023a019c07280b90129019631286190c1e10b41e081d30aae15842ad856f09c6164421d830d0eb101461dd800b02ee00fc3c0888500ca01440a087710326032c0714051807e05dc3b583bb00a2184c30f84030326051411a860e80a3070c028878083870eec3b58177007e06440c58403028a132c343405182b20eec0058177007e06b403280510386064c1f882e10806039436a808b05121eea0e1c1ad048e04cc0a2857b0e5d01460058065035a091c1dd876b00ae05dc01f8051032604cc0a280950e5e037c06581c280a301940d6824702b20fc4170840301ca) (ReplayFast.packedGroup 6 0x152c20e8433086a165c39986fd08960c4c14282bc80f30e7438d40698466195a009c6070c42027c03c86c5049e1ac434b86cb0dc20e74181842d06f2069428985a30b361684082811904d613bc26786fd0b1a13543da831308761ba40348013077a09dc0b140798d8a027c03c86cb02fa168c27785a109aa09342cf84c10b361564267808b0b9e1a5c35881ef0266068c36b833b0291068e1278793073e103c3c7881f03721cc20bec08b04960cac0f781d101bd05961ea8470813f027c31040e7823206dc136409f813e039a0a0c88d0655039e37080e1847218f4114825c813f1b1403c808b006202a404f839901ce0f2c070811b874e1a82070c32303de04cc373863d04fe0e8412781b301c21404263851104da058c08c83ab02a20aa2073c3a107360e6436285cf0d2e093c36b8153104602d427384eb09d2156424384c10b3a11041e783d104a2102c3fa83c1078a058c16981b904e902d60a983230f26014c0ee8097007a0ccc251828f105a0f44382881e813f1b142e786970d620c8c04580e70dae027c35082990eb607ac05a874d07b21b6a04fc27f013e1ffc273409f84fe027c3ff859a813f09fc36b824f0b9e1ac422487870896107421981f302a20cec18b863d0a0e06cc1368297013e15d2073c43903be093c0a987330ace155c42480a30a16143c27a881f105a1e4c27584e9098216741e78449081e10dc04f86f103660912050c2290ece199a041c5970e060a6419c809701cd01e631080790cae020c11a86e106761b2c1ce824f0dae15ac050407980f21d8a087c2e109b101e603c860f021b088c252861081071d8432b40798d621a5c2e786c50cae1e14118863d00f20a84041833b0dad020e12781530fa2139c27584ed0e0613a437e85590982154427f859d10060f141e883cf01060fa4142858880f31b14127807881cf07d437587868173017c1d940838892112c20e8433086a103c0be81050f8900c604183570da2020c1ab868901060d5c310803101060c2c1a18357109a093c05c88850d561b8205cc08306ae0d0c1aa803106162134350824f0d960e742b586d7087208dc1638140810700c404186830c0202e41198651040a21da05dc75d001902e604186d0810b06e4086826c810700c404186130cfe17d4344834b06b61a0433c80850c8a02ec102839d06f616e433b867b054602e43b9844b0a5e14e4299853b099e15341748789075a043c0f480e705f20a94099816510b102ee123825701761972078c24103d21cd431540bb840a07a410e812b0e71021633f86130f96021444540b986060dec3e583150c8a01c405bc20503d5020e01880830c3217b4310834b0cca186c307839d0606081429b40838062020c1a5835b017202ec12780b70d5e1af205bc11106f608ec34c86cd0d460e74181871b0ad6144c2a485550a9610cc21a85970a0e1bf4225826d016e0c4a05dc84d0c1217fc2fc824f077102e61a585230cc608cc352820503d601c40788850816f09ec412409f820a02e2041c031049e1ac434b86c50c0e0dec08880b70d960e74181871b0a2615242aa841f0e0614ec28385b5049a09b404181b9013d02de0188607111e0d2435081110d8a0dec2e786970d62093c05b84ff0a0214142ac855106e61c6c1d9885f07420be43ce87ad08fa146c1f483eb036205440d140b7822209b40d9863d0dce02ec2c3403180620d5c3448031016e0d5c37082390c7a08a4195835703a102de01880b70f4e00c41ab83930cae08c405ec72f0c7902de1c9808d06aa02f421e80e505ca2182018c031016e1db43288683044608c43f0403180620d6c1a5811b0c26185430c861b049e0ee415fc7e90c45046e018835b069602dc06980a9057e19ec2dc867f0d0219e4181839d05e61a2c21683790546046c25f854a85e700c405b8573057f21f41ad834b05e61db415f84cb049e0d7432483b90cb10d761ce824f046a1a8c39e86d906ba0f5c36e42f390fa0d6c1a5876d0cc610e410886a705e6116c34f42f3849e0e742b5845b0daa10941ae428985e61832018c0b70eda00c4309860f0512183c30984a585e61a72018c0310d11128617182d88063093c05b876d0d1200c432b823504621b8431e833b8af21cba03cc3230cae08c431e86a101521e1413f85e309ce152c2bf857d029a16bc2e786970f5e01e404380090e5e12941b680e7007903de07b8262811309fc37e87170f360c4c09a813d060e00242508088806300c4150833b01431b141ce83030d621a5c2e786570dae1f4439984e9026213fc29785490b3a02843b9844b086610d4207817d0f8b046424188590f6e0eb4165831280631e1436b80310d4102de21486d1085202da39ec2910fa220a417443b9873a0de415181a486bb178c273859b0afa1f4c225421188b61b2205bc0b70d11064e39a81ee829305240f7409f83e607d404f827681c304e43e240b7816e084405e80bb01c21b9c31e40e18472089437086db065615e407081cf019a064a016c02d02ba20b40f9414987720522090c27f0c5d02de36b8689016e1884108832306ba093c1ce80bb0e7a0c0c39984c50a5e15242ab858b02421b84216837908760ebc189826b077a1e3a090c1ef02661e3c1e0826b07e20482399c7030b2e1fb205bc6d7016e0cee39986a0816f084405b80bb05420cec1ae4849849e)) (q (ReplayFast.packedGroup 6 0x940424037804a009c009803b006e08ec01d8013004a009c10680d700aa00dc2cc81a702350156009805501af17c4032854480ab027c394403b846608d4012802703be182411186bb015d00de32c803180ca15c2013c0250026009c3458055006d009e01d86e1006208d40134055847e047a01dc23301a61cfc312888e806f074408f40278e7e181c013865680631b8411c863c804f051c0f34025804a198c01b4025804a15cc01b4025849e00dc009820d004a0194290876f0a8a05241cc839d01ae151a012c037004a08cc3524025802600dc090845b0caa00dc22d80250062009c34d40318c2e17fa013c013006e083422d8863004e015401d83e505660ad416b803106010156118829b087201541084025806e1a6c009803708b6181422d8025046218ea012c20d08560f7419b802508720bc400641218d4a1a6c13a82310a4621f41ad843900ab0154178866880ab093c181862f02420a5c381805505210a5e297855706260db41974291873a14ec2cb82e908960a44204885b0c7109d61a585ff108610e42ef425d8efe0f1a103c26d040e0eca115c3a10dfd00b613683b3033600b2043c087050e06943868318840f06640164119823209b403183b2834b021c41d411f840e04363a38644806f00dc3a0801281ab08dc30340898a8a08dc1d240378d12022401b40b7880e181a044c4390466181c111841480af0bb4175844a806f18f411886888063047c01b401380261a0c01880571112194410285c50ef100f621c803d0d05015e01880130d06015c32882051132081411b887a80af10e401ec2310c6e088c119866b071e1802018c6d1002700c4009803d01aa0434345805708de0814322808904560c7202bc03d021a1a2c00980d50c2600c4342815300ae19140478205063a0c7c16d80b70d0209d40d2825d0e1e19e213ac24704ae197404f8367072d02de102808f04ea02da12ec59f0982164a02bc03d0c261a140a9810d0d16004c01881d300ae1a0414b808904b9015e044831f04f204ec1e2855700ae0b3214bc1a50e261f4212ec31f04f204ec1e285570e06158c12e81f7064a1e5a12ec5630ade110c1cf410d807a15cc06ac03d0d11015e34580d504ae197402b82d881ab074c126405780ae1ce205bc20b063e11bc38782db053a0e5c1b2883c807b097401e801301aa043414b80b70cb10a5e11d80b70be1043601e825d01aa004c14b8239021a0a8e11480ae821b027c0868626852f027c32c4275840a1c3c27e40d584ba0b34009825d046a0352068c21d01a2088212ec03d0026097405bc08f016d097601e825d0d4909ae38187330f8e014a12ec031002600f412f845b0e9d094614b82bd0aea0bec241403d807a06aa126c7030b2e07d43e387be83571b84070c23b01c2181a086c0570b6500f63108013006200f412f8657011e0c74161810d02230edc36b410d8c0e0444047824f021a18f404786e6821b06cc37840f1846218f43a981aa807b004c01e839081ab08c40ef863f070e1b02044c08d059900f611980130062097c3034013807a004c086868b01121914102809f01e217d2044c03d021a1a2c11f85f50112095c250865c811300f433f80130062043434583790d0e0224340839d060606941dc859b0b4219e437e84d50aa20f7c1264089807a19fc086868b0c2616e433b8013006202a41258645040a1c3c2378679053a1bac1bc87bf0b36168437e80890aa203543cd424b8d1608fc0e8c0850be906de3ae8738829704c42bf410d802610e4330803d802600f408682330c1e0814395800b0a5905261bd81110a26107429b410d802600f42f6810d013e183a086c03d021a17b202ac14b00a9043601e810c8253144c1d7841d0e3d00f60098031007a04a43598233047619641358205079605241cc839d04a21b320a4c24f0e66152438d41298466116c32a8237040a04162e3863a81a303ec068403d807a004c08285f1040a148c30482390b1e17ba082c2350b0100f60098105007a1b1c11a81d0807b04140098149073a092c0db803104960974135809f073202a42d886470ca600f41d38648807b0de4216824f0112139c2a5885f02520e741d0839b05d60fcc1fa87910a3e054425381f303f2077401e425d873209d4114825c84eb0f2c32c820504a31c3c17a424b846a08c4125863e849b0eb418982e905ee1f220a4c105049a004c018825104d608e4114814884d7196436c820508dd0946127815304a20976057809f1125094621b804f0e2611220a4c0af013e0522126c235046218fc009824b84460b8405741d1813e19320dbc09f0c9d068e22d86d482fb18ec0118748820b004c08280af044605f2082c013020a05f604f86a48293189c08dc0230b65041600980b5004619a205ac23108b618ea04fc08b016d004e0098688810b128426c401380261882041c199033620bc0f9402d80c606ea009c0130222093c34b86c5005a0e7403c809f0e4500b60098031015200b2034c1450ed100b636586c506f6093c03485cf0d2e00b427f85010a0a1c0c37e85510e360e641d080b50dae020c35087170b4a1e6a016c6cb0d8a093c08885cf0d2e1ac4042826d0362027c1cc83a104a6125408286d7052a046c3ce827f09ce144401682aa820b14340a980b509ce13ac3ce84c11025027e0d8837b049e044438d85130a92) (ReplayFast.packedGroup 6 0x10c2d18507091a09b411281ad065610f420b83f907aa0334318822103de04bc038802902dd010e01a836d0e5e010c06d863c808710dc0e7843d06560f54066821f044206a413180f70096010c05a40db88920e64112832b00cf019c32540358296045c2e780bd02aa00d42d1859b0b42141c37e855104da04643f8822b075e0ecc0d680db0d4203c431e81af091614940c682fe81b71a5c1cc820d040e18f201ac14b022e02f40aa811101b615542a58507091a1bf413681ad0d420f8c078863d01ce08940c18185035e0cac0e7803502520e6403383d5034a111c204841b05ee0a1424941a5883a0a1418940358d2e015c08b85cf006a144c1cc879107ce019c14f40358d2e056420e8433086a216418a851b00fe123c01a881881e30f8c0a3840101e206540f780dd0831036e08b87f904560ecc06d85010a061bf425681a5031b06343f941a58d2e015c08b85cf038a017c059818d80e20782078c147038e10040c681a5072a10f206dc11707660bdc1d7839904561fe402b85cf04da04640d686970d4207141f182c901e20894195806707aa0a7c21e81a50442036c0f0c63103dd03c613681ad07660bdc31e8147080206340d280f08223052c08b85cf017a05540f085550a96153c28386fd04da083431e8183030a039c112832b0faa144c08882f904f60b520f0c14b022e173c05e815902aa00dc1d783b310be0be40f085010dfa083431e81ed02231a5c1cc8067039e0a7c3ea8883022108360a386fb0f35078608b83af0d2e0ecc17c839900ae034c21c826d03c2081e11281af065611dc03383e7039e0a7a05ec0bd0c41053e0a787fb03750786115802d029e111a05ec14b022e02f42a485550a96165c28386fd0ab209b40d981b1037218f43b5814b022e173c01b81e1050a14c418c4129850a04a20f0c63d08021a5c02b80d30872053c2898791087a0f9c1ca414f886e10cc21a824509f6147a05ec14b022e055405e84ff0a02140c28385970ab212b40a781e106da0ddc0f9877b062209720f9c69703ce0e6421e872f07aa18f403381ed844a0caa0f3c7f10762112417f8433064e149a0f0c14b02aa02f428384ff0b2e140c256814f0d2e045c3fc87f10b9e08ac1d981e1037207440e241e1829602f42818117076608ac0aa850709fe165c25684c9029e1a5c3fc87f10b9e074440381c483a30b2c16787a2838b0bfc29385250a12122c219881a829f045c01282a1006615041b080b1012e053c1d7830d06220c5a0a7c399073a0cd436540bd8296045c01b826d0366053c1b680bc829f045c13681b9036206cc3fc87f10b9e034c21c822b075e0ecc23e8499091612541ce850d09f214941228437038a0bfc05182b705720b2c167814f04a2111c3d1859c829f0f0c2ab855f0ac6122418c814f10f1071608b826d037200cc0e285a3091a13bc059807f0d2e12720e2c697086e0be401985cf037206c41ce8883052a09fc38b81ec834b0fe41f74155806e1a9401b8656829700942f3845b004a17a2092c20303d500de01b81250495052604083790242152c08a80b909b904ee24187910a560eea00bc02b002d049621c80370cc200dc344411f86320ecc059805f0fe60a9c17f8035092214aa023c23b0c0100de0238036821b103428d40d7805602ca023c0470d52011c06b84b281ff02740a540d781ae011c3b340d7901a011e2138047046218dc1198223015e1f0c30040b5871221d204fc37b0a45011e12784270466148c213809f022e020422d86950d5a011c2d1850709c61234277826d0f3e02cc02d81d303e6035c3ac4047822e020408680470a0212ac08f4047821a011c08b8223015e02d422d86ad0d2a172c04086fd024a1f8c0f0813b026e04fc07f809908f2120423a84c302aa13fc087814882ab011c08b805b016612a4256810f0a9a1edc08c410d822e116c35685cb04620204086850109ce12ac136879f0166074c04d81f3033205740dd410d822e088c05780b508b61ab434a85cb01021bf409287e303c204dc09f80ff01321ec423c8481021a052628d87b7050a0c62092c4d70242078c1b68787087a0e641e4409f884e0094111809f015d048626b8836813f08cc2ec8231013d047e02d80b2821f10cc381859703e6111c2058154821b10cc127840d088e168c28384ef0f7a09b2078c3950e5d027e04f85da81af069409281990f6102fe11582e7040d027e21c84da80a310d41cd8448807b10d41cd82690891009e0288640804b009434680270dca08a433a82390c8208ec1624027804a1a34013865b007a081404f860b0a861d7411b8640807b00943714027804a1a34119860b08721a3411882230c8219d41788542804b0094013868300261b4c11d8601046a1944100808b0e861de201dc0650aed009e0128013004e19441008838804f00f4012c025004e004c344873b00761a1a02ac3fd02f21e0c0c681c50081009e012801300aa009a01dc3e10e41009e013803b0cb2021611d85f11126190a01dc027006f08d4166810f05b1009e0128013004e00dc1ab820d08b602fc32a40378076034c00980250616009c01b86568077004c0128027007617c402ac08f0eed00ee0098025007602343bb403b804e195a01bc20110c9009e012802708b60d5c119825f0c09009e07880258026009c1068037021a009423980370bea)))) (q (q (ReplayFast.packedGroup 6 0x8ec2ec82390b3207ac04a85da819300942f5823b0bb217ac11c82290bb602bc0118568818b1b0432c82390c4e08ec061c11b0be102e6003846c812b008c435405f86f210b424a84b5005215242a586fd0b1a16ac21d80c307ea0fcc1b187268053120c2958379085a1fe41d980290e4e0bfc1f9827f0f9e10ea014c3f503a21f02003c0070dda004636880078052052c0aa8007049e0042022c045003d00460088071012a1fa403c802b822e006c3ef81b304da13fc2818505003e1c0c2cb84ad0aa20ddc02b80b3015a1474015809708b61a54364869f102a079c1a3805e803f14142a88117017a007a008c11703d6080c00887df00361fa40d9807904da13fc28185050e06165c256855100ae02cc056851d0056025c04d801f06ee116c21486950d921a7c40a81e700bf1d6c20f88830da900460f58203022e01fc00d87e9036609b427f85010a06141428387030b2e156425684c90aa21fe4008804b06ee116c34a805b00bb00bc05a884e80b7015c40a8043083e1702008c117036609b428285510ff2140c26484ad0a02156427f85970a0e006c008802f109e05841d9885f012e02740a982fb00b602d2008c0bf022e006c03f81b304da13fc28085030e06165c37e84c900ae012c24a88170085001e12780290296055401b8025000e004402e805f00e201e43f4809580ca19a203cc1170ef606e4256886880bf085421c812500d5004601b814b02aa00a4003836f06ee0dec08b84390022017421b805f02b2019428a81d90822006c04d809900f213fc38181cd0b2e013c02b84470892067c44184990322092203cc117003609b403c85a30b4213bc2a8804f0fe206640dd407980ae053a02fc21508720094035405d815e116c0be809e80b71a4c34887950d1d004601b814b02aa00a40038071024a0c3403f80110fd2016c22d86ac80b7076421b8079108a1272008c36d015e116c21e801103dd007614485ec8023027c31d81890dee2022003c117003a02bc21b85130736001c008804500b6033408c40458a0614142568551017202ca008c117008a01c409287e9005e06e413684ff0a02140c28285070b2e156425684c90aa202c41d982fb00f202d2003c11700360074057811700ba09b421b851307420bac003805f0a9215542a587030b2e123437e844701660c640cd801104e612740dd405f803a02bc08b805d04da10dc28983a105d6017c0ac809480bf045c1d9801d000e02bc02e826d086e144c1d082eb00be02560dd819b0332111c389804e80bf045c02e84370a260e84175811704da06c424c84b9044e0e6c0ec84110132031402f802b016612a438181cd0b2e1fba003c0af022e089c21b851307420e6c175807100fe01d409280950a921c0c0e68597000e111a04ac117076601d403f80af00ba10dc289805f8fd201e408b826d044e0e841cd82eb0362094c24c84950972031402f407988b61a5202fc50d03b20e741d082eb086e01e413b84e709d613a427984c10b3a092444182f91025017621b851307420e6c17584ff0a06141438181cd0b2e12b42a884470fee007c038807d00fe01d40928007886e0764027819f092a01e400382bb02e5007608b805f003a02f4064809500c601741b540cd8c5202ca064c45b0b9502f61d0822b0a26152c37e87b2812b017c00e8215012a01940d383a4812b045c05e85490aaa152c3818597091a1bf405983190f6609cc04a40bd822e1fc41d987e9087206c424c849509f2091405e82b7002f1fcc16582d10a5e14e400b8703008502f6241852b0f4a0bfa04ac011088e066c04a401f87661fe427f85010a06165c37e84ad0069007608b807103d6080c05f801b017a06e43f4401b803a006c00f83fa817f045c1d0822b0136144c2a4841f0de902f603881eb0406085405f85490b2e015c05e87e8817f01c40f58203042a045c3f880bd0fce183205ec07d087201b60d8885680bf045c13684ff0a02140c28285070e06165c37e8559095a13242a887f70ff208ac1d9806d05f6017c05980b100e207ac40b82030fd202d603a807f00ae05840a681f108f2146c2198447093e0fa418783c680db0ecc3fc87f700ae00d4038807f00da07ac0f78817043a080c095852d0086012c24a409580ae025201ac7f700ae02cc18c87f304e600d2036c05700e201f403f81eb03de080c40b806d012b125403cc0430fd101b6038819704c603dc07d82210096183404a85ec809705440b080ab03f1010e4168814805b087c21e80cd02c900a612780290c0e08dc014860706f6052c03e85cf0d62045c01685a30b361684283848d0dfa154413680b3063208ac1d9811900221fcc15382ff023e14940d8848a805b00a4303837b029601f42e786970d62045c01685010a06141437e84ad0aa20c6405987f904560ecc02f87f3006900b6014860706f6052c03e811704da00b42aa854b091a1bf42ac80b30632016c3d98513050a0e6c22385cf0d2e220c0bd8824805b181c113811704da0dec03e85cf0d621fe438d807904560ecc08c83990d9600b417c82d10fe61a8429785390ac6123425d80ad01b2025c03680c90efa12dc25c86d70a1a1264051819b07a500b608b837b0766046411587f90b9e1a5c35881c50f4a00b405f8447083e1f5441f852e806b0a9c0e2402988e202f40a5811702aa00d41b6872f0c7a) (q (ReplayFast.packedGroup 6 0x4e00b80130cae0a3401a80170026195c21c8231046602dc31e403580261d8c00bc0950026005c049803504ca10fc012808f04661174304808d071902560098017046a00d621f8265004a00d422e86588127005c049801104ca10fc0128235013d024e00980930c99023e1ac8024802f004c00b404b87ba029200bc4df0bb9004e0498017009617a410086c504ca004c21f8265004a023c04a8239045208ec198404b840a1794102804b040a08e411d85db0bb222042b440958e4a1b8200bc017012a024c35b4017812a1c740498095087e09940128017013f1174363401783be08e411d876d002d02562f480950095004e21f83510025024e0088045808a1b840088001010b118436d407987ea0efa035c5970e0603bc076878703e9019e416849680bf0b9c09d405585820152010c0210525017616f828a80b705e40684057847615ea027c67d0c11011e00d866c808b0044070403d8f7207ba01dc38107ea10ea01cc659047608e42f886270236075a015c0650e910046000845d002100a60618728803f13bc04b80528037224430140118022119400040118386004200bc5f10bde08142c7401180221b7200ac03302d1004611d8605047218ec15180390e91001e33985fe80030004368843f04ca0c2c01b80010ca2001c01d861c800f099421f80010616001c00a82390da604e4008401584ca10fc0128001000e056418580370ca218dc10985c4800f001c09c80010e9600042bb8001008e18dc01182a2800f000421f82650616001c36982a304ca10fc000830b000e1b4c11c843f04ca0c2c00080070da61f5c023400f8c0200163e18778800310fc132830b006e000432b8001087e09941858037002e1a9a000c0050fea0002002c01f00e210fc1328001002e093c002801500361b8408b85cf02661a5c35886210c0e1d1409180290c7a00ac27f8503007a165c256836d06de0ddc05680b30132003c23a84790986146c2198449088e0e6420686db021e019c0ec832a807b045c022402b822e0604136402988e210040e3872f01ba065200fc265087e0094049401b887e09941858017004a21c4000824f000a0054132843f0266005c37081ef00e2006c1bb837b06da01e408b8471003e13fc28185050b2e12b42a8851d03e6181a00fc07100360dec42581810af5006e03c81170b9e00a405e80b3095212ac25685970dfa153402b803d06320ecc13987f304fe071200ac265087e00942f48005800a080c00a8017057d005600a801704ca10fc012830b10e1005600f805f049e005c000813303de01c403c801508b6027c334802b05e218ea00ac117003600a400a80b304e61f74255401f80be093c00b80010266174c34c86b5003e02bc37d811700d61fe403c801506ee0174425815f02b602cc272804e803f005c02f824f022e1a642e9806b0ff21ad4000813303de01c403c801506f60ddc304805d05c2212c0c0863e802b01e408b8029003e02cc42584a909561c0c2cb86fd00b6005418c405f84ca10fc012801700971cdc2f5401784ca10fc1858037002e00d621c8084802f0004002803501c2045c1bc81330406093c11d8239045202bc0f78071003a00a400b80b2806b10fc13280250bd210e4132843f019100a603c815f003e212a00bc4ab0dfa13c41da40058b7a000621f8265061600dc00380b9018a00040028203049e005a002c43f04ca0c2c0038001000a188c01b88470189001621f82650616001c00080b9006e031400280af0baa089405d863e800b10fc132830b000e00dc0628001004a17ac12781170d6a1a642e9800506f60dbc1bb860903d601c42b8807905e218fc0d9805d1095001621f8265061600dc00380c5000200942f5824f022e00142aa850704da06cc3f281e8800b10fc132830b006e001c05c80c5000200942f58117075e0e7436680050d4607ac38b80710956147200cc23904761664001801c8003093c0004005868e1c3a000c43f04ca0c2c066823b06f210b421f8265061600dc00380c5022e08e4289822905d60e84195804b03d607a403880d90006007403c8001003e1554425848d03620f3402f40038de620ca000c379022e0ecc11c842d03d60364038851307360e841758079006a212c0d880290002000c00285ad028a006206cc62d028a1452025c43f04ca0c2c01b800701720314114832b047208ec101801d022e006c1bc804b0a9601ac37e8816816b08a41958239047605f4302404b84520cac11c823b009618b42fb80230a29012e1bc8117003610b428983a105d6012c0dc81b10051005e00380cd0d32174c311806b002d01b6388878680d7045c2a485550e06165c283848d1096035c02d4017800e188c0668025002e01aa02ec4ff0a0602d425680d680b706e40d8805a802f045c00380370d6a174c34c805d00fa0dec05e80790766012c0d8848b092a14943d2801705fd017610a81170ff21ad42e986990c1201b41bb82e10d6a174c34c81170c7e06cc13684ff0a02140c28385970ab212b426480d7016a017403c40d780fe035a05ac5970e06205402d841f03ba076c2238479021901b605f804b036606e4036404b817e045c1d987f904da13fc28085030a0e1c0c2cb8559095a132401a807f0096016c017884f05f602d201ac503095a140437e84ff0b2e045c03c8034819b001c06480b8812b) (ReplayFast.packedGroup 6 0x942f080270cbe0ac433080390c8a00a432e87d903b2095c3408413005a184c01f8091108100fe14783410e5a0a6400c868480531ce42288025028a07a421485e10b7600a43c080fd01f2091c19a80070d0100e6013868708b6136417182cc804f197c33082b10c5600e412085f5007e18ac216804b01221e9c21483f7004e1dd418e404b8c2618ac216867f008b0de41fb843b0b22156c1c1404386f210b41ce8303000e12143aa825b04b2045429e84950dfa1ed403f8066807f019439c40278c560c2c01383830c2500e6343845b05b2191201ac4f5048500c621783f3087500b61a082030096083a014c7190441009e10181e90f4e154a00fc13f055d006e000801b0dc6000400d801f0cea08a4013401f803e000400d86e2803f006c000801f0c1608ec013c6e508b61b7a00fc00100361b8c00f845b0002006c36f401f803600043728239004d006e00d844d0036007622786da8037007400d86dc803b02d400dc451035500663c988350f2d005e3a88748802703a401f4011833e111a002c005078a0d141df400586ea2072000c0050022005c1858439002602a421f826500020b0c1c58187003218f41fe84710466195c113832b0b0e05e410981c701c5006600b8005002200041858439046e061a000c005002210fc13280190e5e18f404a80050002005c009824f00321b4400386cb067e099421f80110e5e18f43b280d48033001400c84270cad006600880170002001421e834d002602a421f82650eca181c11b82270c7a0cac1fe84050b0e0a7c3a28213019e05140bb878104c601340df8756802f001402286c48023001437080e1000b00040088005068e005c22d88670dde1954111823106561d3c177863a802f00040028011068e219c3778265002e08d4119860909b20bbc394401780020014008834710ce1bbc32c823b0be208e431382ef03ad0046008845b08ba004c12786ed0d92001e04e80068023004411a802880230014000801106a61bbc01c40118022004c35e824f013a024c22e8097000f0e740364005800a116c30f8013000a00640008353000e116c054841305320a3c12780170da9003e09685c8800f001c0028013003a116c127801b0d920e7404e800e8037004c003801d0382006a00ec61d0c360e74044401b800a116c00980070d9e093c36486d5013a04c40294019809e0012003c45d000b004c00286230002001c1a380a9049e00443638413051e0a6400b86d8800b001c00d8005003208d4321823b016500661328011013d00160038005045208e411d832b003a000400980a908260a64147834700320244385831f026609e4127889104d6044a00cc603049e005e2b38797073215b400f8334800f004c00b80070da6188c366809d073a093c007c13103f207d4016841f0069001e009842d045208e411d832b000e093c04e8019001d00b60ae80ca8037119405a401788ca02d436e40058022023a000c00500020c2c00b801b0cae023421c843f04ca029c016863d01421cba016c017012a006e00b801b000200b419580430c7a051c1138030808707b4016c001003602140028017087e099401680d3046e18f40a3872f00aa0b0a016c0430c0d006e000830b002e1a840098621006602143688117000a10e421f8265003618f401681870e5d00b6132843f0026001400b808500021b4408b86210d4200cc185801b0c7a21fc397838505860e4c02d401b8872099400d8225046e091c1958607030e00b2000c017010a000436240a7867a0e2c18d827107fd02861198186812b08c432b408d802e1b2c04286d1073a004c044c24f013a01b609887a900da214a042c005002e0212021c6310e15006e0d981390e01005e00980a90086006c00b824f000a004c050845b0119005e00b80430406069c03287a70111010e04a800504ca10fc0214095802e080c0d3806503d60044319886f046e17f200bc01708b6001200bc013002e02a404a801b8682219c00d40a188ba001200bc24f000a005c009409f887e00dc326409780221afa04ac0110d850236364865501fe1b3a00bc45b0d3e1174367861f0d9200cc04e801680870044021404f8022198a021c64d08ba00da018c70b0c0d001600281aa80330e741944005800a0064014c2230466013c195401b8b52104a00cc235000b004c05480930032001420983ed053900660028659003200c43114019800a1a8c00986cd0066093c04e85830da6005e01a813105010016114832b000a08ec014823b04720064101801c800b08a4195823b0472024c00980050682219c05780a908260a741a0843f04ca006c237809f0152104c147834110ce17e408486010b4e17dc2f785fb006602540d6804306da082c18d800d03ca05dc00b4043806602540dc81b1049e10b405f8513092a0e6419a8097016212a42578703097a02340214095849e212c27f8503049a12b426480b103e205a200dc34108ca0252002c23b005208ec11c842d0036001c0508005073a093c04e80350262032c0ae81f8814317e430080330069001e0038634803708ec11c834f016e0284053801b10e61e2a05bc8730bfd02ce39485f10682008c1d140af912a1ca2050c8730bf1027e048872c812b1954439860481270044363808f847218cc11d80a10bf9023614182aa806b093c04e8266802f017414582dd031d))) (q (q (ReplayFast.packedGroup 6 0x14cc08f844708ea03ea037c379010e078c04081c909c20fcc05884890fc5019602e8021003a03f4084801680bb020c000803b01ca005a010c05d0042040a02ec0210129013e21b87fc808b02f406684b9018e01ba010c0f700e203fc120808301fe10b41fb8025011602740608057000200ec07b8105027201143628091009e043421d81eb06da00842ab80aa804300943628091010604e4216853b0b2e20ac2b084cf00d603ac02e8323073a025c0d0809b0041017601286c501221b2c032832100ba09bc03d404f8272020c21683f710561c1c3dd85570ac2156c207840b036a01ac2c880b70876013c1be80b8808b041404180ff085a0112086c5910ab620aa082c0f701060004082803a80c7018c3a24105804a037207fc083000200ec072c46301a5022e04180010076022c07286da811703fc0698241011503fe041800108c600ea045c0f701060004045803a81ef03f411e80f68037006c36240f781060004069866101c3020c00084d0814b03f405387588107029404185850db5010602080fe81a703dc37040c581220382061c085003a17a2055c85d0785022e0fe808b03d5023601a8049018a02ac0464049818a00dc0b440358ef61ed40548035018500de01b80488083034c020408b81160432041c459022101860368060806f0964041401d810a007200dc0370035039622a81128183173c01285ca813b17a401285e680af1a5c0128694807b04cc0af803c803b015c08281fd023600740884057820a07f404e832b0dc2015c344409d8dc204140fe82290d11024e062816280f70394086400786fe0e7404e80c1000e1c2403d807304b615242aa8703091a024a005c10d00160caa084c23d047e08b4084810c812b009404a84570237000434441198c42045e01280168123024408641138222044c076802b800200940154113804a01c207bc0250db901e62ac86fd06f203dc189813d00f1044637180250dbd04360868606821f13ec05c410d804a1812084c025028100d601a80be804b042423380248213042411c8085046a03b2084c4510002116c3724017802e187a03bc30700ee0c52042c08503fe029207dc115017d030608587150c520302070c0fb0019006e00d867e816b02d40704085810a0382082c58701c103ee3af80e081bf05dc070408f88060382038c6db011e03ec36d81ff03d201c400b817f01bd023e36d8455011d040e36d84530db600e407d40f786f21bf42ac8531088903ae017880a8127213c075408d81ee07e2044c0750a7d01a603480e0802f1b6c00b80930d0e022411a808c8113005c34380010ce100ae0118660802f0994049802b0656005c32a80890cc100ae132802b0caa08b43304101845e0caa07fc18b01c1012602481bc81fb03b432b4065867e0192005c00b01c103ee36f8001004902d6034874480c3068403080b481db03b432a40f186f203c207cc379087503de12d80bf018a21b2075c0c503f203ac0fb40f184fe1bf42ac882101e103d6019827f104e0ab428886fd0ab2208403c40f180f20c4a077c1cb01c103b623384510c8a000432d40eb905a02fa068c3790dfa15642c685ab009e0342074c39b10a9028618280cc81370a84050406b8206096c04d806b074203d2073c03108760fd405c400383f6000a03cc30700f20012029c1db00a5038e0ee87ea81c318ec31e845108ce1904000862a81bb18840fd862481b7025436d40a181420c72030c3af00c20eb206cc259088d035623c813503b6053409340d1806220041df881f050a0332040c37901021eac20f821b0f65027e09e85c2808f027c0234043813e010a067c09f06d1001604f8004819b027c37c40cb813e09f2064c09f0b81031604f82768187027c0ea40bf813e201205ec09f08fd02ee04f85088173027c28f40b7813e120a05ac09f0929012604f80488167027c23d40b1813e146a057c09f08f902a604f849c814f221c36240a5803600ea04fc09f0d6102861d4835e812b11ac04a409f8d5a114435c800108ce19ea04bc09d0659019e17c837d0765004e00985b680c7050c033806302d90256368801b0561019603280a481270824047c01b0d0d023600b865480471d2411680230cdd02263a48023847e08f430280230c750046008857c8017002c1774085801602ea007c00b001d01c60ff810480db0e8407583ae801b002c006400f8a2e003a033c157001d019614c800e80c70f6c007400b8b9a174400580630bae00042f9406388a21742029c47900a5016e019878c80ab04541d9405389ee090a007c00f03461b5a023c01f0a35003e36c800f008e194a007c00f00361a12007c00f03fe1b5a027c43106e210ea026c09b020202b2025c37b0ab9003e00781e8808f08f411f822d008d00fe08a802f0766018c0b5403b804a1a2201cc265056100de23386c2805b1b84014c2610cad009e21b880e804b11a43438451004e00a432f80370c8a064c32f84690d0e114401480370c8a009c0128429036d009603886770cf616e433082b10cbe11a43438451004a1784014867f00861a0401b864506f210b422d80a5051e00b437782990c261a1401c825b04b20de43cb856d0aca123437e858d0ef61f8c01d80310e4d00e6135852f0f6a108400c402d851e00942f08679053a11bc101879b04fe184c29a80330b7d00a6234868708a2) (ReplayFast.packedGroup 5 0x152c083804d015a035c0258037013202cc17f81630ee214a2002c0170bd2173c34b86db0212000c041801306f20004010801d000a007c078803301ea0bf427384ab098e0062013c013010610b41fa828501e5006640c8089006e204402440058006004c04180010042007400f80050a9215542a58703091a006200fc0030026020c00080210b46166c24684ef00331bf44108034800b007400283f507e6000c041801300860de42168001004201b400f86fd0b1a20842d587b50fc6039c21080bb0162033427d850b01aa090c051821702e2009c00c82bc803f020c009802109ce12ac3bd805f04aa09641218051021d007600280030106004c2168001004201fc03a801d0a9215542a585510e06165c24684cf00d61bf403c808d077a0c3c017884f084607c40b3401d80ea01fc00280030106004c1bc842d0002008400e85a30b36167427784cf00f20ef4187803f093602a4029401d80ea01fc041801300060de4216800100da007409a81db0012125c2ac87cc803b01d403f83f507e6004c1bc8083085a21e4066839b00c1002626384e70106004c010803f006e024a002c0030106004c1bc842d0002008406880f909ce12ac263854b0b36164403685330b56002403f8005011a0bec02a40098026020c21680f90b2214cc0018001004203cc1438034800b000c0098083085a03e42c8855b10020de429985ab0b160004010807f000a002418784f9009e090a001c30b0006004a00bc021003a00a2009c083000200ec01c80da8023000401d40038232045c04180010076005c001801100c603f2008c0650bd21b142e7869700ba029c009827f0021004e02e86c506f201942f481d3010e020c2e78697045a10b411f80a703be03cc22283f307ea14bc29c84e300d6029409b8519008900461bc81d3010e020c2168013026e0ef407c83b50b1616542c884e70956152c2cd80e300d614cc08f801f08ea045405780bf0021004e0418379085a020409083f309ce166c03882590021000e04180010076008400980030d8a09fc041805d06f201942e78697085a077c05381d30f3603cc297853907e60fd4071856f09c60c1402380a48027020c000803b0042004c001c00301f9004e36280650bd2020c2e7869700ba10b405381d300de103c205807101e611141fa852f002615bc0718305008d01c61bc81d3010e020c2168285002604dc1de80f90b1615bc07180a080270de42168149024212ac2a5859b0026017a037c083085a074c021807101e611141f983f50a5e01bc2cb80e301d2011a038c083085a074c1bc808700860a140378137077a03e41da858b0b2212ac2a5859b01c6)) (q (ReplayFast.packedGroup 4 0x3f4001802b0105000e0418011043200b4000c08300220084042800f000208643704001800a040401080850106004406e81530186004c002810b00061a8400084a9098a016c01e80148003008404280030d42020c0088005002603740a986db01de10b406185cf0e06158c2cb811d073e103c0008133027a04d423a8745019201a406f8059011e0102000c033000213340b34003810600440108085000a004c1bf86db01de10b4001858b08760fc405a40038542020c0088021010a001400980dd02a61b6c07780c30b9e001c3818563023a1e5c051850b001a048c034847507e204f43d0809e8003165c0198013000a0dfc041842d0216000400184b10aa21e64418881900ce0dcc3848073001215642c683c50062032c0ed8308800b020c008800508be0862002c0d30016001407e80210189002e001801a800b08b4010800a8007000c04180010cc2000c07086e08007000c010808501da00940114003802e17a400285cf0d2e000c11780188007000c00987a500fa009c1bc85a30b36168424686fd0b1a154408387e30062033c0254019810601f4013801300060de4216802100321bf42c6882100f2034403b87db0fc600c407383bd08420334269814d024e05d40ce80d88033000c00987a5010601f4013810b0002008427384ab098e) (ReplayFast.packedGroup 0 0x570002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296210 : (runProg 6 (evenMask 217) (s2296210,get4 s2296210 0) p2296210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h59 h64 h66 h73 h113 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296210 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1434,Z2794,Z3973⟩,⟨Z456,Z1727,Z3327,Z4071⟩,⟨Z759,Z2061,Z3615,Z759⟩,⟨(R u30 Z1087 30),Z2346,Z3841,(R u30 Z1087 30)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2928 57),(R Z3996 u60 60)⟩,⟨(R u27 Z512 27),Z1818,Z3417,(R Z4111 u60 60)⟩,⟨Z798,(R (R Z2168 u105 105) u122 122),Z3672,Z798⟩,⟨(R u7 Z1149 7),Z2392,Z3885,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u30 Z1520 30),Z3225,Z4016⟩,⟨Z597,(R u101 Z1892 101),Z3479,Z4135⟩,⟨Z891,Z2252,Z3721,Z891⟩,⟨Z1210,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3920,Z1210⟩⟩,⟨⟨(R u7 Z343 7),Z1583,(R u128 Z3304 128),Z4053⟩,⟨(R Z701 u94 94),(R u101 Z1939 101),Z3569,(R Z4165 u60 60)⟩,⟨(R Z991 u28 28),Z2275,Z3783,(R Z991 u28 28)⟩,⟨(R u30 Z1293 30),Z2691,Z3945,(R u30 Z1293 30)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1438,Z2806,Z3978⟩,⟨Z461,Z1749,Z3337,(R Z4076 u60 60)⟩,⟨Z770,Z2086,Z3620,Z770⟩,⟨Z1109,Z2365,Z3868,Z1109⟩⟩,⟨⟨Z141,(R u30 Z1504 30),(R u128 Z3097 128),Z4001⟩,⟨Z546,(R (R Z1839 u44 44) u52 52),Z3432,Z4119⟩,⟨(R u65 Z840 65),(R (R Z2193 u44 44) u59 59),Z3691,(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),Z2435,Z3898,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u27 Z1554 27),(R (R Z3234 u59 59) u64 64),Z4022⟩,⟨(R Z625 u5 5),Z1905,Z3510,(R Z4143 u56 56)⟩,⟨(R (R Z913 u66 66) u114 114),Z2258,Z3758,(R (R Z913 u66 66) u114 114)⟩,⟨Z1222,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3930,Z1222⟩⟩,⟨⟨(R u1 Z389 1),(R u30 Z1609 30),(R u128 Z3309 128),Z4057⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1971 7) 37),Z3575,(R u7 Z713 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z2317 101),Z3789,(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R u37 Z2703 37),(R Z3957 u60 60),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1442 u91 91),(R Z2829 u56 56),Z3983⟩,⟨Z485,Z1773,Z3359,Z4087⟩,⟨Z774,Z2135,Z3653,Z774⟩,⟨(R Z1126 u94 94),Z2373,Z3876,(R Z1126 u94 94)⟩⟩,⟨⟨Z160,(R u30 Z1511 30),(R u57 Z3111 57),Z4007⟩,⟨(R (R Z571 u28 28) u44 44),Z1865,Z3437,(R Z4126 u60 60)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2217 u105 105) u123 123),Z3708,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1187,(R (R Z2460 u44 44) u64 64),Z3903,Z1187⟩⟩,⟨⟨(R u71 Z330 71),Z1562,(R u128 Z3295 128),Z4027⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1909 37),Z3524,(R Z4150 u60 60)⟩,⟨(R u27 Z922 27),Z2262,Z3762,(R u27 Z922 27)⟩,⟨Z1233,(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z3934 u60 60),Z1233⟩⟩,⟨⟨Z440,(R Z1653 u94 94),(R u128 Z3315 128),(R Z4062 u60 60)⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1997 71) 101),Z3589,(R u7 Z722 7)⟩,⟨Z1034,Z2332,Z3823,Z1034⟩,⟨(R u27 Z1355 27),Z2753,Z3962,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨Z88,Z1473,(R u128 Z2899 128),Z3990⟩,⟨(R u27 Z496 27),Z1799,Z3386,Z4099⟩,⟨Z778,(R (R Z2143 u44 44) u58 58),Z3663,Z778⟩,⟨(R u7 Z1135 7),Z2382,Z3881,(R u7 Z1135 7)⟩⟩,⟨⟨Z185,(R u30 Z1515 30),Z3158,Z4012⟩,⟨Z586,(R u37 Z1876 37),Z3446,Z4130⟩,⟨(R u50 Z877 50),(R Z2221 u123 123),Z3715,(R u50 Z877 50)⟩,⟨Z1199,(R u121 (R u113 Z2529 113) 121),Z3909,Z1199⟩⟩,⟨⟨Z334,(R u27 Z1571 27),(R u128 Z3299 128),Z4032⟩,⟨Z674,(R u101 Z1934 101),Z3550,Z4160⟩,⟨Z970,Z2268,Z3776,Z970⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2679,Z3939,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z450,Z1712,Z3321,Z4067⟩,⟨(R u71 Z742 71),Z2022,Z3602,(R u71 Z742 71)⟩,⟨Z1058,Z2341,Z3833,Z1058⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2781,Z3968,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1435,Z2795,Z3975⟩,⟨Z458,(R u50 Z1728 50),Z3328,Z4072⟩,⟨Z765,(R u57 Z2067 57),Z3616,Z765⟩,⟨(R u30 Z1090 30),Z2356,Z3854,(R u30 Z1090 30)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1501 30),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3997⟩,⟨Z515,Z1819,Z3424,Z4112⟩,⟨Z811,Z2170,Z3675,Z811⟩,⟨Z1151,Z2401,Z3886,Z1151⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u30 Z1521 30),Z3226,Z4018⟩,⟨(R Z620 u5 5),(R u101 Z1895 101),Z3500,(R Z4136 u56 56)⟩,⟨Z892,Z2253,Z3722,Z892⟩,⟨Z1212,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3922,Z1212⟩⟩,⟨⟨(R u7 Z344 7),(R Z1604 u91 91),(R u128 Z3305 128),Z4054⟩,⟨(R Z702 u94 94),(R u101 Z1940 101),Z3570,(R Z4166 u60 60)⟩,⟨(R (R Z992 u28 28) u52 52),Z2299,Z3784,(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2692,Z3950,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1439,Z2817,Z3979⟩,⟨Z478,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3338,Z4077⟩,⟨Z771,Z2117,Z3644,Z771⟩,⟨(R Z1123 u94 94),Z2367,Z3873,(R Z1123 u94 94)⟩⟩,⟨⟨Z155,(R u30 Z1505 30),(R (R Z3102 u122 122) u123 123),Z4002⟩,⟨Z548,(R (R Z1842 u44 44) u52 52),Z3433,Z4123⟩,⟨(R u65 Z843 65),(R (R Z2194 u44 44) u59 59),Z3696,(R u65 Z843 65)⟩,⟨Z1177,Z2444,Z3900,Z1177⟩⟩,⟨⟨(R u71 Z320 71),Z1557,(R (R Z3236 u59 59) u64 64),Z4024⟩,⟨Z628,(R u37 Z1906 37),Z3512,(R Z4144 u60 60)⟩,⟨Z917,Z2259,Z3759,Z917⟩,⟨Z1223,Z2594,(R Z3931 u56 56),Z1223⟩⟩,⟨⟨(R u1 Z392 1),(R u30 Z1620 30),(R u128 Z3310 128),Z4058⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1973 7) 37),Z3577,(R u7 Z714 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2325 u105 105) u125 125),Z3791,(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R u37 Z2710 37),Z3958,(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1445 u91 91),Z2837,Z3984⟩,⟨(R (R Z488 u66 66) u73 73),Z1787,Z3382,Z4093⟩,⟨Z775,(R (R Z2138 u44 44) u58 58),Z3654,Z775⟩,⟨(R Z1127 u94 94),Z2374,Z3877,(R Z1127 u94 94)⟩⟩,⟨⟨Z161,(R u30 Z1512 30),(R u57 Z3116 57),Z4008⟩,⟨(R (R Z572 u28 28) u44 44),Z1868,Z3439,(R Z4127 u60 60)⟩,⟨Z864,(R Z2218 u105 105),Z3710,Z864⟩,⟨Z1193,(R (R Z2461 u44 44) u64 64),Z3904,Z1193⟩⟩,⟨⟨(R u71 Z331 71),Z1563,(R u128 Z3296 128),Z4029⟩,⟨Z652,(R u37 Z1911 37),Z3525,Z4151⟩,⟨(R u27 Z926 27),Z2263,Z3763,(R u27 Z926 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2620 u49 49) u59 59),Z3935,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z441,(R u37 (R u1 Z1666 1) 37),Z3318,Z4063⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1999 71) 101),Z3591,(R u7 Z723 7)⟩,⟨(R Z1046 u5 5),Z2333,Z3824,(R Z1046 u5 5)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u50 Z2758 50),Z3964,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1494 u89 89) u94 94),Z2908,Z3991⟩,⟨(R u27 Z499 27),(R Z1813 u97 97),Z3388,Z4104⟩,⟨Z779,(R (R Z2164 u105 105) u122 122),Z3665,Z779⟩,⟨(R u7 Z1139 7),Z2385,Z3882,(R u7 Z1139 7)⟩⟩,⟨⟨Z187,(R u30 Z1516 30),(R (R Z3179 u58 58) u64 64),(R Z4013 u56 56)⟩,⟨Z588,(R u37 Z1883 37),Z3458,Z4131⟩,⟨(R u50 Z879 50),(R (R Z2222 u105 105) u123 123),Z3716,(R u50 Z879 50)⟩,⟨(R Z1205 u56 56),(R u121 (R u113 Z2532 113) 121),Z3910,(R Z1205 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R u27 Z1572 27),(R u128 Z3301 128),Z4033⟩,⟨Z685,(R u101 Z1936 101),Z3563,(R (R Z4162 u56 56) u60 60)⟩,⟨Z971,Z2269,Z3778,Z971⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2680,Z3941,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z451,Z1723,Z3322,Z4068⟩,⟨(R u71 Z745 71),Z2026,Z3604,(R u71 Z745 71)⟩,⟨(R Z1072 u69 69),Z2342,Z3835,(R Z1072 u69 69)⟩,⟨Z1431,Z2783,Z3969,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1436,Z2799,(R Z3976 u56 56)⟩,⟨Z459,(R u50 Z1729 50),Z3333,Z4074⟩,⟨Z768,(R u57 Z2070 57),Z3618,Z768⟩,⟨(R u30 Z1091 30),Z2361,Z3861,(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1502 30),(R u128 Z3095 128),Z3998⟩,⟨(R (R Z540 u73 73) u91 91),Z1825,Z3427,Z4115⟩,⟨(R u1 Z814 1),Z2185,Z3689,(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),Z2412,Z3896,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z303 7),(R u30 Z1525 30),(R (R Z3232 u59 59) u64 64),Z4019⟩,⟨(R Z621 u5 5),(R u101 Z1896 101),Z3508,(R Z4137 u60 60)⟩,⟨Z895,Z2255,Z3733,Z895⟩,⟨Z1220,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3924,Z1220⟩⟩,⟨⟨(R u71 Z368 71),Z1606,(R u128 Z3307 128),Z4055⟩,⟨(R Z704 u94 94),(R u101 Z1941 101),Z3572,Z4167⟩,⟨(R Z993 u52 52),(R u101 Z2304 101),Z3786,(R Z993 u52 52)⟩,⟨Z1328,Z2693,Z3951,Z1328⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1440,Z2821,Z3980⟩,⟨Z479,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3339,Z4078⟩,⟨Z772,Z2124,Z3645,Z772⟩,⟨(R Z1124 u94 94),Z2368,Z3874,(R Z1124 u94 94)⟩⟩,⟨⟨Z157,(R u30 Z1507 30),(R u57 Z3106 57),Z4003⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1844 u44 44) u52 52),Z3434,(R Z4124 u56 56)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z2195 u44 44) u59 59),Z3703,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1182,(R (R Z2456 u44 44) u64 64),Z3901,Z1182⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1559 27),(R u128 Z3291 128),Z4025⟩,⟨Z635,(R u37 Z1907 37),Z3514,Z4145⟩,⟨(R u27 Z919 27),Z2260,Z3760,(R u27 Z919 27)⟩,⟨Z1224,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3932 u56 56),Z1224⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1631 u28 28) u64 64),(R u128 Z3313 128),Z4060⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1974 7) 37),Z3578,(R u7 Z716 7)⟩,⟨Z1018,Z2329,Z3792,Z1018⟩,⟨(R (R Z1338 u89 89) u122 122),(R u37 Z2716 37),Z3960,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1447,Z2853,Z3987⟩,⟨(R (R Z490 u66 66) u73 73),Z1788,Z3384,(R Z4095 u56 56)⟩,⟨Z776,(R (R Z2140 u44 44) u58 58),Z3656,Z776⟩,⟨(R Z1128 u94 94),Z2375,Z3879,(R Z1128 u94 94)⟩⟩,⟨⟨Z164,(R u30 Z1513 30),(R u57 Z3117 57),Z4009⟩,⟨Z580,Z1869,Z3443,Z4128⟩,⟨(R u50 Z868 50),(R (R Z2219 u105 105) u123 123),Z3712,(R u50 Z868 50)⟩,⟨Z1194,(R u128 Z2464 128),Z3907,Z1194⟩⟩,⟨⟨(R u71 Z332 71),(R u27 Z1564 27),(R u128 Z3297 128),(R Z4030 u56 56)⟩,⟨(R u30 Z664 30),Z1931,Z3536,(R Z4158 u56 56)⟩,⟨Z940,Z2264,Z3764,Z940⟩,⟨(R u57 Z1244 57),(R Z2645 u123 123),Z3936,(R u57 Z1244 57)⟩⟩,⟨⟨Z444,(R u37 (R u1 Z1672 1) 37),Z3319,Z4064⟩,⟨Z728,(R u101 (R u71 Z2000 71) 101),Z3599,Z728⟩,⟨(R Z1047 u5 5),Z2335,Z3825,(R Z1047 u5 5)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u50 Z2770 50),Z3965,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2924 57),Z3992⟩,⟨(R u27 Z503 27),(R Z1814 u97 97),Z3390,Z4109⟩,⟨Z787,(R (R Z2166 u105 105) u122 122),Z3666,Z787⟩,⟨(R u7 Z1145 7),Z2388,Z3883,(R u7 Z1145 7)⟩⟩,⟨⟨(R Z188 u66 66),(R u30 Z1518 30),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4014 u60 60)⟩,⟨Z591,(R u37 (R Z1888 u5 5) 37),Z3467,Z4132⟩,⟨(R u50 Z880 50),Z2250,Z3718,(R u50 Z880 50)⟩,⟨(R Z1206 u56 56),(R u50 Z2560 50),Z3913,(R Z1206 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z1581,(R u128 Z3302 128),Z4050⟩,⟨Z696,(R u101 Z1937 101),Z3564,(R Z4163 u56 56)⟩,⟨Z976,Z2270,Z3780,Z976⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2682,Z3942,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z453,(R u50 Z1724 50),Z3323,Z4069⟩,⟨(R u71 Z746 71),Z2029,Z3613,(R u71 Z746 71)⟩,⟨(R Z1075 u69 69),Z2343,Z3837,(R Z1075 u69 69)⟩,⟨Z1432,Z2788,Z3971,Z1432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1437,(R Z2804 u114 114),(R Z3977 u60 60)⟩,⟨Z460,(R u50 Z1732 50),Z3335,(R Z4075 u56 56)⟩,⟨Z769,(R u57 Z2074 57),Z3619,Z769⟩,⟨Z1108,Z2362,Z3866,Z1108⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1503 30),(R u128 Z3096 128),Z3999⟩,⟨(R (R Z545 u73 73) u91 91),Z1831,Z3430,Z4117⟩,⟨(R Z833 u49 49),(R (R Z2191 u44 44) u59 59),Z3690,(R Z833 u49 49)⟩,⟨(R u71 Z1167 71),Z2432,Z3897,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1553,(R (R Z3233 u59 59) u64 64),Z4020⟩,⟨(R Z623 u5 5),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3509,Z4138⟩,⟨Z901,Z2257,Z3756,Z901⟩,⟨Z1221,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3926,Z1221⟩⟩,⟨⟨Z386,(R u30 Z1608 30),(R u128 Z3308 128),Z4056⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1962 7) 37),Z3574,(R u7 Z710 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z2311 101),Z3787,(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1335 u89 89) u94 94),Z2700,(R Z3956 u56 56),(R (R Z1335 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1441 u91 91),Z2824,Z3981⟩,⟨Z482,Z1765,Z3353,Z4079⟩,⟨Z773,Z2126,Z3651,Z773⟩,⟨Z1125,Z2372,Z3875,Z1125⟩⟩,⟨⟨Z158,(R u30 Z1510 30),(R u57 Z3110 57),Z4005⟩,⟨(R (R Z570 u28 28) u44 44),Z1845,Z3436,(R Z4125 u56 56)⟩,⟨(R u65 Z849 65),(R Z2196 u59 59),Z3707,(R u65 Z849 65)⟩,⟨Z1184,(R (R Z2458 u44 44) u64 64),Z3902,Z1184⟩⟩,⟨⟨(R u71 Z322 71),(R u27 Z1560 27),(R u128 Z3292 128),Z4026⟩,⟨Z641,(R u37 Z1908 37),Z3515,(R Z4149 u56 56)⟩,⟨Z921,Z2261,Z3761,Z921⟩,⟨Z1226,(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z3933 u60 60),Z1226⟩⟩,⟨⟨Z410,(R u128 Z1651 128),(R u128 Z3314 128),(R Z4061 u56 56)⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1988 71) 101),Z3579,(R u7 Z720 7)⟩,⟨Z1019,Z2330,Z3820,Z1019⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R u101 Z2742 101),Z3961,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨Z61,(R u30 Z1449 30),(R u128 Z2896 128),Z3989⟩,⟨Z493,Z1791,Z3385,(R Z4097 u60 60)⟩,⟨Z777,(R (R Z2141 u44 44) u58 58),Z3661,Z777⟩,⟨Z1129,Z2379,Z3880,Z1129⟩⟩,⟨⟨Z184,(R u30 Z1514 30),(R u57 Z3118 57),Z4010⟩,⟨Z582,(R u37 Z1874 37),Z3445,Z4129⟩,⟨(R u50 Z873 50),(R (R Z2220 u105 105) u123 123),Z3713,(R u50 Z873 50)⟩,⟨Z1196,(R u121 (R u113 Z2525 113) 121),Z3908,Z1196⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u27 Z1566 27),(R u128 Z3298 128),(R Z4031 u60 60)⟩,⟨(R u30 Z671 30),(R u101 Z1932 101),Z3545,(R Z4159 u60 60)⟩,⟨Z947,Z2265,Z3775,Z947⟩,⟨(R u57 Z1245 57),Z2678,Z3938,(R u57 Z1245 57)⟩⟩,⟨⟨Z447,(R u37 (R u1 Z1677 1) 37),Z3320,Z4065⟩,⟨(R u71 Z739 71),Z2011,Z3601,(R u71 Z739 71)⟩,⟨Z1054,Z2340,Z3830,Z1054⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u50 Z2771 50),Z3966,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2925 57),(R Z3995 u56 56)⟩,⟨(R u27 Z509 27),(R Z1817 u97 97),Z3401,(R Z4110 u56 56)⟩,⟨Z795,(R (R Z2167 u105 105) u122 122),Z3670,Z795⟩,⟨(R u7 Z1148 7),Z2389,Z3884,(R u7 Z1148 7)⟩⟩,⟨⟨Z293,(R u30 Z1519 30),Z3211,Z4015⟩,⟨Z596,(R u101 Z1889 101),Z3469,Z4133⟩,⟨(R u50 Z884 50),Z2251,Z3719,(R u50 Z884 50)⟩,⟨Z1209,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3919,Z1209⟩⟩,⟨⟨(R u7 Z341 7),Z1582,(R u128 Z3303 128),Z4051⟩,⟨(R Z699 u94 94),(R u101 Z1938 101),Z3568,(R Z4164 u56 56)⟩,⟨Z982,Z2274,Z3782,Z982⟩,⟨Z1288,Z2690,Z3944,Z1288⟩⟩,⟨⟨Z455,(R u50 Z1726 50),Z3324,Z4070⟩,⟨(R u71 Z749 71),(R Z2034 u56 56),Z3614,(R u71 Z749 71)⟩,⟨Z1076,Z2345,Z3840,Z1076⟩,⟨Z1433,Z2793,Z3972,Z1433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296210 ok2296210)
