import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2401384 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (lf 6644097059) (lf 125908377247941) (lf 108203214755541699262988326)) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (lf 10920940896786848227336) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 9224371956933029675162) (lf 1859795)) (node (lf 981886983952629915) (lf 31339772715033) (lf 1144037465621446814) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 13289160840) (lf 1621357445551783976)) (node (node (lf 1204243) (lf 3244383) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 12544200349672429731908) (lf 140203907735783)) (node (node (lf 10256777044239291965458) (lf 85772107743256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691421747) (lf 68725718556701) (lf 8523833435)) (node (lf 1302559) (lf 2072757) (lf 106390194929471084095471648) (lf 3178761))) (node (node (node (lf 1188972292932182020) (lf 3350935) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 56627600613411) (lf 5167947789) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 52232641470487) (lf 70926084202545)) (node (node (lf 31337759301653) (lf 131953475846196) (lf 31337759301653) (lf 31337759301653)) (lf 12550824083) (lf 121510330736797) (lf 1711436586065690716)) (node (lf 12819095707) (lf 11732696719070564040734) (lf 6913024035) (lf 3522835))) (node (node (node (lf 9887797112474236461060) (lf 3260747) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005338427555) (lf 53331750395921) (lf 59930162339885)) (node (node (lf 46732801122309) (lf 3309935) (lf 46732801122309) (lf 46732801122309)) (lf 16040452267) (lf 1549291054346977304) (lf 132507124760752)) (node (node (lf 720660063086346376) (lf 1867876) (lf 720660063086346376) (lf 720660063086346376)) (lf 93694038668630720082395158) (lf 69825364418591) (lf 140204578824415)) (node (lf 10805829789) (lf 1564849) (lf 1603340847951945796) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 1630279) (lf 131407143297191)) (node (node (lf 3288473609) (lf 3473751) (lf 3288473609) (lf 3288473609)) (lf 792726454291169416) (lf 5839151123) (lf 69826572574827)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686383) (lf 53332555816989) (lf 8523800679)) (node (lf 18143888236565) (lf 11585104751532957909034) (lf 53332690051105) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 876621) (lf 7449960547)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 12544200349672429617172) (lf 131407411994799)) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 139103322218715) (lf 17114833147)) (node (lf 2080595991) (lf 16979959965) (lf 123710025212065) (lf 3178765))) (node (node (node (lf 9731907717) (lf 3227973) (lf 9731907717) (lf 9731907717)) (lf 30239724199971) (lf 14027432133) (lf 62129722712109)) (node (node (lf 29139004465171) (lf 3424615) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 103367511432038939215052822) (lf 111225898279995991999184944)) (node (node (lf 48932092846101) (lf 117659958689846) (lf 48932092846101) (lf 48932092846101)) (lf 169328549208114) (lf 9298167940976811344028) (lf 16980484317)) (node (lf 14966841503) (lf 17114325179) (lf 15369789603) (lf 3277079))) (node (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (lf 1035923583082487970) (lf 15101206733) (lf 132507057873069)) (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 6241869907) (lf 974931)) (node (node (lf 87971199107208) (lf 2080894) (lf 87971199107208) (lf 87971199107208)) (lf 93696104730989123407757334) (lf 123710025195735) (lf 140204511707358)) (node (lf 15100813471) (lf 1613893) (lf 129757741858980) (lf 3244321)))) (node (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (lf 12013854883) (lf 15436792007) (lf 130857387475110)) (node (node (lf 82209907429036952849055752) (lf 3227993) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96768365985928) (lf 14295916691) (lf 69826438324327)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 16174686381) (lf 53332555767885) (lf 7986798647)) (node (lf 51129237069837) (lf 12819325083) (lf 70925010329633) (lf 3424517))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 1925325) (lf 109412288176133265261609002)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (lf 59926672416811) (lf 120960574963908) (lf 1080995317913796782)) (node (node (lf 118208171532435) (lf 1277980) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 139103053766813) (lf 17114816731)) (node (lf 6375596055) (lf 34638576148511) (lf 1013431976714698912) (lf 3211535))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912193109418018) (lf 15906480325) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 122060220809366) (lf 111225898279994892218925104)) (node (node (lf 84628054144109948558278664) (lf 1523770) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 169328549208084) (lf 1826911) (lf 69827243663423)) (node (lf 53328528793629) (lf 17114325167) (lf 1053968771944571042) (lf 3424537))) (node (node (node (lf 918828892453732493) (lf 3227987) (lf 918828892453732493) (lf 918828892453732493)) (lf 57728185999399) (lf 123709085556881) (lf 132507057823949)) (node (node (lf 86321931657349) (lf 3391859) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 14832853203) (lf 1007667)) (node (lf 32437539397651) (lf 105015642742935) (lf 123710025162911) (lf 1148555359906676926)) (node (lf 15100813469) (lf 1459212463857246212) (lf 1892455) (lf 3211559)))) (node (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (lf 99517145063587) (lf 14027366537) (lf 62129454243881)) (node (node (lf 14026940553) (lf 3539291) (lf 14026940553) (lf 14026940553)) (lf 32438613270563) (lf 981902380739747986) (lf 13503584176538450182190)) (node (node (lf 30238650327059) (lf 3506559) (lf 30238650327059) (lf 30238650327059)) (lf 132503030800529) (lf 53332555702301) (lf 8389615723)) (node (lf 10478164982626875768844) (lf 1532061) (lf 70925010280529) (lf 3490053))) (node (node (node (lf 22541129293829) (lf 3522875) (lf 22541129293829) (lf 22541129293829)) (lf 8412526040113556504708) (lf 5436448837) (lf 15906726059)) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (lf 1351139264859291660) (lf 120960574849172) (lf 1974385)) (node (node (lf 963857191877664914) (lf 1409068) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550856883) (lf 139103322218701) (lf 2072701)) (node (lf 10805829783) (lf 69823216672815) (lf 6913040483) (lf 3326223))) (node (node (node (lf 756688309946753156) (lf 3342663) (lf 756688309946753156) (lf 756688309946753156)) (lf 100617059377319) (lf 15906480269) (lf 68727060930605)) (node (node (lf 46732801155093) (lf 3162479) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 53332287348821) (lf 132507124990160)) (node (node (lf 84628054252200188107194376) (lf 131955757547606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638441930791) (lf 69825498701911) (lf 115457138711704186634616894)) (node (lf 53328528777233) (lf 140200551866543) (lf 13134568226422340206660) (lf 3195163))) (node (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (lf 10920940896786848227366) (lf 16174948497) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (lf 62125695639569) (lf 16846151899) (lf 13651140118577370775602)) (node (lf 10404369013426501148690) (lf 104465886920854) (lf 140202699612319) (lf 70926889525345)) (node (lf 15100813457) (lf 13758931077) (lf 61029942616103) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (lf 6644129827) (lf 117111747289221) (lf 108203214782563847118569510)) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (lf 97318121824421) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849709) (lf 1810525) (lf 1859763)) (node (lf 981886983818403986) (lf 31339638497305) (lf 1144036915530088606) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 13960265864) (lf 1925227)) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (lf 10994736881380318601250) (lf 12544200349672429731860) (lf 132507192058031)) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 68725718491165) (lf 8523833403)) (node (lf 2214846487) (lf 1417373) (lf 106390194929471083827036192) (lf 3211529))) (node (node (node (lf 1188972293469052932) (lf 3547567) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 30239724216359) (lf 7315628109) (lf 1941613)) (node (node (lf 15944596496403) (lf 3539301) (lf 15944596496403) (lf 15944596496403)) (lf 8707655931444491223180) (lf 103367511432038939215151174) (lf 62129722695761)) (node (node (lf 31338296188951) (lf 1474612) (lf 31338296188951) (lf 31338296188951)) (lf 6863008549520194945170) (lf 139103053717661) (lf 1711438235534458972)) (node (lf 14966579355) (lf 12819325111) (lf 13060772241828668530722) (lf 3178773))) (node (node (node (lf 9887797121270329483268) (lf 3293515) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298467) (lf 62128917192721) (lf 68726792233005)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 1549291054346960920) (lf 132506990543024)) (node (node (lf 720660063086346376) (lf 1884262) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730989123407855654) (lf 12913153249393756520478) (lf 140204578824383)) (node (lf 123705863954589) (lf 1564833) (lf 130307497681061) (lf 3522845)))) (node (node (node (node (lf 1335443) (lf 3375405) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 21878194247) (lf 130857387704518)) (node (node (lf 5435957257) (lf 3490135) (lf 5435957257) (lf 5435957257)) (lf 96768366002340) (lf 12470404365078758055954) (lf 69826572574823)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 68725718605909) (lf 8523800663)) (node (lf 18143888236557) (lf 11585104751532957909018) (lf 53332690018385) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 876635) (lf 8255299691)) (node (node (lf 5570224147) (lf 3440993) (lf 5570224147) (lf 5570224147)) (lf 1053944578930204834) (lf 121510330785989) (lf 140203773485231)) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 123709890977949) (lf 16980599019)) (node (lf 4228112411) (lf 1135009372759752860) (lf 123709890896033) (lf 3244301))) (node (node (node (lf 92919001325701) (lf 3260741) (lf 92919001325701) (lf 92919001325701)) (lf 56628540137507) (lf 14832771277) (lf 68726792478821)) (node (node (lf 46731190509587) (lf 3457383) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 103367511432038389123694614) (lf 111225344864161882050265136)) (node (node (lf 48930482233353) (lf 131953610063926) (lf 48930482233353) (lf 48930482233353)) (lf 1387139475112869908) (lf 9298167940976811278492) (lf 139105000063196)) (node (lf 8191210140627843104918) (lf 12819292335) (lf 15772475619) (lf 3326231))) (node (node (node (lf 112711552966797) (lf 3293521) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531652258) (lf 16174948557) (lf 139104127639781)) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 6376087579) (lf 974899)) (node (lf 87971199090824) (lf 93696104730988573316399126) (lf 140202833862875) (lf 140204511707326)) (node (lf 88521223381137) (lf 55531042086981) (lf 125909249589412) (lf 3277089)))) (node (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (lf 15235080355) (lf 14027382981) (lf 1071983720075411622)) (node (node (lf 11879456909) (lf 3342681) (lf 11879456909) (lf 11879456909)) (lf 1400875) (lf 14698602707) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 68725987057749) (lf 7986667575)) (node (lf 51129237020685) (lf 9224227823600260169882) (lf 70925010313305) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 1925339) (lf 16040960235)) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (lf 59926672416781) (lf 120960574963860) (lf 1144046262788374702)) (node (node (lf 118209782145171) (lf 98967321215016) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 123709890928845) (lf 17114816699)) (node (lf 6375858207) (lf 69823216705591) (lf 123709957996704) (lf 3244303))) (node (node (node (lf 10268844169) (lf 3227975) (lf 10268844169) (lf 10268844169)) (lf 96218610196643) (lf 13758931085) (lf 62129722662989)) (node (node (lf 46731190542357) (lf 3228009) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 118211594469526) (lf 132507192107217)) (node (node (lf 84628054252200188107210772) (lf 117661971955796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 99517816152213) (lf 53332690034775) (lf 69826438225983)) (node (lf 53328528793625) (lf 17114325151) (lf 1876069) (lf 3490073))) (node (node (node (lf 918828892453707908) (lf 3277139) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727112241161) (lf 132505178579089) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 16846135515) (lf 811091)) (node (lf 50031738724379) (lf 104465887019174) (lf 140202833862815) (lf 70927023841393)) (node (lf 10805780625) (lf 1459221259950268420) (lf 61029942616163) (lf 3227943)))) (node (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 13960265924) (lf 62129454227497)) (node (node (lf 14027071633) (lf 3277149) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 1744981) (lf 132507192090855)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 16174686353) (lf 68725987057693) (lf 8389615707)) (node (lf 121506572181645) (lf 2072763) (lf 106390194929471084095537232) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 3244351) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113757855876) (lf 6241787981) (lf 16040943843)) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (lf 1351139265060642828) (lf 1761367) (lf 70926084202605)) (node (node (lf 963870386419859607) (lf 100067638165556) (lf 963870386419859607) (lf 963870386419859607)) (lf 12282388643) (lf 123709890863261) (lf 14020102025499227553884)) (node (lf 12819112095) (lf 69823216672799) (lf 7181475939) (lf 3490065))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 8707854109071898083468) (lf 62129722466349)) (node (node (lf 29139004465157) (lf 3211631) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 48934106603545) (lf 132507124990128)) (node (node (lf 88520954929301) (lf 1753174) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680295) (lf 53332690001951) (lf 115457138711704186097745982)) (node (lf 53328528744465) (lf 140200551833775) (lf 1603340847951945826) (lf 3244315))) (node (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (lf 10920940892388331929608) (lf 132506252353681) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 11215841098488869093392) (lf 14967070875) (lf 2056419)) (node (lf 120407194837147) (lf 855784546461073558) (lf 140202699579551) (lf 1729453183866896480)) (node (lf 8264866511433774596240) (lf 15369674949) (lf 61029808365639) (lf 3424553))))) (node (node (node (node (node (lf 141839281831940) (lf 3244331) (lf 141839281831940) (lf 141839281831940)) (lf 10699552943005631823907) (lf 125908377182341) (lf 108203214782563297027211302)) (node (node (lf 5435957261) (lf 3408215) (lf 5435957261) (lf 5435957261)) (lf 92919941079177) (lf 5704933395) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 53332555817045) (lf 1728691)) (node (lf 981886983952621714) (lf 1531963) (lf 1843297) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 13960249480) (lf 7449976939)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (lf 129205167038635) (lf 12544182333624451366932) (lf 140203907735727)) (node (node (lf 100615582834835) (lf 1245208) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 105181121531399715726917660) (lf 8255266875)) (node (lf 4228128799) (lf 2072749) (lf 106390194929469984315408416) (lf 3227913))) (node (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (lf 56628003282983) (lf 6241755149) (lf 62129722712165)) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 103367511432038939215151126) (lf 62129454063665)) (node (node (lf 48929945346057) (lf 102266795671606) (lf 48929945346057) (lf 48929945346057)) (lf 1482805) (lf 139103053652125) (lf 16980599021)) (node (lf 12819095703) (lf 12819325103) (lf 15504023779) (lf 3211543))) (node (node (node (lf 95118293082253) (lf 3342667) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 1513262256791060496) (lf 132507057873125)) (node (node (lf 86321931657363) (lf 3375473) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 1794139) (lf 1007735)) (node (node (lf 87971199107220) (lf 1966192) (lf 87971199107220) (lf 87971199107220)) (lf 93696104730989123407855638) (lf 12913288357932669026334) (lf 140204578693311)) (node (lf 10805829785) (lf 1450145) (lf 130307497435301) (lf 3440927)))) (node (node (node (node (lf 10872832132) (lf 3440941) (lf 10872832132) (lf 10872832132)) (lf 15235063971) (lf 21878325319) (lf 130857387704486)) (node (node (lf 5436088337) (lf 3539287) (lf 5436088337) (lf 5436088337)) (lf 92919873962120) (lf 14430150867) (lf 62129856897071)) (node (node (lf 17044108140563) (lf 3539325) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833321) (lf 51133398294557) (lf 8523800631)) (node (lf 51129505521691) (lf 11585104749883086422042) (lf 53332690018337) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 181426532859980) (lf 7449960491)) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053944579064422562) (lf 121510330785941) (lf 140203773452463)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 139103053766869) (lf 16980599003)) (node (lf 6375596059) (lf 1564735) (lf 123709958095056) (lf 3326221))) (node (node (node (lf 10268778629) (lf 3342661) (lf 10268778629) (lf 10268778629)) (lf 56628540203047) (lf 15906513101) (lf 59930565189677)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 122609976533143) (lf 111225898279995991998988336)) (node (node (lf 48932092911641) (lf 1490998) (lf 48932092911641) (lf 48932092911641)) (lf 1387139475112869908) (lf 9298154428528259072156) (lf 2089087)) (node (lf 1318945) (lf 12819292319) (lf 15504007331) (lf 3375385))) (node (node (node (lf 774704907479523460) (lf 3342673) (lf 774704907479523460) (lf 774704907479523460)) (lf 1384489) (lf 14027432081) (lf 130307900350637)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 26941189365801) (lf 104576584825608357357961242) (lf 1007715)) (node (lf 1269787) (lf 105015642841255) (lf 123710025195679) (lf 140204511576254)) (node (lf 10805813401) (lf 55530505150469) (lf 1062975421309026468) (lf 3359011)))) (node (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (lf 8338730055520019054755) (lf 13356277897) (lf 62129454243941)) (node (node (lf 10805715081) (lf 3359067) (lf 10805715081) (lf 10805715081)) (lf 25841543503907) (lf 14430134419) (lf 13503521126143666995246)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 53332555767837) (lf 2056315)) (node (lf 10478164982626875818004) (lf 1532085) (lf 53332555735073) (lf 3457285))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 15705260236) (lf 15906726115)) (node (node (lf 14161191059) (lf 3309923) (lf 14161191059) (lf 14161191059)) (lf 1351106279510458380) (lf 117112082825364) (lf 1144046262788341934)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 139103322218709) (lf 16846250171)) (node (lf 86441664369572614550798358) (lf 69823216705583) (lf 123709823778976) (lf 3260687))) (node (node (node (lf 11342585993) (lf 3260743) (lf 11342585993) (lf 11342585993)) (lf 100616656707747) (lf 15906611405) (lf 62129722662957)) (node (node (lf 29138736029701) (lf 3359083) (lf 29138736029701) (lf 29138736029701)) (lf 91277957943850287122169894) (lf 122060220711062) (lf 132507192107185)) (node (node (lf 84628054252196339615170568) (lf 131955623329876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 99517749035156) (lf 69825498701915) (lf 115457138711704186634747998)) (node (lf 18143888220177) (lf 105015911309487) (lf 57731139264581) (lf 3522841))) (node (node (node (lf 385041) (lf 3342675) (lf 385041) (lf 385041)) (lf 57728186064937) (lf 16175079633) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 14832853147) (lf 811059)) (node (lf 50029859659795) (lf 104465887019158) (lf 140202699612375) (lf 70927023841377)) (node (lf 123705863905425) (lf 14295867589) (lf 57731273482311) (lf 3309863)))) (node (node (node (node (lf 9592613174099549683717) (lf 3391797) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 125905692565667) (lf 114362498449544) (lf 1621357445551800420)) (node (node (lf 14027202705) (lf 3162463) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 48933972369477) (lf 140203907735787)) (node (node (lf 47832447049751) (lf 3211649) (lf 47832447049751) (lf 47832447049751)) (lf 8855234388183685070992) (lf 68725718556749) (lf 8389615675)) (node (lf 14832345237) (lf 1482925) (lf 106389051217826615441096736) (lf 3522821))) (node (node (node (lf 22541666230281) (lf 3277119) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 6241755205) (lf 16846282987)) (node (node (lf 14161240211) (lf 3424613) (lf 14161240211) (lf 14161240211)) (lf 11611234469) (lf 52232775721031) (lf 62129856913489)) (node (node (lf 963870386419851410) (lf 116560312827956) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388627) (lf 139103322218653) (lf 1711438235534573676)) (node (lf 14966595743) (lf 11732412989545260630046) (lf 6778806307) (lf 3358995))) (node (node (node (lf 24740957888517) (lf 3195211) (lf 24740957888517) (lf 24740957888517)) (lf 127005875314855) (lf 1712209) (lf 68726792429645)) (node (node (lf 46731190509573) (lf 3244399) (lf 46731190509573) (lf 46731190509573)) (lf 11745452199) (lf 53332287348761) (lf 1085498367919390896)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (lf 34638307581975) (lf 69825498701855) (lf 115457138711701987074490430)) (node (lf 10625756950164884652048) (lf 140200551833759) (lf 1603338648727339076) (lf 3326235))) (node (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (lf 10920940896786378440712) (lf 1080987069898653840) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (lf 11216124826914795126824) (lf 14698569883) (lf 2056403)) (node (lf 837756402579759250) (lf 31339772813353) (lf 1008928926708973726) (lf 3162371)) (node (lf 1335331) (lf 14295801989) (lf 108203214782563847118798918) (lf 3457321))))) (node (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 1026937276964839556) (lf 131407143526567)) (node (node (lf 2214731785) (lf 3424599) (lf 2214731785) (lf 2214731785)) (lf 97318121824393) (lf 6107619411) (lf 62129856929895)) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849705) (lf 68725987057755) (lf 137454121795762)) (node (lf 1286173) (lf 34638576050203) (lf 53332690051153) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 745549) (lf 7315742763)) (node (node (lf 5570207763) (lf 3375457) (lf 5570207763) (lf 5570207763)) (lf 837765199746654370) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 100066027552796) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 123709890978005) (lf 8255135803)) (node (lf 6375612447) (lf 2072733) (lf 123710025212113) (lf 3293449))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (lf 56628540153895) (lf 7315496973) (lf 68727060930667)) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 103367511405016791359471638) (lf 111225898279995991999184976)) (node (node (lf 31338296188949) (lf 116560447045686) (lf 31338296188949) (lf 31338296188949)) (lf 1387139475112869908) (lf 8265136760400524181660) (lf 16980599005)) (node (lf 14966579351) (lf 12819325087) (lf 15772459235) (lf 3227927))) (node (node (node (lf 112710479126669) (lf 3178833) (lf 112710479126669) (lf 112710479126669)) (lf 819750800968704162) (lf 1513271052884082704) (lf 139104396091627)) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 6376104027) (lf 974947)) (node (node (lf 84122707067016) (lf 2064508) (lf 84122707067016) (lf 84122707067016)) (lf 93696104703966975552176150) (lf 12913288357382577635358) (lf 140203773386943)) (node (lf 123705863954585) (lf 12752126112) (lf 129757741859012) (lf 3178785)))) (node (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 15503909063) (lf 127008761233574)) (node (node (lf 5436219409) (lf 3211609) (lf 5436219409) (lf 5436219409)) (lf 96768366002312) (lf 14698586323) (lf 69826572574767)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 68725718605853) (lf 7986798679)) (node (lf 15944730714125) (lf 12819325099) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 1794253) (lf 7181459499)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 121510330671253) (lf 1144046262788374758)) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 121510733455517) (lf 17114816747)) (node (lf 4228112407) (lf 34638576148527) (lf 123709958095008) (lf 3162383))) (node (node (node (lf 11342520453) (lf 3162439) (lf 11342520453) (lf 11342520453)) (lf 10847144907794660253730) (lf 14832738501) (lf 68726792478765)) (node (node (lf 15944596496389) (lf 3178857) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 122060220809414) (lf 111225898279995991730552880)) (node (node (lf 84626873552489231146975240) (lf 116560715481146) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 169328347856916) (lf 9298167940976408625308) (lf 70927023726655)) (node (lf 18144022470681) (lf 17114325175) (lf 15772442787) (lf 3408153))) (node (node (node (lf 918828891648401540) (lf 3195219) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727649128487) (lf 132506252353741) (lf 139104396091621)) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688749) (lf 14967087323) (lf 1007699)) (node (lf 32437673631771) (lf 100617327796375) (lf 140202833862871) (lf 140203706269886)) (node (lf 10805813393) (lf 55531042021381) (lf 129757741613220) (lf 3457315)))) (node (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (lf 95119098552483) (lf 14027382921) (lf 57731273498665)) (node (node (lf 11879456905) (lf 3490139) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 14698569875) (lf 13503584177088541573166)) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (lf 16174686377) (lf 68725987057741) (lf 8523849851)) (node (lf 10478164980977407000588) (lf 1532077) (lf 70925010313249) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 3440955) (lf 13745036271621) (lf 13745036271621)) (lf 8412490009117514285188) (lf 1679437) (lf 16846266603)) (node (node (lf 10403111059) (lf 3342691) (lf 10403111059) (lf 10403111059)) (lf 1351139265060642858) (lf 990909030104334484) (lf 1144045712696983726)) (node (node (lf 819742003801809042) (lf 1376296) (lf 819742003801809042) (lf 819742003801809042)) (lf 12148170899) (lf 123709890928797) (lf 16846119099)) (node (lf 10805829787) (lf 69823216705567) (lf 1859683) (lf 3293455))) (node (node (node (lf 11342651529) (lf 3293511) (lf 11342651529) (lf 11342651529)) (lf 127004935774371) (lf 14832738445) (lf 68727060930637)) (node (node (lf 46730922074117) (lf 3441003) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 999917328870719638) (lf 132507057660081)) (node (node (lf 84628054252200188107210760) (lf 1736788) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 53332690034719) (lf 115457138711704186634747966)) (node (lf 53328528777241) (lf 140200551866551) (lf 59930430971973) (lf 3162395))) (node (node (node (lf 148437157003280) (lf 3375445) (lf 148437157003280) (lf 148437157003280)) (lf 10920724719606218145800) (lf 15101206673) (lf 132507057627309)) (node (node (lf 99516071190661) (lf 3539315) (lf 99516071190661) (lf 99516071190661)) (lf 62125695672337) (lf 14967070931) (lf 679987)) (node (lf 10404368998033204142098) (lf 100617260679318) (lf 122610245099679) (lf 70927023743073)) (node (lf 15100813465) (lf 15369609413) (lf 61029942616135) (lf 3375401)))) (node (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (lf 125906229436579) (lf 114362498449544) (lf 1621353597059760168)) (node (node (lf 7674638256168252833928) (lf 3211615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747488291) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 10256777031044749778962) (lf 3244417) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466419) (lf 51132995575837) (lf 8523833451)) (node (lf 8117288054694580748428) (lf 1482909) (lf 106390194929471084095537184) (lf 3547567))) (node (node (node (lf 1188963496839159812) (lf 3326271) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 30239321546787) (lf 7315497029) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218155) (lf 48934106488855) (lf 62129856913457)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 139103053717709) (lf 1711438235534573660)) (node (lf 10671579287) (lf 11732696719070832476190) (lf 7181492323) (lf 3490067))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 42334217805837) (lf 42334217805837)) (lf 100617059360931) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 53332287332377) (lf 1085498367919390896)) (node (node (lf 88520954912905) (lf 1835104) (lf 88520954912905) (lf 88520954912905)) (lf 65424633159703) (lf 69825364451415) (lf 115457101795695841518534718)) (node (lf 10625756950164884619280) (lf 9371806279240076607646) (lf 1603340847750594628) (lf 3440925))) (node (node (node (lf 11678236816) (lf 3490133) (lf 11678236816) (lf 11678236816)) (lf 89464347826477860678582280) (lf 1728595) (lf 8855504637150434525356)) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (lf 11216124826914795126800) (lf 16846119067) (lf 2056371)) (node (lf 981871590655615122) (lf 31339772813337) (lf 1144037465621479582) (lf 3187075)) (node (lf 2886000675) (lf 15369543813) (lf 108203214782563847118798886) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p2401384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d43a5415f812a00840af8058965f0d2c596c9b509452cae38e8b298a361cfa432c86508592c9e1a589bd029d0d1e26f80d9068d26ee30d8280903b137c06c851302b226ec40e4b2585520e4a576c5b90c2e2b1c57685da96470c841b34b218a5a14020ddc37706ea0b8c0dd4b1f962628bc39f4b1d86aa2c6e38284b496331bc437a8741162f22fc2ed4b1580ae1082589c51309452c4637784a2961f0c841a448798226043c4c4481d903a21e450dc34d0dee128a3feca1b0ff92c363a08b0b945e128a584c73d160f277c3684b0584aa27a2581c1170e260d9240ac30f060201fa17dc2fb102a01da515c1d70b4922fe51588be8fab194439e47d191f61f423cfc79f0fa91ec63d8807696030c8c1c18347868e2bfe4de815895fb16e42fe4afb930a0d3a57cc3ad07cd2bde37e85b5089212c257ac1c303091e5e3cb87fc95e709741b947fb91f61fea578c13306ed217e42f842c95df26ec43c4aed91761fe22c4c58902a52bae2ee86f309492ba6394896895cf15442ce4ae5825a0dd2571c0d909492b8618b86e295bf05741444add87f2009c22d486184aa0dca3c4c42d0f12218256dc23d0c012b6612183af06c52b5e37e83f509612b5616e820f05591f4e45787d295a70ffc2f54793903e20843c98797120e22fc568c7410dda176a567c32306912b362e28a0495971c44123836294bb1c743b983b30e1a297439e4ac98bb61bb439e4ac78c2e2b16123827890b7117c231842d00c2216c47e87a8957f14b455f488381b20d4211dc911110508d611a800904752b0e0f98ac1862a0f9a41ec7b511be20f23e1c22b0519038e00280e30efa23f43e14abf891e12da55ec5c514512aee11584050bd52ae633386d8956f1a6c2e5860a956b15a4559c493099d2ac6094807e936f26dc4194aaf93362a4a556c48f0961243e487891110352aae4c78900860f0c1c03f4aa98cca2a9e2e385e6954b03e425a4aa3809a0ff42104a3b8e5228ea550c31b061201fa54fc47900fd1dfe3bf885b08592a760968a3695371a2c2ac875a953316e42ed4a9791fe1e0254ac4630da12a4e38b873c95230c8c1a78a8f93361cf2546c8fb120d2a2e2078a370e02183a544c48109891d7611e825d12c616e438485fe8eb71d74372875a950f1c8c1c44a858dd61bc43ac4a83930a0d22517c90710f723ec43d479b903e208c3c9879b120e21fc5174a6d861629b2540c70d07660d9253fc6f10e7d29f6171828e94f70fec2f34a798d161b1a53bc40f09ad29d62e485e894e7217421647e18f361f82538c22906a929be2b7876c94db085c1444a6b8dfa1342534c543078f123425943c5878a0f1a533c5590eb129961eb837494c703d40b14a618e0212ca52fc4690b6929763ac8a5b93ae240252cc3a712cd295e1e883d300fd295614782070521294e3bc85130b4929461e18374949f096403f4a4d936a1292525c307051d29264da834e948f086c1464a458b8a179a521c67b0bd1290633785e8947f1144227874a947b1ca43a54a3b8d421daa42ac8df10a928e63998392946f103c2694a358e2e197c39e4a33892212d2518c71d0e7d28be25386ef0e7d28b6304877094330aec50c873c945723b44844a2987f617aa513c3cf0ed528961a68a23930a17721e3c3c700fd288612c8a1f87960de250ec8af121506ee0dd807e94371e5c41047e38f3e1f8a50cc909101f23b44074a17860a01fa50ac8e71177241445d4a1385220a3c103823894230e844b34a0f884610842248406941b1e4c4554a0b8a3606624fec7010b9227f425a4a0989021292503c5210e812816207860e8fb323fc3ec4a039406207a4fdc0ef13f5280e47d880c93c7278c43c4a0181d2059a401c8ff100527fe23a85b493fb03a400649fb892202fa4fcc3fb084122f647d88bc93ef03ec25c49f584520a324f9c3170dc127c60e1817e93df0ecc3ac4827904e24443e649ed8d1a1a1c4f5c077085a1ec447f885c93d30dcc1bb81c50271279e29a84b2915b22bc45649e58b3e240e48189e3920a22a24f0c48d09a5277e4ca88e693bb275c47248c991f623224edc12506e920c63cf883093b310142f649d79222243a4eac33306e9274e2e2860c93a315642cf49cf8aa21d524e6c48d09a1272e48a882b91f620aa4e4c915138f23ec44349c58c86117436549c3869620963cf88249383123426749bf82aa26f640e89bb920a1f3a4dcc3cf0ed923be37c873f11de26de4888900936b266441149b381d2124425949b18a421cfa4d7c8ef0df126b618b81e507cd1e8603b80410f5e23f43d049ab8e2217fc37a83668f7321643c7c0770f1e1ee24d4c51b0b3d269e0b681ca934b083c13549a383d207e403f49a18c861d024cfc673045a17a24cec3230e820d2c4cdc977120d26663cd887e932f0c8c1a54995920a240a4c9c4970e0d264638885b9048e176c2ff88b9118b2444462498f9222209a4c6c319052202643714237800e002c11b420d841a17424c5c199032a01740b8816f1313001403b878111fe1ec23c2c0050f071e143c149878bb62616410898391da22fa4c0c321069525fe482887892fb0014216878311f2217a4bdc5350e9525e6219854c92ef1e4c40f49758e3a1cf24b9c905103920563d788fd102925c6389811709ba131a4b7c24d0d1a17fa4b6c5090aa6167a4b5c3fb0961) (ReplayFast.packedGroup 6 0x7725fec7230aba2ff25e1c6d10d92117c5e14c138e460ed43478756982330142f083eb1129303e342860c981b0c8c1c18b2098171fcc1284c0992be27fc4b24c078d161c243aa4c058c8a300e2dd85da9803120c28284a297ff1a2432286c897fb0edc3ac4bfb87ee179a5fcc70b12b52fde0b685510a0127764ee86c897eb00d40ac4bf382e20e32086c383110620844078823175a0aec15b805f00ba04325f8c2bb056e018414e8bef8efe1ea20c2c185033d1ebe1f48424821b03641918299052e0a7442f88650f0a1e3c2428171021a1eba5f6c3f317d721243d54bd797ae134a5f4c4090d0a182a5f3c85311aa102c1a685fd10e321c44104be58b72185c2ed4be388ce1dfc4334be18cf219ac21a4bdf8c661ac25eec0af02712f6e11d87cc97b328543644bd7826a15fc2674bd589be034c28a84a297a702ec3834bd185c609a25e7c72314cd2f363918bc097970ffc2f34bc98c16183c17286b2978f103c2e28acd0c160b9435982670c66081c2f44bc58eaa27242614bc38d122252533c70b14cd2f06384868b0ead2efe3cc885308192ef638882470c2e2ef22c4c1170902137c40d882304761f4c4cc8588977b16e430045899132162425141c1838207242804bbb874e24c25dcc3a512712ede2aa855d13d52ed601e81db02b12ece14c85c104092ec601d827c975f121408787b2975b0bcc02d82ba975712142514b9d8e1a090c347836301fb272c3ab40eb81fa03ac0064b2181b20d2a548c10b150129ce22f89ea9473103c3058701099d23de1d788f692230a5c4c44905905e21d426348ff85ea1b4247ec6330d6523ee03c831c91f31c341b148f78652090c14b83630dca0e2247ac6a70c1523ce37e84b291e30c8445788ed869623ae4b9882891bf171c38348d986720f5c51c48d780a611e404f48d5864a0c9c3c248d388aa114425b48cb8b7622da45ac5bd116d22ce37e84b4915f0c841b248a586420d8a44ec71d152122663898b9c90831cb4590478d90821e3241fc841107d202642088088fbb21043ee47cb90821f2a3d6c8410f5910b6452842c80ef229403b4005914a0012435c8a510d51e9e45287a690af229442b478791be1e1a425c8df10951fb647c87ec891723e4245489791f2234a448c8f911211fce47c87f28f8f23e43e3485391f2214a3ddc8ff0f75225647f8a728f0323fc3c0484791fe211a3cec8fd0f39222e47e88d8900323f440047d791fa1f5a427c8fd1139210e47e884e815b210c056401d908600723ffc8430ffd2046421881090c723ec431479191f61e42409c905102520d648288348f8322bc3e047af915e1eba048c8af01211e2e457878a90eb22bc44547b791da1eda3cac8ed0f2921ce47688ea90e323b446547ef92221fba276c91109d90b5648882d4840b244410247b392221eca37cc8f50df121be47b86f890c723cc37c481391e21be2318c8d70c611fbe46a86308b8722d42e147ed9166170a276c89509d91f9644c84ec8f83225c276448b90e2122a3dfc87509151ef6439848a8f7721bc245442d90c610b216ac81305a908163f682048f6f1fbc10241b58fca06d2056c7c101591ece3de80ac8f5f1efc05640918f76024203bc7b700ed1e763d780768f331ecc03b401d8f3a00723c8c79100391e563ca801c8f171e6400e40058f1600123c3c78700091e363c680049323185c4c84b9d89b62e7257bc53315ed2a6e3bb8a9a92df1c444b74b21891e2c82540c329150127d602b89f497370f5c5cd49a585ba269259ec2e116792ea63458ba78b7217fa5d2cb110e7d2e8e1e783e6974315bc2d74b9f881e182a5cec481022e131254bc40f16291ed63da80768f8b001454b87c496e714845b94b9b8e661dc241ec83d07791e063c080049733011c1444b97920e1cf241cc84310712e561c5881b106724444194b938b9208525c8c9070e8128b637a85da943b04cc1ba49af945a0dea45bc911135d0c0e189830300fd1f6e00285c30f1a210445b478382ee00143c187da90bb10b434a885d11fe236a22bc051143a05ac22b802700e52e3e09a8374971b1bfc3b64b8b89e613bc3b64b8996921db412c8b878dfe0dca5c2c6a50dbd2e0e111828897032c2c39f4b7f80ae05aa5bec6730bdd2dee18d847b0dbd2de6108870696ef15842af89ea8fcf01dc3d788fd0fcd2dd6353876a96e7037c5a04b718e2e1cfa5b7c40f09a92db63bf884496d70bc417c83bf877e20f641e80768f6b237c3da4b6986422b2a5b3c7170eb12d9635086e08a9b061c2a64123824605925b1c34d16c31ff413c4b5f87d203042534b5d825a13425adc4810945293e1ba83730252293a5acc12502c12d5e12c8372903f1c5c40f4b558dc21b8c22a863308692d4e1d686850ead2d4627884ef099d2d3e227844b0835273e34289ce969b0f341e5807e96972c643c98348942f0c5450b4b498ede1db437f863d06e609743584b4787b60f7403f4b45825a05a250ec051013d25e6218897890ff21fc50e87428a9f120426345498a9e10bc2a447c3809e1f0a5a1c6eb0dd22cba5a0c81f06952a3608584d0903f207c546873e967f17142e386b6967b18fc1544b3b863201541474b3986460d3a59bc4870aa6130a59ac7170eea1d623bec8fd0efa0012424c8f910912cce02b828e8f4b23e43d24a0d8b3e221e50688869663)) (q (ReplayFast.packedGroup 6 0x36860df81389b3f03d425c4d9d8ad61cc43b64d9b8676098c1bb4d9982ca00840b44d97804a101a6cac82312ee26644838ba49b2714846394d9181be03444914d8f8a362792594c71716512bc619e8af09b1b25cc4ca83490de21d026c5c503165d3626191871d172a0d226c3c6750cce10d26c2c40f0c2130ee3988c3a9b07125c05885009b032c4439d4d7f864e03141a64d7d8e32192c39e4c518b7631426bdc315060a2d3403f812906f128060928a009af32c5c51a4d3b8a1e34ea6bbc7291aca28ec55083d1153d1df63be884507e135d635683d10ed535ce09481689ae305ac0dc81668fe717742ed843f07e107be3f9879883c307bc0f04d6f8d36172c5cf4d6d862e0a2a6b5c69b0b9618320f0c1e100fd35a62e28acd19022e7a54fcb651aca2a7a6b3c08901161b424f0c40f13c13596350876903921daa6b1c6ed0e81358618686da9abf1c64327873c9abb07341f349dd8c2a27726adc8bf152526fe26d8117064203644df8b209ab3227c2b24d57822e1e7c4188157034a2c0a6aac243047e26226a9c1c7026d35464c788c506ce1804085840909a5353e2b784cf09aa1bf424a8137038a1db26a6c4df0a26167a6a5c4ef16a9352637b84c69a8f05546a2c0c701ae1e026a1cc9d06cd27765e0868b13b903f6386860f0c1608f434280fd114935064eb8c8c9a7f17142e4826a9a7b141c69dc71b0e7d110e39f873d0886141c42f4887910e166a69cc55b0aa627aa69bc2f5160d34d632889bb0ff225cc45d8a2d945a0d2254cc65115312e360dc81bd17192c1e5838742965b03645968d33921a241c412887b14352cb606c8a7f0e7e2c843778b2c9a631dcc5494d2f8c3609e2696c5c50bce0fa452683509a57191c38c873c9a530fec2f74d278d1e1a244f54b1f8902144c58f4d258902036458949e593ca1cfa691c021005a0a32690c02500620a3268fc1d71351347628184b0910f221c2614afd8c2a1c243458afc975318545d44d1b881a2cda68ccc8d1392132268bc3e90bb12e365c683749a2b0cec131837a9a27134c26781c71a2302bc09b4d0f889e101a676c82f105621d448a8cec93c7278c2cf4d0d8f3a1ea40304d0b82d63426057813c9a0f1c0c1ba4cff8e3e33fa682c4810985340e24684b09a031a2c5e0875b0e3e2eda67fc72113d533f62e5870699f703e425a802502cd33e629684b299ef1c843aa4cf587fa2a92539c46314e533ce08b84dd16061bdc2624cf18de6177a677c6e30db20b6c35b4ced898a1bbc5334ceb8caa1b2253cc77714f133a628a8ce78902128c2618ce592fe2212671c0d911e1338645b881a99bf101401685ee99bb172410f8a2899b7075c0a94aab95560d9a66cc3fb0969335e5748c2a99ab1cac3834cd387260e640bf4cd189be0c8406c837f199f2c4c666c9b506952c2e0698521161626c2665c2e305ca1daa664c8510815331e235845a998b0b746624cc1802a330263ecb0318fa2262662c20f05510c1e18c830699870ccc1b94a5186722942660ca4d069932fe2058cbd90a6217a65dc5ff0bfa09143dcc7b9081532e60dc8136996f02e409e4cb58422099a659c5270ad616ba658c8b3089e23ca657c03b019e0562656cb4d19570dcc1ba82651561300e3268c0299530ccc1bb4ca7890e12244be49e1825a2782652c33b19470cf40064ca1822a04444c44c9f85ea19545764c9d86560cb43c04c9b8d4a15bc4d185b299330fec2f58c978e0212d2506c4df141a226264ac6fd099d324e54989df93be1b223e8c7d111553246641865f191f260c484873c991b1c2c2ac875499171cf44ef86c699131944643c73d13360d225f4c70b0476275c2618be90ea931a61c08c6898bf034c2908c5f136130366068c85933628c2641c65f0bb53206172826695df2bbc0aa47dd871602a4313c3890716189c0bbc1770fba219263fc65905ea2c2263ec875105d31ee0998495146d282626d8a0898f3137c2898c5f0e7531de199835498eb0cdc19a800c98e7136c5ad4c7189be118c0ed8a5298df18a445b4c6d82de073c0ca49ed8da21b24231845f13d931ae207860b0c1e2f5c17284330d6531a61d98329179e272c5814c6789be2c4a632c3b1075e1e62631c497066e1c1a630c173182d317e483887b09513176483887b0941316e016800c8347068c0d8859e98b3236c34a4c57834a0d9262ac2d1059209e24d8c71d13612b661948ad8985b0ca40898c2c98a708f41b94c5190be16f43c24c4f8b9a098c306481987661d5a17fc81905fd31360e9811302ad312e344875698930f3c1ba4c4783520e2a622c51d0cae1cea621c7db116d310660f83f2987f16f42ed4c3d8b8a17a261dc4930e0d30e634385fc986f08ec2634c35847e09e2619c40b0c0130c62e485ec985f01ac22d484f908a213c2b34c2d87620d92608cc051822194c44a4c2b8cde1d2a614c2f30501309e01e81d502b130961918b2098470eec1dc87b0984307642d24bc38da22f0c23187b08a0b14142cf443b887610e425448b590ca1dfc3c68845065e22d41f94c1f80760a0260ec43d1129226e22f85110b3510f6251843d094914963c4889b0a49306e24181730a1a13b460cc48309ce128a60bc4830a0a15542764c15890212143e2c7c502411f9e3ce87b1108a1e0424284a3094a10f41f941a7834a069c3ac41dd8fce) (ReplayFast.packedGroup 6 0x303e11e8c0e854b0a94334869b0c8138a628a80df0902136459746398e6a18e41c94e27992e179a712ca7b07f6325a711c52d0e95388602881609a6b186c69a4ce386fe338a6dbc7731b6d34061be8b0e975f031c5d749e7891a279a046c5130eea1c5c39f890113ae323426c823b09021c2c2ac84c3120e21ec250890b115a299c1698a89035e167c2cd808d0f32214c20684390f3a219c345846697871ddc5e14cf38eee3402660c71319e5324e0708cc098371dcc64947278e4e306a5e2c70b178923b61bf88ec9b9f1dcc6e74dfd8e0237f258fc4d9163d2a6630c8a989aff0e0c6bf4d5b8ee6356a4dfc37f137d2e361ee8b8c9a4b137c6924e1f86fa2602630c72718c12ece1978bb2975f0cb45d74dab8e1a36aa60bc721182d38762e28bfa9c3719c45fd4e059c0a24da70cc66f148923d62e588f49873120c242878d1871385e107826898732164432840b187123b619080d911da0d9a437cb03106221ba70ac0870f41384e27785829c2335c409e4e0f8ef21d0a706c11709ba336a705c64314f5377637789709ba722fc3a04cd38c861d0a651c99b0e85281603c8051027a05a2357c957091a256a2c3c393037e334a10ac4cd083904ce49a8e05126e161c4b0821512a20f0c19c86af10c20dd46ff8133001a08ac70346af926a250c10a89511c0a24dc2c389610eee161435c895b0e161564502896308221a2c35789131be22c161cd89668d5f256c1e1897f160a328c10d822b001a374c18a8055083e026c1f34215928624d470289370b0e25843bb85850d721c8c357821512b628144b18411180e244c4bf8b051946377402a84209bbb08ac10d8e0a99470fa41fd8ddd12ad2c1609f82bf19462c14705cdd30019377606c8a089ba72d343e182591b4d328e1ff8da11ba617ba3e1c7c319460dca10ac6af0e46250c49a8e05126e161c4b087770f72258c10a8c0704b2095448d882510723774703c2bf1b4e3804006870315a53776191822b001a0cf4099849506ea0eb41c5816d017e3466060834e8d5f250c49a8e05126e161c4b087770aa215644ad87b9042a0954357822b001a2bc6099849509a11abe7028937126a1ddc4a1858712c215644ad87b9042a09642a886af1c021c141b784d08d5f381449b82bf862a368a10ac96306460e1435c874d057e0cec430821b0b920eb410a8bcd0526246c41c8a86857f2bc4006822b17322d341bc813506e601fc38186af057d2e6618a8b98857f08ac18283cb05d20a2401285ed0c720afc15546af84561ad435783050c660a2401285ec970703fc00648c987861d7619c83728b0f161c3bb8a0512c61c2434586151a32229c45c8dfb12721d744ad84dd07460e944988d1f12cd1d764b1870917061d7446489151be2382268cc9d70eaa37c4391896715fb0e6c4a84a0584ba1ee44ad84dd140a29e65a68055062a0a3a502c70b06f20dcc08587030672183c306895108121a143918d188f73097450245878ab215744ad8ddd0b0e2e0c49c87b912c628162078a050c1e0c541828a788f731ddc34586151bf6285445c88bd08c623144748afd1c0e1ee22c3c777047a09744b187090d1618546d488c7118a22ec4ca88e51bf61b1c49c85870e8638261d289669bbb194432a8ddb9772259a5c1c30b15e2376c006804f1705376e4308ddb14d9281612e8ddd140932fe2ac8555197d3776381825d1bb9381e32a82ef0d912a9e1fd8aa69c0b0e0c4a14a798e06380250ac6551bf6285453c4e0387d2190c63c4e01969a2e3c03f4dff867209641ea83729bfb12c4259802f015e00326fdc6551b75011e18a8047052124d64a1837f129924ce49a893b070224ca49ac37f070624d26fcc0090042348c01782910bd60b642e2826a94b7296c5e64daf9b5e244a582c00b160937de3488df5853a1fba26bc4950266135a6becd7d088537ce1bb81c506e537c638b87750ea936ce3718db30dc137be343829d0c6137b6240852101a62c326f5c4990e0d2bee32a8afb1b7537a619e813885870b0c1d54de78922379438283549bcb0864113800c8bb312d425983e90a06176445f87429207075c28d85a512061d0a6f1c0b711b1378612c83db06e5323e3288c8f1b81377e1458023051d2c1619d8b048447088c1484861867621820a1c4dd0eea050a6d0c04f07fe107a6cacd95170102de05b8da09bbb0dcc1478ddb80aa2d324eec7090d16194430a89dd0d920eb44728373118a08f46d449cf881e2e7c4e784ce9bb31d4c2d04dd7809e375611582909ba7113423e49dd8e2e19444ee41438e1615640a14dd187662f3a6e7c651192521fe069852110fe128a0a3c0d30a422e020a1c4811ba2051c0a18dcf1625374626e85130b3e229c454823b12fe2a240a08c729ab719446ad8dc09b2b1bdc6ca834e9b9f33945444dcd881e10826e5c4b31b9303bc0064dc78902034c290865f161937165248bd49b870f44352876a9b8319446dd4dbf8e1a308c3d88dbd8aba1d6224fc73b120e22f42ef849f11dd36ee2dc86150bb536e632186e29b6f194438b8db697531c245d44da7867a369a6dbc73b1b5b1c246d64da7969a369c03f4db580fe295c1f381bd0ed936ce31986b69b63146c0eb89e49b5f265451a4dad8d1624044628da89b570ca41d9836a9b5316e430a85fe9b4f04bc1ba4da580ae0a426d1c0550521))) (q (q (ReplayFast.packedGroup 6 0x1ccc3978731144a254421a85030a8210dc65889311cda0d2406081d70c96208c41087e11306282c0ca8ead0bb901a64f389690e2225341e7895713fe3b144b28ecd12c2185c4b386e70dd6289c75a876d0d3a020423c8e6d069215d421a86430cba197c411882107ea24e43f0898300d2177422d8541126203440eb8a0b0032018c5f587f29c57103c3508e2a9d9b12344b58ea512c61c444a683cf171635dc75a86fb0e5e3b2e70d84349aef0c6c23c8b5493ff12344f389690dd61ca475d89ff12c20d3441089831d8e25946bb89630e22185c4a68a25144e14fc296869d08693b1e74e8bb89b17257c4ad8d8b1d8d3b26297854108693b1e4f3896912b61c4c4a683cf0e1e258c4af8ec512ca1a84513876f0dfe1cc42be81c706e93b164b386e50dd61de45a08c8912c1362e4f389690e2625341e7870f12c613741a286eb147625941d283a7127224c41a480d103ae208c41087d31306054c74e810b12c234542e28abd07f608cc53d802d157e2f82532c33914c9335e37486eb1b16335a5cace67069127a613189e8956b1a8436c497b92b617c42078ab51a9d0e4639486e50dd625ec5f08d9d0ad621041d6816d07220d245ca89509d870ff425c4ec18e660ce43834b4189361b9437583fb1d82258c38786af12d612d428180c116813b0637286eb0b8a29ec3218c869d7f19d423586d89d7712341fd896b1d7612d429f852d12c610d45f087110b8e237c4a685ed1d7b0cec19e8c5a9d77171453d8be11d73123c296896a9d6f279c4b44eb5968e1db43b5857b0d4a01fa759c4ef0ed13ac610382669d5f1a843064ead803205cc5b687f28bb3393c2ec890d0182270a6a9cd53099d3aae246896a9d5317143398a7a930f261c1a44dcd809e0fe46e6446d80920fe423684248807100c25c4ea387f2106a4f3c70d129a1c244b189e7126e1c2c3dc895a94d312c401784b293ff03040688a691261279e75189e712ca1c2c4ff895b0e123a9e4b18ea59ade103c4e08b4f09de10d2751c9ff0e12258c385895b0e1a253424d86af13ce25946b78c7b081e31ac4e04e0b87fa106a635c4b3096200bc1fa8ca5001a10d42e68bd789f21c1a4f3cc6b12c20e0c37286eb13ce1dcc64449e78e1627fc38687090e9a279a512c6e70dd612c451284b293cf259c24d86af129a256c4b18bd70a6a279c258481f903e0d22152c5cb0e6a0a92512c0c107d22892635c9ff07061c2437289630b8a31ac75185031d4a25dc4838e0b0e813a9637583489d471c2c4ff849b0d5e25aa635c70b13fe126c38687090e9a259c635853517ad31ae386894d0e161c244b189ff0ba63a8c4b28c6b156a257a751ce1918561004750c72b0e5a10d2635c5850d721c244ff849b0e161c343a68c6a9d3f1b9c375861b0ca2261c1a64e8f821629424ffc3830dd21bac4ab80d913fe259c747895f069a208c4cc8bd517753a763738e9c9d1f27fc4b38bb901b20e0c375834d13fe259c386894d0e16256c38489631042260c7478ab592c2256c4b18e97081e098c55a8c7b001a2f841ff8a449d1f09b409f86e71d1e259474ec6551d37186c2ed49ff81b21c2c4ad870912c60e0c136813f0dd21bac59088231332319c4af89ff0ee62594747c40f1ade11d455a8e8f086a108c1fc844f14be025402c49ff8dd2036437583831642208c4cc8c6712be25dc48387390dca2dcc5498b711262140c0f88e9b13fe396a74dc6e901b21bac1c18b2110462664633895f0dca2dcc49881f112ee241c5b885031526190c386894d0e16256c38489630ba63a5c4ff8c7b04c62594006865907fe24e411785ee99ab03444e149e793ce00bc63d840f07ea003455a84350676173466a4e9987fe0032747c47508352f5e4b1895b129a1abc4ab840f1d1e27045eb84f909de1c1c25884b3005e329274bc96312b62b344b04e9587f612e2635c96312b6253435789571d1e31aa749c52d1d2314fc21a47f38dce1fca747c5cd0e02103c51b89c117ae13bc6fe4ced8ab233b2610c46318413a363c688589d17031406a878c965b144c5964ce3822e338a744c6570e853a1e32b85230e853a166aa83669d07196439e4e4b9c960d42740c1ef04a139fe3778c069cfb087c1188e7b8922003273cc39512a128be517873a9cef16f410249bd82aa26f470f4e75841e099a739c32315f90dde09283769ce300fc3d2879891f30ca447c4aed86fa2bb2737c37d04f92da61be8b68865b0cb408783669cdb2a0c5f24bd98caa37ec30a8bd89cd706bc0a94e69848e2d8a1b4c61b07de39521b0c3690dd60d82733c82112ee260c4838ac89bd7103c6f54e6584c60dca731c37d129934ce06c851309be34cc39d4e61937a054a72fc0cd0f01397606c89249cb725844b2865112cd299e38b8a669caf19b472b4e5986422c0a72bc67d0869395632885e09ca70fd42a084b09ca30ff407f84b49c9f1b9439e48f9876623e2726c973132a29fc1a54e4b81b62352724c9bd06a1031e0638baa9c8f144c6064e458dc2113436d4e378a2638da721c5130951390632f8a189c7f1a743b74e3d8eb20b4c3aa4e3b83b600f40ab4e3980ee23826c0c97f132a360250dc97f143538de32f8e329c6b19942f44e338e3a2ce44cd87409c6315bc2d9809914ad38be3da87c9024138b632e85170e8538ae308860b0df617345138d7504cd) (ReplayFast.packedGroup 6 0x28fc5f689c09877049c0b34bef84562e0e10d800c948708945214b4787ee17aa560c5c51ad22b34108820718762f8461e4a6182ca05ac095805100fd001634c800511c1291e07880e500190b0e25d851312ae1abc16149e784c6183a4d1c255148d22ce022816a8f872d1c65541eb80a607aa236c05300fd07ae0f5816a8723277c39e42c38a06146c25982ad81ea24c2033cc5d16e1009e1a289e700ce24d47028969079e0e44387802714de1bfc6f08e0113462b02013c067068a24d470289e712d20f3c43083910e1e2d04007813f0dd21b944af87c312c2009c4ab80d909be0ab44b3851318ce2c344408e5b0cba192c32f87e3062e2e8c49c81cd171a0e8c1cb893103f6254450581950102018c0b98bee855b009c4ab80d912be1ba437583a71b8a24c2013c7c300ce257c1a2893513ce25a470283910e1e258c530848d079e21845a083fd08da1bfc399872f0e6222cc6f08e011ca229a41568435004e00b418a8455058511b61e7886116821db4513857517063ad434e846d08692e0e4b389610dca25945bdc779191d29860338345126a279c4b487c312c20e444b1870f079e1bac39483a5074e1db45138939126215d4068834f1042260c53047c380ce0d1449a89e712d20f3c70283910f861c3a5a1c5750ed91f0e4308b4104561f0c12c8e069683329450e800c8723019c1a289351c0a1ee403389e712d20d147028935079e09741bc813f06e60cf409c81c71681019e1c8806713ce25a45a1870f12c615bc388894d079e1db437f8de11c02268c18a8ba296870e444f3896900ce04fc5bd856f16822d0a5bdc95b0e26253412e83cf16820de41b985731bd12d0612e83cf170e1db256bc0ed1705289635385cb0c250e461c8895701b2257c26f8a2494bf144c28a8d8a8a8b14c42a284348bb319ac2f6439187221c3c75b895f12c6297c5a080670e2225342ec8b7b0dfe1cbc3988de11c0210d46bb8ad696f7019c388894d0bb20c5c75a8a2700aa11e437182bf0d3a109416083f50d0517664b08967091a1b9c37589651cb61de430a85d896830e4475b8a5f12ce257c3878ecd16821de44b24a5f92c61c444a683cf0e1e1bac39483a7074a289c3b68931127215d4068834b1042260c52f896114c337ec4b28d870d3a3a4451e4a5f8e523aec387c95b0e1e258a3b2c25d0ec3377c652439196f63adc4af8a610ec21d944a6813f07221a84246840f1a26297a1c8c96712ca396c3bc8e4f121a20944c080c101a224c4246840f072212cc47a8c6b8a5e10d2530c13f0eca29825f6c57508692986246840f07f6344c25a476594c2019a3b0c13f0ec21d925bdceb700ce04fc4ad8713129a09741e7837306f21bfc19e8139038e1db246fc72f11bd298612e848d18f6103c267860f11ea15d42e6800d1b9a10d252fcb9f1d4a29823b2c48d081e133c68988f50aea3a442594761891a103c63d84cf11ea15d47488c6a872312347294069892a1c1a033c93700d20e440338eb70ec2140c39c86e50dd625843b283cf14ae25343888963069225dc48387410c86396c3508b7a8ecb36743b2895b0ade29bc3b7872f086a14cc225895701b23a7c64d89648ec301a475b8761079e0f444a689a30e262e844ad476180d23adc6ce8067072225843b2895b0ade29bc397876108691d966ce870f0e26258c4a6876501a224c40f88bed086a036452f4bed8e5e333a3b2c713129a1c3c4b18d9d1d3e25943508ead0ede1cbc2b98435030b2a84722406780d23adc1c880670e5e1cc421a81850eca0f4452b89a308e216ca0c2c39100d23adc033872f0e6210d437f86fb030a258c388870f129a256c2b7876f1c361ac4571c2e506e51d8623485ac830b0e440348eb700ce1cbc3988435030a15bc3b786ad13461d844bdc44b0b651d862b7876f0d5a268c5d04185872201a475b8cb301b2019c3998951132e208c4cc872f0e6210d437d83450dd2256c38984db18e628244a6897b0a060fa449881f108d234b42f585b10cfa11642b98761189e08cc003802d0309019e09f8067079e2534388871312c62d0c4ad4067996603642e986e90dd629bc6ce876d0ed6256c2b9870f09b6258c4bd8d750d421a9c498807f12ca10d429d808100ce11c421b83f708b6190c33e893906920bd441188211332203c57182bb00322fb40304cb3827e255c66a895b0d5e32cc3978731086a10042998d02996715bc2688a6f079e0f4c1e88137134602e45d08cb311be14cc21a4cd592ae1c4c4a683cf1b3a335437e872f086a100429984b099ab1c4c4a683cf1b3a1c3c4b18a271aea1a9c21a89a314bf255c2998a5e92f71ba43758ed0872301a475b8391027e259c4b0872912f6256c53783cf129a1c444b18b43881e353a4bdc70f12c61ca4389894d1d5a259437583a71d8e24c466a88c28723174c4f3813f12d2259c394839112ae0e9c4988b4309b625ec4ad896314de1c441e7894c968703644f3896919ae2d0c4b285030a1a28f4321867b073624e44a882f502193b462908b2e9d9f145c39d4ec588ce166a200c40108693ab63508a26999f1a9c513406992be333c0344d8b9776259a667c4df01b2289637486eb144a333c4b34a25968627fe28a8bba80d3257c4ab80691b151fce2e4870680d3255c24689e712d21b9c37589ff12ce3b144b28ecd12c238ac4b1861700d2)) (q (ReplayFast.packedGroup 6 0xc1c6d1807e968321845a04f01804605aa77fc12b02d13bf6028816a9df7147c1f584a095b7102456d4ef98a161cfa6e7c68b0c2a373a77bc6591deb1a2c60d4ef39bca24da607c98f13ae23e4607875694eb087c53a4ef186522542075c0eb126127264e48a849dd7035c7754eef8ce61b8a5edc54f17b60552008c0111a1938ae06c84df0a26286c45481db1c562072776c9eb107a3ba46004ec58f1e2edc4368ec4859f0b3c2ff4eeb80760562774c8811dcf20944c04ee587d612a2771c6f1069d393e2e385e8864f0c9c7274ee191aa0d2276fc7210aaa1d62651c3490cbe328a76ec3fb157a39f673e84b49db703e44fe4ed98a9e21442064ed7866e039c1aa45d98b8e176276ac349133628d267cc48f19f13b3611e8daa9d5b059c0858daa99e322f443d8cf10941293607083ef149a3ab2763c0e107de3ab475dc9b50951393e0668e4e9d5b03841a64e9f8d162f6274cc0e7024e015c0b34e8d802e038a73fc3ff0bdd33f63458cfc9ccb1204242811e975703345d54e518e4623e44e5875893270d044c94e4f890a2cba5d3c247174d392e12388f89c63283c01884209c57022c2d24a41881e17145e38dcd1481385e06f89809bc33a3420640018002047a6e6c60f0c16081c6404d8f87de17726a7c231043e003268cc4d912ad33f646289d70bfe1bb46034cfb9cfe1312674c05713f1268e4b0842113463a62665c0f900191be63db86f8930f1bc437689869953171c3204c8388f2108a62dc1af0989311e199812d1722366c5374bf989fa12625f6c51b1c992f462dc861719052e861fd841a972304b40b38165012a06ea282ce931255131e2aa85048147122405184c696eb037c6744b65811a259a5adcbd119512bde06f8e290de22c7a50dc97314352b0e16e8e168cf719ec6184ac18a2a037c5ad4ab38ab23412552ce4b069129be07380f70019298671e885d0ea928ee38b8d8e87ab09941ea837a944b26d41a847dd988e1f724f4c72b19f9279e2e689e692f7008c018841e8dd7002c4f446e581de040c00644cd97f225a210ac12d19f60032108c72f0e6210d20c2c66d0bd901162028aa4804f009c49280450e1e258c384871112d225341e7812d06ea0de437f833b0eda332c134857b02bb2b0c03f4045804e249402289671d7625a426681f303da07dc0f28cd714ae24c44af86ad1aea08443b786fb0dfa1ccc39884350afa25440ae818512c905762a8851b039a1de4595890b115a168422e840f146e184c093815d04c208541fc800c899b2b0475d8969099a259435086e514ae0f8423c8b648dcb28ec1f344cd899a25845608ebb12d201144b38027124a19444bd83c912a21b944af8ba11c62140c0b580c11c651b9602289671d7625a44bd83d1099a25843288027124a2b046f086e50dd61de4728873d126e243453088251a3125ee5608ebb12d20844512843514de257c2b7897b174129be5378ebb12d208445608a25086a009c4928de1099a258402289670ef2394449b840f00ae37345074a6f9d7625a41088ac1144a10d40228967099a25843288e650ef2257c57b8a6e899b009c4928ebb12d22b0426683d3156528ee550857b0edd133675d896904222b04512843507ce009c4928de10ba612ec2f88e9714760a1c74f812b09992d0e1cc895095833aec4b4895b0e2625341e783e7008a259c01389250dca1bac6a781250252377c40a8aa1009a24e44b2816b0cb2030407c80f1069e255c49889770a422e42559c5c5081e3a7c5cf88f514761d9c55984349477103c1fb8420944b1cc45a144cd8b8a174c4ad85f11d2e28dc6b48207092617ac1fb843484231cbc5ba4045868a009c4928ecd0e5235d466b8c5b129a1c4c108849b12b6133452b8a25024e011449b8a61074e04240168046808b009c4928ecd0e5235d466b804512c2316c4a686eb1cc60d24136871312b620844c18e2a944b009c66a8924899b316c4a6871312b6009c4928ecd0e5235d466b804512c20f9c51d876d1daa0e944b2857b02d624e450b80c1126e2b0470f421192b61ca44ab86af17da1a9c2e5876b0ed21c1c1e48a37024e13341a18211144938ae7638e2b12c9316e01389251d9a1ca46ba8cd7008a25841d28939074e24c47568965079e0f9c3758d4f1c9e04a44ab8a1701be24dc1a78ac1930a3a72022cc5b1d9a1ca46ba8027124a01144a6871312b63b5c095807f00a22b0262dc045129a1c4c4ad8027124a3b5c093812b02d62b0450b8a5518b60a42560cecd129a1c4c560895a9daf011401389251d9a2534389895b0e5235d40b48ed507a63a7a76ac3e70eda025c2bd807e9da7196c02f82ba808b3b3401389250e520f3c2e28d751a9e04940948ddf00fe01140b5802f005a17aa766c9691d77009c492870d129a1c2c4ad812d1d6e353c0b4805316993ade0f98b4d1a9d3ad618d86e29d4b09746bd828e9d3f17145668b9f00a60b9403f4e9181822c7a732c027124a37844b086e50dd6394449b873d121a2094729cd1916fd394637286eb1cc6322258bcb170e79393e1e78d4f024a377c07c804d02d537861e7812d1a9d377e6528e65001937162028d9d845e17b26a7c37506f232941328d2d9b32335e0f981e500fd33560298168999f04b45284cb380a605aa655c9390cee19a421a4c9b8ce2199421a4bed8e52123474984b1081e) (ReplayFast.packedGroup 6 0xbe436848c1921623047b34fd593322c427e9c1ed16fd3f4660289ea9e631c6c7984d378cb234da4dac9b5167137560258dd49f9f0c8c1c6444388863f3677080d506a1334e06080f906a227f44bb85e7120e334a4fdc33713f53f2e38d85070e753f2632c88fe9f8f0bd460f49ef8e4627ba7e2c98f15b21e643c28baf82e22eba7e1c113039e054a7e0c1d503313efe2de823f053208127dec51514552d660738b5896b70ccc005812516b60dd2542c3b7150926de1c589b70e79378672b8c309593265445d8ac88223131426181111bc13cde0eb8f3695a322ec4ca8ad09db3006c1f94d9f8a820fd46cf4af580ae0a32229c1111db1101e27d8af4805700ac22984069f7703647744fb9804e0c8c39188b69f6f08ac02347658eca2bca501c2f5069e280c15d4fb5892a049c2694fb38a361de47cf4fb1879e276a6e9cdd317a12446391838b150e05bc0b889109b5f1dd46d78a669ba7197c6e94faf94ce3eb64898995165132e607d816482b7056c0578cb8970725141a44abb9db62aec5c14fab926a045c7954fa9847a2292404c3f1054620244264fa78e02173c79f4cfb8cc20aec22085e0972b1c2c11d89d719f52c5e5ca89870dea2c5a7d2c68d048a180a13fc2f904fd206639188189f471c7445b4f578eea3b52742c0d11c1928363ba8a0c9bd70ca46168e849b67025c6c9c07b08f236ca511ca23069d319e6c98dea941b144c38687170ab212044e48117141a22641dd83b903b6223444287b1106225fc63380d71ead28ee0eb8a3a9f430be417889ea9f3f19643a14f9d909221a27cdc47f09a12e964bf899517493e6623c86e09f2f1cd43834f958ab213225b0c32106fa091c5b08348835b0edc1c581ad0eb13e4e6af87430a2e217a538c33314e13d2632f8a35121a241c41288bd1e920d22596c4df165937ae0698e0c871f002c2e68dea85bf0e3c16f82a69f2302247374ee3876a0e2416687569ccf323c7338ee29f1f0d3c45e86f51d3519fe21784330cfd3e360eb851b0cbe1c743a0890d0fc620445d6898b1f170a5c17682b69f1310bc21986829f0f1314261811d177d3e1617a8d2e9f070c845b94f818eaa1d6c1638cfe8887357c2214a1d86662872564c65f1591384670881669eff04940b24f7d9a9e2af27bdc1b902713de611482909eb306c44574e399c721a5a46cc7331eb223627bbc703067a2aec0064f7584ba2bcc381860e9c9f19b47274f738e3a2542797c33d143939867308980880310047974f719462266c4cb4f6f88962d527b6c4550d013dae2dc83e90bbd3d767ae89809ed3124c2ba84d09ecf1cec3768e9a9dcb09041024d938f9e25fc6a4c0d31b25338623c86e2888f066422387408a231444772494586420c8c4a242d5852e0b5260ec7131a9121be02a841e8c5f1c7467045798af21db2101c713040515961eb837284071c7426d8481022e0ca41b28c7d10de20a441a897f0712080c1c544eb8ce21b62101c4eb035a18bc1018565113e351460e4f6586462cba51fca3f0cf2291231fc63f05c21ac27b1c483094519de1208bb288e714540ca431388e60c4c33b4e6b834a39aa7abcd45193a3d5c4094f61886a10dc4f54f5f81b23c2c26d8f5d822e39827adc81b047622627a8ce5712710c1e1838f5093e313ec4f84f59967a1daa662c63f19893d5e373820106cd3c6638d850b1e313d562a888989d1314747444ef98e363be27a9c32f05322a1a7a8c055013d3d3e1688756831b06340c484a299c30c8c67089969e6b0fdc79a4f4d86662b927a5c36306ca093412588789e931bd42ef49d189ba27427a3c40908393d160778d4e9e8729d46a78e7f00193d06240887e9393045c26e855913913cfe2588f3d87ea10d279dc3fb0842106c04c80590043008c0108c989e731c042e68f2899db2ca40688f0499831c5c3ea4a858e4605bc2ae8a85071527266768b031392330279bc0d115ff2bfc1a84f358ce217ba799c6630c9e2192798c50b09062e02797c6710bcd3cb639b87069a93045c6a44c0f8e1a303a6a4c98f04763522795c0d111e119de33b86e29a9335245814f2994d2372a273c4e7090e130a6bcc65f1af138d62e38e34999703a46654edb87f628a476d8c989e4f3c9c4d9800c84bf097c1bc4ec381f23b0a793c40501f212e2792c5c5187a179c4f38f2380620032790c0c119f13c7e68088eb16d122ce07c88b29e3b185c2dc85dd117e1cfa78dc0f704620d525fcc1a9015238ba05ec0bd17f13c6624187c09873120461c4e5f81c2397a51dc775147539463868e5096eb009c5ba4def8c9237ba5d3c711174d2b0626c8ac095671364559467b843a19ea61cc6e918712f9e0138be690df1c4c43749dd8ee627725cec3b9173933f63848cfc9ca30ecc7284011810600425bac4d916e9085624682149bdf1c946f74df9845637e250ac615142923c601388f0974f185c5d34b298eea2ca2559c70b15651bae19d86ea99c71c4c67148ed804e23b2533c77514cd38860f98e20915f009c45748a5804e22921eac33907a939d616e8e74948717145214f178de6129a78ac13500fd3c4e28f805f032d3c4664e83649e1f18d42e84f0d921e3092785c321164130de40d848109b630da784c6431525093e0ff824e9e0f0fa42534f0593360d42781c6e10dc6199c35b4da3860e368c12c828a9b47)))) (q (q (q (ReplayFast.packedGroup 6 0x15b42d844ff89ee2f5a27ec4fd09fe1c1a832c1e900fd418e02b81f702d20f9c0958a16a0c311dc0fc85b2a0bf15cc3b7505d881e106a82dc475083541661148ed6a0af15c403f846d08ee108a82ac5330b69414e23a8569081e35bc79e841aa0a307dc0b2504f88ea03ec0fb81650b6a071c293904d95422d52825c4ef09ee12c2146c2570519412623d8a56a08f171453d5045881e133a821c4750dc541062d685b5037a07e481fc07f15421a8c3704f8783ee16d26f5c3811bd53d2e3888f4a941b1c4c7c34143828628327ddc37f1f753eae1a28faa9183194446049b78e3a26da771c7231dc506b639181ac9ebb0dfc7ae4c898e3a3222730c37f1cc1100621784008c5f009c31749c98e262722742c37f1d093e9630c8fa49f2b1c2c7ca48d987ae23627afc37f1ebd0c1e03c830690331c3440c49ef8e1a27ba72cc37f1cb113ae23584ea9e170dfc7854cc18ee633024afc07b19ad1616384896883f716140fd454b8b0a152a2a3c5850a8d11f62c2847c8aff16142bf457d8b0a15f22c0c5850b0115262c285488b6716cc4af45b18b62257a2d7c5af12bd16b62d6895e8b6b16d44af41f583ea257a0fcc1f912bd078e0f1895e83cf079c4af41e983d2257a2b4c56912bd14ae295895e8a5314a44af45278a4e257a0fbc1f712bd16ae2d5895e88e311c44af447b88f6257a23bc47712bd11d623a895e8b5316a44af45a78b4e257a2b8c57112bd15ce2b9895e8adb15b44af456b8ad6257a2b7c56f12bd11be237895e8a6714cc4af453b8a76257a29cc53912bd11a6234895e8a6f14dc4af453d8a7a257a29ac53512bd07c60f8895e95731a6c55c503d8cd629ea81dc6791c39401637e872b0e5a401281cc40f0c1d40de1128c3c90e334044388ba68ffb1ff47fa5035862e2cca819d02d14f540c618f83230e0e1cdc4a84e6b8c162f243198a44981f0ecc6074dbd9cd636f2817c41309692ad62358ab4a05b0fec4fe4adb815e02cc1bd8adb09a540ae328861b162d3b861a880e11dc1403e58c900e95bf335c12c8adf144115e63988578a053103c68950278646207a812c2e504d5408e07d835486ef0cf41bb502184d20dca10cc21904ae35b280fc43907e23e7423246138d0a184a57ac25715e93e8e1948fa29dfb07cc77e4a9f95422a7a80ec1f319593a9602b8ea4a0371bfc1ba4b3b867215923b2c25d062e2cec5a68764a0330b4c34b444f889e112c2124ce987f63b6c674821b04561044006848d01d212d2768c0df1da1405e2e4800ca02b171475750138b8a1c1a808c5210e85403e3c9834ea01b3c8c25a4a2f8a4228bc6a44f7d9efa03bc76e500b881e3ed2804c66f18793c6e1998f1aa00f1a843b4457994ae15e403f50059d263cfa70cc3fb1c31400e39585cb0d361902800c66b154d3ffe7a989109ffb1c1466b81f30796293a7fdc5cd06761c1a7fccb4d07cd3fde52b876c9feb0bd413c48af875a042c4574ff386fa327a5a9c263189e2d4c1b94ff184b601fa7f7c02d020939c6123837d0642009c1b38b69035e2b1c73782c7011239c251dc55914753d3e7a788a4880711542014fed85b2099a7f5cca5025a36620d3c55d034e167a66dc0d119b5053e01a814e90df11e44374fe981a226026a9cd5309a53f9e2a8875e88871c5c2214fe58d4a0f443b74fe38a42037c6d9834f104625dc4cc89071fb32c443a04db38de21bdc58645f18be23f626c9c5f11b252d6e2f88b5a92c717c46d9463f8be218fa3b2c76512c50e3e1c789629efb3df44b14eaf9d5e258a5efc5f117bd3dd67ba8962947f28fc4b14c0f981e258a79ccf3912c52ade55b89629e0717c47814a399472258a792cf2512c53c3e2f88f0e95e72bcc4b14a439486258a76ecedd12c537366e68962948329044b149e193c2258a1eac3d512c5366e6cd8962988f311c4b149e993d2258a375c6eb12c51f0e3e189628e1f17c438749d393a6258a75bceb712c526be4d78962956b2ad44b14ddf9bbe258a4f3c9e712c52a5e54b89629d4b3a944b14ac38be22b0a5b7cb6f12c53aa675489628f731ee44b142a5854a258a53bca7712c5273e4e78962953b2a744b14d859b0a258a6bacd7512c533be2f88cee81fb03f44b14a9f953e258a5cfcb9f12c52f265e48962948b29144b14d159a2a258a6b4cd6912c535be6b789629ad735ac4b14e199c32258a6b2cd6512c52fa65f48962995b32b44b14c7b98f6258a70ece1d12c530f661e8962989f313c4b148f591ea258a5e3cbc712c52af655e896295172a2c4b14acd959a258a51bca3712c50986130896284cb09944b1425b84b6258a304c60912c5095e12b896284c7098c4b1440f881e258a351c6a312c51ab635689628d4f1a9c4b1469b8d36258a354c6a912c517362e6896284bb09744b149a58be22692134c5f104d11ac62f886b084d717c413546138c26258a308c61112c5183630689628c1f183c4b1460b8c16258a350c6a112c51ad62f886b48c0f181c4b1420d8be208322e8c5f10ba1172e2e589628b8b17144b144118be2104235bc5f10d6d26f61c089bc930b0d244c28dfa9fc3199436c4f638a163d8a037c3a300dd061611685c703093f7e2a88b349fbb26642534fdb8cbe2d2a201c0f908053a0e38e8e829fb30b9c35b49a18a4226827ebc057025a2d145108cd69ecf1ca44dc42f988c6) (ReplayFast.packedGroup 6 0xa1e1d683cf179a25a2141c65f0b72009c2ac8d791526240411d89d7099217dc6f8413589b6371a097c25d1ab2249449b83170616285c182831512ca24e4097836f04aa0a1c14183a1128604d44b089dd1b4e00324eec3cd1c0e36544a783ff1cfe1a54208841f0cf22f84380847d0ada0dd429489a3837e14021b7c9371ab209740978a17061624e418b8965124a0e844a18ef5026b0d146fd88c3073620947528950825f04bc4b48a17079a0c144b3830b12720c5c4b282eb026a258430a836f14ca254438e8c3716f615ca1b7c3cd15e504d61e68d9515e60dd2097ca17062e0bac097836f026a25821b7c9671b9e259209ac3cd1b2a0dd2097c967062e259450b82eb025e04d42088f75050e0dbc4ee89a29eeb259c4b28dcf1deb25846ca8df2986f25944b386591dea2d244b44af3838e2d223dcc6e518ed097649b8d5904ba1ee44ad8a7919862bcc1bc8f7512860c7c3828ca50216013c6918d21004e10244928fd31cba255c61b834e9fa740bc2124ea592860c8c1a780d1177537fe49b876512c9292656080df149136563818695194935ce017816a9ab3057449b4c198ad614a42d8445780f206ea0cdc1f500a2027c0b58457033616d257dc43d183222546ac4adf80ae4252558c17302de27aa31fc63f0ee22e6c3978ad48447012c1114a4f88f616d2523c7171b2921861918afa8acb07dc5bf445788ae16d21b8c1f702d505762b281ed02ba03d45bf415d8aca09b40ae83711de6250c5f789611d4a16e47eb895b12ae12045278a47040e085c81a893912ca37ec45c8861079e0f0c4b48fb912a121862b28a4f10c2291a527cfd30acb09b40ae83711de6250c5f789611d4a16e47eb895b00ae24c42b28951149e255c24080df1672206c4118fb9133225a456083cf15bd293e136815d06e23bcc4a1832317de2584752849b149e03048728207042e40d449c8afb12c9293e5bf8ab11dfa3ff41e58cf5194a293a2b2c37102ba1594006802d1bfe2ac256fc1f71ae5159619c815d06e22fbc4b08ea5040e40d42b2839b12ca25a46ad896686e304945108cd71af5057656f815d02d20dc456f8051050e3fe26bdc05702d105761b8825902b90dc66bd90d882bb04a41b8815ca187156467e4adfa1862b7a6b9cd7307cd439e04690e49ae735cc50b4ab199ae3bf45588164a1cb332c4ab50e38a422e92870cca51959437e4a1895112ce396c44e50dd92d21dcc4b350db92ca1ddc4b450d985122b7c0288ff8a1af14cc4b550d58fb205e2869c1f503ce01fa868c47700fd433e0fa84770b65433623b85b4a19712441fe800ca193173412b90388bf308f434285f913a52dbe81c8b6f047a042c591416381f201340b150c788ea16c2862c4750b6911be217846f0b6207242c150c188ea32f681f85b08ea311d436c462993ae18a42068c8d10a21c7c44a46298ea222dc8608629197a1032861c30519ad1a561158ad28c4b189434a50c193ae08ec2ac86f309861bb42fd8c8ca04b295481250bf83ee0f9a0eec15303ba055222cc09f0dc6116403950bd83d20f9a034c33700d142ee34c86ca9e2332747888363021e08fc3c04f1781ba0fbc78b8d8e9fab335c0b547938f263402699c7791fa92c4626f851301b234cc3788ccd16213f561c184df0a26036432888c11faa34ca85cc38316592c8e0138b229a8f21e46a387b084ff00f413f50b788ea07b42da4b57969a2d5c7004e35845238d285ac2d904d542ce23a8424a1632d1409690af92be06ea525c25b149542b600d8350a15714d43a54f919c723e4456350a98ef240aa853c8731306178480f86d0a00f00e41404a8b847a042c54544498bce112436c4b3f8bd21b6c1728b3e9aeb15ac8034a9f9aea2a7a82fcaa107c2417a2b8c1e90ae216ca852c3191b253a7618b8b54889716bc22585b2983714e43a5491193ae20cc38b87730caa0bd430d8c7f1922390474e8c03187e33ec2f08c1b0dea1bcc0428c13003206b46938d0d1222427c287875309d9428e65384c4a143285c1f3509f82e205cc4be509d845a30f284dc1c70b5d42662078b509357263c46289aa86070c0c36f509783d207e403f4c2b929e30aa84ac4750845424e23d85b29fcf042c1ae8fe709a1422e3ba908aa1232a84184908f82520dd41bc833b04d1423637086e30c661ada4cec71d1339422e28d881ea113025403f42098b8a1a6c71a8aa90cca1cd432082a516420824791505782520592130c26109ab04b4566840f09aa099482b50878b8a0fec83d8e1b155210d2842c12d03ee420e0b48feb2103014c5a68ae497af1c746e9426188ea35bc207905d159a35a421183f704c210d42368b5103ce2f5a83fc475207d41f623a840f207e41742da8423169e365a81fc1f903d240fa83dc48f0a4e25aa829c48d081e414c267507982e2030c0ca507783a627aa83ac1c70b0541ce19987069fc31a6c7f0507187f640f455f8434a08b12348224b6d96da0fc2837c3c713663842836c02706460d2c40d898f185a16245818f5f137e0ebc0eec08703b941ae2f383e9144a12a2834c1bd07cd397672e895697f711bc2da492986920d4419189289643001c0058232929f3a844a786fb17f5253e3968be092570dd40928dde9253253c06f8928924324ac590892091f701f447d4dc9843e3722082c1870209419e23b841c97af)) (q (ReplayFast.packedGroup 6 0x50649b876104b2011c04a803104aa08f4097825d1ab224941d089670666425c0a0895b16ae01e44b481b71c0e25820dbc9a9036d05064b483a112ce1c5c3dc895709b612041cf8931028e37b43b9864307ce25944c68b4c808f02544b480311ab2011c4ad85590742259c38b87750742259c492895b09ba0e7c6d88930808f00c4508809512d205044a8872300620ccc49b8b57010209742c2876104aa08f43ba8047044208a4779893912c2028450e8a350b72197c1d68901120e275c5d988bd17fa2cd43ab85df0aaa1a4c348879913d60fb43c240478eea0ccc5ab80790f72255c2898b711202275c0238b41050e06de6d1896482830e540184095806224dc1e78283036e0a0c0f08079006224dc097876104b20f3c5bd83a10afa0e541ce843315aa05044b28ba3012a3de47c48ce0850700c449b83cf025e1d8412c8333189201fc0dc83e683c300c449b83cf0742259c097876104b22dec1998c491ab2249403c8283174638fc3b681e1012a0e7437e87150e6224c47bc8939086a258432f836d12b62f7426e8ded12ae234c670436d879e0a0c03c8937006228747798da2850701e4018825d126e0f3c3b089650c7e05040dbca1d16823bcc02341418062097449b83cf0742259c097876104b22dec3bc8333189235645ee842712a21c746478a7112c100c649b876104b204bc12e8d59124a115c4ab8141079e00c40db828316f60db45a444279bc629921b6c0790afa1cc412c84330d62289a141c9370ec2096403f812f02820f3c83489371ab209740978761028200c41e78259169106de12c848d036e01fc78a857b09a106de1e78965128606dc1d283a3072e259c498895101a22e242b78779165608e648681bd904a2ce20dbc07904aa096449c83cf1e5e2d044b2894317120f9c2ba81e102fe24c446c80d112a20eac430872912c2289c115840517c21ac431d85ec80630f3c22b895704aa09645d181e10d6a2e3403f809b012a06dc6708da3058208e40188424836f3bbc37182910cde178c76083aa828324dc6ac825d025e1d8422b892506da050422b895707f606dc5a6805508f210920dbc2551bae003422b895707f609645a0841110de369a0a0c9571286096411e89610282259c1d383a5073624c449c895101a22ce440d882317661f8453c8d931e062dec1f3807f08d6075c0de81b71d4221046c384350e96188c2818199032a052602e8c368283096411e8a7916f625a40a0893112d242944e141418eea16e41cc83a312a224e41918a350cbe3b544808907113a2ecc0a481411f7222f406a80c51d160a0c2ef87bf084e1df24e1c0d113ba2ca44ad890d16ae209418f834e860f11e4183436d926e356412e812f0ec2115c12c823d1386259c1d2836c8d6b1c14248848d1ef60dd21b6c23d04b2115c4e189670d6a25944ab8943124a24e41b68af3074e24e422b895712860954492893101a20e6c4a88bcd10c21c04248848f12c200345f78be113b12f3649c894312622494068825504b22544153886112c2253c22b895704aa09641f38bcd0e9632a47494bcd929e3ddc38383750bc606e4844829086db096429a8b7b074e0e6c1b68b4d12622544068886100aa25844a7874b17c2123c38385e30521270e4b289690e2e1dcc4e183c3135225841cb89390cb21cf448089d7180e375c5a0895b0ab22dea4e1c96512d2250c4928951179a24c40688bdf1202243441289970266425c4e14bdf92d225944d489610ee61c5c4ab873d1d06190c49c82251a512f364b489650ee607844e189011d06291e1d18938938725944b4877313ae0a1c1f349a99b5a330222bc94304aa096411e892501b2115c4b389c312ca26a44b490dd148e136c4ad8bcd12a22f7c1d189390cb222725efc96712620eac2908db712c208947034bcd87860e645a089311bae14846db8960948f291c49883a312722d0c32c80d91139291e06c8521148d26a64e1845712ce24944a180d904b20f3c4b28b4907ce15440e681e1212e24c426f85130ef22e9445489a89387115c4b38925128609644e18ba3171a078484b807f1262137c04d8db91fc5270e4b4845712ce24944a180d904b2270c26f85130eea29e41f381e1174a24c44548fbd08ba42324e1d09714f20f9a22bc94304b224944e1845716f60f3c53c4457873625441d389310646096422b8ba31ece1ca46da809b0dc6361c2ba8b3f9492256a22bc0d9073625441d3893104b225a453c8f0307ce026c03f81b9037a2f344b0866f167e2fbc19e8456979b0c8c2dc8b391492206c4ad8f9b1f7129e68528b4c93872bf424d825913860f3c3948a2716f60e9c5ef86b1086210cc2a38a3c9387250c1918965124a036412c89690d161c8c53c83ad16f6436c0998bcd1682256c64689c312352f3606c8dd71af2258253cc92504b229e25bdcb7b20ca0f9a53cc94312d2259453c8b4d00fe2f3485e4a79928603646ca89611bae25a4391832312ca020402a82bf044a24e45e6834f03f211dc40d83a7013e20cc498807307162a1c217843102e605bc14b829d1ec11d8649b876114f20dca5e6d0db02663c345e64d9592ca250c6bcc861177130de02f909e8ec324dc097876096f707e41f34af392860f0c4a883cf12d2259486d8133050e246c41289671776296e068835094770e8c49849dd89ba28ea1b7ca5b1d05) (ReplayFast.packedGroup 6 0x250c4a8859f990a2b3a250c51312ca1de439c842f0c861a041cb89510e3a1cec4868825159e0e744a1411d885e17144ab90471452123c3408cd9043a4392051c247047a350c2e2860d202a259426489250c7e174c74b86a70d0a183c1378271047e090c21a83f72076259c3bc80a312ae411c6cf8f7d08aa24c44a18e950a36334a051d03b12ce1de421b87130812174c24d848109b2144c08e882d111240ec4b3851309b21de421b840908c6028c3218e1c8147120436688e511ce08ec4bf89951b02128439d80a300361e14437411d8a2612043bc8713023a156c2a78887111a221411d86c310622654453873b0b3e1bc462b48898f6234e442387190c8e1cec483887b16263b64250482d8ef2255c68c84810a26341444388850d862654707463f8d5a335c3538a650c7e10d4234844f0b6615cc236463f8e6215ac49344c9847a350c2e982471d2e1c4c2e2860d0d5a1a9c307840904e609c408b84c90c7e255c69484db17b6250c0698763873e24c231fd04720f629942cac4550869132611e8d430ba6091c80a89651d2e045c38985c50c1a1a9c307840904e609c426e84c912e2153c23f86ef12ae411c51486430b2a1f3c4b989950c7e12cc06089811e8a250a31fc5031d26259c3bc873a8b2b055c0aa81d7018224c425988d318d5132611e8d430ba6091c80a89651d2e1374264835b022e1714306868504e609bc138823f0486223444288890f3e355c4ca887302ae055471d87b103ae35144988957074e411c4b386430ef21b342ca8e0e899318fc11e8d430ba6091c74b81170e26171430686a70c1e10241398271047e090c2a8876309ba307426487cd111a31340aa8e3b10621ec40608e591a8a250c76e89568ec715442b584350ec622344188e591606250c1948e788ec7045c38988990996255c23f90d68c7f091c138826f04e6350c11e85c50c1a183c204901512ca174c74b8763022e1c4c35686a70eda1c54399873112a210d419484371c3a113422a867d06ca24e4414882f106a1f4c43a8389053a18fc08b871304e609c412184dd189a2cdc71d89ea8ec7045c38986850ece1d8c1e4895106520d94416882f10e61f4c43a892709ba13240ab854f0b22163c4ab86cd0c86411a538ca710869350e1238961047a186c4b28eaf0df62a7e6b28a9e9a53045c06c84db17b533de2e6800c98df3a140688e4898b71c446a849e393c62b02624c3231c5130de06c83210b120d325fbc2f51ded2f1e1128938971729541354b7d8ae616ca598c5bf1bdd06962ad81a50b45283e2ad8c5a9397434c2d946298ab2275c11d8c8d0aaa1d6c37886ef0c52130a4aec32907662a1a42ac1210f8a1f242e0824110aa30ca4accb7d127125566ce893892a71c8c1d98e4b13961d7a4a5c5c51cd525265e486330c15251e289873a92831c341dd8c231aaa350a49fc311127124be29f8b30925b0e5c49c409b8846283c210809b1ae50c4e1898938924f41847fb492389b21282490c777191916364a189310a0b2cfc4ab434389e214b427785290a6210cc281894f0b8a29142f4839b07d20ffc1d083a50b1a2e2c80983ad14ae0c7c1058343046602e405984d11c42256c49089470a0a24f47d589229243346424084a1110220944a18a490f0624822c6c4330b8a16345e38b9f2072096c359458d874a24e41d08a4507d20e6c29685290a62140c4a8892f124e25244ae892d12a624fc19487770766037c1a7881b104620cc4eb87e1133204bc4f784a90b1a0662493c3a1073614b429485311282249c49d8947128a29224a0c3a10a5a14a4298832912ae250c5248930925f24bc4a5894112aa25641948a48967b11d482e42dd967a0a9c16e860c97bf1e1408e87988aab155467b42cf85a60b3a5e6cdff12992e8e391838b1ea6427a54ac2f715292e3637e872b0e5a3cf425b439184360e425c4c3451c0a24923c1c345085724d449241ab864610ac14e87251f9e0e240d587829693011c4a64b418e46303a59acc0112f92c963d083b91e952bce2a88cfc95ab285c5994aaf84b62cca556c32907661c8c1c58bf713dd28ae28d8a2a94f303ec0298fd494e314cc258410387fa040c25a44fb89f6070c2be4a65a12e16bc2da857321a1289e29a8a1da0fe4312506c5c514f6190c55783488c5718ac63749d99a7228324e1c3f1003600540ac49c181f62dfa4c6c6a70ee10cfe2e4833f0e0d24462e285ea91b31da43b581c90af921be38c871b10bd004e009827c811f1b2404786c68f7f253c80947b999ae11b45a24761837201fa394c48d1e5e4032143c48d050d0bee0f885372189023e04782fa8d6b0cec3f946939d0e34ec5528d2b10bd1a1e7f2863fa12e16c231dc5c3116d02de09c80b700fa2c922c2c3fb091a3aac25a850301823dc2245d0cb0971116613185cd2071115e2a885590a6a11d42d643918b9228a21b7c41117410a1e2078a37050e27021b6c5cb1f2d0a1e0e3857e850b091c59142838e321a1c1c8425d8a5a2ab212ac99b1c1d089e24084d90ab22fa20f0ccc1120224344838811117a24420dbc71d0bb622e446188bd10662044483838d057206443a040ab8156045c24541418ee60dba097c05d00b602561948ffe808f24dc12e812f0ec20964018809512d2011c84b814104420a14114822712c228446ad83e712ca2d341cf847b08b1))) (q (q (ReplayFast.packedGroup 6 0x259c1d1847503ee26f46a585b287470c8449c908b14750d6e4a18e09072e0d6c0e683a3103a256a1cbc3b3072d20761908b03105225cc5678397872e25421d1d03908ae255c40e907c86b70c441ab83e7074a0e8c1d68967126203cc1ad8fab12ae414c4ad490586860e761ce893890bb120408b8b0309b624121adc49b20fa1484069835b12b50d0e00e89610c362594051827304de09c4123823d068621744cf49a1876636ba4cfc94312c225a44cf893107420e544b389510cbe268449289bd0eea146c49449bd88ea3e1a4d0c9a112b640e422b895720fa034c26f85130eea075c5d287cf02b126864ee8a1c933f0e7c4a1485d8686250c42e876291131a6c21a485d8a0600744b080a312d209bc42e89510766267c4b3865f111215124cfc34312e30e844a1485d868616461ca89428a8b1c5c32f874086b7045c26d8aef18e50d0e00e89610c362594051896904de09c4123823d06420d0c4b3835b12b640e42078d6f0df61844342845712ae41f442e85030a8a24c41a480df1036208c41989d70fc22bf438683b30e4604bc40c875f0b22066242ec74b074e0e6c3218d011262254440d8821076620cc407853088af17343808a371d4e37f21adc24704e2028c4b4801d12c2186c4b2834312ce0c84386826f04860d6c4ab83a708ae24c41cd834912a2206c41083b30e4620cc4eb880f07121d7c1c5812f053a05cc15d866110b90d6e0518969003a258430d8965048e09c41a18967064209cc1ad89711c522eea4b8c47503ee2ae42da88878a520d7629c843486b7126c4928e5d022e136c4de434392c20c8438b8ed50cbe0d243ba806792ee11d4483903f0e82140c2da401d814625a41378271048e08fc11e85d30b8a019c217843306861ce438b801d12ca437474b835b055e19643408a7b12ae0d743b1888686bb1c5c2908f83125239e44a1435b92ca1ce486e896912720e5c4a8839d0652174c4a18acf141a25dc4ab8907090234ac1ae40f38642422a00ec34300ce091c051827106b600744a8892d12a225a438b80f320f6255c1ca894306420d244bb8907140e202a44bd03f0dc616c42b68aa090170e6449840f38d7213944b8401d814625a41a1871700ce139412385c504e609bc138823f06520ecc0798901121a263c419882510222a04567810b1286267c49c838b02da02a44d082bb0c863ccc5228c3d0f1a0fa46a7801d066e125c06080be81e7028c4b4835b0686019c123826f04e208fc121823d101603cc49c86730622410a079c98f150220cc1d983290d721c5c27285d30e1a03cc543838b12860a740d48acf1042203c44b8663057611143a0489793ae217c42e87890fda1d7c4518fb90982158a405c0a312d20ecc194835b0d720d0c38b806709ca091c2e285d304de09c411e880b10362b3c4a1899f127203cc5408829106a2a1c14e89a1112e0aea4d0c3b3025e1d8a079c0f3159a256a079c10b022e24940fb816501f603cc53789571262268453a435b8d72028c4b4834300ce139412385c50ba609bc138835b133e24e41ca895116ee1d8a4b8c5d312e12dde3ba851b125225c632788978cc6217c44b861c92530ecc3a188899202243441988110a6304bc15d435b92860c848458931069213945a18977120e206c419898f06421dd438b83b3146225d454085170fb90d0e0338433048e08f44b38343074230ac4a18e930a5214c41908acd0b190d0e03380a312d209c41ad895712ca259c4a7824706ae0d0c1cd83a50742190c4a8893912860e9c19483b3159e24c440d80df106604bc501435b9d72259a033c24706b620b4033896717c2411a416c5c5193629ea033c067014625a43ba871706b609c41238965208e395c49c882d110f250c1908926905b411c1fd85c514521ce410f82311cf61b9425b88d30a7b0e7c2a5435b848e09c4051896900ce255c1ad853c8bf308f474b435b8a261dd438b85c50e1a1cfc48085f913ae303c3ab895106b60e5440f89428a7b259c12385d300ce08f474b83a112860c8425d882c80cf174c051896904de09c41238243047a221c4ab88891d2e1204033894312e2259c4a78be1148a1d2c1cd83e90a0614f4498892901be3f74411497186421c5c3b989271f0618ee51d893886bb1c5c190870d204e2b3c28e850b0c76206a033c23d0ba63a5c4b884350c4612044b48b77148a42741f4893907420e541cf896721ba2544498865914ba14841ae84bd00cd2dde3118969047a190c5f08e570c66259c86e89390c2210243b1835d8e2e120438685211f3e2864480805f00b608ec4eb8b7709960d743ac4971897617144b4846907ee40ec4b390dd0e2e25c44a18a450bd6190c22a8d4f073e24c4517892503ee039c2d8907502c925c61908f83126214ec49389391cae30ba493c659190d22262e289651d9611d47f04887814609c41238887210e2592443c9690c7f3df4823894317c20c844b390dd141912862178887094217aa31dc42d0c751656247896a843b087449c44c999b23a542478594894308b434040a3848e08f46a185c50c1a1a9c80a85d304e23a5c25d84c9124a18fc05184a112ce0e8444488e5891e3a4c4b5488992860c84416c3a70b190d0e1a1874a89431cc44b285c50e721de408e85130942221c4a18255105a24e2443cc631e85095632c8255161d20b6289909d072e) (ReplayFast.packedGroup 6 0x20844cc898308ea26f43938aeb0a063a741f583ef18ce128c49b885f0f0a31442408299040a256c120907c8063361c21a8539137a14e461589610742250c1cd895106462ee41d38931086e0d744b4892501a20d3c40d8823104220cc3e989991306300c5c289571446035c3938ba3112a0ecc1da83b7129a1ec40188383184d288e29c8c2b12c20c8c1a7881b06ba25a45118bfb1f7216e483f4b85a00a42aa5bec04712692ac6069872694cb0e241c582971561295e37f874a8d0f0e9c6d6898086bb0d74343856b1b0d1a1e52b868720922e6a52bc35d0a52361a1aec47514ca0d7452b4a6586122e1252bc07f212e2df21aec47514ae01ec0fc8a6518320d725cdc76f0da628f252bc69d1c261dbc5cd8a569c271a743338e130dbe15cc5504e138cce169c51e4e0d81b2136c2408db3165d24ee013870d127538263288779104225dc4c189071d361bb44a34101820224c2703c33313e232b26ffc48d19b137f61fd907b0f6d37c619988aa9bdf2a8485f4d558e3a20dc483838907161d0414b817302de35526f1c5131c1d37866a78354812735d44b4406d812601b2252c6f30baa12926e7c07908ee36e24f1c42d100d0ea61d489309157420485840f79036240407b489b806a09ea0e8c55909b21a2c3bb8ac113c6076443b887b03a2275c45589211536226c1dc8cfe940b01445d38a0496872d0c4984dc7848e3fd43fc8dc592e63402009c37d0025023e0d9808e9b7316d470985b29b6f140c28d82ad097136d632b85171c1d36c64868825161d359e0ed8d6702b136be00a8e6e95770ffc54b4a3387f62aec0748a328b5716ac37045378a6e24c2547c6150ca2399a1a5c6f70dde2a3c1a54dad81a224c26d1c3230e3a249a6cfc99501ed367629080df201d1a4e4b98692857b171c33790090d36400c1048c4f055e0af2693c2f51da518a60f8893085e32b3c4a842d1822a349c31442c785e20942162c2d10d920b1416388a4973707e484947f3866a1fca58ec3fb01f628cc58e4ac39cfa31da53cce7b096927c603d8a78884f2cec56184270726123479786b513e209a43528b9a9b37123451b4225861608926cad0c92016003207bcef91d1234ac770885e809703dc025816a9b27090c4ec48cb8e4a232a6c0c33319592efe1908ed4898b34e468284c503462efa45fc6510faa22fc74d4c4d8cbe2b423dbc21d1899092612487b69afb3d6c78541b18362159a6bcc3b31e3d209e08b8e85104e0a126b9c775217135963ba8e469ac71dd45964d619f8a30526acc775111a221441289950885355e06c85211f7612a26aac78f1e65339606c837f20d930be0cc808508ce3b8c617489999ca2262437cd7d1c5a21ba4fec67312b2179c713802d13f9354632e83eb0a3a358c2ef4d4b8cbe3f8a5f6c0d117d9004e30b80129a3b2e2c1474d0f81a23d72257c00b067a4082053c0a70f7900be257802f1a1d319e24280cb094527461c08c6681af0fbc06b8aea8fa3075c4e887d11c1923663838435091a18cc46c448b891612ca68bc995117616e43288d1706521c74409874108fe347249cc45108aa12c21cbc2371dad0896112893885bb0e5c49c4223844624e2157c2af05b902de15780b68cff0abc33f419b855e066a181c3031271350e6e2893891f70abc47d4b21855e2c82694d03712710a96152893899d73aa449c4cc99ac224e2662c2af1ed90b7e15782de997f0abc7c44237855e08da65dce4f1271321e1578cc49487290c49c467b8cf624e240ac815127129b6536893894270abc509406580ca24e2180c301127101ce15780728d030abc340466d8cda24e2341c2af0d050ea61d4893886170c2c49c4233855e08ca038c2af00e101b6157806c863b0abc18e42a9855e0aa2153c2af054d01ae03589388cfb19f449c4235855e08d2155c2af05550eae15783aa8cd319a449c42c1858224e210bc217127108be1178938857b0af449c430d861a24e2110c22112710c3e187893898ab31941c54c29807a30a216ac8c518aa0bb412282cf05a9250671d8d5512820d82642c48101a60ca41ab8f5d1f5626fc0ea81cf075e324c3d049e38a2a15644f142d185a20b4c4524c8383663d62635d00b081e4324551800c98971c7c6254c5785ea0bcc71c47fd890639943e58864874b0e941a487fd12712e9e0b480af02d523363808cf52059004e1238ba7119a209441887ff1c3e004c7384c4d9bc224e258ec0fb1a9e2c7217fc07705fd1a4e4ca8692985f1e3c4364c1d881e2f22309c98f13ae23e43ab823d0c25303e06f8b3897b70bd467548ff8caa23fa5e2c2f70575288e379849d14452d1e1148b46974b0c8c51144498ce211225bbc6430cb217b4116c22d12712bbe1188ad2830b061449c46738ce624e2566c3af04922292368c6d105921b1a507c47900a610924e5c475139508961128da48fd71ed43f581de8aab1864345846308be1ddc11d88c513ae15545438cfd0eb61d5412286ed0dde1c7c67f85fd112a283c6644a878c321a2c231845f0ab2157465d85bf176e32fc7d24a3b92b62d14096900b009a366c006499f88ea40fc482c9bd09de16ca40ecc8300fd0d6e18d86dc8687045c26d815486230ecc3af40a389021c5c3ba855909b22f1200ec0a304e609c4123823d12d200744b0861b12ca0d0c49c8311120a250c1ad8925074a)) (q (ReplayFast.packedGroup 6 0x6942438a610cba3b3a035c4dd0ab21dd468f893100d610d434d82a5156e1b744a8841308ba31a42cd894d0a06313c56b84b880d70fd403541a5927e069426e8559055e25843ba84c3081a214c43741a589ba15643ba87170476271c45389150eb238f464686850dba117423585a30b36069421a81db0a0e145c31189ea8943256c4b484cd00da259c136811d055e2584250865f09ba15643ba87170fd1110e036896704da25a408e8925055e25843ba87170c86110c14384cd12b6156426e8cab0f2a1fa64a18e051eae3d246ac86f7064a1cf4088890d104a42b23cac967094327743b1444384da25a40368967023a24941578cbf06970e7413689431c0a33b431d42af8eea0fec2e28abd208e326c3f4848f128638148188a0c823b25a403689670eea09b44b2861b12c20fec55e90471296190c204840f099a256c15786fd0c6e0474492834b085e1cdc279868112a212dc11680c10f290d2e26e85590c861dd47a8843511a603040168dc9128638141a58d5909850476823849b023a0d4e49c8434855f25a44b2861b12c20fec4a5840f12b615648238643157a01b44b387750e2e09b41578f5106a6249458e8db712862c845498901121a242c4eb8825115a248468086850d7a253462785a1001a439c0e68f0086a72af42e287750e2e09b41a9870708fe124449e8d4f103624044a18e0508850d4e2e2831f06a62bbc63a435384da250c702892684e3082c56b8270855f17141fd8967093610cc08e848f0942249438389431c0a0c7c506406d80da259430d89610b8a411c81e88e517c109c605983531fdd01b65dc839b07420e9c4a8894300da24bc70c82af047a00741388d6b129a2b3c21a89c9194a0ff412e42af9c322ee41d3806d125e0e844a1839b12a225a44f489410e061c144a68ffb194a0abc1fe825d1b0e400c21a49e997720e9c036892f0742250c1cd895112d225044a689e90b9610d44e48f21167127265dc83a700da27224f4c9e90e0d01b6395872d0e8a1d1c7508f3d171a11ac6638add00da1b8a4e4c39b177224bc4e4870113d3123c6c384350d36400c62782ae939320844c1896113d21c1c74985b70e96190c2ef83e9096125061be8d0111d623e23e8c51b0eea156426e8381022e1f444e48d1f019e030c1dd88a71162263c3cf894093c725843ba87170ab225342728a471262278c325865d1f5a29824f1c7750e2e146c39d890113ae37444aac92d12a114c639c84550732152a0e1c96920fe11d417d8a27218a36e42d9893112ce140c29385330386072438b8b55086a0bac49f869b0cbe1b643a08639120224344a8883310220ecc298493d8ab213745f448918e2e249a320ce750c811fa624785c50462087c63a86e5096e13cc3834795913a250a1adc47906b5098623a907f081e098421185b500b242646bb476188ea3f842e28e1b133e10d2035c54100d6331a37cc3391e59184e29789308a73300c4be451f8e021c8c309449d81f222cc0b58cad004a2c6a237c5ad08d210d21e3c3ff12a90d7620788f512950ba600581391a290a861c4838b054205cc4f1428f95d62b3a0efc7311ae900c61ae8969051e24940ef8957006214a41d0894303aa0e6c4a88c25103630ac4b084750b6a41fc2dc8fb909020ad44ad42bd8d461b6a155c2ab05d10ad62b485ac8527034c068893c851f00c429489bc83bf00c429489bd00621cb41cd83a7126242ac3218529074230ac4928961128625440688b391042260c862825d1ed641fa0eac38316f906e623a8adf00ae1b84304828e832f0a6414e897c82b70dcc1ba82650ec1035e0dc815b078e04ea043c32f0532090437c40319b0e288c6c3803106ba24dc04380d708ea289c83f8ab920fa1b8c4ab843512b62a8429c89bd14ae16c423783a1124a15440e389431afa0dd44a640d7929e28fc55c8434810f0d7430b896108ea410c1cd83a1185633bc1d38aa112a2250c2818535155224c4191895707d2037c1a788231332129c240857112b500c61d38031126100e61db8a64806300c433380d70072288c49b4039893a25845cd86670e560e844a190ab12ae037c24e8bb90736254459c8821101e1e5c41189990fc2206c41983230e96140c4b085c70c460d744b484a70de61204241848512b600e40438fff032e0ed41db8f1313d5021e395866701020bcc02d8199056a07340ea80870526249414086411cc61a7c7f58e00832f05bc4198943064609b47ff83b3076a0e1c4a68799057a3b943c2403980ba1e540cb8199007600e40b781df09c222443f4449d8cce1cac1d089432156255c06f80270c460d744b4839b12a21c8c1918b391036208c41088331332260c24e86f30b7216f4801829307120e341da83b702e605c445a84a70a3e064484f89eb00721e5245ac3eb07de22d224ecfb9093a177206bc0d715f92ae623a8ab895d7206c419895c94470c5c82140d78062199c39583a11286288c49283232156255c06f86230e962ee42818c1912c20d3c40d8823104226644c1847501ae1c9c5758c6718e60fac628895b12fa41f414c82051d3a090449b4c198646037c60c834e944700c4333872b2156255c4a180df1446258459c872b0cce1d2c2818c19904626642548b9b87d22aa25c2c94d1cc6392a511c0310cce1cac85586231772174c4a1832312ae037c1a7881b1046) (q (ReplayFast.packedGroup 6 0x4c67a189690ec60cdc53a83a112ce1dd438b870904da0234594895b120220cc4eb81eb15420c240988269072a0f844a88df3129a27bc1d983290aa2269c1c541eb8db61a1457c875683871d8c4ab81eb08ea0e840c381c319de25e42da41c388ea326c0f881c31b7107c62b485b283d711d44b483a112ce1c5c0fb81e9212e07c44928aa11262410c37085210c8619942f882e519861d044a689010702263c7258e78838711d464d856d0b6505ee23c8eb480db250c010861912ca255c4b4806d0e721c5c0bd81c30a261dd40f58951011a1cfc4ad890d199e20944a68e63161d07ae4b487750a2628c40468901121a256c4c78825170a22ac7f581ed181e24c20e1c9690e1211d40fb89bd0b6615442778c9b16aa33bc36c8aa112f21a142b881c9038e0e642088951084601340e1894d1cc6254a0e1cca506e905ee4a180210c3225944ab89690e1209b44928b891cba05ec4ad848109b607ac0e18951064630943178ed1165e206c2fa89310a0608ec26181f10aa2431a0f5c4db0e2e1c2428987750ab2349467388770bee35020e1c883104626646a4880a82f7250c1368b89124a25a438b817b12a235cc0d2c4750ae20e6455089310dc614843218f050e8105ee1368b89124a1c5c6128977120e359423a857115421b8c3218c9b0e8215a428185ac80db250c4ab896904da259c0188c2b0cde2ee4281839b074e2544498832301be29242c6834f1036208c4c788330fa61f845c28357008a22ac4928b890066137c0eb8bb518da3bac1938fff076a38ba022c70317963292019c9251712137c66d40218066185c30c896112ca0fec554806d0042259c7498c2a80430fec21280211d560dba010c96902f60fec13689630042016481989fd193641ec4a183fb155209b40228c9b086a29ec2a088cd126224945c48cec82f709b458e8cdd0dca37fc2088f3a823b3b24498406d8066185c4b083fb0c322594554896908d610d4247806d19ba1b9466c406d87f62aa4235843508ea09b40248967008a19cc4ac8a7b045e40b40368924808b123c136806d124a23340228eda80db1dd44a1848f07f6381467689310a5e12dc0608ad706a217244bb8a7b120e3c22024c52d185500ce4b4826d00660124492811d00da11d42348965086a186c2e58961208e3df47a8903d0c86250c702896721ba368c38b873d12a2243441283991b5a0d4208ed07b0a4e258430d806f943a2592036c049124a00cc4b4826d00da01bc829907f05f6289c84390c516aa36e42d9893112ce2584281893f079a071c38b865f0e82243441289d501eb250c7028a5a80df01b4024826d12ca186c4b083fb157a411c7be8f51084a2c84011800d00b2313c03d88fc80db0124492803312d225341c0806d12ca186c31f896080db2534136905320fe421c8628b5512c214cc18481c300de10d2024c03304da07dc024894d00da11d484389bd133e25848298db90a6610d40e1807d00df32d46b5406d80922534019896912ca186c4b09047163a41ec5f089431ea2259c86e8e6306422242024c03303ee278424e8ca51b9e32b2019c06d12ce01bc4b4804900660a1c4ad80f5128604743ba8717105a25840bd8a3521ce240448689d7104a32346808685129a07ac1d58339034a0d6c65641eb83da07ac24e90e0834b294429881251d86003207acb1d1c0e25844a689a11cf101be0378071873a250a037c06d12ce04740198cab127e25a4143895b00921dd438b8a4712622ca4480890d13ae20946468d010d0a25341ad86dd195a11ac3828ca50a9629a2019c26d023a012407a896900da0694266806f006601c41ce89430012002c4ad89670eea291c496893112a2146c7d78323103e0eb46ef8e6280e325a4036811d00920694266806f04da03d4019839d023a01240d2895b00da259c4b490e7099a01bc13680f5006615644a18071046a257c659423592d21dd4870894d1cc60074728895480e3123c67a403392c206944ad848f085e259c1368cbf04ce439c15283fd1d86040c0268a0f0a5e08d40388032854b258432f87750e2e09b4006839712861cf4480890d13ae20946468d010d0a25341ad90e084cf256c005817b1286381c07d84b5082a38420bdc65f0eea1c5c39e8901121a275c4128c8d1a021a14627894c81eb123c2e28abd19d62c74022c595008a08cc279820b0e0d01be1368aa300de25842e28abd19d62c743078207046501be4b3826700a62a8c0d2895b085e1dd438b85d3054a1a143518c8d19ae01fc4898995165224c429780f502f601bc0cf42a592ce099c02981a512b6123c35c826d0c16184438185cd195a439c7f689e3096a32fc20c86dc84cf2a8c0d2895b0d7209b4210842307f611e44b082a50c16184437d87030b9a003465689b3129a39d413389e309ea0b8c4d082af87262542152c479091e1dd438b86850d46323466b807f122626541528b29126214bc07a817b11e61402152c1c714c62ca449841a5881e411422b8b9f0aee1a8c035c46d1039012608e826d00d6123c0d2840f208a115c5cf90390aee1a8c03f847908460124152800b18f6099a152c40f1aa6116400641a592d201b44b3892509420d2a035c443124a0474036896712d209b414384cd12b6128449f806b114e22a44eb8995127e1c5c3ba8c8d0d0a1b7423584350c46156415789610d72) (ReplayFast.packedGroup 6 0x186c4b286170042255c5c48e5d00da00c483e896712b6120426d80bd12a218bc2ea8286817b24b46a5880a80db09b44b4802112ae04fc72e8d7312ce2e241d3893106a2208c4cc802112ae2b04036895a817719346fa406d8042255c26f800712c204fc72e826d1712009c4b484bb1ae6259c0368357073625443918323069a206c41187d30fc226645da84a5116e0e9c498851519b6075c7638159032a31b46b0827317f20a7c73b406d84da008472e8b8912d2253400e8e1f1036263c47c8afc80d731d46a780ba800f01ac003894d003a00844ab80bd1286398c0368931074e02fa036ce63129a25a403680eb15f902fe190896512d2259c86e80be817b0e7c05e893081d723e44758e16817b01ac4b28007129a00844ab89690742259c86e839d0cb2148417a839512522542036c96512d2259c86e87171f0501ae003894d003a01b42e285d3004225a413686b90c3a233c421840d017a03ac4ad8e97081e2e7c6b782e51d623cd421a8493146e04ac03540eb92ae1d84075894307422d92075cab3111a20c42ac894d1cc62dd447c8b42817b01b42e986b90c3a233c421840d11a225a4003894d0e1a00740108957124a0e0405e895b09b604c408b89430a9e0e84446888512ce1e7c418897f02860d9c1b08d4906560eec1dc8d4503b902f64a68925070217144b4826d081e35a45208dcd001600240fe896704c2351438b8775017a250c7a18e030bd502f66b18924814719640e1404588ee1092003c06d0b8a008400380a3008a252420480bc808b08d461e8a45008a3c8c4f38c4f01d61acc219863d071d02f60518965000e01b411a802112ae17144b480bd189e1834006800f07fe2bbc2f58943045e008c016826712b617141b88559044e2dd46c542678c8625944ab895b090209b44928e5d1712136c0e1896717c21394133808115fa0bd41918f65159e043450184451042203c5f8426792ca190c72e826d1712070c4b3903b04ca2d3418e8b7b08fa10920e1cf051a6102f603685c5014625243218965000e00844ab823512b61204266896904da182431986b300f601f41e582e11986250c05e85eb01d600341178023005a0bd413389251cba2e2409c84db06f60f5418f8951069a3d9440d882112ee070c50184450476203c48384e7056e34c4086829d0a49099e4ad8957195a0dc418f822714b21632075c3cb00fa01ec00490e105d102f61ff8ca50bca02ee5c9800c8147001c03682350b8a174c01089690d72187446888cf108e210c445840d0146182c4f38f250da600344bd8ad28147171470d895b12ae02f405d84f109ee028c3378967011a4302051cc3d148a3c8c2098c4f112e30ac34280a312cd02f664d8435187a291434d8c4f1e4502ee4ab85c50df2254405e8031133e259c07586ff017503ae4ab892509b612042e285d304da1c1c8398ca5128638140078e5d1eca14741f98286817b1ae42e280eb0e0e01143378b64800f01b411a895b0042255c2e285d312d20cf41338409000e1ae430e88cf111602f424b870701d602ea05ec5c51c36326c21a869b017a0d6c6d340eb9566271c48a8885132a1c544a789670146144c3ba8a6705a6189439d40bb8b8a386c23a8fe1086a13fc2798cbc800f099c204833d001601b411a895b099a00844ab85c512d22594003849709fa1be43838951129e259c86e8227017603ac4928cad03ee014c5d340eb890209b426d8b0b126203ac4a18e05206202fe4488a4681770cf4240826d017e042c092892509b62c2c2a78931111a0e7c41289431c0a2b3a003c9650016001c036823512b600844ab85c512d209b405d903b07ee38744b390dd0bd6190c7a88717044e08cc1cf8931145e24940fb80e71efd02ee4b28267001601b411a895b0042255c2e28969086a02f405d894f0e6a18dc4b390dd12a2291411383e9082a425c1688ba712ae249414384db18be03ac4a142d192ae0dc4492828709b6317c152c76312850a1e4ab89251cba26d450440bb80da171421a80bd04da02ec5f082a5187902f613286a90c1902ee03685c5046a256c010833d0e0e02f405d4267867a01b411a895b0042255c2e2896904da182c307826504ce2f2421986330c7a30f438380bd054a02ee05d858300f2369a05dc96912ca00844ab8967044e425c19e870701760a1c23b8b4d039601fa152c3a116422ee2143c9650042255c4b48967044e425c2d942678b8a182c34285d30d72386c55b861d086a233c24b84ff10861c1c206894f09e6259c05190c0846b17142078b9f13ce08d40068ca5092a135c38384ff0c7a3b2c60e42358b8a2e7c20783ff129629142f586d312f5089e28987170eee13642ac8227114e24042cd86c3128d070e2ac84810eee137c1c180d9004e206c411823b127a1f4c4cc8a890e422ed421e82d08263007408b88ec80db18644b4802112ae259403683a112ce1c5c0e187750262190c3398c9b128e1394480898f1066275c046895b09260e7c1ca82350a9225444928df1129a00745568dab09f22a3211ac4df0eea1c5c4a3890b115a241c43d890d0fc62404289839f072a24c44a881d701a6051c7de819908761bcc0428df717c507ae86a8c22826301b47a189690c3225941d089670042070c4ab813107ca1dd428987170db61a141ca83e3011a1cfc4a8895b12023cbc4eb88191299)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bba1eac2291b490db619c836c874f0c64670439f9cf6372a1adc72b06b50e661a281d486f7199c801436f845639fa127c2cb049d0d8637288d286b719ac654434b827a32dc5e9422d8c3225344ab894301be08b219bc8cd14650cae4b98d9e8627148c22342d58ad625a2154c9571cba144c4ce4149832a0aa40cc40398646009c018826d124a2e2406881d714b6206c4118821106619dc3f087971306052461589610c2e16e46018e6d0cc230a416a8643131628f43a5850912d21c5401c89ea8293140c74981950332188c0a442a980ba427a138c29106aa009463a42358b72177c1f4905a84632c3c4cd8544845b0c8473182f51cd102de06981d70331012623a81f71209001e003804912ca18641fd85c5157a02dc24787310e0e12d4105c20b0936439413840b78092259430c8abd208e001c2e283fb04da2f847a880b7040e18343538681198a113411684251d2a057c2da422d8092259430c90471ea22f8400385c5157a02dc103860d0d4e1a042268cc503fa08b417a894312ce190c1fd87791d2a030444e8951084a00d41188b3b1cc508c61a8882112ee1e5c407890704ee0adc69e8f93003a0b2c60540b78092259430c90471ea22af4003822d128609b41198023005a336438286fd046202dc7318b890f8607cc4594231a08e0fec26484251d2a1a9c2d38768816f09b4003822d128601244b28619208e2af47a88233005a336437e87051bfe2c845f085c5016e100c46c40b792ce25943bc8da312a2256c0038619124a0f241188681016e11344bd8235135e25341cc8c6f126108d62be84fb00fa0aa41c94231931a13ec31c4049845a09b41fd8aa9065608c42e48049086a11ac79a8425004608cc1898058809308c42e485c50e061c042db822d12860cac49281d507f609bc003826d0092259c19b85ef069608bc006835b1262075c28d80d106c20d444ad882309ba209c3e988ad1e6e253466d8035046a10944a8845d0c5e13042ce43619bfe02bc7b4435b95ae14bc25b434b87f60cdc2f7822d128608c42e487010df60cac49281d504de09b41198cdf1bfe12dc4ad852f069624c4637894c8697001c27789b8866f08b44a1804912ce190c11885c50df60cac49281d507f6001c1368f3b2096165420885031ed236340858829050a26e44a6423187f62aa4003826d05f629ec5148435046219ca195c3fb1552001c13688cd1db60bec53d89fd046210d2116cb1d045908c6398848f0e0e082c1188c75046508c6398848f004600b421284b70da63aca116c007045a08c453d832b193508c6116800704da1c0c2e486e506aa1bec6e183fb0b8e08c42f1817b0af2016421a846b08490cae3988a2918c6353a116c00712ca186455e8cdd0b8a2bbc823822d1cf61b9463a88d320e2237c34042fb88621002174c0571b4a0b8e50b81e51dfd0b86228868085a3005c42d4273838e05a2137d07b07f62aa421a84010e02435a133c56f12d108d639983d7084d089e4a1894d126a2602108c329025e3f047ff41df92b643242078a6f00ae2a5c6b8809b1b2a3fc469041dd8b7a0a641978c3f040a09bc15b41c38f3227ac3c2829d06622fca0acc48f0a4e12ca0a1c96912ca077c65540bf8c2e008205ec05303ea05aa036c0270e3a0c8c431402b8e260ca44314021804209b4003802b00da283c05e86a1153e1bec37f872f1d5e32b421a8fed1c8902f60038731153d01b654f872f0e6210d42288ab48057001c01085cd066a3abc103802b2046255a015c00700421a842e68b9f12b63abc103833509361484240802b12c22a7c38a8211073a0d54722865f20be030468c8b0c8057001c2e68e1b04222a7a010c9650c3625842e28aef18ea1ce40038395163a0e744a8895705ea196438e85210e82240448688110042087c53a85eb07ee1a041088433071e23d2010c961163a255c1ca89510b8a2bbc63a839d001a02847d8900b129a256c15d82b70e260ca4240805d053a0a64621400780da24940a18943017a24c400389610c36259430b802112ae25a405f8521072a2544015840f12b6023483f8475073a26f44cf85b30cbe15146dc8b55121a06840e382eb0fc620440b282b7175a030414b82990fd6262a015c00712c2186c4b2806d124a050c4a1839512a2185c0108159129a0ccc656847903e6014c18d88d70056107a0acc01d017a24c4010895712d2001c4b08143017e14844a183b3073a197c2a28901121a263c419881111f204bc13a82ba828702f4498806d124a001c4b0861b12ca185c010895712d2037c0a1894d1cc6007470f80eb12ee2544483815916522c120acc031137a24b44b385030a89050e4b4815912b60d1449881c308ea00c44de899f12ce2d540a1893e838702345248e7312cd056645587051539050e39c83ab0786333c528895b025202346f740bd80da249400389610c36259430b802112ae25a40f683a712ce02f44a68a3b0976023423a90b71b72067482b40bd873e250c1cc895112d200744a0406d80da16440368943000e258430d802112ae25a44a880bd14be02fc3b1877509be1c8c5958b0b18be075c0698901121a1bdc37485d707d6279441989d70fc6240c2ae8c2e817f28444a140bd92d22544391806d1286001c4b0861b12ca185c0108957006241f44b3895b073e0e7409a893080db04fc136800712c2) (ReplayFast.packedGroup 6 0xf2c1ab837d12860e541ce89510e3a1d8c20b84ef1936153465c8961072e071c6e984470279105e0fb84750b650f2e4a684150796272c0188967082a0f3c38b83c3079a07dc28184ef1956326c2c18feb12c22e446e9819d188e0eaa20ac1f70062259c28190bf1bde24fc18d86d7025216cc27785731936366438b89611ba643821bdc64300620dec21984ef09e613c4293852b124a381449b89570702253419983f9073a0a9c65f87f30e0e17142098cc3171e09a455082e50b560f9a209cb4d07960f8423d86ab0dc10fe61e786a086f71154018843506f6153449287631c090dee31a86690c6618dc3328b890a0600c44b38961128624dc4928381129a0e5419989510e3a374c011d073189e12b473d84ab06aa008c85942bd8c860a9a155c95b09b62492153c96712b6249438b84cc841f1b8423a820f003e15243b1420f841e10cc36d801f1efa1a0c1ce420f8dc2007c29e8474838317540dfc59b0869007e00f8ae90257179434e83d315420f447cc807e803f083c00f8ebf0256361c21a872b0e9504ae00f83a117762ee41cd843302562a847cc86e100fe06fc0e084130c2208f412d876c8383070412d8611082e292a0e0c031104e103c308823d0ed906fe1328c4f07960aaa095c72d041e0e845dd839b006207040e381bf038a04ac4208493054e209c09487c2838301e400f820f18560e845dd8bb9073600c40e08701091e124c305837b07c20f8c5a686e1104e1dc420b8a13126a366449241c180fa1cb41078c2b17762ee41cd81c10aee0dec3a58643057a0fe420484b301821054018897112a2256c49b892517120c8c26e8f370076116a209c41304b9105666b825d082a05a215ec9ad05790fe600f8611047a1cb410781c1073625c41fc876e86f7007c1d08bbb073600c41bd82a70a8d15de2bb8a768a8f209c1fccd070c150dee1d0807d17760e6c018840f054e209c1bd8ca51a5a1f0a1bdc03107360e845dd8375104d0a9e1d08bbb073600c43b289ad08561dc2095c1c71345007e107869b003e11ac369812a803f1a6c10783a1177600c400f86750e8a1b54153837b07f1116e0eb835115fe206c410896112a2256c49b803d106608ec40789831ffe3e540ee83b519410fe621a8cf904ba123c1fe81051b0602bc6cd8581038241a21bdc2a7003e1b543a286750d461a6c1078bbb17723b0c66b8073086a235c247807f03820f9a15ec76500621cbc1368bbb006225c435c895b179a13dc49242a7803e19d41078c2b0fd200c45dd83a10812103c4ab894312b615645ba401f8d36083c00f812b886a1cb43a5401f9776083c34d817b15c20a9c37183e50d4601fc52b83a1073600c415e837b003e108c02c8fb5025604240b2401f87f2116c00f841e86f7209c6d389e71d46003215ec40f0c1220c2153c74b0dfa1cb479f420f8e92083c18482bc841f151c5dc839b041e0a9c1bd8e92841f151c296853f0b9a10d434d837b041e18322a3cbbb0062218c2078b51169e151a437cbf5083d218e4ad83a117760e6c018895712a2250c42ec323149120c66f988268f871f0c49248278ee224dc7318942903b03ac4a847e98836365c21147c39c0a1dc23cac5cd16f11dc64ab895b12a231244a1476f926e25444a0894c8edb24dc4a8894d1282250a3b5c3b31066275c771895d1ea6206414e87698f0231623b3c321069d1d6613389cc8e9b15440858a768e772a0c2f0473587ae1a72399c2ad0a6e12e2047c68b1202242446289d710e625bc603808f17811cc62818c4c8d4f16541eb86a689f713ec353472f891a366c8229029038e33e42bf4725972a1f32390ca090ac51b7624089228d870134078816a8d6f1544350445389b6036430d80271036208c410823b1332260c7b18be51d3630442298c508d6724344128ace82830ecc0a046ad8ae601fa0fdc5f70d39061e0c381fa8a8f061c2a3454b830e152a1d5c1870755041e0c381068213061c0844549830e1522039c18700e505fe0c3817e8303061c0c0417d830e05f20c1c1870305067e0cf893083c7078c498453b8a7624c2295c52b12610196032893081e303c449840ff81fe24c20cec19d126107b60f689308a87150c49840e581ca24c2076c0ed126115062a0893087bf1d341ef457f8e9a15fa2c0c74d0b011aae3a686b68d531d3435945838e9a160a353c77112d11a963b489688d431db44b4469d8ed625a2333c76f12d115ce2b989688c7f1a9c4b446258d5625a21ecc3d912d10f4e1e9896887a30f444b443db87b625a21eec3dd12d115d62ba89688af715ec4b4461d8d5a25a21e4c3c912d10f3e1e789688bef1a944b445f18d3a25a22f2c6a112d1178e3b3896887af0f5c4b445d58e6225a22cdc72f12d1165639989688b23185468b458d89b632122bcc6f3187115be1be8db08adb0dfc61b435f86be3f9a19dc33b16a515ae05a8ada8aab0df46e345318e121552297c709150d06de32f81b68137014c04d42838c8e0a0a292c3571f5513f63b9889089f318645fb44f786fe31ba164c2c918ad13d6389885c89cf1ddc86144cd89b637b2260c32319111286191898488af0dfc7f440b78a2a02da223d05320f902ee39280ba86bb35bc1ae44438c3623fa21ec61b17b50cbe1978fbe884f137c7de44218e6e264a201c38314b50a161be828486330c647cc44018b8a)) (q (ReplayFast.packedGroup 6 0x114e4ad82670c360da461f878d10b2418420585cd177a1a842078c94865f14844b0839d124a197c05f8b19072a254438e87411ba62404486890710661f8c408887b117a2eb478b8c030bc20fac53283ad065e25341998cc3195a098c53780bc865f0cbc1d88c65075e1fac3c280cb13150c0e49b89611286106406f896508a60c0c7028351104611d4278c9991a92256c13381b98b5a06e42d9445392c2197c6ce861711550c0e49281f712ca24fc18183cb12990c0e4b089bd08ea1db400583030d0a004c2f2444592ca106630d86511b39078e2ca866480eb1d8c03a8537093618ec3148961128624dc4b3809b124a2e2460481318cbe186c17a8b4b041e34d4406803d00760aec22280610f56212446a83f10e75026e29b8629055a1ccc2da841906e101d63b180750c7625844a1893712ce255c4a6865f0136249472e8b891106208c4108977037e26644c1890712b631cc5e88d511412140c1f7845312ca078c550854681370f3c31483cb037e1b0c652837506e604a409282d91bbe01fc208809a80eb1d8c31d8961128624dc4b3895706fa340440d88231042263c4cc8983037e256c24080750262136c6be80d909e101d61be83210cbe39b403a88b392ca22ae2f2875080eb3404410887313060df4190865f1cda186c17a83690f26300c69a850b182201d2278cc0319062bea0dfc2670c5241842d985af0b9a11a429581bf0d41079e2b985ae838b2ba444886a509e2079c0e2489195d21a8434e857309e1223662e87409117015c6858d7a83eb07d484947f388ea1fcc82143dd87ba2e3a0f1c1e30ae6431a0e2c1c51af51e9e2f28cc88d2f18b434b46098a661822278c61d0c7e434c03f8887219902fe05f896087af1e9c01f43938b2a1cd41eb84f1072501d63d188db007e01d404590ba8edb01f43b641f180fe18940f8486398a609ea420c9610c36259239ac5950e690f662ca83d903f520c67cc8e45082d209e3768c5a805f00bc4de4259879e05740f4909704b228841b98b87067a0fe413381388ebb0f5c3ae47f3801616b23f4c61d21a51f0e6f783ab025229423a8c4750ea2002c820476f94d61a823b6c57313951d161568b7e8e5b0c5c2a3472b889a109231ac6350c662e7a36ac26716dd092e1258bb28d370f2434e461181b2184233ac5cd0d4119961e486a08c233eec639460799ea015c50945f9a04a1b6a2c0c12f016d15de3968e228a930b541fc4219843216d20a8c03502a1151e2f286e11c8a11ec20b44f1990e0dca1bbc37716b2099423644ad83ee16ca255c59b0d4112561e7869c882f17340e083da873f12340818fa7073d10562b98a168827099c35043ed86360f9a1f0c3db0d3a0f9c30e831c87b7179434e415b87ce1bfc0f9815a87970f3c1f343c58012348c85a8dd486f7125434a800c866b2aec6ca42bd81b2045c2a78ee7111909ae5578cd68443042c6cd4219801616cc36f84ef0b06178a04ac3b3012a0fb4532419ba17e0eac1e2847b0335083e4bb88bd145907c61ed869c8373425c1e88220834b099c352400b8062259c00586430a0606e44a181f1193609bc277804912ae3974492899d1c1a25444ad9061078a086438b81a483e300c44b381b91286002c321850303e2149c65f80491cba26744aa41f192c200c44b381b9128611d400584550c86140c65584350c662d2c2d589370dc2185c550844720fe256c0f889251c1a255c29b80f50b6625dc2b989070a8907c623a8455086a18cc281800b0062259c0dc894319561b8455083090b5624dc4e581c90ae608c420a894c8373008c10781f1037108862d48549212d086627784f30d4107c6012866508aa190c01884750046255c3708309212e16042a684ef03e2272c1538666841f11d401283e10dc106e622a8031041e0e72011c025004616ac23a86e106122a8484b85710822382c0dc409388ea00c40fb87630b6612b4277904c8047008c0128455006211d4370893f0126083e65f854d0ec5024e012802312ae115401886650b8a024c5cf8761086a0af429541b98a4e11d46bb85b30432108a011c023037218d431b8527004a1154306847520fe16ac2d9820f1aee00243ca84ab216608668278058841f3fb41074023837218d431b80250666008a0dcc4550c1100960dc894d08aa18cc21a852712ae14ac27984ef073a002c2818025082e2492012c6430062259c1ca89510e3a18cc21a86d3099a256c01285f7212e07c2012c6430062259c38e84cd0e8224044c783290c661a0c2e98025076623e449b8acb0bf106e6018839d08aa18cc21a84f109e61a0c36a8333079615dc355841315c5002e30886d506f600c422a86330372088414582e50a8e10d427985270a5600942f2826b0016002419a839d0d0637841ea8106804b18cc21a86d50062088414582e505221aac10c8607073a1a0c4888c63004a00320dcc6110daa151c1bd842b217e0b9c0dc466980a217320dcd03500ae2e2c0dc46118b560dea110c2290d060882304c527086917361e983d100fd16ae23a89f2805f015c5bf802f2165160629584348127070404984348aef0f3c1f38b7b0b5215262fb86668a8f0dec29ec26d008d12b60fb85b309de071c65c854c88b707dc5a6847b0b6613bc0fb83cf169a0f3423d85b3210a160a1e5c5c520e50dee49b803112ce0dec22a850303ee) (ReplayFast.packedGroup 6 0x6742d7418b8276060683085cc82df0e241c58297049e05bc0f7413d8e3a20a441588351aaa0e24291813c8297197c194871d01a614846aa874110f62404486890b10662ebc3f18389071631b414c829d052e262c53287b103160fac3c084a902961e2a09dc0750ae6285c09d8259079504ee0db813f00ea15cc50b82d504ce258409d81b9046e0f9c31490970b52256c49a839d072a197c4a881810e3a13344ab89fb1bca0a2c12986e51bce3ca211bc1b9036e04fc2b98267027601d450b82d50aa225841368b4912b6045c389830306620e1438e8329046e04d40c0895706ea27ec1f38de5212e16a4163827912ca16444148367047a0a2a1bac385075509e679c861d04b6183211bc96100ea15441338573036e0cc41368b4906521c7432f895b0e26045c16a86290ec6250c6728acf12ae206c41089770a6e263c4c1890706ce08f411b90c500fe25946dd82788663197c4ad826d169225441ca8595128635f41908957069220844c18397082237ec11a89648607099c4b08075036e06e44ad826d16921c4c08b857305aa15441ce863b128635f4190845712ae206c4108977131e260c4838367047a24b44a8871d046e01fc13c82c712ca396c6dd42c78bee16aa13cc3970c3a1bec306423783f211dc2da85031d3a396c3a041b9836e04fc2b98267027601d450b82d512c209b41d683c90b9a178c4a8871d037208dc4ad8b49126a045c38983290ec6060409a895713f6379418c805504f225941448591047a20a41b542799bca09b45a48329010209e411e825706d61b944158de70966140c6aa4279973233dc3064237879225440dc89610cbe1c742e68081075a06dc03a826d046e2d2417f8329105225cc41a8995159e0e243a08943053a1d8c2918a64846f099c4ad41b9836e06e41ce893483730f244a8871d0b9a07e42f181b704ce01d4136895b16920bfc23b8319105216d472d89950a061d020dbc0750ae606dc1e78259214106de2b981b7214207dc49241b78ae6099c2e681f9111624920c9c71b0e322db20c8c53308dd050e32a820f130e20dc40683891a4e04f614e8a648273166c31f869c818714cc5fd4089914a09e413e83b1011102b623b8f8680eb258403a81b9126e259c0a1865f027a04fc061894d079e0b1c199839519860dd44a8823d02161c7409c85b917a2185c6e98c911172230c45e850f0a46231433b8811015a1dec48f891d112a0a740db82b9066201743c240ad90220bd459882bb10be01740c9819110a61e1419880ad0dd2329c619413986660f3c1ba8cc304c60994372909718ee0f9c11b8729027223ec2b985e50ccd0b1e03a81b912ce050c09e80c3129a258432f8937093603d4410898317ca0b1c4b281f58bca1cd41d540c392c224dc24d83810a8e07d406185b90e22327c5e882470c2e22e4461898f0ffe0d9c5d886f1193a324448e877a81872584459813f06ae138c4ad85470cbe186c06185e107d20c0c1cb86fd0baa166c53843978d3a1a8430e863f0ae60b5484b832f80fe10d423b905486070e042e682ff03f211dc41487310b69030e38983811172230c4c788110ffe2eb47e3839512a20ca46f580c3091205c405642ff875a0f247788b0283eb24dc1c0865f128603d40138321103620844c7879713060d9c00e85e10f260c0c601850f0a460cba09ec14312ce06e403a892503ee04f44a683cf07ce05fc6618cb901f60b64094846d02d505fe0fb83cf07ce1f0c1d588fb0b2a0ce452883930a9204940bf413d924a07dc4b0893709360d5c17f8943197203ec1cb80bf02d600d422987f9027a09ec0fa89f1048e17341f041f581f6166c30488f2827b07dc17582f507ce25941e985cd027a099c0fa44538cbe22ec39885e107d227da17fc9610cbe24dc190837d08a639b4459414392ce06e424d807505fe130c0a186431cb624fc23a86df0bee17c484b86090b69050e49b839d1286381406883511042260c4b08be502860b1e49b89610c36250c70280d116960d44287852310421e5c4c185e1187e301444a87f116da2ec41638c1e8987130c0384665927e179441845478216045c3ac895a839715cc0e544e381ae14cc29384350b3618fc0d244c3926e0bfc1c0896112ce06e403a802708ae206c410898f0f2e130c328864b1cb624b44a88c2d15b222ac43882470c2e3e42261c961064224dc1c08e6d028624dc1c0896108ae20844c187971036263c013849b0c36395460287930a1e148c5b68c1f1f4224b4616895085ff24940fb82ff129a0f3c1e588150ae604a480d83f885ff01d44b3839d1286009c0dc8937093625841be8d01103620844c788c50f2e130c3288e5b115616e41238f1f0c2e0a1456382cf1cde06bc044c08905fd130e49b839d12862584680882113062f94229814392ca050c49f85e50db5114e49b89611a0220844c18be5103608ec013892503ee186c74d8c050f261bcc281850f0a4616bc44a855104ce2144447895b081a138c26140d784ce1d6406b85ae865f3f1c5b64303962e1e4c2ed877b0a1e148c2dd8895123906e603a8961126e259c4ab852106060cbc22981b9129a0f3c19983951986254438e81351ba6256c132826720c238020dcc65f037239e2229c07512ce255c1ce830283731c744ab8521099a1d044ad8901120e099c4628baf117a114c4b284750371))) (q (q (ReplayFast.packedGroup 6 0x27fc4ab41939e3e21c414282d3035e38e2062c93712c2004c03a81a3018a043e4a185b912ce249406a865f0a36075c0688823104225dc3f089991306241c0cc83150bbe1d0402e805f0936064a06ac9431692011c2158b0e818b250c2dc89251692259c023842b0cbe2c3c40d8823104225dc3e989991306241c2ef83150936043c06280d516861c743a0851704961df2087c3311686009c4ba8fa31c6613a428b85971cc23d744e1810f10961ef2198c80b12a225d438e85930e810c5672e895709be144c7ec41a3802601d44b08943034625945a48321008e10ac4c241fb92862d242158e5d1301068e5748943124a2d24023842b062a2eec34384f71036256c4c781fb0346273445786a0862b0c844928ae9004e16e472e89570ece137c40d88230b12263c4cc895b0a2230040fd81a30d4a1a8434283ad079217341b1836512a202041268113017627aa0fdcae907a207ea129c3cf05920b4434e8f4d04a50c0e18483e684a7199c03e85d50af9004e12980130ec601d44b08937072a254450882a58a362f5a009c25300ea258400982a485a317dc16440139286009c00986550c2a37ec45c88c3117a08ec4628811120e23a47d9893705ea3fcc69382bb00ba25341e7896715d212541fc86850aa22f646d486cb047a09042cc88c906f22544085812d1662428c4ad4013928604fc49b8013129a259416485f707b2125457483aa85930f3c66b83ed211e01fa009c3211a020df40098f1f10362084736898f0f2e19341428ac7035e0b22152c25300ea258415286150caa250c6fd88c3117a204448388e906060d5c5a48bbb12ce0bd43bc8a8f05063f2c22182d105750c0e4a189371fe62532152c25312c225944a181ed126e2eec4b38bd111862094680894d079e42441f341918216064213cc15d03e6281212ccae9062a285c2e681b884a7258412c89650caa01d4129827912e2259c7d98907117a36ea13cc15d129a094c02b8dfb0642230c45e8825120e0d3c7d980c101be259c4ab8ae916fe3bf48378cd70b9a3a4c312869c84b3258403a825300ae057418b8237036e347452a81e50bee1b6c78785f70cce0c5c72286db1b4a01d412c83a11bca32fc341857d0b3601a212cc15d129a17dc33383170db6015c03a894314260c8412c83d9075509663a48d871d8615d428242539776057402b81ed046e25944b382a50ef22a3c127c0c116fd08de18b81b707cd0546085815083df0ae40c7838c81171e8c44f80410ace022c2ce41c58f0a032c0a441b98af61a820dbca7d1a3906963d08d46834715d42bd8d87074e01fa0c8c23d06d503c6249857514ed039607880e5001905f60d1855b1511035e3828cf4813f17945cf409d80fe11b404f407592c201d45748031013a25941d08bbb01ae2ee41cd895102fa425c12c83e3026a064449a81b8832325841498861128505f604e807515d205f41f38a170ae61a820bec07502fa035c574809d03220e845dd83ad126a250c4a685471e5505f603a8ae9013a064406b817d12c106461fc8415079505f61d08bbb073625441368ae902fa104c49a81b682fb0eb41d08bbb05260e6c4a88bb900622594574819104ce06940be85ae81af027403a8961124a0e6c5dd895103ee2ee40ae8971038a255c29a80d70b5d0716018896501be21840e280d79af62dfc2b982671a11027603a8ae901ae0fe42b9849503de104c4b0839b07422eec4a88bb90062250c191809d124a034411b823d05ca2dec1758937171221045b1423786e637a41bc409d95d20fe42b9849503ee0f2c16d807f013a08dc29a85b4846f00c44b2894315d212544a8895701be05f47c341358c3a1a7206bc1ef12c201d41cd83a112a22ee40188ae901ae249449981350372259209ac0750742035c492896115d207bc209839b177625445dc80310269035e03a83a101ae07be2e68081079e0eb403a839b17762ee41d08031128624dc731896112a224dc4b28943108225140a141b9928612841cb41b792b6250c4a6858d12ad06464ad8943129a338c4ab418b92a2256c4a1894d19ca255a0bec8871286218431f413b92b6250c4a6861112ad04d649b896512b6250c4ab80f505ea195426d881b104604344cc8ab081af01d406b803112c224dc4b2894d12860bd432a8aed1121035e5dc807592ce01d44b0813b0316199c0db823701ae256c0dc839d072a197c4a8871d026a255c0f78965049e07a484b862502fa064421a417d8baa149c24781591b0605f4280424f8cce1a141f3844b0b5e16cc17585030a4e11743a08435121204e443986150d9506e6333826d1692250c22b81b910420eac4c1830b07ce425c30e85f71b82259206bc237036e04fc0c5807504da258409d80470d421bf438a85d50b3610d4127839d0cbe035c4ab85210e82241c45e84cf03de103c6dd896481af14cc06b424f80ea04ec0c586a10b36175421a859512a208dc0db826d008e250c49a80d1049d08de0db818b00ea09b44b0813b008e2d24314880b07ce254418583170ec60ca44b28943126a261411b424f83de11a472d85ad0a0626720f7c3170fe506de0c5807504da258409d8b49124a07dc1f3830b0cbe418c4ad81b703de0e544a8824f1382255a127c71d0e261204290874112023e8c2dc823782721a842ea844b086907be1d581b98b2a1a820dbc1f716fe) (ReplayFast.packedGroup 6 0x1c743a08907117a176c37385b70bc230fc601890d10222eb443d8901106631344428b190bca3c5c1f5909f013e0e34305895b052e102426c8d391a0901a60668011002601d44b0806912ca02640958937026219545a4804712ce249428d8fb303ae240448689071216263c419879f10f622b40a48957028630842d28d1f072a15444a890450e3a256c389811712da156c0a883ad075e199c53986850b7602ea0a8c32902de0daa0a4c1d70a36034c26f887f14a635246a684a908fe11744ad855107d2103c53b8151083d050e4ab892509ba256c3579045219215d481484b51e520fd42a5412b80ea03340348965025604c63bc8966825702640348965002224dc0668013072a2d244b389510256255c07d8278825701d47d9890b115a241c43d8901047620cc194871d0a36258400880130936077c0d187130902308477d88cb13b20ebc53240998ec60042034c011126e033400980750bca0c5c36d8e450dc232fc0e08683082e026435285cb00f20a442be80691de503361d08010818b165434d40978bca20c4550831b07a6105c65883da80230044062826d1286025c4b380cd1712250c0628011012e259c0668e6300ea146c4b0865f002607d44b2844505ea186c7d9877912ae403c480890d120e34dc4f080db0192204445e845f12b6176c62882bb0aa61bb4379818f09d9033603a851b12c2197c0098b4b0c3625942f2883115420f4c1ed87150b2a1d044cd82f0812f250c00880c504da25840098075003e259432a861b012e24945c481d701a203d4107882310421f7c40689990f2e260c6938fc7187e3a6c2f08c030de60e6c5ea895116da14240a4409780262ba400880c504da250c09f80cd1cc60f3c09a8cd707c20f9c03c809707362544191801315d20f3c09a8cd707f2007c03a8b45147615f4524867f0aee255a066c0c512c2004c00f89650c360bd432a8ae91286004403a820f101a2eb415d82b700ba0e6c4a882f105320a5c06688210f2e3e144dd825107ae1fd2066c6551a0220844c18e9b0de61e5c7c282430c36300c17a8c3510360c84107880d057601746938bad106e261c0a1909f075a0ec435081c30aa21424276401192c201d40098943018a2eec066826d12ce24945c4801112a216541e483db12ca34cc09840118cbe09b45c4892505521c74567849b103620844bb8131101e260c483896503ba25d43a085e50a0e145c2cb859310620bac55082bb056e068414b829d002221947458b0081c71bfc2ea8ae50af903360668b4281c315f464386a6819b250c5dd896712c2197c0f6813f018a004c03a83850e3a0334070896505ea186c3bc84c112ea437c6488a191612398c48086f30b7616f400b885b1476038c2838553014a13b2070c96100ea004c0668957055a03842ea859b196210d2070c0130255033638e865f03da009c24d8513049638dc3a08d01019a0384480890d120e2534419823b102221ec45e8a3b03ba346424086dd1cbe06ac45a88511a35092e4bb89071c12144c4b287410bca1c5438e820c818b24dc4a180c5049e0c644b0807512ce011c5a4842b0a360c841258ca286332584009807512ce2d24190831912a216541e483db12ca3ecc198c90d104a0a96152834e800b16f400243198a36197c71982a5818209e602b8b7f1ae2285c135424f926e03144b0894312ce197c12780d512ee241c12589751685093e0f6824f04e71d144ab424f83da2d0c4b3807512c2093c71b424b92ce004c03a877912ca084e2f283171061083634d8950818b250c5a4832117762584062892501a20d3c40d898f00ea011c215820d12ae13dc357895b00262ba410981390d423a4c2ba83530e95084e190802700260eb41108364841b296c41188ad13321f843e9881b131e13dc19080d103ae145426f80b708e60d1c1938ec71f86300402d808b0f421f643c08acd02f1031657e8bbb126e250c1918013018a08344ab40f981f205aa062c01300ea126c524895b00ae0312106cae900ae31ac13c85cd026a1a8466b827300fd068e02b8075093613644ad80c5881e38c4174401392c201d406281a30026259473c89670ef21c7464740138346031403a896112ce004c3b182a51cf1004e0628e790346259c03a80c5126e0c5c3b1851b002624940eb8b490e22258432f85b90e3a1d04480890d1f461f8c23f833112ae08342ea859b086a10dc2358e4504961b8a106c0c512c201d42dc8013124a068c4b3893716921d8c19889570a36197c38e87410e2224047d1847f121622b41098075126e0c5c3b181d7008e0c642fb85f11a3a08340278c750e0d0cc628d81d70cbe1c743a0890d0fc641e448588ad120e21ec48084df01a63d8c72180b70a2231b41f7805b0632065c0a586850fde0ebc4f54319862e0c6437085cd08ba2b9c3334315865231947a5424b86c2234c34281fd018202ec0a442138ec601d426e895b020631d4383820d086210cc2a5839e841b08342e882131ad9068e1d080c4832714540698c6716690316009807512c2250c06286170326068c13689671712146c7ed41a384da259c5c4865f1cda0c8c5a14193818a250c009807512c22eec574861704da009c2dc89251712100c40d8821131e23143cb89831852300c2ed8dfb0cc225940c9894d092a1a142ff824115fa249420188230fc203440eb80390292)) (q (ReplayFast.packedGroup 6 0x1ce40cd89610b72250c0028717064201d44ab83170cbe009c3ba8b290a36240448689071216263c4628825117a22b402b9035069e177c509823d01820fa455180f902ce109420481cd021611743028dd906d501d632f80df140e266c1a7403980ea259c4a1806912ca255c00f839b12a202ac01c80e3010e253207fc96117ca04040de88c2810f258430b80050e4616e44ab802701fe2ce406080db01920404330864d010e177445c86771f7211fc6538cf512b632945c8408787d21df425a847f010d040606480db06460014391896117ca22e446188330cee20440f78785175a0a5c7ff83b70f3103fe4b08617000a16e440d88211f72260c23f85dd19ea0fa465284b50962332c74987470b9e1c1a071cd79000902ae4a18967000a01d41cd895106461c8c4b08965003e16e44ab803100d22d2402383b301c6249421580d10d0e075c478881b104620cc7dc87e112ba04bc1c5829d033205cc28c80ab10bd038e4b28937062e007c3038057091a284c2088aa280eb259c4a1806912ca00c400f807515fa258430b85b901be001459c8ba5103620841f583ef0cee3ee46308983090a14e203ac96112ca00c44a18069000a007c28a80df126e2d2402383210ece292440d882312b6263c3e987e100ea249449a84df1f8602dc7638f3700b62c9203ac317000a0e6c02b903505d22544509823d005a3ab2034c0751286362c034896512ae038c044c6290111038e4b0865f04da00143ba8a35121a209440880e3124a2e246bf8fcd1eae3d245678805064a42b43be842908820aec15c82ed0545038e4b080050eea28d448688251a02253448388bd17a2255c15681ed0d8605ac066c05321c101d64a18d8b00d209b44b28075129a026406680e3171218a400289bd088e11d4024819d02ca16cc094858281c7001403a894d013218a438b89610cbe02a440d8823104225dc4cc880f1306241c3a08503168608ec4b2849b12c2009c0ee89bd088e249472e895b0556431c50484810aa20fbc08840cd800a25944a180691b1601d44a680990e2e25841368bd11ba6230c2818825015226f45c440a9959e2d0a04cc0050e2e25840468d730a2624946e981ed147501d64b289610cbe00141be8d0106423d5c118881b1cda18a428189bd088e08ec86389251eaa256a034c96500d218a403a8957011314dc862407580d218a44b289431776259c5a48937008e01d42158b7f085606744de4075800a2584118850b0a3a2d0c19083491036263c00283b315020a3c6c4829d015206a40bb406992862eec4b3800516920c8449b804712c2009c3ba8f57146a10ac48681ed104a0d3c13980c1000a1dd438b89610cbe144c24f85b904f101064ad86af205100462ea85750d410016008839d1286001404c801100ea25840348041070642a4002806901a2026403a81d712c20044020838312aa01d404c896106a2208c3f08a0b0a3606544bb89071042260c40d873900221c744ce83131cb6192c06686650b72177400c80888083146c02086511c1e24344128457169101060238399008102264628027064605cc84f88950482081414f88db0d2e17fa020c0d112ca24dc4a682271036208c4bb87d30fc2241c742895501a2075c505851b032a0c84013871d20f226740b983130c86192c3d388950f1216e43d18fa30f7a137c1a38ec701060102028c0ff001900160288925128601a404489610c36026432880750ef2146c3a18907117a176c3768c3f1caa2a6480780c901b62b44473841900221e34496884d12a20fc422f8c8b0da20012044c9430022259449f80e30bca0404731808882030f3c0ad849481c725944a1806904da01d40808e63079e0b24168807d092a038c333410192ca0334008893f1286026403a851b12c209b45a580890c860b4424a86df0baa166c2358434811325344a1801112aa259406680111a0220843cb881b131e009c56c8089048e1992066c01112c2185c332405180d2250c49281010022033449b801112aa009c1918050800b194471980c90ca238cc60285db01b60012028c099002201d428d89610ca2383c48388bd1202263c5a48957061601446e0826a80a30c2c5bf8051042e332a066c0cd12c90406492801112aa026403a8961002203344b280df0ef2194444e405187ce0eb42e68051051206440b440cd927e24dc02380571b4a19941608d1d018b17dc36d40bb8b9618fc30640998132259a04fc02706fa229456c801d047e1cec2ed898707d616ec150409980222ee2034c0110c75004e5f3885e802301a400882f512c2186c32a801300ea027c3bc80990a363ecc5648b19160e2304480890d120e1fe4473846308be26644198811117a10f415b82bb1d3630142f08c3f059a017437686f30d32237446d88e310921e944018895107e0fc4151817317aa0e2c276803f0aae0a0413d83590781025e37e85d50b3610d479e8541096d00464b28961013e025c49280690022004c03a85e5018a254405d89570022004c2f2806900ea25844188aa106360f4c20b83db08d61bf436c88d306c2030408081fd1f1902ee2f280c512a21c7432f8a5f09be1d044188901121a241c175881110f622f467882b703ba0fbc1f5829d03261d8a04fca110021025e066896712ca25840348011002601d43b18395017e254404f895701f6025a04fc65f0a36) (q (ReplayFast.packedGroup 6 0xd3c40d89d71ba22bf2043c00500461ddc1908961142a3a7c6fd898508c6117c17788b9118a275c5d4835919e5019e4b383a112ae011c5a4893712ce0264002802312c2250c19080df069e206c410898f130637ec0338087085607dc02b839b16fe35ec5d389510212042c7668d22810f001449b80991692021c492809312b6038c57e408783ee0e6c6bd8a9112a1019e49b802312c2250c04c8b490642255c06f834f1042260c6fd80051492256c0338133010d038e0758a8b1501024e190800512c212046be8ce3137e3d7c26d8a4d0ac20ee470a40879286255c0438092813300140118d8b12c2038c04c8d8b1692011c053813f0ec6035601180050ee625844a1842b177d02664ab8763000a026431480231b161dcc38b89610caa1f5448689071212209440888bd10e6035417a861b06d230fc6018fc9087a078450c82b719f61a3c0428061054620043d440d5928624dc5a480d50642394a04cc023000a362c4b0809901c707845a140998132362c5a480a70ec6008c0028961128604cc1908f5681331d8c04c40cd90322542061c907117a008c6e08960813325840118655000a362c3b9871712ae251c48388bd121a20944a18dfb011a256c01c902b0132398a01cc40f126e00e406a40bf973e18d481c82e50d51029e49b892503da1d12049c0d909be258400280230eee19544c0881b104620844c789d70fa626644c188731802176c6b382c518221bb46df408792c2008c30a861b000a04cc09f8943004e1ddc32a89571cba2d2402381fb0ada137c40d8823104225dc4ad898f13ae1f4c4cc88ad130621cc2078511094a029c2ef83e907de021c04980bf0d9a11742c7886e810f137c0138777010e030c35e84630eaa1d6c38f83b907763bb2061c4df18021ddc36685a30d1e1a240ed9076817f1a143a98fa91b09024e2ae84df05de0bdc35f8bb7034a33fc14d8630810f1ddc17b86c50d7e168c0e98f8080d301340664067881e249401cc2e900ae38c2011c96500d2019c4ab802320fe28743a880c30a4e2222011c08700d2019c4ab80890072008c49b8475012604fc002871712c2197c39c8dd317a2140c2878523117243142d688c503d2425c55080bf0b0632fc0ac86df0dca2f7434282e71322097c4a640bf88ea16b425d848d1a0615a47948f3d1f4e188c34f88950dbe214431b840b20e62ef44a6406780d211d4049813f000a021c38b89610cbe1ce401c80670a420a9c3a084470ae224043848dd31542275c49b8b490fe616ac2a883950d0a0c444a8409380d200e449281f7017e255c0618093137902fe01c80e30ec6021c49b80bf12c20e544a880050e2e197c29085451ba62c64480890d120e20cc40888bd175a300c2f083e9012a25345078d8081c701a4067c9bd0016288a011c069006200e400284750b56288c0118cbf0c6643142d68f3d03d2340c2c14025872a0c5c23a907f0b56288c3b283e7004a1a8c2d881c907bd014e19483b312ba014c40c40c7881e029e4eb898f076627bc540851f0e9901a603489250072021c03380a71cf225840028775146a2434408865f175a241c45e87e31202275c419851b03ae077454290791f1a033c3c08f8b0f61029e4b08005010e1dd40338a35121a1f8c48089d7106601a449289dd0a36075c01c8b490e1a031c1ca8951076641e476f812f1ea6066406780e30f0e16e40538fa2818f00143868961010e1dd40338a35121622b4483887b121a1f8c48089d71212146c034892503ae1c5c32f84df01a621fc05b8427098e031c0d38db30a221bcc02e805b08ce2f8c43488670f0a1e7414d824881c71c344a883290ed5021e508803880d32594002803912c2019c03489670e2e146c0438b49129a374c1998cad03e6038c703895681c70014055c08d1475021e033806912ce00143ba89610a361c5c39f8907117a243440889011066197c01c8087017e2eb42f08b19180639e404ac005012a2582043c06912ce00e449b8317000a2584043895701f6379c1ca89511342256c74c84b51de609c2043c005011a256c02b8da514aa3bcc5378c3a80d30e8401c40678ec600e2029c62d174500e600280390e2e258432f894300d22594043826d0156014c071892500ce03d2071c00512ca250c0348039010e014c055873912c204044a68e6301c504063e183c3075503e60fb80c3009222243a84053815625944b0865f000a2ca44868907104a22f42018d01124a253407c831f0dea32b42ef805308f21eba07cc00501562584594890d104a34044a680f912ae100c4928907117a2044480851b0eea1c5c32f802706920d3c06d80c9020227844ad410193ae00144b08559191a38f40808275187e300c3b4410193ae0adc15d862d00be063c530848709d903e60028b29121a209420189250e2e258403a808d14760c7c80e40ab92ca001438b896117a2374c46185030a36209420189bd1249021e4b280050072258403489431692011c1908087015610ac84580e38462140c50e40ab810e250c034803916920c844b28937062e1ce40cd800506622ca2043c961128601a401c80050e2e2d24190807512ae011c49b89650cbe1ce401385b9010e043c49280d50856034440d8823104216ac51188c513ae22dc3e989830d0a18cc0058cbf08fe08d479e90c50812104485981cd0c0a0d7c0a74087862e) (ReplayFast.packedGroup 6 0x30e19180050e46008c1d980eb12ba0b2c06b409384ca1a8c306402f804618ec06181f7005e008c6ed809312ca24fc04480c3005e07dc0118ddb012625941ce8943027e25844a68d01103620844c78797130603e42dc8617048e39c46d785dc81af07fc1504093800a1c5c011839d1286009c4b087731ab6194466088bf2056240448386f50b7a398c41989d7012624b424e80db019225448708785182606b404087988187008c31d8023073a250c061896500460e744a1802f124a0e0c4b080d106a220844c1881b118a24fc23a80d70a4e2d5206bc475004e09b450e90c50b72185c5f285dd0c860fa436f84b90d0a057c7a385fc81ab008c49640c392c200bc03a826d000a1dcc5c4902a8133046c5ef407781d20494828402f926e00bc04c8057004600144b081f716fe376c665807714da08f44d44099805e008c0028961124a011c1ce8943126a376c3288773125a02564a886b312e901460768050805f00bc49b4089a17e2d3422d8a4e805f259404481f7005d02264b28023061a2d240238925073a250c49a832108ea022451187f301a2002c6558a1d218a15a40e6895b0822045c2118035164d023e79784d7075a3f7a043c2bf16ad00e6002802300ea1dd438b803912c2255c5a48047124a144c38684df011e19444a389011216275c45681a700e2255c4928651128e242c4568c7109be241c43d890910e622f4480898f1cba0c843c185111802021c1628fd0811f008c0388039124a2d244ab80751cba0e64047807512ae00e449284df1cba0d140238e43110220940fd408f89be001438685130eea1c5c4b08b111436192c4148913011e0ee47a7408f92c2001438683eb09be144c3ba87171c56286c3e788a9122636f4762408789be021c6668e42810f175c5884039926e01d44ab80391692008c18580050446365431d82dd1f5e256a01ccb49007225842dc80050eea1c5c01186510c2a023c4a3403980ae008c1ce894316920c84289830b000a1dd44b290351b4a081c5b88223001a24345d38825007207b203bc25714d901d60118dda80cf2ce4487881880b7008c31d403f91f60f9a01cc0df069d00de1d987230e1a206c410883313ae203c09789ef0ebe1b0415d4023813225840118655000a00fc38b87730faa24344838909102222f44398037093600e417a861b03c230fc21e8e41056e300c2f08cfb0d1e01744044039807e001438b802312c202643b987d5121a204448089d71066263c32a893716921c3402d80670072012c1ca892512a20ecc097807512b6045c5e2815080b72d2401b803f000a1c5c01189610ee61f5432a80c300720e544a88a5d13421544822895a807300fc49b8b49008e001438b802312c21dcc3ea890d104a250c06a8321054900de01f80050e2e008c4b080990ee61f544848873120e22f44868811120219544ab803705ea186c0f08c7f175a0da461f843d056e33ec601868f05462014403878510d601dc2168175182e119201bc099007e255c002871712c224dc5a4803900b6250c033804b124a00dc73c40758e2e2d9c3ab85510d0a28e201bc0d30a42001438b802312c21dcc3ea890d0fc624044198907076608440a5812f07de00dc3c8404b83ee015c0258ba7001a37941464067800a1c5c01189610ee6323a02dc32100e900e649b8957007e001438b802312c202643b987d5121622b4483887b121a1e7c4128655011a030c4ad81490072077c492403f92ce0e8403389670132258401186551286021c24d803f129a02541cd853512a203fc02d80c101a2122c4928009017a438202dc32312c2008c30d82f50caa00140498b39140620dc474882100ba016c7ff8983214e17843a7901f0d950256033808712ce2bf401182f512c2250c00287771d3e026424d803f004e186c1368655064602544928b8901a203d45b1820f1406208441b891500b6260c5428c13187e3a0204ac02305ea258400287771d3e026424d803f129a01a44f0895b012a03040b581f3195a035c8704095800a1564191872300461ddc4b080270c360bd432a80931672280c41b88e9101a2454412805d00be016c5428fff17fe0adc60989eb070e142424387e4807f2584011861b05ea19541be8d01064200fc107873b1042036c064880d0f2e349c61a877c810f02644a1806712ce255c04380e315fa026406f803f12c2008c32a82f50126203415d805d056e2eb46938837000a1c8c1918b39052e0a7414c8fff1036208c4108825213e0edc4cc87971d0227ac3c78d2f0906143439387e511260e0c2af84e0807f2584011865505ea024c40682bb00ba0adc5d68d27106e186c002837d1a020c845b189870e76206c4108243047e263c3cb89831376300c04a82a3100a201c40187a50f0a01dc2168c23007e04640ba81cf190606d2071c02312c219544a180ff15f9021e011806705ea258432a80990c36259c002808715f9024e4bb8f8e810f1ddc06f802706462ce440d88211066275c6308873035a304c5e1406792ce0e840338047169224dc4b38099000a008c4b089430642021c1cd853512a20ecc04980e301a20dfc29288f10442256a071c92503ee31ac6bd909b1115024e4c28861085603042b240878132250c0238b49000a021c049813f09ee1cbc4ad4093926e2d244a18087000a008c3bb8321124a31ac13c895b0182))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac185821f0516056412b8cca81e70b0c4a683af00860e8c4b28043064203cc27e863a843f05dc10f8f3c85870ebc021894d005e0b0c1d1ce6300ea24da161c04306421ae438b80270eea0e8c587881f103625dc16185170a0e275c483895b1abe156453043af92ce0ebc0218783129a0c845878977120e13f44b2802f05e21dd478443af92ce0ebc021878312ca25343b9832104be08741178e7b103e140c0cd43118e6e0c421d7c04312ce00bc3c183a312990e9e31e86a8800b0f14002439f9a7e00121cbd01700090dee1bd8004866b0cd400243919e6a001217dc2fb00090e3686b800484c309840024389878e00121c3c82d00090d6e1ad800480d701ac002435d86ba0012003c00700090e163b0800486ff3374002401380261f6a1bacac300090dbe6ff800486d337f4002422f845e00121b2cbc700090896112800486c723340024361948600121afcd2900090d666a1800486a72d1c002421d843a001219fc4c9000906160c28004866f2ddc002433199b20012192c40100090c7e5f7800486331ad40024311867e0012186c39100090bf61ea800485f31efc00242f1a08e0012175c58500090b9e4a7800485bb112400242cba0f60012162c4d500090ae67f08004854b38d400242a39932001214fd05900090a6e8358004841308240024291a0020012147c69500090a36674800485132aa400242799e36001213aca29000909ce81d800484e33d14002426f93a60012135c5c500090996522800484bf2af400242519ad20012127ce950009092e3db8004849330f400242439936001211fcf25000908e66698004846b3874002423186de0012115cf51000908a67db8004844713ac00242219862001210fccbb0009086e79d8004842f3d0c00242119e4e0012107cd4f0009081653a800483ff27e400241fb974200120face25000907a62ec800483c319ec00241df9d5600120eec0131d2d076e5538004839f2f8400241cd9b4200120e4cdd70009070e6fc8004837b29ec00241b599be00120d5ce1b0009069e0098c40834b004c3f341a380261fb20d0c0130b85066e4b58004832727d400241918cda00120c4c66b000905de2f5800482eb086c002416f845600120afc21f0009056e1ff800482a3004c1f9414f8ce200120a5c67d0009052633c80048287101400241338bce0012098c5e9000904ae2f68004823317bc002410f8026187a080c0130c4103fe2e4800481f3171c00240f58ce60012076c66f0009038e114800481b70fdc00240d787f6001206ac00507f6411c55484c8819333ac00240c38baa1522049c48f0df1024658e800480eb0cdc002405b800a2f1c18582910cd20f9a021c9431efa0012017c26f0009008e00285c505f6179420b831b1f31004e2e98005805e255c0118ddb008601d40118005073a250c023801300b62ca448688250eea258428d87171e3a0fa448085b9125a254459c8fb9018211fc25a407580ea008c0028043073a250c4b0805b125a25441918723008e009c00987751652240448689091066275c41288731dc62ff41a780db0192024430d88bf0ca216f417c89888123010c048892512ca008c002839d1286016c49689510646004c594890d104a0d3c060890113ae1dd4391802700d228040b5833b001a335c1fe8c97012502460218023000a0e744a1804700b6004c1c18ced1bb5010e0178957129a038c4a1800500b6004c011804306fa03cc6ed404380462ee4021408989ba156474281170e49010e071894300b6259c4b08013000a2ca4486882508ae24044eb883312160c8428d877512761c5c04485b911de00bc01180d512a20ecc7718bcf10322f041c58edf0d2205c43dd87bd16721e8c40b8dbf0f12036c0c4818f00860bf423080908113253401180e31286376c002805b00261dd45948901121a275c4128d0108ae249449b80d512a23744635895a80e3031c4ad406398da2152017c023005e376a01cc1ed1a321b0c4ad8ca521022d12017c02f0026144c00287750e2e2584011892509be016c069808900721ae439f90e3121a241c45487e310f6109c05b84a9010a119c43687ad07de018a01cc02f124a004c4b08039004625946998070813f11643754089802600143ba871712c219741f58c78805f00bc01cc49b0072004a017c023073a250c0098513000a1dd438b808d0e7e256c48688251a022534667812d12a22ce406080df03da0592009c013005e255a009c0890026008c04f8047073a10aa04fc089124a004c011826d073a3812044c0231bb6008c1ce8943011224dc02d80df01aa254404f80cf12c9027e002896104723302044c023073a250c0fb801312c2398c044863a8027008c49680230c76008c009839d12a203b44a181f712c20bc440d8821131e20cc4c1809f129a2ee44b38089888a24fc044409f81da008c1ce89430646258400283b30186027c4b380d700622592076c023073a250c5a48bb912ce18ec061c96101be385c290881b133a20cc325865d0185004e011863b004624b44b0895101da01d429080e31286037c20c82f1133a249440d88231042190c325865d1332260c6a4800512c2008c4b2895b127e111c23a85b90c2e1b7c6c78fb90d0a120c00940ed92c201d429080e31286037c4cb899d1036192c32e883301862d22071c0230739035e4b086530c8a) (ReplayFast.packedGroup 6 0x3d4c559829d081a215c0d040e187360082066c26b051e43241bd80f30019016e5dc802192ce016c07080cd073a24dc01189570a262534092896505ea1de432c813512b6120426c871302863e7c43f8901121a241c484890b124a20cc11d881110f621cc456839500422c4c6108951160e1b24194871d08be18ac0f782cd0989050e3b180e0826b09ac1288b9f0126057c31f82e102ed0336070802312ae259c5b2895b0046255c2898775129a2dc448089d704d62e7c1ca86850199038602d89370046255c4b38513129a09ac4a1837d01c2050c6808255103625944c785e5026a08f445283ad07b60b740e0414392ce016c0708937129a250c1be802312ae144c33289650ef218ec06f8f7112a9043e092896481c3016c49b894d12860df4190802312ae259c28980a58eea207a02dc02312ae259c289826b00b60e5407180c90ec605dc4a880e10c860fa438e89250e82137c069890710f6390a02dc02312ae259c4a1802702860294109896502b210ac66b805b01f619644808907121208ec43d88730ef209b401189570a2609ac19a805712b6120426c86dd16260fa406081610216153c204840d0c16107c421868508ba233c08786c680b7029466b805a82b3084c4b287791286008c4ab894d02b218ec57b8b2d040f256c19a892482b3084c4b2802312ae144c12a414382860564215418f87d205da0acc9670046255c046833512b5050e4b387170eea250c01189570a2625341358f8316e224045a08b42826b09ac2f2860c816b2eec0528cd7004609ac147833500ae04d40b08109016602d417c413585ce0d2c1e981c70d41046606d8118824b179441882230636105a052c61d014903ee32c8de281e70d0417c40e9812e024a070c193053e095c192800c8193038c124409b866a024a04bc26b017d025626980b91aa5024e135840f1b9a0922021c26b0c1e1e540744023812e010c04d809500460f3c04980c302723cf439980c902fe03ec1ba409392ce025402180c901260f3c1048023008e25944a880d5000e1de438e814318fe117410c4093879e008c4f0826b0672024c2ca875d14a2049409480e10b0d0356652892a81930bc4160825e814b096c1374043812a029406480430136259c49b8e6305e2190c5c18977120e03542818f730e81035601181f7033602b42d786fd0b9a15cc09a807e8193029404a826b004603cc2ca81f7079204e435081350ae60cba052c0c9012a259c4a68043068a02944a880d512ca1de4741890d104a010c680809b126d0356011826b0bca183403a825f01aa081c0168232814b259c0218345012a02944b2809b0ef224dc73183c902b10296011826b013603cc0524159804609ac06b82f104be36dc6e68239081e0cc419f87050415032604a80c881e7123c210831119ea0032074c26b0c1e320430540c98046097c0ac821d045e123c00680e90661029613582fb01e5026e03a8022812b026c011813f093627844b3804700861c5c04a80c900ee07dc24e90e11bbe00341d683c303fa2544191818912ca1dcc32c82f5136e227450c80a5031e3a320c4c0790311032602380070e2e008c3ba80c912ca31fc22e80d7043301a421240c98046035c1c38a0f091e33d487040958046026c04a807703ee12741b4800c812b259c04d802313c203244b2877312b61c2c38b80951202275c12f8069067608bc500800c831311ec18d821881530924590823e812b2ca431d4023812e0254011835700860d144b38b49124a09b41e78189043e030c09c80a905e1087e1ab8b49079e0e0c10489650ef2368c4a8821f121a3ecc405421f904a100c405420b8b2a18fc27d863884130e1c2ea83da8313008c04a826b05e208ac24785d50e0e3294117825e8153097c0178b21086a3314127844d005a041431485b4812b025c01183570086259c5a4892507060254054816f0ee6028c6d180d1168505be017896481530d5c5a483830eea33b417886431526243441280a8812b008c021892512ce025417882cb045502561ab8b49070609ac3ba82f10c8608ac049809481e7082421a40238046259c04bc0d705e2097c0e7848f157e082c17c4041831210d2011c73904be010404b804301361e0c4a68925161e206c41084e3131e1e5c4ad82ff027203cc49b8023000e259417a8281006a035c178872b0d0103ce135817502de1cb473d81bd198a066a04bc25f0082026c16581588083253402183210f06026c135892504be025c060802d04160d3440d882112ee08ec3cb8907008203cc0288e7b1f661c1c4b282fb038103ce0fe8175040e24dc0118007185225940ee8fc71fea1de46da8d2b09ba329c6c94041924a126c10e805109ee010204bc9250f0609ac0798b0f12ee241c04b84f71f66256c4b282fb0bca0e1c0e085750d49025e07989250f06025a108c2430379025e587881b0476263c190826b06de025c4ad811705fe2c8c1ed823d12ca183c3bc84091bba249a079c92501e613dc1b7895a82b30d94135822b02663cf42cd863f0c8202ea079c22f043a39ec06b82f1096e052c0c886130869026e4b383af00860b0c4a680f307462594021832109fa25943b983210136056410e881f0a0608420acc77306421c5c1458937173a05640608ccb130207f440d89771066241c6958e87125a25441d982a082b309ac0ac821e8517)) (q (ReplayFast.packedGroup 6 0x6400940cd84d6259423a81ab057210d429584ff1979032605d89430042011c1368b8900463974492895704d6024c4b280c7194a1c1c23f863b0a4224b44a8862f1eca032426d83cf0826256a064c9430042011c1368b89004639744cb8977120e20843cb881b13ae20cc1918925004e255c3b981ad1df23a246958ee310be3e844f581a3007a080413b40c782b608bc0bb40bb9286249401080470046255c85c8d730ef2043a05ac02104d61be41b6822b046a10d204dcca50672056c4a881330c862672038c12d1d6d016e19e8b2105f2092424b81ce80971c5c1998cad03e601e413c83770096148439f890113ae0cec006404b8046255a012c4671f3a0542010c05b0742012c010805b004a038444880f3039e10d4124863f017605d41ad82df06c1016e05a805b00e21d8c01180cd013502d60388021004a02fa038c0210046255c4a6802512ce249406380c9016a01c4066c54d08aa08d2064c55104ce256c44c8d4880e30094010807103f2425c2e6861d0ccd01c6012802100e216c423481c0816b0084012805b016a24dc4a689250702259c011895704d6175416a8c630d420eb41e483d312a204dc10180f112b5031e3b1805b92ce016c010804b004a008c13580bf0136153406d8455026502fe2ea82d5219e19d2038c02500421a9435080710b61016e010804b03ee250c01288ab12ca253402d8937012a18ec32c8d0112ee241c04d85030a761d040e084350e3a18fc106409b804a00840568f870b9a11a409c8434812b0b5429585ae80e318fc2e684710869012e2158925128600944a6802104d6012c36a81bf105225cc22b404b9286008c2158925129a009c4ab826b12b6136c08b82bd0812183c11e88ec806f0df449b4025804200941d0804b03ee2eec4a1802312ae037c4a6832100622594038893706fa0d2401b80e91046140c294895b1332073c2408f0704c900de5dd8bb905ce0e6c3a585af12a2190c2a8803680e307dc066404b92862494010802500620b9c011826b0096140c09d80e92192103c1bd80950e0d012e010802500620b9c4a6802312ae09ac1cd874b12a202fc1d98ce312b500964a6807100960e544a8839d004a24dc4b3802312ae00841c289650ee6196417a87630a4224a2025c94d009625441d98329004a24dc49283810046255c04d81430d72031c074895b0abe31f204dc94d009625441d98329004a24dc492838112ce008c4ab802109ca031c4b2809b08ea256c63e8b030aa220a465e897f1a9214aa063c94d009625441d98329004a24dc492838112ce1c5c386802312ae1ae43b980e912b62c0c27a8829105610344ca891510a23114625889480970e54038402580e20084012804b124900964a68071072a25441d9826b01c605dc1ce87630046255c4b385210e2e03243218741120220cc097890d0fc6008401289650ee60fa438680d3099a317c0cc895b029a031a038c9670e2e008c4ab894d12860c84038893706fa03f409a8951076603ac3b980f716e6409c4c78833159e142c0a440eb926e05644a683b306fa0c8438b802312ae00844b2815f0a42037c70b80eb133a206c4108977003a20cc3cb895d071605c40b980931aaa198c1589007032d057e010896508ea26f415c853b086905664a683b306fa008c4ab8925184a338c40d898f11f208f40ee41359286253449b837d064204d407e814392ca00841358475057206ac21a40fd9286253449b837d06421c5c011895709ca03f44a883b302861dcc07b8b73204e263c4198acf0293147454089770fba2e5a0a1c951004225944cf894d0766008c4ab8021124a338c04d895a81fb250c4a6893706fa0c8407e813589fa24b207ec02112ca267c4b280210046255c492880b0a42026c09d407180e2259c07e87730e2e259c010813503ee033402d4135929a250c0118957124a04d432c873d13363c2a09ac22b06bd01c64b380fd0ee625344a183210e2e1c340118957026a0894492842b16e624b44a88c2519ca01c440d4135886610bc07e86b91286008c4ab8967129a008432c86811a6208c448688251e1624940fb805b00ae02e41b840fd9286259418b8021129a008c4ab84752086033c0058243124a32f415a85511afa256a079c2e70a520b542d787e90d4902ee31f80bb1cea0d6a070c2e70292306a066c02304d60a3c02b8b7f01732e9c08440b5819209ac071817708a222ac1ce82bf0d02173409c409b84a20024130409388ea24fc07a86e280b718a402b8ba70d8600340ba8af4808709ac4e7402180420e844a1805b00420b9c4a6802304d609cc04980f3013624dc1be8771173e010c31f84348137250c04980f30046255c06f8515129a0c8402d8021019a03840e7809b0ee202d4215409b84d60a3c078809b219202e400640cd8046255c26c84df040d010e20784930085024e4a6894306420084173802312ae03cc066893706fa024c0e78e2912b6077412884930f29024e4a1894d019a24dc1be802312ae03cc06f809312b63ba456040cd8046255c079851500b60084066813b016a2492079cbbb0041016e01083a100b5038613283e91d760d3a04dc49305f1016e02d894d12860c840118021003e25943bb895704d603844a883b30e4603cc4ad840f012e03f404d842a81e71c8c1d9870d0902374448d8913123220e4409887512ba) (ReplayFast.packedGroup 6 0x190c327866302f600743fe8fa300e2136436e811b1eca01e400d82f3013101e600184d9048e0c840138b6104ee17d459b8c9312f901c64ad857b0edd01b64a6804b03da01b44b2880b12a201bc26c800301f6241c38e8481005617043bc8b1f10f6144c36e801b121622b4480823b004e2eac0be80710f0a0bdc177879880df24dc02b806f12b501c626c800301f6241c38e8481005617043bc8b1f10f6144c36e801b121221cc32c8bab00e21b2454a87850d1a1e62038c0030e3a03ec4848873120e21ec4868811120208ec32c87790a26009c24086dd163e00ac00d85bf0bea17cc15d8b3710b61b32037cba7063e0ba2036c003126e015c11b404b800604fc4ab80d7055a0dbc02580a7096a36dc2088965000e13e4382877905ea196469b8b610e8611744a6890d083a0f3c3ff803510c501a628987750e2e15bc39f406580060f3c0ae83030591016e09690828097035c15681f505120cfa009c7630025007655080c500fd004e0018013101600741ab863b12ce24944a18951008e144c06c84df07062b3c7b283271436267440d848309021f3c32786631e6619dc4be87cb00763bac0aa81d302410076001880b0026126c215863b12ce24944a18951129a144c06c84df004e2514596871d055230946728d6319a2286c19387790c9e198c40d86f3090620a4463877f085a22544198c2d119e23844288627081640642fe8605003a0402022c6fb0355004e009895680870d940a5811880271d8c0094029808a1d02009c0130052259c49289431c0a010c07f805b00962d0a02dc0ff0ef21dd44b281ab037a090c0e0848f0631012e5678977120e1c7439e80458c8606f2021c0430a061504309843501f2202c4a8859f0ef208444b240438c76014406b880b096e2544380848f159e08444bb8965120e1de474140298006004c21589251286253449b8007048e00a40fe863b1a022d8440d882105da0bcc4c78797050a09f401d88788053000c028836f12b6045c1428dc51051008e07c8434802709b402389670856004c06b89430042008c144896480470c341368b4900a2007c281825480430c34028811d003f035c15184b709220c7a009c30d06ca0144151400380060e8400183250026259c010802312ae1d8c1ce801f12a200a438e83cf115603546ef8965124a3cbc32c84cd12b500a601080030ec6004c4b38029058a256c1c2870b12ca1dcc025402992ce1c5c0018021073a1d8c0118957124a00a435c8659099a256c04b8c7b042d00a6001832500421d8c009804704da008c4ab826b12ca11d40d582b904c2027c21a82a7001a318c2798643112d007e1ca80028027259c00183250042008c4ab839d0ec6004c1e7812501aa377c4b289251e5e1de432c84df1e82256a009c00300421d8c192802312ae2ca40468901120e256c0ee89d710f6311c2078263124a00345ea86e9011d000e02180290042011c001801f0062259417a89430046255c1cd8951008a190c0e784e5018604340098924808b0084023826d0052000c02d801f05ce008c13582490e9604cc294815b1e4632941c789e6803f250c001802312ae007c1cd89510646010c5248044803f00a401080470006007c4b282f51286008c136895706ae09ac4928e5d1712137c02184030a2a075c79b882310420a6c01e803b0fa61f844cc880f0c8600cc2398bd515820adc0d48c15052a2fe2021cbbb000500a65dc800280332054007c1830085000e00189670032003c010804704da07dc00983cf02fe1b0c06a4013804201a40fb816902522e9c16280130dfe32b403d802902b6003406a8c4f03120e9a009c02100d207dc5d38371004609ac009810902b600b6016817680270084034837103ee0b1401186c301ca329487080d5189e279c1c7807b031210cc354400f8046255c28989430042011c022848109b202341e7812501aa259400780fb0cb20bd448689071fc6204443d82b717562d0c14c829d002601b2022c02112b601c451d402988da011403f40198006006413580c70051010e09481ca80530084652802300d232b40fb816b174e01ec03c830f08ee0424032809c8033000c4b3826b018e008c4ab802101aa43841e781f30155000e4b389430042011c136802312ae24945c480290e2a000c441882312ee266448380191a92281c4ad8643081e02a200cc9430006249401189570042011c1368b89110625dc4838821101e208c4cc881b04761c5437f80bb1cba009c31480cd0cb20bd40518741056e0aec40581c1037e140c4a8846912b600642d840038dfa02ec0108093016a25944a880030186070411582348033154414c848109b6282400c81108007250c010804704da2e240118e5d132e25dc48388231332206c4eb871d0646249401389571a621dcc323865700863be442f842d12b621242408a09116e054400181a08053259c05d89430042011c1368b89004639744ab826b01920284652833d0672026c0ad85030a4205dc3148029005a067c20383f9014601ba050c96712860324492802312ae0084023826d1712220c411899901763974135870708fe02842908d49094e256c1f48b3d02660d7482e84690d01028623f8943124a008c4ab8021008e09b45c488831042203c05d8e5d019a196417a80a3056e0aec061880b037e25444ad84990c5e0a1c14c829d0142))) (q (q (ReplayFast.packedGroup 6 0xa402d812d194a42ba014c003000e0dbc060848d0a36253473182470ade0c8470f8029104e206a025c05705c60bf2024c17b0b9a06e400e40258006057418b83ab07b23472004c9670006009400480130a360124025892512ae24dc4ad81d701a6352443b88810fc627444a68333073a277405b819500ba017c0b6839312a21c7433b909f0c9e1332025c00300920094004870f0026256c49289370096253419989dd079e0dcc001837f04d201ec03e80508097000c26e81d701ae146c1c08247022e1f44025877912ca0e544a8832906ce20bc3e988ad02ae00d4212845d08d611e42ce81c10b9a1ada025c003022e091c1c0839512a22cac1948aaa8093000c01280090e1e004c13680e3072a0114492895712b62d244a88d4909020ca438e8877116e13342db864302610116071830d00721c0c3728354804b259c0048013004a0114492894312ae256c1498e05144a3492022c51b01ae24944a1893712b6075c70280d109ba2774687894d079e01143bc896508062bfc4118035115a109422e846b0b3a070435b404581a2146c5f68f710f9e25447478cda804b004c004826d124a250c5a484f712b500260048966802b120c05b84a900ba017c045884702a100260098015008a0124025892500060ccc1ce83571692255c01283cf07ba330c797820f18ee041c004826900f6014616c818707cd009600180d309be146c3ba84f91652438c486890711521f8c43d8a2b016e12a421d805d010a0092025c33301c6021a024c0d7091a077c1b7810301de0e5c83984f30a961b9422a82710441011600a80130092012c492894d126e0e0402887790eea25941ce839512a2014c008824302f600742bd80450d41014e0018329075a1734565808102790146001801312ae034c26f824707021c440eb84bb00a2438c7988829118e1f3c454832d176a32bc0a98fc31a3e06c4450889f1146214c3c28f110f6a102c2e082d30c090146001801301a6137c1c081d70a361c5c871873f028e3cc44f288290f9e243437b84850aba392c5da87e3159607ac239404b8092005425d801301c60e5415f8925129a255c4a8804b0ef21dd44b285cd00220a941c8843480971c7406984df03ae146c4d88c5f13ca3cc48718901121a22a448988330fc60e7421380b718da10e402e8053109e0542024c015091a0dbc08180ef072e083c13a403981c609d200ac015007201244a18b89124a255c5968d630ef20f3c0088965048605ec00e857b07f2011602281c0809314f400a4039802a004c0ef836f018200e44a18b89124a01241a8897719da241c1e78fb312ca00442a582431aee113c0da80588093004c00a803912862e241ab8b49000e249402489650ef20bac4aa40498006009c1b780c101ea06d40de81050b6e0d44676881b079e23142b5403986de077c06b801f020a06d402781c904521154212831708f9007e7978af1079a0f3c825857e802b000c009851b0856007c4a18d91124a25344ab81d719a2089c19084df1aae286c1a386ef090a120c41189771cc220a400a87e1120e044c05b8313032a0544041884510921f5c18a8178803f000c21580130a3612341b780c1003e00e40248943124a25341a8893703ae0c84123881b104625dc0038c5b0fc2241c5b086ed14160acc3a0403980060dbc24680391a261024060842b0a361de44a1802705d63934492894d126e20a446387f90642091c0038acb050a3e9413f8113077d0126001836f018212342158943124a25344b28937044e0c8412380f5000e206c62d85b7037900e61b780c10856250c594890d104a26044a6401f86de03040ef80d70856004c28d801f038625940828779015e2734825854b00863e7c7828942803f0dbc06081df0856004c18b8943003e00e4008857507a634444e640399ede152a00fcf051651004e3b180030026007c31489671286012404a803912ca18ec025826d0c320bd45b0894d079e1b0c1e58ca506e60b6418e80ad033a02f2025c1bf0c5224dc0238b7f111606740f34049800618a431d805109f225944de804908ea12b45aa8aa1038e012a028c003126e2d24067896502822d0a025c19d02c900e64de84750eda413200fc7630006004c3148967124a250c31d801f070600e44b2865905ea13e430c81bf16c2256c4a680c30096255c72e88831c1a208c410851d13321e5c4078a09183e30a415d81a717d60182025c537033616bc2da86fd0ae611a423b81f1086900e631d8943124a007c1c18629005e11d44ab8e5d1106208c4cc85b50a06002c639904312b615c4550401f928624dc5a480470072259432c801f12ae3c2c4bb89071a62202c0df818a803f14dc00f830d00a100e602389370c5200bc23a8a230016090c2d885691016062a00bc0030706265c4bb8907104626641918619004e1c5c3b98c0d01ee0cac285851d1066275c3fc81ad180e34ac7d0885f112a212444f81a70e41004e3b18003002607b44b38943004e18ec025849b0a2601a402d80470072256c240808d00ca25943bc861905ea196407d8d371202243448389091216117c231823b102221ec43988ad05760adc58986c902fa005c1668d0c80d3012c4a6806d1cc62d0c0018d011036263c5b48285035e042c1d6851304aa25940348977120e20843cb8823133208ec4198027027e1c7433b88f70e82) (ReplayFast.packedGroup 6 0x275c412887b180e005c00d841112b612042538b8107d212f458a89370c3217f437a834e803707dc25d90851cc601ba00bc0df06a10036001800112ca002c00684108023000c06b828d059600bc1b1893712ca13e41b4822b19960e2453c400580ae2dfc00280b88017000400989bd08ea2d3c25684ef0a990026009801b0012255c492800b072a254438e801112b6133432c839c8023000c00586b900120044492800104ce005c83085cd0826199c37d859b03821ac41a982e5126e330c01240178006002c35c801b00120044009800112ae1484133906103c617344a884130cce1c7437d86fd0b36070434284d10d620d4c06d810b05ca24dc19b8cc30c321d044a68901048e26aa005c0030026002400d80010022255c49280d312ca0034387841112b60aac0058d49090224dc43b8881131e1e7c014877b123a005c4a683810059005e1e780c31986090c00b402d8006091c08b834306ce00ec64e4029961639e200bc00320860814184826880170004511800b002d00460048011003a0e72012c3811299007600184f916920e540a089508023000c00d89570002004c4b28475001a0a9c32190430db20c2484b86ab086210cc2a690c4801b11d42b88aa10dc6002c15a82428013006c0008013001224944a189570526148400e896503aa255c4a1800d12b6136c2408e0d1eca19644aa400d8006099c0f1906112a217344cb899d0022104c40d86430cb21bec37e81c1131e0e2426880db0086042c1258937050a0034578894c803b004c4a1801b124a0a4c4ab8001001211d41cc835109e2208a00bc00108ea024c00982c71446073484b814f00e616c418386ac8013000c00d800100261c2438b8025003a1dcc492894312ae0a4c5b88901121a23144eb88251782301c0048457036618641c1801716e62a9437a883b059e0ef200ec71700360004009892512ca250c4ab829308ea0e641a8882312ee26644838d49140e256c32185710039009600d80130a42255a00ecaa12085006e001801b08220074022821a803b000c00d8411003a09b410d401d8006006c2088013004a007449b80010a660b2c06b81ff083601542d385cd0cce10d431981da804b000c000802f00361044009871700520074281873f126e2434412830d03fe013c73d83310182002200ec19b049e1c042488105051e24da00dc003000200bc16580d7091a077c1b7838d0a060074014801b020603bc1cb8039126e05bc3458619066e00947cf82f513bd00960c28434803700a438b836f0182077c281801b04da250c5c4802480531dcc4b240259e0a1cfa00dc1df0a060dbc00d8964803b12341c682cb04ce418421a85cd0955006e060877316e224344128009924a011c113400192ce000c00084110012004c4ad802501220e544ab8951011a1c7400d815d04a62d6c4b2820f0ef23a4463b401b8006002400980010e1e10444ad8025072a25440488957011a120468c851b129a00a449b802d0ef225940018247072a2544194871d0122255c240839d003a190c4468b0d0e82006c0658901121a263c419867710221e145d681ef18ca0a5c04c836a803b085c0bd80e7003a0794091402d80060ca438e84810a362c7c4d888ef01ba032c4808907121617043c68785106621ec456884d0dba054421c85a503b2063462a4029872a254438e809112ae038c14f819305fa085c1828643073e063c44640258006250c012826d0052255c56080df011a22044128e1f129a00b43bc896505a2125411181c0805b2b0443d89070a3629fc52440299286009428d80d706c6001c014804b079e00b44b2877900a23ecc17a8d37121a11743ff841d006a013413d8ca518a50146028814b032208ac0e0833f091e0c64665405186c6035c0958389043a32944ed800c8097000c28d87750e2e2dc42ac8faf1202242c1d689d7115a301c4b281bd03f6117436b8d5d0b4100a64a18025000e146c4a68e630642029401689650ef200a2016c36301ae06f40fd8a0f04861b4c2e6904b0ccd00a6001851b0d2620a43fc828516d206bc014859f16d500a65628002804b24dc5a48075064229244ab400192ce002400080251be22532012c00900020e544a8871d009624dc009839d0052255c28d84bb027e0094029877912ca00b441489950e82190c10b80e7024e0142029c003027e12ec0148957073a012c49b839512a20094194871d0a3626c4480890d120e2424485898f106619dc3f1887b10e600b44b286190cb20bd463f8a950506117c53283b118ca27b424181731e32162c2c7888d0946006c0e2402d80060e544a88329009624dc1238053005a17341f18cd480a7000c388810b024e0dac10b83ad0022090a028c02d07c60592016c4bb002201c4028402580060ca412387110e3a146c3ba8b7107662404486898f1066275c63088111b562a141c58ee302e2047c3e487cb0f6a3ccc5d64001802600244a18025126e00044a6805b025a07cc0dd8703194a056c026802d02cd0006001802912ae037c28d84bb027e387c2b7881b1652263c1428b69021606bc1d680010ef20044038896500a3090c0bd801c8003037c808873f1a761e6c38c843f10be21243e3800102a1009600980090052255c4a180df04da015c1128b4906420d3c4bb890716523ecc01289648053000c146809106c6123449b894319ea)) (q (ReplayFast.packedGroup 6 0xe6c4ad89510ab20c8c39189211236246448b8839102221cc00a82f51a4e1b24367864908c629941db83b513d614240b984870f81005606b825d039e0d8c1ac81e1004900260038943001600040048bbb00360e6c4ab895b001f21744a840078006250c0008bb9001e001c00a8937045a2eea00ac9430046003c003895700022534190800b17762cfc001805700020b9c12c8b33036e3474172869c800f000c0008bb9129a002c1468937000e1552007c0010046250c4a683210016259400a8bbb0012003c49b895712b6398c7144023800625344a180270eee1a2c00b8023126e18641238e6305ea3fd43fb87fb118a33f4474852f0d9d008e0018943004e1ddc4a6802312ae0004014895b03a22eea014c0030016015c13680270d162534011895700020b9c25d82e900de0c7c0f68cd703ca049c06f830515aa059c03381b7134a02c405982ae804f000c4a6802312ae002c0008015126e2eec1cd82471cc62072011c0030016000406b828d06c6002449b825d12ca001c0e7812b0aaa08bc10e8024804304b43dc82e506f1007600080d7209600742be401f83ca00fa00ec2e7091a007c18c8214803321cc00c401b800203b40bd8b4d00b604b466b83e506f20b9436d4015802a259200cc0030d16006200ac003000203b402b83170bf240d2009c2ad0a8612e2005c0010742000c005800d00022eec5dc892500620b9c149894312ca255c1cd89510646004c02383830c320bd41a883a51036208c4108977048a090446287e113321e5c4078b311f8e30a41408d270af2427c00a8c6d0a0614343a58643021900560d287b1028a1ecc3c040138006250c000800b073625441918bbb1772009c00689570062259449282930856253411682270b1a206c410897712b6263c41989d7101e2cc400988f9185a1a2c39183b3049a1d7c097838b02e6158c44f88a3112a1ed432d8bc48027000417382670302104a006c00101c20b9c16580412155002e00083a100022eec00589251286255c1498515001a256c09d801b18e500360018001001a2eec00589570a2a249426f8bb91286009c0eb82930976003c4b2801306ae011c1c1861908060c9c50d8aff10460e6c46387cf00761f844a8806319b5004e00189570a2a249426f894303ae0a4c215894d044e08b450d83211cc2208c4548b2f068e044c3f089990029003e00082e701da0122005c00300022eec5dc8009124a250c4b281d701a2002c4ad84dd09ee2d24003838308062bfc40d882310420e6c01d803d0fa61e5c4a881531fea19dc1228ca0801b0034007801312b624944a189570a2a2b0409d801b9102011c4128402801f003425d800f06ae24944a1804712ae397400980030a2a075c26f838304da00045dc839b06a2254450d832715fe206c41187cf007619dc3f0803318da1f1200cc53105ea1b3a00bcbb90001004e5dd8000801f10ac006800117720e6c5dd8925128625344ab89510d0e0ecc40d882310661f842c0400d800600040068009001e0d5c00889650eee256c4928943008e156426e8e051776075c06880130b4614c440d84028027000c30c84dd0ab21ddc34588a71162275c2738b950f3e2a6c4908245022a309c391883c8023035c173848d03be0dbc296853f004610d43838ebd03d1003e0018009001a0004007896512b624944a1894d126e091c30c855509ce0ea43e68e84801f002c000400981ae0024000400d81ae0004148800912ca002c001877704da256c492894316920224010400b85223a4c0ef400985ce03b449781330aee008a000c96700060004009800903ee003c048800d073a0e5400c89570822148400589650cb225444ad871d09021d04483887b0022005c4a6833304f20f3c06183cb19862d6c47d82d9072e1264236807f0e0e419c06d81c0802f000c000800f001200341ce809100321044005896503ee255c009852112b6120432c839512a21c743a0890710f6004449b82f50c3224343ff8247002e0fa425380c111360dc200bc003001e0004006800903ee0e54048801912a2256c1ce84110016259432c801312ae148438e8741120e120401585b710f6004449b824705ea186448687ff002e006c44d841c8037000c000800f001200341ce80910032104400589650e1e07dc4ab80130a42256c2408659072a254438e8741120e21ec008893705ea18644848873120208ec22e846908ee1b2c2a685cd0bf616bc1f38551063a0b6416b84cb021605946cc80e700d5005e0018009001e003404880190822002c1ce842f08661a04099401196fe2d7c58a400d8012003c048839d003a0032007c0090002004c0088943002e003c4a6801b006e00a2007c1f702ba0f3c0bf80c3079624b4180830f102a369c007402980060024008801712ae00644ad8481001a004c4a18027129a006c1908e17126e3b4440d89770c32091c4c788c5120e0a1425f86030c021bb45b986bb140d005e0018013001200444a1800103ee0a341658937002e25347318321005225cc1a4402980060a3449b8247005e259430c80d710521fe41428ff502160da40b18025999629e200dc003000207dc0028012803300040fb801304ce16bc22580bf0a99005e0fb83cf00ee05fc1e5892d0031004600180010012004c3848717128600444ab852101be0034345877316e224044868907118a) (q (ReplayFast.packedGroup 3 0x3e1c4e2874a800b000c0008007006225940068bbb1772001411689368013000c0058007210a10440ae81f7001a00045dd8bb900620b9c1e784950796007c16d84af063a11b405e906702b60422002c0030016001c0fb800d000200145dd400780020e84005800105ce250c003815d001200445dc83cf092a0fe400f801d0042255c4ad839b001e2eea008c003000e011c00489650c32250c00580010eee00444ab80170026256c68c8bbb158221dc00c887c8027000c02d8ccf025a07b466b81f312a206ec06f8a1f0e0a2ce411e8b5d15e6206a008c003001225943458777000e011c30c89430016000406b80110026) (ReplayFast.packedGroup 2 0x10742002c003800d00022eec4a189570736037c4a88005210a00244ad84811672206c4118fb9133216dc00185030e92129c1f481328007000c4a18001000e2eec006895701be0e6c4a88bb9000a011c59c882110e600c44b280090d16186417a800b05ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401384 : (runProg 6 (evenMask 217) (s2401384,get4 s2401384 0) p2401384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h18 h32 h58 h60 h92 h94 h96 h100 h108 h116 h122 h123 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2401384 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),Z1755,Z2618⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,(R Z996 u18 18),(R u57 Z2067 57),Z2803⟩,⟨⟨Z485,Z3873,Z485,Z485⟩,(R u96 Z1210 96),Z2325,(R u121 Z2942 121)⟩,⟨(R Z649 u69 69),Z1402,(R Z2433 u103 103),Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨Z387,Z3753,Z387,Z387⟩,(R Z1046 u5 5),(R Z2138 u58 58),Z2837⟩,⟨⟨(R Z519 u3 3),Z3939,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1239 57),Z2348,(R u57 Z3117 57)⟩,⟨Z705,(R u96 (R u94 Z1539 94) 96),Z2459,Z3351⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3613,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z921,(R u37 Z1912 37),Z2748⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,(R u94 Z1120 94),Z2183,Z2868⟩,⟨⟨Z549,Z4030,Z549,Z549⟩,(R u121 Z1280 121),Z2373,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z745 71),(R Z1578 u32 32),(R u57 Z2503 57),Z3410⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3666,(R Z269 u5 5),(R Z269 u5 5)⟩,Z956,Z2026,Z2772⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,(R u71 Z1171 71),(R (R Z2248 u36 36) u60 60),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R Z593 u92 92),(R (R Z4155 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1362,Z2401,Z3251⟩,⟨(R u96 Z787 96),(R u96 (R u94 Z1634 94) 96),(R (R Z2567 u18 18) u58 58),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),Z1765,Z2639⟩,⟨⟨(R u7 Z340 7),Z3721,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1017 u92 92),(R u57 Z2080 57),Z2808⟩,⟨⟨Z491,Z3877,Z491,Z491⟩,(R u96 Z1217 96),Z2333,(R u57 Z3010 57)⟩,⟨Z653,(R Z1469 u30 30),Z2439,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,(R u37 Z1876 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z398 1),Z3759,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),(R Z2143 u58 58),Z2845⟩,⟨⟨Z525,Z3964,Z525,Z525⟩,(R u57 Z1248 57),Z2358,(R u121 Z3132 121)⟩,⟨(R u7 Z716 7),(R u94 Z1546 94),Z2465,Z3372⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3635,(R u100 Z180 100),(R u100 Z180 100)⟩,Z928,(R u101 Z1932 101),Z2757⟩,⟨⟨Z446,Z3787,Z446,Z446⟩,(R u7 Z1139 7),Z2195,Z2881⟩,⟨⟨Z562,Z4042,Z562,Z562⟩,(R (R (R Z1310 u18 18) u30 30) u58 58),Z2378,(R u94 Z3204 94)⟩,⟨(R u71 Z751 71),(R u96 Z1583 96),(R u121 Z2523 121),Z3427⟩⟩,⟨⟨⟨Z289,Z3691,Z289,Z289⟩,(R Z966 u67 67),(R u100 Z2048 100),Z2783⟩,⟨⟨Z470,Z3828,Z470,Z470⟩,Z1177,(R u37 Z2281 37),(R u57 Z2921 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4166 u60 60) u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1366,Z2409,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u96 Z794 96),Z1712,(R (R Z2589 u116 116) u122 122),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z851 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z360,Z3727,Z360,Z360⟩,(R (R Z1022 u92 92) u116 116),(R u121 Z2100 121),Z2817⟩,⟨⟨Z497,Z3881,Z497,Z497⟩,(R u96 Z1223 96),Z2340,(R u57 Z3014 57)⟩,⟨Z661,(R u94 Z1476 94),Z2445,Z3332⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,(R u101 Z1892 101),Z2722⟩,⟨⟨(R u65 Z418 65),Z3764,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1080,(R (R Z2164 u108 108) u122 122),(R Z2855 u103 103)⟩,⟨⟨Z532,(R (R Z3977 u60 60) u124 124),Z532,Z532⟩,(R u57 Z1254 57),Z2365,(R u121 Z3143 121)⟩,⟨(R u7 Z723 7),Z1565,(R Z2485 u128 128),Z3384⟩⟩,⟨⟨⟨Z184,Z3644,Z184,Z184⟩,(R Z943 u3 3),(R u101 Z1937 101),Z2764⟩,⟨⟨Z452,Z3794,Z452,Z452⟩,(R u7 Z1148 7),(R (R Z2219 u108 108) u123 123),Z2885⟩,⟨⟨Z568,(R (R Z4062 u60 60) u124 124),Z568,Z568⟩,(R (R (R Z1314 u18 18) u30 30) u58 58),Z2382,Z3226⟩,⟨Z762,(R u96 Z1588 96),(R Z2537 u97 97),Z3434⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3701,(R Z297 u69 69),(R Z297 u69 69)⟩,Z979,Z2052,Z2791⟩,⟨⟨Z477,Z3835,Z477,Z477⟩,Z1189,(R u101 Z2307 101),(R u57 Z2925 57)⟩,⟨Z605,Z1384,Z2415,(R Z3263 u123 123)⟩,⟨(R u96 Z800 96),(R (R Z1734 u33 33) u36 36),Z2594,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,Z892,(R u100 Z1857 100),Z2654⟩,⟨⟨(R u71 Z367 71),Z3741,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1028,(R Z2112 u97 97),(R Z2832 u39 39)⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,Z1227,Z2344,(R u57 Z3110 57)⟩,⟨(R Z678 u30 30),(R u96 (R u94 Z1529 94) 96),Z2452,Z3336⟩⟩,⟨⟨⟨Z153,Z3596,Z153,Z153⟩,Z915,(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z427 65),Z3775,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1101 u18 18) u30 30),(R (R Z2169 u108 108) u122 122),Z2859⟩,⟨⟨(R Z541 u67 67),(R (R Z4014 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1274 121),Z2369,Z3158⟩,⟨(R u71 Z736 71),Z1571,(R u57 Z2490 57),Z3390⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3651,(R Z188 u67 67),(R Z188 u67 67)⟩,Z948,(R u101 Z1941 101),Z2768⟩,⟨⟨Z456,Z3818,Z456,Z456⟩,(R u71 Z1161 71),Z2224,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z572,Z4143,Z572,Z572⟩,Z1346,Z2388,Z3234⟩,⟨Z773,Z1594,(R Z2562 u58 58),Z3443⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3708,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z992 u18 18),(R u100 Z2056 100),Z2796⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,Z1201,(R u101 Z2316 101),(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z625 u5 5),(R (R Z1392 u92 92) u123 123),Z2424,Z3278⟩,⟨(R u96 Z804 96),(R u100 Z1751 100),Z2601,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z830 1),Z1756,Z2619⟩,⟨⟨(R u7 Z335 7),Z3716,(R u7 Z335 7),(R u7 Z335 7)⟩,Z997,(R u57 Z2070 57),Z2804⟩,⟨⟨Z486,Z3874,Z486,Z486⟩,Z1212,Z2329,(R u121 Z2943 121)⟩,⟨(R Z650 u69 69),Z1408,(R Z2434 u103 103),Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2700⟩,⟨⟨(R u1 Z389 1),Z3754,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1049 u5 5),(R Z2140 u58 58),Z2839⟩,⟨⟨Z520,Z3951,Z520,Z520⟩,(R u57 Z1242 57),Z2349,(R u57 Z3118 57)⟩,⟨(R u7 Z710 7),(R u96 (R u94 Z1540 94) 96),Z2460,Z3352⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3620,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,Z922,(R u37 Z1913 37),Z2753⟩,⟨⟨Z441,Z3783,Z441,Z441⟩,Z1125,Z2191,Z2871⟩,⟨⟨Z552,(R (R Z4031 u60 60) u124 124),Z552,Z552⟩,Z1282,Z2374,(R (R Z3184 u30 30) u58 58)⟩,⟨(R u71 Z746 71),(R u96 Z1580 96),(R Z2511 u33 33),Z3412⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3668,(R Z270 u5 5),(R Z270 u5 5)⟩,Z958,Z2031,Z2773⟩,⟨⟨Z462,Z3825,Z462,Z462⟩,(R u71 Z1172 71),(R (R Z2249 u36 36) u60 60),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R Z594 u108 108),(R (R Z4159 u60 60) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1363,(R Z2404 u39 39),Z3252⟩,⟨Z788,(R u96 (R u94 Z1635 94) 96),Z2574,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3527,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 Z341 7),Z3722,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1018 u92 92) u116 116),(R Z2086 u33 33),Z2811⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,(R u96 Z1219 96),Z2335,(R u57 Z3011 57)⟩,⟨Z654,(R Z1470 u30 30),Z2440,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R u37 Z1885 37),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z402 1),Z3760,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1074 u69 69),Z2148,Z2847⟩,⟨⟨Z526,Z3971,Z526,Z526⟩,(R u57 Z1250 57),Z2359,(R u121 Z3136 121)⟩,⟨(R u7 Z719 7),(R u94 Z1551 94),Z2476,Z3375⟩⟩,⟨⟨⟨Z181,Z3637,Z181,Z181⟩,Z932,(R u101 Z1933 101),Z2758⟩,⟨⟨Z447,Z3789,Z447,Z447⟩,(R u7 Z1141 7),Z2196,Z2882⟩,⟨⟨Z564,Z4046,Z564,Z564⟩,(R (R Z1311 u30 30) u58 58),Z2379,(R (R Z3205 u122 122) u128 128)⟩,⟨Z754,(R u96 Z1584 96),(R u121 Z2525 121),Z3430⟩⟩,⟨⟨⟨Z293,Z3694,Z293,Z293⟩,(R Z969 u67 67),(R u100 Z2049 100),Z2784⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,Z1182,(R u37 Z2291 37),(R u57 Z2922 57)⟩,⟨(R (R Z598 u92 92) u108 108),Z1367,Z2411,(R (R Z3259 u123 123) u128 128)⟩,⟨Z795,Z1729,(R (R Z2591 u116 116) u122 122),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z853 65),(R u100 Z1845 100),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z363 71),Z3732,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1023,(R u121 Z2102 121),Z2824⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,Z1224,Z2341,(R u57 Z3015 57)⟩,⟨Z670,Z1499,Z2447,Z3333⟩⟩,⟨⟨⟨Z87,Z3589,Z87,Z87⟩,Z911,(R u101 Z1901 101),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z421 65),Z3769,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1092,(R (R Z2166 u108 108) u122 122),(R Z2856 u103 103)⟩,⟨⟨Z535,Z3981,Z535,Z535⟩,(R u121 Z1265 121),Z2366,(R u121 Z3144 121)⟩,⟨(R u7 Z725 7),Z1566,(R (R Z2486 u108 108) u128 128),Z3385⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3645,(R u100 Z185 100),(R u100 Z185 100)⟩,Z944,(R u101 Z1938 101),Z2765⟩,⟨⟨Z453,Z3795,Z453,Z453⟩,(R u7 Z1149 7),(R (R Z2220 u108 108) u123 123),Z2888⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,Z1322,Z2383,Z3231⟩,⟨Z765,(R u96 Z1589 96),Z2541,Z3437⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3703,(R Z298 u69 69),(R Z298 u69 69)⟩,Z980,Z2053,Z2792⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,Z1194,(R u101 Z2310 101),(R u57 Z2926 57)⟩,⟨Z609,(R (R Z1389 u92 92) u123 123),Z2418,Z3266⟩,⟨(R u96 Z801 96),(R (R Z1735 u33 33) u36 36),Z2595,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2660⟩,⟨⟨(R u71 Z369 71),Z3746,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,Z2117,Z2833⟩,⟨⟨Z509,Z3886,Z509,Z509⟩,(R u96 Z1228 96),Z2345,(R u57 Z3111 57)⟩,⟨Z696,(R u96 (R u94 Z1530 94) 96),Z2456,Z3337⟩⟩,⟨⟨⟨Z155,Z3609,Z155,Z155⟩,Z916,(R u37 Z1907 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z428 65),Z3776,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1102 u18 18) u30 30),Z2170,Z2861⟩,⟨⟨(R Z544 u67 67),Z4017,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1276 121),Z2370,(R Z3179 u58 58)⟩,⟨(R u71 Z739 71),Z1572,(R u57 Z2493 57),Z3397⟩⟩,⟨⟨⟨Z261,Z3661,Z261,Z261⟩,Z950,Z1957,Z2769⟩,⟨⟨Z457,Z3820,Z457,Z457⟩,(R u71 Z1165 71),Z2227,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z573,(R (R Z4144 u60 60) u124 124),Z573,Z573⟩,Z1352,Z2389,Z3235⟩,⟨Z776,Z1597,(R (R Z2563 u18 18) u58 58),Z3445⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3710,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z993 u18 18),Z2057,Z2797⟩,⟨⟨Z482,Z3861,Z482,Z482⟩,(R Z1203 u32 32),(R u101 Z2317 101),(R u121 Z2939 121)⟩,⟨Z629,(R Z1393 u123 123),Z2427,(R (R Z3289 u32 32) u60 60)⟩,⟨Z806,(R u100 Z1752 100),Z2606,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3521,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z833 u18 18),Z1758,Z2620⟩,⟨⟨(R u7 Z338 7),Z3718,(R u7 Z338 7),(R u7 Z338 7)⟩,Z999,(R u57 Z2074 57),Z2806⟩,⟨⟨Z487,Z3875,Z487,Z487⟩,(R u96 Z1213 96),Z2330,(R u121 Z2944 121)⟩,⟨(R Z651 u69 69),Z1447,Z2435,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u37 Z2703 37)⟩,⟨⟨(R u1 Z392 1),Z3756,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1058,(R Z2141 u58 58),Z2841⟩,⟨⟨Z522,(R (R Z3957 u60 60) u124 124),Z522,Z522⟩,(R u57 Z1244 57),Z2353,(R u57 Z3123 57)⟩,⟨(R u7 Z713 7),(R u96 (R u94 Z1541 94) 96),Z2461,Z3353⟩⟩,⟨⟨⟨Z178,Z3632,Z178,Z178⟩,Z924,(R u37 Z1914 37),Z2754⟩,⟨⟨Z443,Z3784,Z443,Z443⟩,(R u7 Z1135 7),Z2193,Z2878⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,Z1288,Z2375,(R u94 Z3193 94)⟩,⟨(R u71 Z748 71),(R u96 Z1581 96),(R u121 Z2516 121),Z3424⟩⟩,⟨⟨⟨Z287,Z3670,Z287,Z287⟩,Z961,(R (R Z2033 u36 36) u39 39),Z2780⟩,⟨⟨Z467,Z3826,Z467,Z467⟩,(R u71 Z1174 71),Z2276,(R u57 Z2919 57)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z4162 u60 60) u124 124),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1364,(R Z2406 u39 39),Z3253⟩,⟨(R u96 Z790 96),(R u96 (R u94 Z1646 94) 96),Z2586,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3530,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z847 65),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 Z343 7),Z3724,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1020 u92 92) u116 116),(R u121 Z2093 121),Z2813⟩,⟨⟨Z494,Z3879,Z494,Z494⟩,Z1221,Z2336,(R u57 Z3012 57)⟩,⟨Z656,(R Z1472 u30 30),Z2442,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2716 37)⟩,⟨⟨Z410,Z3762,Z410,Z410⟩,(R Z1075 u69 69),Z2150,Z2850⟩,⟨⟨Z529,Z3972,Z529,Z529⟩,(R u57 Z1251 57),Z2361,(R u121 Z3137 121)⟩,⟨(R u7 Z720 7),Z1553,(R (R Z2482 u108 108) u128 128),Z3380⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3641,(R u100 Z182 100),(R u100 Z182 100)⟩,Z935,(R u101 Z1934 101),Z2760⟩,⟨⟨Z450,Z3792,Z450,Z450⟩,(R u7 Z1145 7),Z2214,Z2883⟩,⟨⟨Z565,(R (R Z4047 u60 60) u124 124),Z565,Z565⟩,(R (R Z1312 u18 18) u58 58),Z2380,Z3211⟩,⟨Z758,(R u96 Z1585 96),(R u121 Z2529 121),Z3432⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3696,(R Z294 u69 69),(R Z294 u69 69)⟩,Z970,(R u100 Z2050 100),Z2786⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,Z1183,Z2299,(R u57 Z2923 57)⟩,⟨Z599,Z1378,Z2412,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u96 Z796 96),Z1731,(R Z2592 u122 122),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,Z859,(R u100 Z1848 100),Z2648⟩,⟨⟨(R u71 Z365 71),Z3733,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1024,(R u121 Z2106 121),(R Z2829 u39 39)⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,(R u96 Z1225 96),Z2342,Z3105⟩,⟨(R Z675 u30 30),(R u96 (R u94 Z1527 94) 96),Z2450,Z3334⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,Z912,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),Z3773,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1097 u18 18) u30 30),(R (R Z2167 u108 108) u122 122),(R Z2857 u103 103)⟩,⟨⟨Z538,Z3982,Z538,Z538⟩,(R u121 Z1270 121),Z2367,(R u121 Z3149 121)⟩,⟨Z728,Z1568,(R (R Z2487 u108 108) u128 128),Z3386⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3647,(R u100 Z186 100),(R u100 Z186 100)⟩,Z945,(R u101 Z1939 101),Z2766⟩,⟨⟨Z454,Z3801,Z454,Z454⟩,Z1151,(R (R Z2221 u108 108) u123 123),Z2889⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,(R (R Z1338 u92 92) u122 122),Z2385,Z3232⟩,⟨Z769,Z1590,Z2544,Z3439⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3706,(R u7 Z305 7),(R u7 Z305 7)⟩,Z988,(R u100 Z2054 100),Z2793⟩,⟨⟨Z479,Z3839,Z479,Z479⟩,Z1195,(R u101 Z2311 101),(R u57 Z2927 57)⟩,⟨Z612,(R (R Z1390 u92 92) u123 123),Z2420,Z3267⟩,⟨Z802,(R u100 Z1749 100),Z2597,Z3505⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3564,(R Z61 u18 18),(R Z61 u18 18)⟩,Z897,(R (R u100 Z1866 100) u108 108),(R (R Z2668 u36 36) u60 60)⟩,⟨⟨(R u71 Z370 71),Z3750,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,Z2119,Z2834⟩,⟨⟨Z512,Z3888,Z512,Z512⟩,Z1231,Z2346,(R u57 Z3112 57)⟩,⟨(R u94 Z697 94),(R u96 (R u94 Z1537 94) 96),Z2457,Z3338⟩⟩,⟨⟨⟨Z158,Z3610,Z158,Z158⟩,Z917,(R u37 Z1910 37),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z431 65),Z3778,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u94 Z1107 94),Z2175,Z2865⟩,⟨⟨(R Z545 u67 67),Z4025,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1277 121),Z2371,(R (R Z3180 u30 30) u58 58)⟩,⟨(R u71 Z740 71),(R Z1574 u32 32),(R u57 Z2497 57),Z3401⟩⟩,⟨⟨⟨Z264,Z3663,Z264,Z264⟩,Z952,Z2011,Z2770⟩,⟨⟨Z458,Z3821,Z458,Z458⟩,(R u71 Z1167 71),Z2230,(R Z2908 u116 116)⟩,⟨⟨Z577,Z4146,Z577,Z577⟩,Z1358,Z2392,Z3236⟩,⟨(R Z782 u32 32),Z1598,(R (R Z2565 u18 18) u58 58),Z3449⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3712,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z994 u18 18),(R Z2061 u103 103),Z2798⟩,⟨⟨Z483,Z3866,Z483,Z483⟩,(R Z1204 u32 32),(R u101 Z2320 101),(R u121 Z2940 121)⟩,⟨(R Z646 u69 69),Z1396,(R Z2430 u103 103),Z3317⟩,⟨Z811,(R u100 Z1753 100),Z2615,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R Z1763 u97 97),Z2633⟩,⟨⟨(R u7 Z339 7),Z3719,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1002,(R u57 Z2076 57),Z2807⟩,⟨⟨Z488,Z3876,Z488,Z488⟩,Z1215,Z2332,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z652,Z1461,Z2437,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,Z904,(R u37 Z1875 37),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z396 1),Z3758,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1070 u69 69),(R Z2142 u58 58),Z2843⟩,⟨⟨Z523,Z3963,Z523,Z523⟩,(R u57 Z1245 57),Z2356,(R u57 Z3124 57)⟩,⟨(R u7 Z714 7),(R u96 (R u94 Z1542 94) 96),Z2463,Z3357⟩⟩,⟨⟨⟨Z179,Z3633,Z179,Z179⟩,Z926,(R u37 Z1915 37),Z2755⟩,⟨⟨Z444,Z3786,Z444,Z444⟩,(R u7 Z1137 7),Z2194,Z2880⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,(R (R Z1309 u18 18) u30 30),Z2377,(R u94 Z3194 94)⟩,⟨(R u71 Z749 71),(R u96 Z1582 96),(R u121 Z2519 121),Z3425⟩⟩,⟨⟨⟨Z288,Z3689,Z288,Z288⟩,(R Z964 u67 67),(R (R Z2034 u36 36) u39 39),Z2781⟩,⟨⟨Z469,Z3827,Z469,Z469⟩,(R u71 Z1175 71),(R u37 Z2278 37),(R u57 Z2920 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4165 u60 60) u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1365,(R Z2408 u39 39),Z3257⟩,⟨Z791,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z2588 u116 116) u122 122),Z3469⟩⟩⟩,⟨⟨⟨⟨Z35,Z3531,Z35,Z35⟩,(R u65 Z849 65),(R u100 Z1799 100),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u7 Z344 7),Z3726,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1021 u92 92) u116 116),(R u121 Z2096 121),Z2815⟩,⟨⟨Z496,Z3880,Z496,Z496⟩,(R u96 Z1222 96),Z2339,(R u57 Z3013 57)⟩,⟨Z657,(R u94 Z1475 94),Z2444,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,(R u101 Z1891 101),(R u37 Z2719 37)⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,Z2161,(R Z2853 u103 103)⟩,⟨⟨Z531,Z3976,Z531,Z531⟩,(R u57 Z1253 57),Z2362,(R u121 Z3142 121)⟩,⟨(R u7 Z722 7),Z1564,(R (R Z2484 u108 108) u128 128),Z3382⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3642,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z940 u3 3),(R u101 Z1936 101),Z2762⟩,⟨⟨Z451,Z3793,Z451,Z451⟩,(R u7 Z1146 7),(R (R Z2217 u108 108) u123 123),Z2884⟩,⟨⟨Z567,Z4056,Z567,Z567⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2381,Z3220⟩,⟨Z759,(R u96 Z1586 96),(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3699,(R Z296 u69 69),(R Z296 u69 69)⟩,Z977,Z2051,Z2790⟩,⟨⟨Z476,Z3833,Z476,Z476⟩,Z1186,(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨Z602,Z1381,Z2414,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u96 Z798 96),Z1732,(R (R Z2593 u116 116) u122 122),Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,Z891,(R u100 Z1851 100),Z2651⟩,⟨⟨(R u71 Z366 71),Z3739,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R u121 Z2109 121),(R Z2830 u39 39)⟩,⟨⟨Z503,Z3884,Z503,Z503⟩,(R u96 Z1226 96),Z2343,(R u57 Z3106 57)⟩,⟨(R Z677 u30 30),(R u96 (R u94 Z1528 94) 96),Z2451,Z3335⟩⟩,⟨⟨⟨Z152,Z3593,Z152,Z152⟩,Z913,Z1905,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z424 65),Z3774,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1098 u18 18) u30 30),(R Z2168 u122 122),(R Z2858 u103 103)⟩,⟨⟨(R Z540 u67 67),(R (R Z3996 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1271 121),Z2368,(R u121 Z3150 121)⟩,⟨(R u71 Z733 71),Z1569,Z2488,Z3388⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3649,(R u100 Z187 100),(R u100 Z187 100)⟩,Z947,(R u101 Z1940 101),Z2767⟩,⟨⟨Z455,Z3805,Z455,Z455⟩,(R u71 Z1158 71),(R Z2222 u123 123),Z2901⟩,⟨⟨Z571,(R (R Z4137 u60 60) u124 124),Z571,Z571⟩,Z1341,Z2386,Z3233⟩,⟨Z771,Z1592,Z2553,Z3441⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3707,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z991 u18 18),(R u100 Z2055 100),Z2795⟩,⟨⟨Z480,Z3841,Z480,Z480⟩,Z1198,(R u101 Z2313 101),(R u57 Z2928 57)⟩,⟨(R Z621 u5 5),(R (R Z1391 u92 92) u123 123),Z2421,Z3272⟩,⟨(R u96 Z803 96),(R u100 Z1750 100),Z2600,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,(R (R u100 Z1867 100) u116 116),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨Z386,Z3752,Z386,Z386⟩,Z1034,Z2126,Z2836⟩,⟨⟨(R Z515 u3 3),Z3889,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1235,Z2347,(R u57 Z3116 57)⟩,⟨Z700,(R u96 (R u94 Z1538 94) 96),Z2458,Z3339⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3612,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z919,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨Z436,Z3780,Z436,Z436⟩,(R u94 Z1111 94),Z2179,Z2866⟩,⟨⟨Z546,Z4026,Z546,Z546⟩,(R u121 Z1279 121),Z2372,(R (R Z3181 u30 30) u58 58)⟩,⟨(R u71 Z742 71),(R Z1577 u32 32),(R u57 Z2499 57),Z3408⟩⟩,⟨⟨⟨Z267,Z3665,Z267,Z267⟩,Z954,Z2025,Z2771⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,(R u71 Z1169 71),Z2236,(R Z2909 u128 128)⟩,⟨⟨Z583,(R (R Z4150 u60 60) u124 124),Z583,Z583⟩,Z1361,Z2394,Z3237⟩,⟨(R Z783 u32 32),Z1605,(R (R Z2566 u18 18) u58 58),Z3454⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3713,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z995,Z2064,Z2802⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,(R Z1206 u32 32),(R u101 Z2322 101),(R u121 Z2941 121)⟩,⟨(R Z647 u69 69),Z1397,(R Z2432 u103 103),Z3318⟩,⟨(R u1 Z823 1),(R u100 Z1754 100),Z2616,Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401384 ok2401384)
