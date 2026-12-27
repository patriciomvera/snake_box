import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2450453 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565599039546) (lf 155653) (lf 155653)) (lf 129204227498147) (lf 9076798001593970114710) (lf 3326223)) (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 1107989974220062870) (lf 6510338135) (lf 3490121)) (node (lf 153933775577096) (lf 140750441808032) (lf 136355080077512) (lf 3424633)) (node (lf 2886000675) (lf 6241755205) (lf 3080313) (lf 10201194520))) (node (node (node (lf 2483101701) (lf 13893107776) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907620) (lf 136904298930329) (lf 3277083)) (node (lf 14026940553) (lf 35738222026797) (lf 1585320401323032608) (lf 3539285)) (node (lf 10805813403) (lf 55531042021381) (lf 68726792478765) (lf 3408255)) (node (lf 11342749859) (lf 1712335) (lf 208915598770268) (lf 1695900))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 797232803100295312) (lf 1810525) (lf 3326251)) (node (lf 1286297) (lf 4362592287) (lf 876643) (lf 3473761)) (node (lf 14966595743) (lf 963883583311200390) (lf 1135037413930598604) (lf 12483354682)) (node (lf 30239724216359) (lf 1728595) (lf 141304224751841) (lf 116559507521576))) (node (node (node (lf 1155085) (lf 14362992726) (lf 1155085) (lf 1155085)) (lf 12550824083) (lf 139103322218701) (lf 3408193)) (node (lf 100615582834835) (lf 864796144030826654) (lf 128108474179749) (lf 3457387)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 2056419) (lf 15033491552)) (node (lf 162730472669192) (lf 14564368581) (lf 3326211) (lf 123156845821996)))) (node (node (node (node (lf 1106053) (lf 12482895930) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 123709622509769) (lf 3211543)) (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (lf 34638710399019) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 10805780617) (lf 680003) (lf 1925227) (lf 3539321)) (node (lf 15235063971) (lf 14832771277) (lf 1153058410315186392) (lf 123155503644696))) (node (node (node (lf 1155205) (lf 125357211287616) (lf 1155205) (lf 1155205)) (lf 4228243495) (lf 9150593986187843240088) (lf 3326241)) (node (lf 1812127763) (lf 1423172670715281452) (lf 123709890896033) (lf 3473751)) (node (lf 990879889489084556) (lf 125907840344261) (lf 8389501005) (lf 3539327)) (node (lf 15369281699) (lf 1712209) (lf 141304224768237) (lf 15302099044))) (node (node (node (lf 40133852274697) (lf 16912449603) (lf 40133852274697) (lf 40133852274697)) (lf 3691405347) (lf 53332555767885) (lf 3408183)) (node (lf 1745053) (lf 4228341807) (lf 15369789603) (lf 3375461)) (node (lf 12819095703) (lf 44535120437257) (lf 3014764) (lf 1105987)) (node (lf 100616656707747) (lf 6107619411) (lf 141304157634784) (lf 136350717116456))) (node (node (node (lf 95118293049477) (lf 15302516836) (lf 95118293049477) (lf 95118293049477)) (lf 34638307680279) (lf 121510330736797) (lf 3522881)) (node (lf 118209782210711) (lf 1441187619047702560) (lf 1044961022799544484) (lf 3441009)) (node (lf 123705863938201) (lf 1794253) (lf 1859763) (lf 16644104312)) (node (lf 1044931881915957412) (lf 1540282755446358086) (lf 3482023) (lf 102266795671606)))) (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 11068316684945203691532) (lf 136903762043033) (lf 3375385)) (node (lf 1187857) (lf 11584834533905444192282) (lf 1004422578034032798) (lf 3178833)) (node (lf 1270046982769172498) (lf 1728707) (lf 15772442795) (lf 3391869)) (node (lf 1351717) (lf 13758931085) (lf 140754200363224) (lf 11275567144))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 6241869851) (lf 3375401)) (node (lf 1728659) (lf 1564735) (lf 9445746397716005191840) (lf 3178845)) (node (lf 6375612447) (lf 125908377182341) (lf 68726792233005) (lf 1278087)) (node (lf 125905424130181) (lf 53331750363153) (lf 140754468946156) (lf 100066832859176))) (node (node (node (lf 79791760605864921497911300) (lf 116561655005256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499315) (lf 12839492374438441861196) (lf 3522871)) (node (lf 30238247673875) (lf 106115691405495) (lf 59930162274341) (lf 3506533)) (node (lf 35736342749209) (lf 1477224663142137864) (lf 811091) (lf 1695751)) (node (lf 819750800901554310) (lf 14698602707) (lf 3162371) (lf 105564659515436))) (node (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 1396146124410372118) (lf 8265136760400524181660) (lf 3227973)) (node (lf 7896026205551422750854) (lf 175926223028256) (lf 24025776198) (lf 3539313)) (node (lf 123708011454617) (lf 1794243) (lf 16712130743) (lf 92369177608216)) (node (lf 1044931881915941000) (lf 119311441748119) (lf 3178761) (lf 109963377180726)))) (node (node (node (node (lf 1597603) (lf 12885450816) (lf 1597603) (lf 1597603)) (lf 130303739125925) (lf 136903762026697) (lf 3490073)) (node (lf 5436088337) (lf 1126004372998078634) (lf 53332689952801) (lf 3391829)) (node (lf 120409073885339) (lf 55530505183301) (lf 8389501035) (lf 3506557)) (node (lf 55528357437477) (lf 1695823) (lf 16846250171) (lf 12886179904))) (node (node (node (lf 581639) (lf 14228676692) (lf 581639) (lf 581639)) (lf 106114751783081) (lf 14832853147) (lf 3506473)) (node (lf 1253523) (lf 4362592315) (lf 1859683) (lf 3318163)) (node (lf 6375858207) (lf 1630279) (lf 139104127590605) (lf 11543830572)) (node (lf 8412490009117514285188) (lf 123709085556937) (lf 3129438) (lf 13087604776))) (node (node (node (lf 110512261243017) (lf 136352864600136) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 139103053766813) (lf 3195197)) (node (lf 47832447000599) (lf 106115691372703) (lf 1603340847750348836) (lf 3457383)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 2056439) (lf 14228185172)) (node (lf 162730472685604) (lf 186923151433810) (lf 3227907) (lf 11543371820))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 855784546461073558) (lf 9298167940976408625308) (lf 3375433)) (node (lf 1261025489527685128) (lf 106115624206496) (lf 136904835899593) (lf 3539315)) (node (lf 1335331) (lf 1679437) (lf 3080313) (lf 105563317338136)) (node (lf 10994736874783114616866) (lf 8191327264458147414166) (lf 3211535) (lf 123157516910646))))) (node (node (node (node (node (lf 286725) (lf 12482797626) (lf 286725) (lf 286725)) (lf 129205167038635) (lf 123709622509781) (lf 3490065)) (node (node (lf 1695889) (lf 125359358771296) (lf 1695889) (lf 1695889)) (lf 9076653868811560468630) (lf 6510338079) (lf 3539273)) (node (lf 10805780631) (lf 1597507) (lf 136355080077480) (lf 3449251)) (node (lf 11208532131) (lf 7315497029) (lf 141303956300009) (lf 13892780056))) (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907596) (lf 136903761928345) (lf 3326235)) (node (lf 11879587985) (lf 68723839311931) (lf 141302345490653) (lf 3359063)) (node (lf 10537361549) (lf 97926090784102505085681668) (lf 8389501029) (lf 3441023)) (node (lf 125905424130211) (lf 1695943) (lf 208915598770236) (lf 14228357204))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 864788446912512144) (lf 53332555817045) (lf 3391789)) (node (lf 1253509) (lf 34638576148527) (lf 811043) (lf 3490145)) (node (lf 10671579287) (lf 1646665) (lf 1067481769849749676) (lf 12885426183)) (node (lf 3154452519) (lf 5839167571) (lf 141304224751809) (lf 117659019165736))) (node (node (node (lf 1207006482650996740) (lf 15033172047) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1458340) (lf 123709890863261) (lf 3440961)) (node (lf 100615985504407) (lf 860289795624386718) (lf 130307497435301) (lf 3285391)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 2056403) (lf 15301640199)) (node (lf 92919941079177) (lf 990910679573217476) (lf 3350935) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 13893058618) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 136904298930391) (lf 3227927)) (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 11584834534455804051498) (lf 123710025195735) (lf 3260747)) (node (lf 972865490711134344) (lf 811075) (lf 7315742763) (lf 3187075)) (node (lf 11476983971) (lf 15906513101) (lf 140754200477928) (lf 125354526933016))) (node (node (node (lf 1351813) (lf 136352327729216) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 9150593986187708924056) (lf 3178789)) (node (lf 10109185075051814371347) (lf 1423205656265465914) (lf 141302345441489) (lf 3490135)) (node (lf 2214846491) (lf 125908377215173) (lf 8389500973) (lf 10200743943)) (node (lf 11611218085) (lf 5436448841) (lf 139105067180253) (lf 16644276344))) (node (node (node (lf 40134926016521) (lf 16913031292) (lf 40134926016521) (lf 40134926016521)) (lf 3691405331) (lf 68725987057749) (lf 3424567)) (node (lf 1745029) (lf 4228341791) (lf 1053967672365564066) (lf 3391845)) (node (lf 14966579351) (lf 1477224663142154308) (lf 24696946768) (lf 1597575)) (node (lf 100617059377319) (lf 6107586579) (lf 141304157634752) (lf 138549740404776))) (node (node (node (lf 112711552966797) (lf 16644694136) (lf 112711552966797) (lf 112711552966797)) (lf 34638307581975) (lf 139103053717661) (lf 3547567)) (node (lf 6715326495144419672198) (lf 175926223028284) (lf 1062975421309026468) (lf 3457393)) (node (lf 106113677893777) (lf 1925325) (lf 1728691) (lf 16912449543)) (node (lf 8560081976655523119240) (lf 1540282755446358038) (lf 3514795) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 125356808634426) (lf 1335431) (lf 1335431)) (lf 11068532857727317475340) (lf 123709622493385) (lf 3408153)) (node (lf 1140957193) (lf 105015911211163) (lf 1843297) (lf 3211601)) (node (lf 1270064574955216914) (lf 1859779) (lf 9224444023324234498218) (lf 3416479)) (node (lf 24741763391523) (lf 15906611405) (lf 16980599019) (lf 11544002604))) (node (node (node (lf 73735) (lf 1695811) (lf 73735) (lf 73735)) (lf 12819226795) (lf 6376087579) (lf 3408169)) (node (lf 10403111059) (lf 35738356244535) (lf 9445746397716005126304) (lf 3277149)) (node (lf 2080595991) (lf 7822338331541218279556) (lf 139104127639781) (lf 11274616839)) (node (lf 11611185285) (lf 5436416017) (lf 140754468946140) (lf 102265856147496))) (node (node (node (lf 110512261111941) (lf 117661166649416) (lf 110512261111941) (lf 110512261111941)) (lf 1532083) (lf 139103322218715) (lf 3359035)) (node (lf 47830433718291) (lf 106115691405487) (lf 1603340847750594628) (lf 3359079)) (node (lf 53328528793625) (lf 128107668906183) (lf 811059) (lf 1105999)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3187075) (lf 11543273516))) (node (node (node (lf 253969) (lf 123159530176596) (lf 253969) (lf 253969)) (lf 1396149973036613654) (lf 9298167940976811344028) (lf 3211591)) (node (lf 1253401) (lf 175926223011872) (lf 24025776166) (lf 3359091)) (node (lf 123708011454609) (lf 1925315) (lf 16577650871) (lf 94568200896536)) (node (lf 1400875) (lf 122610110881943) (lf 3326217) (lf 13893025846)))) (node (node (node (node (lf 873787397950718084) (lf 13087801408) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390243469) (lf 136903762026649) (lf 3522841)) (node (lf 10035389081661512712200) (lf 1126004372998078618) (lf 1585320401457348688) (lf 3424597)) (node (lf 120409073868947) (lf 55531042054213) (lf 7315742765) (lf 3539325)) (node (lf 55528088969221) (lf 663631) (lf 16846119099) (lf 1278019))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 14967070875) (lf 3522857)) (node (lf 1286291) (lf 35738356211759) (lf 827491) (lf 3375457)) (node (lf 10805829787) (lf 5839069255) (lf 139104127590573) (lf 12214255623)) (node (lf 1368103) (lf 1008921229322191048) (lf 3129406) (lf 109962437656616))) (node (node (node (lf 6198790635083801870468) (lf 138551887888456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282388643) (lf 123709890928845) (lf 3277117)) (node (lf 47832446984211) (lf 105015911309487) (lf 130307766132963) (lf 3506535)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 2023651) (lf 14362001415)) (node (lf 1333088032240467976) (lf 186922681647172) (lf 3252619) (lf 13892943916))) (node (node (node (lf 9961593105864873607174) (lf 123159664394326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1107989974220161190) (lf 1826911) (lf 3408201)) (node (lf 153933775577110) (lf 140750441922736) (lf 136904835899561) (lf 3252619)) (node (lf 2617548835) (lf 5436448837) (lf 3080313) (lf 10201096216)) (node (lf 10994736881380318601250) (lf 9076798002144061571222) (lf 3244303) (lf 125356540198966))))) (node (node (node (node (node (lf 286739) (lf 13087752250) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 119311441764553) (lf 3358995)) (node (node (lf 1302663) (lf 136354475212896) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 6376087639) (lf 3162443)) (node (lf 10268893321) (lf 565315) (lf 128108407095464) (lf 3473785)) (node (lf 11476967587) (lf 7315628109) (lf 141303956299993) (lf 116558433779736))) (node (node (node (lf 1122437) (lf 117660629778496) (lf 1122437) (lf 1122437)) (lf 1062944631225090188) (lf 9150593986187843240136) (lf 3178785)) (node (lf 7674638256168252833928) (lf 68723570860077) (lf 141302345490593) (lf 3408215)) (node (lf 14832345243) (lf 97926681079912863791333380) (lf 7315693645) (lf 3473791)) (node (lf 11611185315) (lf 1827023) (lf 208915598639164) (lf 14362574934))) (node (node (node (lf 22541666164741) (lf 16643981379) (lf 22541666164741) (lf 22541666164741)) (lf 1466419) (lf 68725987057755) (lf 3522861)) (node (lf 1745049) (lf 34638576148511) (lf 7181459491) (lf 3514795)) (node (lf 12819095707) (lf 40136939708425) (lf 16040706222) (lf 12886007872)) (node (lf 3691323431) (lf 6107603027) (lf 141304224555201) (lf 123156577386536))) (node (node (node (lf 95118293082253) (lf 15034081376) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 139103322218653) (lf 3473729)) (node (lf 118209782161559) (lf 1581121) (lf 1062977070778040516) (lf 3375473)) (node (lf 123708011454623) (lf 1695949) (lf 2056371) (lf 15301927012)) (node (lf 128104447402149) (lf 1761367) (lf 3416479) (lf 136350985551916)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 136903762043081) (lf 3277079)) (node (node (lf 1695919) (lf 138555109113976) (lf 1695919) (lf 1695919)) (lf 11584834534455804051482) (lf 123710025162911) (lf 3293515)) (node (lf 1269787) (lf 1614019) (lf 1630362445917470762) (lf 3219847)) (node (lf 15235113123) (lf 14832738501) (lf 140754200477912) (lf 136349643374616))) (node (node (node (lf 1613957) (lf 138551351017536) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 6376104027) (lf 3309861)) (node (lf 1237139) (lf 1423205656064114732) (lf 9445746397716005191888) (lf 3539287)) (node (lf 2214846487) (lf 125907571875973) (lf 7315497005) (lf 10201653272)) (node (lf 11342749829) (lf 6510223437) (lf 141304224653533) (lf 16912711804))) (node (node (node (lf 40134926082057) (lf 13422420040) (lf 40134926082057) (lf 40134926082057)) (lf 3959840803) (lf 68725718556749) (lf 3473719)) (node (lf 954848893111255172) (lf 4228309039) (lf 1876069) (lf 3424613)) (node (lf 14966841503) (lf 1477220814650114056) (lf 3014736) (lf 13422362631)) (node (lf 783718705347707014) (lf 14430150867) (lf 141304157438144) (lf 100067101294636))) (node (node (node (lf 918820095555379332) (lf 16912449615) (lf 918820095555379332) (lf 918820095555379332)) (lf 1396149973036711974) (lf 139103053652125) (lf 3178821)) (node (lf 7895918115861830975622) (lf 1441187619047702560) (lf 1062977070777794724) (lf 3482023)) (node (lf 123708011454621) (lf 1794255) (lf 1126035161941164210) (lf 16912539772)) (node (lf 1044928033423917192) (lf 1540278906820018198) (lf 3547567) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 11068532865973856010252) (lf 136904298930389) (lf 3424537)) (node (lf 2214731785) (lf 138001260044443) (lf 53332690051153) (lf 3342673)) (node (lf 102815008792731) (lf 1613893) (lf 1941613) (lf 3441021)) (node (lf 55528088969251) (lf 14832738445) (lf 16980599003) (lf 12215091254))) (node (node (node (lf 188423) (lf 1695939) (lf 188423) (lf 188423)) (lf 12819226791) (lf 12765570287955625000986) (lf 3424553)) (node (lf 14161240211) (lf 35738356244527) (lf 9445746397715736690848) (lf 3211615)) (node (lf 4228112407) (lf 8412634141899923931268) (lf 130307900350637) (lf 11275395112)) (node (lf 15369347237) (lf 6510223377) (lf 139105000063196) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 123158724870216) (lf 92919001391241) (lf 92919001391241)) (lf 1466531) (lf 123709890977949) (lf 3391803)) (node (lf 30238650343447) (lf 106115691405471) (lf 1603340847750594596) (lf 3408231)) (node (lf 35736342700049) (lf 128106595147913) (lf 679987) (lf 1695879)) (node (lf 22542605918217) (lf 1744981) (lf 3195139) (lf 13087637548))) (node (node (node (lf 385041) (lf 125358553464916) (lf 385041) (lf 385041)) (lf 105015642742935) (lf 9298167940976811278492) (lf 3227975)) (node (lf 18143619768329) (lf 141300197744817) (lf 196819158614054) (lf 3391859)) (node (lf 8264866511433774596240) (lf 1925339) (lf 136356019486902) (lf 100065759117336)) (node (lf 32438613270563) (lf 119311441649815) (lf 3178765) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 130304007577765) (lf 136904298930377) (lf 3195163)) (node (lf 10805715081) (lf 1126004372998013082) (lf 1585320401457348640) (lf 3473749)) (node (lf 981871590655615122) (lf 46734143692805) (lf 68726792478821) (lf 3359103)) (node (lf 10773096719422698307588) (lf 647239) (lf 2072701) (lf 1597596))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 106114751766673) (lf 14698569883) (lf 3195179)) (node (lf 1745043) (lf 4362592311) (lf 7181475939) (lf 3408225)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 130307497500845) (lf 12214919222)) (node (lf 30239321546787) (lf 941365585509941392) (lf 25636356158) (lf 11274936360))) (node (node (node (lf 7379382255801213173892) (lf 14227767375) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282388627) (lf 139103322218709) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 105015911309471) (lf 130307497681061) (lf 3539303)) (node (lf 10625756950164884619280) (lf 8560226109437932765320) (lf 2023635) (lf 14362402902)) (node (lf 1333088032240467976) (lf 186923151433796) (lf 3285391) (lf 116559775957036))) (node (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (lf 1107989974220161174) (lf 53332690034775) (lf 3424585)) (node (lf 153933305790472) (lf 140750441922720) (lf 128108474212521) (lf 3375481)) (node (lf 2885984291) (lf 6241787981) (lf 3080313) (lf 13087473688)) (node (lf 102816082665643) (lf 9076770979996205891734) (lf 3260687) (lf 136351656640566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963645616186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 136903762043093) (lf 3490067)) (node (node (lf 1433735) (lf 138553498501216) (lf 1433735) (lf 1433735)) (lf 34638710399027) (lf 6376054815) (lf 3195211)) (node (lf 14563877015) (lf 581699) (lf 136355079848104) (lf 3506553)) (node (lf 12013838499) (lf 14027432133) (lf 141303956185305) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 1062946280693858444) (lf 8265118743802991411352) (lf 3211553)) (node (lf 1204243) (lf 68723839311917) (lf 123709890961569) (lf 3424599)) (node (lf 14832378013) (lf 117111747322053) (lf 7315693613) (lf 3506559)) (node (lf 125905692565667) (lf 1958095) (lf 1711436585126035516) (lf 15033663584))) (node (node (node (lf 22541666230281) (lf 16644595832) (lf 22541666230281) (lf 22541666230281)) (lf 3959873587) (lf 68725718605909) (lf 3359031)) (node (lf 1286277) (lf 4228341815) (lf 15772459235) (lf 3539297)) (node (lf 14966579355) (lf 44535120453641) (lf 24696946768) (lf 1597447)) (node (lf 3691307043) (lf 5704933395) (lf 141303956119745) (lf 125355600674856))) (node (node (node (lf 112710479126669) (lf 15301640271) (lf 112710479126669) (lf 112710479126669)) (lf 34638307680295) (lf 139103053717709) (lf 3506497)) (node (lf 118209782145171) (lf 35738356260897) (lf 1062977070778040484) (lf 3408241)) (node (lf 106113677893785) (lf 1679555) (lf 1859795) (lf 16643981319)) (node (lf 792726454291169416) (lf 52232641372183) (lf 3449251) (lf 138550008840236)))) (node (node (node (node (lf 1597573) (lf 117660227125306) (lf 1597573) (lf 1597573)) (lf 59927477723173) (lf 119311441666201) (lf 3326231)) (node (lf 927837191354318982) (lf 11584825526706189451290) (lf 1008928926708908190) (lf 3342667)) (node (lf 50031738707987) (lf 1630403) (lf 15906726059) (lf 3375485)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 136905708339416) (lf 138548666662936))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 6241869907) (lf 3326245)) (node (lf 1269907) (lf 1423205656265465900) (lf 8302034753247350751392) (lf 3359067)) (node (lf 4228128799) (lf 125908377247941) (lf 68726792429613) (lf 1277959)) (node (lf 15369314469) (lf 6510223433) (lf 1153060609606910172) (lf 94569274638376))) (node (node (node (lf 79791760533807327459983364) (lf 13893173320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959840787) (lf 12839366271999406669900) (lf 3506487)) (node (lf 1237015) (lf 4228309023) (lf 55531981545509) (lf 3457381)) (node (lf 1318945) (lf 1477224663142154248) (lf 24696946768) (lf 13422878792)) (node (lf 819750800968704134) (lf 14295916691) (lf 141303889002688) (lf 102266124582956))) (node (node (node (lf 918828891648401540) (lf 16913129596) (lf 918828891648401540) (lf 918828891648401540)) (lf 1396149973036711958) (lf 9298167940976811344076) (lf 3195205)) (node (lf 7896026202252887867526) (lf 1441187619047702560) (lf 6644359207) (lf 3506545)) (node (lf 106113677861009) (lf 1925327) (lf 16712130775) (lf 10470227992)) (node (lf 1044931881915957384) (lf 1540282755446259734) (lf 3383707) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 138550948364346) (lf 1597587) (lf 1597587)) (lf 97318390292645) (lf 123709622493337) (lf 3473689)) (node (lf 5435957257) (lf 855786745484361882) (lf 53332690051105) (lf 3375445)) (node (lf 102814874558611) (lf 46734412161093) (lf 7315742821) (lf 3473789)) (node (lf 24741763391493) (lf 15906480269) (lf 16980598971) (lf 12483526714))) (node (node (node (lf 319495) (lf 14227767363) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 14967087323) (lf 3457321)) (node (lf 10537345171) (lf 35738356244511) (lf 9445746396616225063072) (lf 3277151)) (node (lf 6375596055) (lf 8412670172895966150788) (lf 139104127639725) (lf 11543085063)) (node (lf 15369281669) (lf 101553310987325458780586000) (lf 140754468831452) (lf 11274838056))) (node (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 1466515) (lf 139103053766869) (lf 3178813)) (node (lf 47830836387863) (lf 106115691372719) (lf 1603336999258325028) (lf 3424615)) (node (lf 53328528744465) (lf 128107132035209) (lf 203416228479026) (lf 14227767303)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 3219847) (lf 109962706092076))) (node (node (node (lf 385055) (lf 136353669906516) (lf 385055) (lf 385055)) (lf 135802505322647) (lf 9298154428528259072156) (lf 3342663)) (node (lf 1261025489527685128) (lf 141300197744801) (lf 24025546790) (lf 3424627)) (node (lf 8265006124671624773776) (lf 1053962173398220994) (lf 2039929) (lf 102264782405656)) (node (lf 58827831877675) (lf 9076798002144061571270) (lf 3162383) (lf 117659958689846)))) (node (node (node (node (lf 872488965) (lf 12885549120) (lf 872488965) (lf 872488965)) (lf 792728653582860428) (lf 123709622395033) (lf 3244315)) (node (lf 11879456905) (lf 1126002723126591642) (lf 1585320401457250336) (lf 3490133)) (node (lf 981886983952621714) (lf 55531042086981) (lf 59930565189677) (lf 3383707)) (node (lf 10773348923200854310916) (lf 778319) (lf 68726792364093) (lf 13423050824))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 106114751733905) (lf 9224371956933029675162) (lf 3309867)) (node (lf 10537345157) (lf 4362592303) (lf 6778806307) (lf 3440993)) (node (lf 12819112095) (lf 927851487757353094) (lf 139104127393965) (lf 12482723847)) (node (lf 2751782947) (lf 1008921229322190992) (lf 25636356158) (lf 13892911144))) (node (node (node (lf 7379454313395251101828) (lf 14228774996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824099) (lf 123709890928797) (lf 3375425)) (node (lf 84023517546408279781031942) (lf 864796144299262110) (lf 130307766132901) (lf 3391851)) (node (lf 10625756967207516225552) (lf 8560262138234951729288) (lf 2023603) (lf 15033171975)) (node (lf 162730472685576) (lf 14832836821) (lf 3293443) (lf 117659287601196))) (node (node (node (lf 1302673) (lf 136353804124246) (lf 1302673) (lf 1302673)) (lf 1107986125593821334) (lf 6510338139) (lf 3457353)) (node (lf 1261025489527685128) (lf 1153027620231053472) (lf 136904835670185) (lf 3408249)) (node (lf 6644080675) (lf 7315529805) (lf 3080313) (lf 109961363914776)) (node (lf 102815948431523) (lf 9076798002144061472918) (lf 3293455) (lf 138550679928886))))))
set_option maxRecDepth 524288 in
private def p2450453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15741f14a4587860c6c1ed895309a5290e2af826294830c742788a3f8982130c45448bf88960f62174c2b3048e0ba445f8a28947b10742c84a3b81aa034445949bd854626f251cc1bb04fd27ee18d89fa946f01341d78350946b11ec2004a338b8e28c6205858c945f168c516c9070a9d28ae0e4890e945303641374a2789f613a2512c23d046e023a367c6cf09a525862d086cf92c21b3a511c5230b45185638186148c3704042f6c5ed0c3517e62fc807a94430cec50fc4bb09e12876057811e9437051c08f463780d608922f4c5e90c6d2866211858c8d2301ec348870b0bed0bbe45782ee918b23142bf4a178af222744d24a158ab2283a509c183121d22ee2b28559002a02b445d827f046a09f2508c10101f6011c2eb4a0f8b86162a1c4c38b071216da506c1d912db25b431b4a0b8aca098a31ac7030c6928262b28976916b22d431a4699875e12822f2c5e506361a62503c0e704fd1a2634483628d331a6436589ec940b0564501c04d1403078408089ff8c6e1bb430b49fd8322098a4fdc4bb09a527e6211858e93ef125c07d49f5863613624f9c15901f5272e05989ca93e312ec4f7c52709a927b626b89eb8aa20f6a4f4c31b1271279e18d83dc93cb039413e49e3856209ea4f0c4110b19277e18a83dc93bb13e42c449db809a04024ecc4210b19275e2e185b680cf019c09449d5844a04340f9828e93a70cbc27549d1832e0782359c2a105d51a2e35985dd86c6177434549cf80d6089a2ebc24701a2035400385d50bae17e403d81c1058609b24e6c563064e10141f149cb8286047a4e3c04d0b02271c07e49c98b0203ec4e3c7070c331b1430c48ab8ac2131c45585ae865b0cb427449c5916a18524e1c25104fd2706072827e937f071413642ff810208f417182fe937b0acc2d188cf05d526ee01a803704e126e614c82970b36050c08e49b7838a07724dac159121a168a4d9c4810a9a0fa437286a38e3e1a8a4d8c0af087204724d7c25304c526b629188a293570504051808e93530cbc1f149a7818a1e8a342c2bd05d5174e2e9868506c5269625d84d493470af444949a1812a0bc24cfc1470876123a4cec3c307d5266e25d84f28d371c0c34d42dd858e09ba16dc2db011e045416e829a85b707f416d499981821e424cbc5610b6926562b9827c93271e144c8c0c90edd1a1e343836285b70b6c14c498f8542205a4c6c887054e1f822f1c60f06c6178c347495585a625524bec4810b791c7609d829b053e04fc4be45ef8bde1c742de498b83960b6c13c498989fe25fa108c79101821dc20fdc211042a142c0fd4987877212da4c2c8fd0e1d245622584a08da72454369498385a209f24c0c5710b1d25fe211859092fb08cc0474971808225c24bdc1b50a76139a380c1a504c5179e2f387010af125e61c7838d0b5d25de0d7826292eb10844954973929a0d7c1b08329077d25c64b3858e92df1b3c4b6c57b0bd317a4382496b8a5e168a4b4c66905e5259e2b7834092bb257449e496584fa258e2ac829a92c31bb438b495f865613a212dc1c904b609fa4aec36106be0c9c1df495b8976135a4acc1710842042a4abc30d061e0d7a4aac2d5011d254e36786ed0d39253e0e5894f05ae25462af8280929f0b5c13c494d87420e8c1b0494b884624a244ec89d0d95252611c808e928f153c26c89458dce250e38986ca925b24b42be49418342098a49fc25504c524f61b0835f070e0cda49dc5e70d7d24e61e183da91a715ec45b82f08cd319a4469857a926f182430ec70d0c39190e3898642926b08ec0d581e6926714ec2d8493189f2163a31ec70d0c7924be1ed892d915a1bfa41cc839003524ae2e085909253170c2c849278eb2217c047489990621d3c44c46cd8e061b32402c8050e82006a492c5710b19248e27d8590924316e448fc8fd0d75247626f8262923715a42744919917a18c248bc56f080e163248ac71f0dc9244e16385bc8c8f191c38f8610922301ec1b185f90e1a1a1a487c27b04fe0524076490d919e0bca333c6670d871b14361490b893a1c4638887130d7924261e683fc920f233437349058a92240e2dc890191fa1b9246ec8dd0e3923be33488ef0b791b5e38186d68ca317b432848ff8d9223f638f871c91f71b5c381872291f3094413e48f78b2e15b247ac8c10df923ce0a180b301d523c623d85b891df17b439448ed8e46192e381864a91d702ec3cf48e987d6239e39188e58e061a9a2a5c5150752152a471c5150b6123860e284f291bf056417848dd8e3e197a46dc3cd07ed1bce379855691b313cc2a9827091af11042d048d58cee180603d85e30c01234e2f6870891a30c541ed469f82b20bb22f5c5eb0d3d233e33088cd8e261c42465c41b0b1923263bf80c10f3d231e064879e918b22f437e48c3897606640e284d509e61b24460c71f0da522fe32f88bd8e3e191a45dc01b039a22e6056827e916f1c0445ac7030cc522ce003807b0baa1c342fc45db800e17662ed85d891631bb436748af8bda19a2456c7130d3122ae229846106ed22a600383630bb21bec34448a7878615fc37f88a58bca1a641ec45e1800e178c2f048a38b4622862bd889f8e22227638986fe913706ac1314899834206b400d4897900e204c406831b07ad22560c2820906e70dcc00d4893838a13cc448c55304d9223e1f5855504dd) (q (ReplayFast.packedGroup 6 0x364555864f0c3203f2555c0d9154f07141394aa395462a9c0a580bb01d5261e4ee8543071e0e2c4c38397025202ec4e5811f133e0fec03f834100b60d6a554c2bd154a22f4325865f0e4616f423d84b1154e2aa424086b30fc12aa646f887a954f0cfc1fb4aa5848e0af44df4aa3867e0ff2174c26505d12a862d985b70b26165429f8a98953f07144df891903b12a76163824705ba2a6e421826c952b006400b86f6952716cc2db85930b2a14fc545c019002e20124abc019002e1b7a41dc5b30b6e164c2ca853f0e63006439842e98f221e544ab876f05d220ec3d5484383822a4a41dc7ad152a20ec3cc4831900220fc40b45d9858620c2174c7ab12c6176420e840d0f2e1e9c3d2815905d117664b18797048e0acc175865f117a28a43d2840b0f4e056442141f5848e0a2c14685bd03ea10cc2ec495792ae2a2a54cc019002e1bd254bc5c30b82209a54ac5c30f312a4e0de8a3a9523149c4614a8f8a2a16da545ca8b0f55191e07e864705b92a3618e83dc95171e643d685c310692a262a78a878c6a1ba2542c1c103bd29062ac85b292af255c3ca4973833227c24b8c47b0b79258e3c982a10f2d255e3c987970f2222ee12382a105660bac32f88bd137d213627484e710970e3c199484390860acc403804d05e6211e4e2810090870bb432f8663117a185407d8101008a0134023882f109a201c4188247147606f4136483f8b8620ee17e8301045e0b8c41cc07f048120d62d985590b1920c612381c104d9206e41e88630ebe22ca3f7c25904f209f42ac829903fe07323eac33f07f11ee62cd874705351e762af89628efb12fc37947618a461f1a3a5c25f053d1d1e08d83708e63005c37d471f83fa07fc343808e8e3b005c37545d7806a175a389c97312ad1c3600888ba8e17021438e4703874625c200dc76100351be63b686f88def1cb437b46f58ed21bd2376c73d0dd91bae3a286ea8df71d6441c46e18eba1b8236fc7310dbd1b663b286d88d8b1cd436246b98e721ae2357c74f0d5d0dde3aa83768cbb00c432e430f80820c3a181c749060515161d1854486830e8c1a0433f87460cfa343c7550d0d0cf61ce830706790dde3a58376803300641bb400f801e0dda00bc01706ed006e41f801a8df3212c00d46f78efa006a37ac84700351bb63f7801a8dd7206c00d46e19076006a36fc79d00351b66421801a8d8b1ee400d46b98faa006a357c83100351a1e41a801a8cbb1d1c00d437186e2006a187c30f00350c0e181801a86230c4400d436786ce006a186c30d00350c4e189801a8c831974320462f8cba18ba314c65d0c51188e32e86228c1f197430745f38cba17ca1b1c6b906c501ee35c807a800f1ae4003460b8df6182a33ac6fb0ce919be386868684431c34110466b8e1a19ba32cc70d0cb117de38585f68c7719ac31d46458cd61912302c7030c0919f6381867c8c071c4c30145ff8e2617fa32ac7130ca917ee36285fa81371b1404d46ab8d8a1aaa340c6c50d011436376850c8d1b1bb4375467f8dda1b62303c6ed0cfd10d638f843481571c7c05545578df2155a302c6f70aad180e37a85568a1b1b8428645ff8dbe143221ac6af08690d8e34683628157181405545fb8c0e02aa04dc603013501ee2ff807a8bef17dc03d45df8bf601ea003c5df000d257618b8a4092af255c4ae48bb802e22ea51dc03514750bfe03f82fe85b7096416d4a3f861628fa38ec08b0e3924f64ab893c91570c4c4554971861e25c24b2c25912c9262e12c898a85bb091c16e4325860a0c92244c39f09110c8e182832280a300cc028404f8066013a19ec03906790ede1cd83b681bf00d406f40dd806a037247cc57111f126ae1d289aa92cf09543804545861e259a199c30d0665017e01d805e80b700ec02d405d807601721dec3a107790efe1d083be87770e841dd40ed807a03b2078c03d01e103ae01e80ea839f00fc0e741cd807e07320e8c03f03a1123e1d2848e87a70c441e94335861a0cd21d3c3a70a89132e18984ca89230e942484341861e0d0219fc30f067d03be01e80ee94a700ec529409d807602724d8c1251361267e1d2899e91e700f44794a83878603641f545fd8c1a17562fe807a84431754003420184020882540c44b113d194e38f865293ab2754094418f8992063a53fc0e704f91bce38f86f294fb044c1474a7b83fe0a6230fc5990531176608980070bb2187a53cc8fd0df929de23d83f694eb15cc074827c872b0e4c1ca822294e703941fc4a5d90162972538c2590b32080c14c489f8af6227c2d046cb8e261b2c26c4a6f890e1214488462580f617dc385862494db020403f82e28dc70e941d084b487ff071427b43f987f215741ff45fd8dc617f214ec3e709e90a5e14e8565052d29ae4088481101d0cde186833694d30f0c1ec4a6782ce05c42394a6585b20b5c0474a63847e2522450c0e50215169e45085a6814b01540524a6187860fb223cc3af0a9d11ce23c836908e5297e45085a494bb1d040474a5b819e11ec1fd447d879211f41f445d18e16174400346718df619c252cc0cf07d9295e19d834b07d224ee35186788d4f24ec353410987fa0ffc1e8848e813b0274012810900b5295611d82fa94a70274012810900b92946460870e949f2304318468f8d1e0d8a526c5cd0b19292e0dd8282949303fc4e282f2948f) (ReplayFast.packedGroup 6 0x12140698a3e962318ec2f68b10961f15c42c582510b6e16cc57785930b2a137c015854303720e5c00a8183019a09fc4e5812893df1fac48ecabb107d185648e86150fd227bc509c5710b1609443a088bb142527be2b8858b0b1a0944205840d1022201c4f782b104f622ec2db8aef09be060c01581b88c2b247430a8b0e8c870ae44be46158c2a190a589c19909a92c4612881df037609fc06780fc8c8716cc2b285b70ae22bbc2c6858b0322137c01586430cc618d40ec8af983762b0e13d827f02922a9605680ec8c8716cc15c85930b6e145432186b3083a2a9402681e10c66250c4fa87e30a7e2b0a552c7d7154a1e7a502c1590f4d18562d98565057215c4577858d0322102c206802b0c86198c30a863503c2076402681bb15f22152321c2f10c86056450287a6961f16dc2d985930b2a2acc29f87cd15c70a8456a4ab38fe6006400780170dd927be0ac8ab305e118462e085c3003a247457187e9100220444f7880f14d60564128857115de064430880cf04fa09fc15881bb05e222d40ec4611878627cc1f586a30c2127be2e188010b8220440ac857115ea201c57d89ef10252c364a184d493df12ec128857115de064401589ef04fa09fc11a8b07830607324f7c0cf01ce27cc402861312ce250c4f787ce95eb0ebc2a686f10bda276a571c5c3003a2bd43f58a970ae20944583882509022b8c2dc4b0b83062bba583c5c3160e20a412885710b862bbc0c8802b161616ec15888f904f6039c0c186ea961712ec2b885c10b861c8439288ad128619fc4f684d509e213cc18d8515067206ec40e85b504fe10342b18595161303a424783f6960f170c2b88aff15dd2c1636186ee95ff09440d481b70dd6039c57f4b0381761baa580c3510cf622b44a189ec95eb2bd448e4aff84fa09fc57ec235039922e645c890e95eb0ae45558af495f713e4206858e9567198c30a8ab295f309fc57bc0cf13e52bd62e0864305e20564579c7a7018e2812578c19115dd23ae47586ae95df09441314aed836a098a575c15905722ba655582f095cf16e447383e8928f149c1d7894695cb0c6c26b4ad585722a3e55582ea923b1dd42b8872d0eee094456a858b123a2a3c55d8a138b6e098c01584df037200545094a8f8ae216341288a8f0f1210743bf878707860cec15c85bb0e4e1c94355868d07d2153423d83a909652a3e2c5858d0926109c27c878b09762a3c4fe84d5128b250c3738548923b15c42c6840d0efe102c3c4858b04a20ebc4a2878b123a16da4a2ca8f13fa153c4a289f495ab1dd412885710eee170c2e087790f120ae456a8787090216f4571c7270d5626740678ae184fa09fc11a81cd15bf060c1314ad58b821e2412885710b761c94346854d0a920ebc28a877f081a163c27c878b0a4e1dcc13181a50b6a06cc38686f6955b06940d98aad0edd007600e8ad495bb071456c4adb8cfa1ba256cc4bb09e92b5e20689dc95ab2ae440b48318cfa1c8a00ec01d04ca2ae440088150b8622ec4184a8b801e2a2a569c5950b652a660078a98954321ac5504ad190d61f94550c2e915412b3e23f848312212b36023815702012b2e02681e095932aa43f24a3b820203ec0238a3a892b12542a741dd808a0772055c3c701a202aa563c85f10770ba441d4aaf801e2aba562c04703c12b0e2d9859510d20ba400c80170db12b061e383d8957f006400b800f0dd52af631d868295730b1c55c4abb8b6e16cc2b2871d06020874131471d8b6616542db853f0a6e208417480190e392ae612381f5137d2ade39185ba83eb23b42dd401d803a205455b81f50fc92ade00e8aa98f56259c549c0c701761bd245dc80b1525007600e8817155222ec3f34ab58a4e27d2558c40d0b11211e42382f095531eb406380bb12ce1be249bc0bb0df1007600e893710161ddc5548a9385d22a4a554c5c115512ab605d86f6954b259c05d86ae940b259c05d801a9377259c4c3c0bb0df524de552864b0e462ac232ac3ad12210ba62d985b70b26165429f800e803b0ba4063801c83eb0acc55a86b2803b1e5c174801d0ede1e4c15986b30cbe23f432988bd048e258c16e89bb01a203543cd81f485d30ba432a83650106022c1b6806f025202ec08f4655930e19543e78777057a28142e0881102b20bc432f866311fa18544ed8807081a24da502c5b30b6e164c2ca8a8b0a720e2c1cb88130252066405d811f028e12cc4088159140a0bc4403865f081a23f449bca6b0b79195612382b3155a1dcc3bd872b0d66197c45e88fd0caa170449b465585661acc32f88fd0ca622f415082470b6e145432a82dd042a02a4099819703e92ab64c382b3155a17043218ab58cbe23f45584ab382b2276a558c2b30b752ab615985b30b6e164c2ca8aad117a192c32f87230d6616f423d8aaf071612cc3214aaf802e006435c4aad8566091c5148aad0fbe102c3f08159081a190c3eb86630c2a276a556c6b31557197c551c8fd0b75261e55189870e7222ec3a04aa38ee622ec3bb49378f120b742de8655026e120423f80a9022624dc06e4987930e17045518aa99022056415e82f10cbe22f446089a295470acc321865f117a2a92321c6b311be1f8210ac2a10caa0bac08686610252190c03082148cab0a84175828d0caa19824c3c2650b6616dc2b185590b26165415e89871552201c0268aa3101e))) (q (ReplayFast.packedGroup 6 0x2d4e01a803301fd05f60be801c969b18645a645fd8736153215ac2b702a2234a159c5810e1217b455d86fd117a03ec08088d3008a0ad42fe82b2969b1c1c2bd477d86220c4c2b6424d8d1e174c2f0866d049a1df41924b49856a0bc254dc39b073e127a159c55507860f1c06f82b315352cf61d684490a9e265e1c183dc923b1c14358c68d0cd70ebc2a64451808a008c0f0417f82fe07620bec57d0dfa23f4033817c87032d3c2fb85d50d621adc24483c312720f641c0845082fb05f432bc57d0e1217b402381010132183638281818d1a15320bec57d0dfe22b414786fd11fa1c242f6820b15762d044a188bd161e17e40be86571392276c0808045153a0604126824f044106062ea860d0bee19b42fc828f0cd6037c11088a7127206045a4466b851e00141e38b4b09761bca32bc57d0dfa23f438485ed04162d0455d8b0f168918765a7848883030a3c26784bf078a1bca0bec57d0dfa23f458786ff115a0a3c38485ed04162d044a1817d03010a3e184830507b50606080804513b62aec2fb866d0bf222f45a68a9d0cd6229c48e893882fb15f437f88ad13961c242f68abb0dfa23f41058b41161e17e430e85f70cae1c143468653132e155418483c71672044c157828d058e15f438485ed15761bf447e820b16822c3c2fb86570e0a1a3437f88ad139617e44cb830916720abc32985550c3a0f1c08983c30baa183431d80df01fa011459e817d000a044c147818103b12d0e15a82ea862f15f437f88ad13961bf459f87090bda2aec38386810bf22d2c110804d075e0d441e3831716861bca5a8c2210d6a1222105cb47041603ea5a7c3c5085a0f625a6c9cb099d026e0ab809a886b0f14221847f086905f6126819302fa0abc147420b826e082a5a5c5f70bf219b411083c707b20f6c5a4c38106492d1e09781310b792d16312815e968713043374b41873e16e259fc30906161bca59ec5f904420f1c4cbc3d9092e16e204dc047076a026a335c0fb0202272c56680450bf2175433584cf0c1a265c06f4b3b8906082a59cc5490a3614b43374b0f859216ea267c4cf0aaa093412783db06420882267c4cf16462c3c4f644cf832a066c11083c70de6133c1ed4b2b96461364587c31f0cdd265e1e383d907b624762248324828f265c275401d803a1ecc3e587c9161e24743d88b2b0ee2051c2db85b30b2616540ed853f0f5e0a84177414782b21f143c885b70b66164c2ca81db07120e5c25b84b30252102c0a3849083b71efc0ed4a318ade28c248ec7b3161e1ec4595891d0f692cae3b885c30b821ed43e2815916552cde392867f09e12cd60da853b141616d2599c4bb00ce2cc6302872296571e4417782a111731ebc4b388b904ae2ca606386c49173098c0d988b885df0acc1774b2791fa019a587c771164e1e443df8b0f12ce0ba445c4b278f66170c3da8b290b821f140ac8b2696530a8457787af0f2200ac05d89670d892c9e2e187b505720bbe03382ef0e512c162928688917302ec36241db801e006400b86c480cf0ae42dd401d803a019c44687ff102e21e445c878f0ae216340ed8b288d432c142a641db84a215c45788b27110e1074205885b1102013418d83c307b61a5c35088fd0c76076c0dd827b056216ea593cb2b10da21243b5840d110212ec1e18481164e16e434b86c90e420f6c4e58b230c060c7c190824d049e22a245cc8b9105a2b54597c2a115de1f9c3d689378366069449b48b991722ca64458b290f5922e657888b89657216c026831b16030ebc58048b98ae21db459588b90f5a2bbc596c183005624da595c5c7110e21b4424876b09762cac0dd84f30daa230433f89430dca1c9459184d50a9a16ec2dc8525076a0b245674b2b8ae212ec128827b04fe0ac407385bb15de1c8401589430df213540d285270fcd2ca657781b7035224da593c4810d4623f44ce85bb019e0ac447c48b984a222e2308c0ad121d019e00e861100cd2c9615c82ea9647145c25e84d49553033c07d49cb878a110c1ec44dd8a9a12642df42158a2e1522105c2cb0b79019e40a820b0b66164c4358595153215643fe82510b6e2a8428a85390fca222410a882b04c600ac0dc8067002a033210ac19905721acc330894309aa154c10a87aa84171ff4128886b041620ac2e28263110a2aa426e85590b26165454c87ab00cf09443b4886b1526060c13d827f14ca272c03344dd84a2098c2da851509ba15cc43f8b0d8902241226ec02b04a22c340668015016206e426e856c961b14540c88251152606a40c1888904f60ac42dd84bb161a1c82105c8150416222455487e5044e149c0cc866112862692590c10d08f610fa575c9010a91082e172881504162b8c3f24ac78b2614cc2da439195261eaa113c2b90d65082e43581b50a7616d42b085930b2a13ac54c802d07220894113822b0416090c00a807f023e04a40664611803a184456387f48e63003c3984ac7901a1e145758ac7161d2bae2e185c110462bac4394b1f86020bf416c8a24963b1f344f887fa963716dc58cc5150a912c5e58487cc962b1fc4584c5710b152afe4108abe904f209c205882492af003c4ab4abb806a00cc07e4a3f96120ff24f7c2bf0582177a341c69d1162135a30ac8ad13cd1846308801d0c2a27bc55d8b0e863b0cec1e186830d5a1b741a7834d07d20fb427883ab063a) (q (ReplayFast.packedGroup 6 0x2e140bd4b8b8b021bfc45687090c7600141e3819f07b62b2c1924b898b021c242f68abb0dfe22b437e88fd0ca622f44ed89c902022d045c3c045051e1a3c2e9860f0cda0c941ed89390aaa0f1c16280df026a04ce099828c858b011c02284cf058a0b0c4884b85808e01145c28a9d0f292e1602380450176031c54e86ec96ef1e9c5b8c0bb018e006a59ec5810e0a1a3438485ed0dfa23f4587883b050e2c6e0238b770201175e12384cf058a176c2eb43098b021bfc4668b83167a13341848b1b16e12e0e22685290b412dc62c086ff115a0a3c37e88fd16820a945bd85190b3e0f741ec83c5078e160438485ed157618ec34785d30c5219b45c1862b808e05ec5b884510c552e0e2c087090c76057c5b8812d138d2e06097812b05212dfe1288b7d84c62dd60db81b503522d9635c80bb0f252c6e26685810dfe233422585a10a52146448ec7070d862c6c37f88ad060a0f744e5891c96370e6c1cf849a923b1c2431d85d3123a19b45b84309899a160437f88ad0e1217b437e88fd163614a428c859f061118ae384863b0ba218ac0cf8aca9673095c3764309860a0f645a483c50cda2d042e9430586120c141eb4b1b8b021bfc46685a1089611342c087050d1a2c6c59c4b3d8b021c1434686ff119a22b437e88fd167a2cac5b285290a32167c5b0876310ce1604382868d0dfa23f45ba8b0f168e2d145bbc0990a992dd642088670ba619b437f88ad0e1218ec48e83dd16e311441924b658ec6219c2d0844b161e2d1c5aecb450132153a59ec5810dfe22b438485ed16562cf429485190b3e2d745b0c3c507b12d7642088670ba619b45a4c9db02020f740228324967b2cac43385810dfe23342d0844b089a2ce62c086fd11fa2c3c38485ed16a61c1434689db020220ec02380170a9d2cae2918b7a96370e6c2a34195897e065251bc5150b3e277e4ef84ea82fb15dc2ce817c856b0a8c2c082b512d21c2437f870502aa22bc2f688ad119a1a345a185a30b4a14a428c84470bfa274655d828f122126863ec87370fa6244245bc8d109d50a1e43388410ec6244200ec01d014e0a1c3d947bd8b6616dc56385950a72076a3dbc57d116e0baa2e4c59503b50a1e2c0828716361f2a143c7c10f960a1c3da85c50f8a1604382868d0b920ed42a645c98b021bfc45689cb0dfa23f459d8b0f12861ccc3de85f90f22172418b87b08b931edc3de825104c602ec06381910d8a195c0d487c6862f0b1c2dd42878ee20b942c086ff115a1c242f688af0dfa23f439987bd0aee2c3c15c883b0b9e16f4249838113422d72053c5c9003a029c143831691a7234c2ed89cf808a2742469c193037a0762267c26d108609ba262c62b033d0c5e2c086fd11fa20b42dd82b105f90a1e00e80a710f21e3c40b82b50b021bfc45687090bda1bf447e886d10921dac5af8b0f05720a1c5b242b3808a066c0f042878b021c242f68b5f056a1c1434686ff128622b445786fd167a056459c89cf1396234c08082b3050e18042fc80450de61a3c26784c5062d278e06386f882f707840bd81de939f05645a445d7848e177c2eb81c104e126ee29385488b930074053878f0b9221e241dc7090bda1bf447e820a8d230b14137465796462cac292866e8b93160438485ed0dfa23f440b85c904161dac43685810dfa23f458786ff115a195c5b045c98aee0c8e24985c882fb0b942e541478a4a145c268868f0bc20f1c1ed40178d220eda007c86f0032003c00b86f8814f00740be880d0f0a029c3c285b70a2a217442f87570b6620ec2b285590b2616543ee873106f20e2429c88750332273c2bd88730dfa1c2437f84b311fa18ec4a1847b161e078456584d90b7a0114023832305962dd2053cb73014d047e0d989ba814f16d42c985950e620de42ac856510ba20dc3ab880d023e1f745bb88230b8a21cc4e7858110ea1bf4384870711fa18ec3408b0f1676278c0a38191036e06a40ec81e10df6011402380a70bbe06fc2ed49e3862a0ca451b8850823f16d42c985950e620de42ac8565101a047c41185c510e6273c5768874939f160437e88fd0e0a1a3438485ed0c7622f44e78b0f10ba20dc3ab821503b207840dd8045008e2a7456787f513c616f24e7cacd16e1047e17287a30e62217c03581290176031c08f86fb011201fc12189ce96f716045bcc7050d1a15225bbc669044d2dd633885de96e715ec382868d16312dc642e88370322066c54e8aef0fe91cc642f8730952b16542c98783001e2a520bec17d003a15f458dc7050d1a2c6a5b7ca6b07d11c7638e87d0967305644b4417d803a05f459c4b63859e0b342fc4b398eee2d8c59c8b678afa2a8c37e4195832a135259cc8010b8a20442be86ff115a272c38485ed159a1c14346863b16ce2ce411482cd03b22bc43f44b399012200c39f85f916722db63e7879712ce2dae05d8b69818e20125b3c153026a27225b1c7770afa1bf447e82e50aee173c2498b630b752d961c085bc96c715f438485ed16be1bfc45686fd11fa0afc160873f10122d861c085b896bf011c5aec155020105f600e817d16b92a563c185930b2a2a525aec5790dfa23f437f89430ede16ec5adc2c70eea09441318b57032206940d4877313e21e2a4e7c1a5139e0062593c57b164e1bf25acc1d90042077a5abc0bb018e1bda59fcb3f048e1fb25aac4430939) (ReplayFast.packedGroup 6 0x19b6026824e8c4714bc589450b8e2a1a6c1ed428b8ade102c2c4411395e61f82054c28d01520a2c146850b0226188c347464f89f228f2320c56f08020fdc075858702920bf231ec4f90c5710744c046278d56193a307c9010a9917662b88a328baf248424d45d3836a246c57645d18ade2bea25fc795018e1bb2228c0c70d5d05f6225817d0b410e761cd839d0bfa2b6c1a744318c0e1a72217c3b502ae2452161c523009a0c6c16143db878622fa1b1c2c7048e25f4164c8ed14510b1651685a084d7112c2d087150d361b3413542c388960ebc2d083510cfa1c5215bcaef00560694581426b95de064426a8551117d093653282fc83f3148c18d85a30e2a067e34d86cd13d6134a0cac1a916d505fe46685a482fb1c5434d83dc82f322b449c409b90c6026a000c001049904ae466810f8a56168a03cc0610c7901ce25e8b1280030074000807300f21e1408787830f021dec39688a30a5214642958773163e1dd4123857b0dfa1bfc45e8653119a17642d2876f088e0d8c5ab82c70c7e05e2087c785054a1dcc2bd86ff115a1dbc1648b7a80f31e143bc82a30b021bfc46685a5089a111c2d188ad0e1218ec45786fd0ca614543b7877905462d0c3c0872b0ef626b428c852b05e60bac3c5868f0ee60adc0da86230c8218041628095116e05ec0fc819480e7000400e807302562dec42f87590a561f7458f87f50a5214642c087090bda18ec37e88bd02fa043c03c8047049d01e634882e510ba20dc3ab817f168a01e40e08b5882ff217441b8101008a2a72087c5810dfa22f434887070e1217b431d885d106e1d5c566860f02fe2b34123885d106e1d5c0cf810f049f07140ef419f82f606f407a827082ff1d5c42e85810dfa22f434887090c7620dc2f68acd0c1e1c1c361847f093905f629485190b021c242f6863b0dfa23f432988bd0dfe217441b87570b3e05fc0be804701fa077c227826b085a16f20bec17f0d22091c172860f085e10c4301828d02fa0b0c5a2417f8d221114566860e82fb040407d804501a2175c421817e82bf011407e412b80e600740958822825b031c4c3412b8546160438488af164901ce00e817d00e62dea03ac24f078e180a039c5290a56148c28c851505ca160437f88ad0e1217b431d86fd1182194c55d828f00e624741ec83dd0aaa0f141e383150256174c03a866d0c5504ae3ec8867097e01de0da84ea80eb0f7433783630ba6189c31f866d1692057c03b85d117020c9400181f880e7160437f88ad051e14a429585230a320b9438485ed0c761bf447e8653117a167c225844716820d8c2ee812b0c7e18b4310807500e6011c0bd81e103f2067c0ca845107b504ae1478abb0cde207c096862707b6057c2aa812f02560a32096c28f0cde189c55d881f138e01140af812d01f9271e1478abb0cde174c40f86270cda057c2e8832480f3091c03c89c6939312f426949c78586133a348c24701aa1a422e8c9c7025a276a262c5d1098905f600e817d16f5207e08080fb13b62e1a25fc39d097213c215ac689097e176a0cac555078e29f20bec5810dfe233445682b50a4614ac41487d102fa16940ca879882fb0ad43a18819103e14a428c844b088e05f2000c001049b1ddc406824d00391d7e2258a5e849b09345bd85810dfe23342d2852b0a46204c29485190b021c242f6863b0dfa23f440488030e7e112c2238b7f0cde1fa435a875f1076011c07e80d9091216f413581de907719bc5b185ba8ebf2d1c06a80fa849b2dec2c086ff115a148c295824d10251a2e0ac82f28c7b18bc488815105820bb2317c2bf05d518a634486751222121c19e424d8f9e1e5c0da824d16d50c8e131825704aa2da2000c01d00021e1419185808bf711ec25743cb928622b4190819b13d90c8e37f88cd12861bf447e86530f021dec5c183230b46169429585230a32111c3c5876f0d1e19045bf877516ae2c3c5ad824702f305e40fc828a86471bfc45682a50ee61dbc5bc82c98a2a167c291878b036a277c162c4c916ad05f62c087050d1a1c242f68b1b02f909362648a36832b06d405d80c7146e1324375417d8cde1ad434786290b0220ec37f88ad0e1217b437e88fd13a2057c16489db139204042de804509120f0c49c80d30499026e3af883d122101860aa82f2800300740be8001032a160437f88cd0b4614ac3ee852310ea06d428c85290a2a169438485ed0c761bf447e8653117a1c1c42e88370eae1e8c5bf87f5048e2754030809b089e10b4489409b848e026c222860f058a054c0804195832a0c8c43a410f848e011407a85d70796043c2fd460f848e0b14542891086470a945bf87f5052315ec144c6fd11fa0c5a0cac2a50a460c8c2bd86fd0dfe23f44a1819505120a422ffc2f914ea2892227c68b089d0a4637e88fd161e1c1434687090bda194c45e885d0eae20ec5ae885d106e1d5c4e48101019e01140238a110bf21fd431e822104a207e412780a901a60a4443882b113290a2625e85ff051216ea191c5770613167419140018b021bfc4668b83061226b42d185a50a56146422385810dfa23f45c48b410b021bfc456828f0ba619b434786230c1e2cf438485ed0c761bf432988bd170a18bc000804508a22d6407e83db127204b42aa80df022609ac146462f8c5e160437f88ad051e1c242f68abb171617825c2cb7f02f2)))) (q (q (ReplayFast.packedGroup 6 0x2e061f48b138aa213c24d9c33b100e01641b083a90a99237606c8a290aaa0faa44bc7cf03561b2e19187968c272cf440884db10021b2c40383af0c2615c42b787e9101e0af42a6890112f9184e36588070c261ecc59e8811075e136c400858b09f6204c46e877702b2153437386ef12861b0c24f8a6b122e203444b89fa91bb16343658807167a20441d788cb08222034407833b078626ca45dc33b09e11b4e369854c8ccf199c17846cb8c261ecc26d8801167a204427f898915621ddc407815916121fa415e861b85e223744be46138f2e186c36588131702184c40588bb0a7e2e3a309c8130c262c4c3f44b818c261fa429b8b1395221f3a4a4c8bb0f9d184e30988978a2a186e4a487968c272c242b88b3d1022184c3e7861b0eee1634465842308222034403880f075e1e5c2a788bb0dce1b2c22088968c37136c4008b3d1022186c40384f910262c0e25d854914af1b9c4a186bf95e2135230dc159075e01342a7861b0de1184e59e88110d7e201c1d7854f0de21b9c31d89430c262e6235fc4f9102612ec4a28b128c2715c40cc89f5101a2b2c465877689b7170c5ca86bf09b6204c5c287cf0c261ecc2828419124a2a443f444db9702136c58146138c26203c2e186bf170214545ca8b3d102213ec27f8813100e12ec1d7833b1427151c369c6d309e11afe309880f167a20445ca880d07861afc3d984fb09fe204c52b88068d7f170c5c588130b86184c25d880f101a1afc3f481c515221f3c45d844109e61b544fec8ad14d11afe40985c30c261afc25d81d3101a203c5098aef04a211040158a690d3a22c44fe85150b62252438680cc8d7f170c35f8b9990262e2e36587968d7f2e6c3d98b990846201c30985c3167a20441d78b9f0d3a1a6c45886bf1716269429387cf11761104535849a971706643e7896717152e7e5cc841b101a108c403831b0c2624e44074b9b8c26203c5cc841b101a0f0c2118807172a2cf440884fb1026295e18d83af14d6295a5ccc613101e2e542e18b3d102224943f48b990f6613ec27f8813100e12ec19d8b9709e12e66309880f172a2cf440881c51732204c27c880706762e5c27b49fd93fa13525ccc4bb038a184c4078b3d102213cc5cbc6d713c31c8c3ac46138b8615bc30989e10eed184e5ca85c3167a204430987b309f613fc4098807122e0ebc25d880d06361e5c4a48515171b134c542c6cd0dd2151a4a4c80b0b6e16c422c846d1719093641f824d14ca05844a482fa907f05ac11f83008c27170c30987e9124a10342038807101a170c59e88110f2e1b2c409831b15de207c0c889470f9d1b2e36585b30b6e165458d46cb901611642368b1b1516164c2d846138ade170c132858d122e103440688070f2e074c5ca85c30646064454288bb107e16dc0a7851509be276c409861306361b2a542c191172a170c405844108b211b454585930b62145426f8a8510252ac62b78ab0912f22b444b4b9187860f645c883e8972b170c58487e9167a24a450a858b0b6615bc220880f14d60f7c40683c307b21a5c3518a8307d21ddc19d8423100d2e4645686a4971f11645454b3d972a2cf4494841d172d2cf62e08b8f102628c44078b99101a2cf420e8807148a17045c84b3d8b822cf45cd87cf171e204c49287e9172e13fc54887b29737202c45d846108a62e6c2d84b97971e204c5cc880d0b8228c44078807148a2e4628a8b90967b202c2ca85931516170423085b7167a204c28a855917322034518858d101e10745228806972b2e5c28a88010b82202c518880f1732203459e8813148a201c20e8b950b1a15642d9846108ca114c5cd8962973b254c1eb4a45897629125cccb970b82105422e8b98973714dc5454b998b66202c2b185950b260f8c1c78a8a972f17045c8489787860f5444b4b95883a16342b887e917270af45474b91901616c42db85950b2611845454b8f8b822cf25c6c59315152e2e06180b910092e265b58796970f02f4065880496b710542c64b039702137c2998b5b160616ca5c2cb81117614dc5814b818b6216dc2c98b0296f303144064b6d8202060430b4b6993fa280a5aec1c504e21934279428b8b820a2a5adc80b0b2a164c58d89d3151528ae12a8a2a9607202c22b8b029693139c276855b07c2163a5a3c6ab0db52bd60ac8af496872bf447c4b3d90162cf42ca859316362a2c23085b6967b16cc2d8845316352c9622e85c10b652c6e40585330a722a2a45ac8b503bd2c0e2338a8a90870a8c4214afb89fe163a579c68d0cc90ade3cc82b70fa12b6e2b7840711b52a76110867306792a1618d89e712a6136251ec231147929ee12f8a7a94fb098408b829a8c4f189c5414a3d83160822519c31b09760cec49c8697118213c2516c1ab135d284601580cc93d70bc433f866493bf094413d498384b2260a344c33d0cea1a2246ac4f309e2070c46a49d58c321b0c07d8a5b0939235646a833c938f04f4075464d8cfe193228fc02d066901ce28f807281a7035c06988b2930f092412582209277145429585230f9e204c490caed036a15a412b825509d600b4402491d8ac60fda48dc5b91202151a45bc5a3120e1522433c4b1096e11ec1d483e912760d3a2fdc6f10e5215342dc83a90bf5210e1538b6c903f2bbc0d28b6a823f047c57747d991621c5c2d14759890216e23abc1b515dd) (q (ReplayFast.packedGroup 6 0x1b4a218c43106a11b4e1d7844b0589129606b8817101e05fc40085c7102215c43a084070b1e128c40383af094a13ec409833f0a46236c2fdc54708f6240a252c80f02fe20042e388110ae2101c2518807075e0f340b387770e821ecc026833f11b628fc23d84370b720f8c39383150d020d42251c0d7102e1744418417d8a460c6c0be448d8a2a14ac49087ce8393103457d417f839205fc246881080f3168c2d28b830a32111c03c417f8392035c40b884302ce1ddc4c0815901ae205c2068407100e20341d7844b122a05fc35e448d881626020e4c1c9056207e21c2c8cd0b4507e606b881710860b941c282ea839328e43a0833f0ae2277c0b387770b0e035c40b82e50b9a28e424680e7019e201c4218571037607e440688db079a129425183e3005a20140e487b3009a03f42f685fa83f3035c40b86d30f6613ec0fc88128da7035c40b804d03be18cc31c863b119a18642d280ff0882053c2fd448d85ca15c424641678ae2059c2e384211002163c51c8b3d02ce171c40085710842163c51c880701ae205c421873f1006202419d85d9102613ec3d988b70a322724294804b14de2b9c2dc8551166d012e02583b30da60d3a4e4c2bf03861c462dd88fb09ed17662918a2114a2168a0b3c0d7102e20440b384230822106c403880d089629ac1d785d6869f0cec1a741678ae2163c0b385d901ae17322ecc0e50bb10fbe2d087110935059e40785710b1e204406b881707de210c40089c902ce201a40fc81f0f9d0fbe2b8858f1022035c40b89c9100e0ebc19d8b7908960f0c1f7467d88962de21f7c5a50e1e1c5438c86a30cfa1b0c1f6834f0942033c02183ee967b203c072848d967a0ff41fc856b091a09f413f823505bd2cf63a0833e9473035c40b84f91026148c51c4b058a46204a47fc4bb0a461afc47f85b896070f0c2918aa9889622fc53ac69b0e2a16821f7c14f0215059e2498167019e03944078a6b06761d6447383ee870b19943468661119a197c47e880101ae205c2b8873f100620242d185cd0b4a0e1428c8523102616ec2a685b9057e0b0421689110766201c52bc4f9083a163a51cc843116d27ae42185a29393035c40b84f91063204c2918b0282cf035c40b85d902ce13e42118813124a148c2e38a6b1209059e0b385d9101e201c19d80d7102e20c4210841b102220342258a6b172123a645688be90630cec492810b0b8e010c40883af069e20c43ac45d9882215c440587410bb217d419f83550216059e0b387968d430a9c1754655968e0fba325ca2505f5185e1fe83f7029602b407546138c961c8c4be45f587f20ff4084856b029a29d22c1c1c91711136e13d827f0562033c47485be83970d04206833e80c717dc2fa806283030ebc24f40d78c26072c59e84db1002160c408818101ae05643bb84230822201c407860f875e183c3ac40d78caa0ebc1da83ad100e108c20684190eee203c40686170cbe1aec350849d08860f0c39f880310121d6439387250e461aac33f8a83133a1fa406780d71222130430284f30d83091451c4617875e201c206880f093323f43ac428187860fa20c0cb3d1022184c0e58a6b081a201c203880d09b6200420887770b0612641d7847f090606041d781590e7e200c40486650d821c9435084a10bf2112433785bb09820ac415e87e9050213cc46086e50a990a0630b81bb15520a024d9c8c10cf11b4e33e86e90a991a8615f82f089330ebc0ac804916d9072e59e84db1002184c2c188110e7e200c404858f13661fa424c81cb100e13e427f88130f6612ec350848108fe27241da86d30a9a0cf452b86750a2f145c58249c989760afc16089ef11aa19d4460833d0dca1b4c10a85848d43136c4008613167a160c2c781cb100e13fc3d984f9102612ec24c82bf05820ac44d987e910221cfc40188090d422e044e485850a2e24124e4c5b90e421c9433f88d509e60f240dd8603048a09ea350c3b50d41207e40f879683970d0c30984db1002126415f82b113661fa459e85830b1e204440587410e7e200c404833f171a11ec5358adb07f20fdc40680e501d215ac3bb827b15ea06ec3d984fb0396204c04789eb09760c6c0488acf09e6145c36a894313912e361d78b818c1e16e2350c15b0cab1a8424f44998c262cf426d88010b06163c40884990f6613fc32a4a73879a0f8a4f5c3af0976149418c8b8c8cab201c1d78b80893326cc3f48613167a136c40085830b1e20443a08499102613e419f88070caa19ac37286f111fa22bc2df88df08f629cc3bb449989b620044d987e9167a2e5440885bf08f629ac24c8807075e19ac37886e9115e19f446f82f10eee053c07283f902160ce4021834e8933120c240873f10120d0c25d84990a9a1b9437888c1115e23540ad82f089330ed424c89eb11a92e56392868d0f2e1524293881f0f9d2e3e3bb8b8581821e5a4d9c61309b6200415e8b3d0b06163c4d98b8509fe1ecc0e28ab709e52e1626d8801167a2e144084ab78dae2ada5c5c0cf07f12e1640383af057a2e0630785ba93670af425d85bb10261ca439284fb0ca219fc4d187b28cab20444078a6b12fa0cec39387250d5619fc5c04585876a19522c1c8110e8215c42b785450b0616143f4880f14d60af44be87290e4a194433f89a30f6620444be87290ca21c9c35588dd0eee1c94346867f1366) (ReplayFast.packedGroup 6 0x13fc5d04ba781921b7a5d2c12d0f45250612a89409747278c3d64ba1883a18425cfc523116d2e6e08f87a297331e8c08f87dc972b1b6405d87a89723165c4ab4b898f2a02ec5c48b8d84aa12fa5c4c7950176098c0d084be970f2d5c3b74b81834206b45814b79854e25aa5b7c3c30902281c0dd84da92c3148c4b08b048fb3148c3ec8b0496db0f8c05e830c96d708cc1044b3d81761e6259bc3c30f492c1629189a495cf148c5734b038df62bae05d87a294a329442d04ae7946e1682535c823147303243cc4a378e1e23044cd4a07972e266a4fcc7f5028703243ca40ed828603b202fc05f021507a6012810a813f07a404f81ec93470974503495784a60a6a4a8c7a112ad09e64a88278931321ac2998539153125c62be86ff119a22b422585a1146e1d7a4aec3c112e210fa49fc5970b36003a465c08b011a0b8a407c1a9127d126e1d7849a856b12f415a46cb82d6058404743238f2e06bc19140798d9601e440787b29167101c2c7480f83422e22403c5210b451d0619181a116d50176012805c8c57171c0b683008c23171c2c844b18d4612041f54195838206f445940f1829603aa06bc5c7146101e606b881700f203c420e881108322034206880f0f2e0654581881280f312c407884f9102612ec03c87e9038a184431544b1919620042c784b10b2106560ca832281e301e43f480f1038a201c02687410c62077a3a0c74100f21fa40e288c109e51d0603c87e901e20714403864d101e01343a0833f0aa625740ef8631117a23f413880cf130b23c41fc495d80f21fa407881c50c9a203c026840708162034408895d0c66077a4aec0d7102e1544474464d81b20cec4ae83ed0aaa1544138864d09e9257635686a90ca219fc138855309e923b612a82571009232e03c87e9057a01e43f481f50b7623ec4d148b582b22296225849c903f071440f85ba90cf0f34203856f0c2d207e47682729013036419d8a608d7f1c844a184d28cfb077c48c82728bf7111c48840f7808e03da252caeb0b750d2e2dd852315d503c606b881701e20d2c40040f1894a1ecc078880700f21fa406b88170bf613e440985230c97071425d862b89e62304303c6e50a9117ee3bb80f1100e27e43bb80f1100e25fc258c56f0b8e29ac3088904894b1ddc078880701ae205c27f84a5102212c44fc856f101e18442ecc9c50b4107262b781c88963129440886070eed129607888070eee262403c87e90b8e200415e80d7102e210c27f89f90ab617ec2d182c5930a16ea078c77701e21ecc03c87e901ae205c16284b10bb2168c38784a511fa200415e85ba8bb30b1406b88170bb2163c2ad85fb8a2a14ac29187cf102606ac27345d981ae176440b44b181ae205c4218801094a184406b881709621682252c70f0e2e230434684a48963035c40b88431002110430388110b8e05c425b84b1075217ea303c0d70cfa205a2ecc4fb1609160e27d858e858b160c162893b0d2d160e208880f083620341e180d7102e108445f8810894b160c252858c8b0715bc407833b094a248c50f8812894b171c40883af0c22151a162c411084229aa078c77701ae205c07888110cfa0ebc30882c482cf056c48840f180f21fa406b881701e2171c0b3880081e303c440784110ade163223ec5a3119e1a12078c0f11002035c40b834b80f21fa40b3c843172503c65bc8167067601e43f481c507ca0f0c1a588110b8e05c423e844110ce12c43cb804312b202dc0a580f088fb0f0c19d84f7114a1b521a5c3c306760f94249834b0d522dba0b3c4211022106c40683c301ae205c0b388be86970cec03c87e9038a19fc27b41678786204419d80790fd21cfc40188090d2e1a7435188c10c0e0fb423e80db075e25741a5407980f22c242b8858d01ae205c2528167100e107420c84f9081a20444068813101e112c25d8a690d3a22c435f416782ce01e458483430a0a2bbc0d48b88894b035c40f881682cf01e458484ff100e07e440980d7102e148c252880d13f61b442f5831b0ae2059c2c644a580f215c425289170e822e1c05e8a2a894b15c446543db82d60584532864a83f315c40bfc4fb0b15059e06b881712720f74407844b0816204203cc3db1022171c4008079100e28e41ed881100f218ac403407980f21ecc2c184a480f305fc40680d7102e0f6c40885c71002210c0b387770ae21cfc4018809009a07e41588251162209ec38d81bb116a01e20bfcb37100e2b9c1ed8811082a0f5406b88170b8e2004421817f02ce1ddc2b888031012163c2ec87b3009a2c4438d88ff0b4a168c294844e8bb3035c40b84fb0bb2204a59bc3db102210542e388010ae228e42c74ae787b6204420a83db1022171c400817f0ae2163c51c880707930f24242833b15cd28fe02681de939313fc51f48ff8a32168a1edc9c902fe120406b88170b721c8439388ad0d860f6c40688ff100e0ebc24d859f123523fe2b888ff147f10642c749c981ae205c0bf89c50c22168a4e2c4810e1e24ee47e85b89217242c2d2481f8a56207a47fc0d7102e13e447f881292430bb448ac9c501fd240e012802b03d920c6013802f03d912962b88251094a09fa308c0d71276205a252c16702fe0f9412885710e821842251c3c107b112360dd84f682ff203c252880d02fe128c403417f82fe20042e3881101ae205c0be8813091a))) (q (q (ReplayFast.packedGroup 6 0x20842f587f309020af431587830dc7237c32f88bd0d462372315c0eb10c2108c307884e8bd703041288b0902d22194612816910ca03ac064842682d30e841d28a3110c217ac0b487830c56213c20e8127095918ae315814f16d117ae518886107420e9437184b3083a1054210884f10be1e0c315844104c6064456585eb14d118ae128864d0fe50e8e0e9836d011a020c1b7836518260e8c4a8816d0c5602ec17e8241182a26bc46543a397f21e0c60987f30aee074c046808b01062194075886111ca0d8c42f8815135e02f40648c1502ea090418040eb93c2213c5fc8c1307460db4045836f074a0d942b78adb10be254405d80eb080215ac131802b182a1a1c3ed880f128e21a24f0cbf90f06304c3f98c230832103442f886111cb120454188e513c1308e60987f30b22163427c856f10d22184503c1c5140d304e60989251612074c1b6836f06ca03cc6118950984b15c4206841910c2217c5b784f910d1308e128857101762bbc06386870306203c487840d0a0929d618d852314ea0f5a610c14f00392bce579854c983f0db41b78365175230266048950983b26c42da49e58ae6279260dc253011626c414d4c19818e1c7a60bc20903661c7a604c1a5036630225c6c247171930560d281b30d0d28465088aee98271e0c5fcc36d06de0d945fc4c1197e62542607c2a51145302e1b6836f06ca2544577880f181530361b6836f06ca203c1318951181700ac604c0bb0d0d301e4a189fa980b09ac42f4c038ae6236a600c57d10d52ffe13f80ad0d0d2ff612580d104e12fee3c18bf9818225425fbc0c10f052fd6236845900312fce2e2816d08ca12ca4fac5c108ca16ca4b5c9f50d9a1ba423c48cf854e1a84467896a826b04d407d4bf196f61f224a2c94513492fbe43e864d10ad245648a82f0979f06ec50645eb8bd618e2380c25f0e0129de2b88bce92b7230447e8a1f0b720ce453b44dd8cc61ba426e82f0913b22744ad4bed9112148c44649d386820d6a0d3c1a70a7a274a5f5c53f0a6e00625f4c7c50f76183c3e14be78a4613625f2c5b1072616ca5c6c2c704d92d2e23f85b8963b165c56385b50a722aca2f4c5810bd22b2a4fcca7912f91fb605d84bf101e1fec4fc80c70fda1f342938191128a2c7259cc2b10949251e18d894693f32e34131474b840e1d2a4eac44b07b9273612a8b3881ef055c07b42058b320b4c1028298921723342d0474b8b321d2a3f6c0bb034a1bb230fc59b02320a6a1bcc50f0c3d07fe22c85b280ef0af415c87e90b2e1ffc0ff82bd00ee12040ac849d0d7a22b43ca8a6901921fd20ffc44b13f101de15e82b90fd2165c3ff85990b362acc172856109262d2c4e681ff0ff60ca42e68ad70ffa297c44f82a70a2a01dc3e641ff857a0ae43f485990b362acc2cb87ff169627340ac83790e761fb415f81ff0ffa15f444f87090e0e14742f686c3093a12844258637812e04020ffc2bd05721fa42cb87ff0b32166c55989cd02b215642b1840d12160a9c3ca87cd018e02ec4ea86ed0e3207fc0d285a10a2a18da485c40d057a0ae43f485970ffe16642cd8ab3139a05642ac85630b4a242c387847b11820fdc19c8a1e939b110422589cd0fe92d2e15e87f6967b0af43fd48ef91de1a7a312c70b15a90576312815c965f02ec4a089e295ff06940d986f889eb12ec0e284f50dae1c8c2de4acf8ace1392314c3070c5129be0d78a6e928f06644a34689860e1a2208dc0110235271622589c50b4920ee1478b4a873f2d0441d4381873e0e02314c39f0c5129be2b98afe8b0b0e6c2c24195806e0652069c03501a525361cf8a6e90970e7c5674713929a1c4a344c39f0d111c361538b3c814f074c053409f8026027a0fcc1f910950c8e15283228157092c055400b80161c32100c5350401046e2cd811a8e170a8c597407f80fe1c2a4d1c573134504b6064812c96af03045ab4ad78ade2b5a557c7db155d2a2e4058a8a953321ac54c493f8b3224fa476c25311d9072e02081ca8a8b01042a2434180820d0219fc041067d205603c881497c315642af8a7d112a0a62100c1a704010f1e1e385e117c12f8e0c581cc97c319dc19e84f093ff03fc4ff81d68aaf28a4328855697bf016449e4bdd8de61b225edcbd30d912f662ad84f912bd2f5e29b85b097ab05144d8464d838a19325b5c5370b6d1ee6169829f030a082208dc11b04c2005400583750f722dac14f4bd386762c4e35188c116260fb25e8c55b09cd2f3e168825904f52f362b980b286a710041a983fa8d13120423f8688979714cc2d8490f9772243a218c43107ad2f261588aa2978f11b42db4a2b84f615ac1fb49038b860932459c2fb05fa08e4365484b89f6248c0bf81af0ab607c427484e707c2212a0f8c00d004a240c0e8c1f1045a07421d8c56f1165027e00a8a2a80bb027c02e415b8762056c25046d189760c6c40486d109ad017602e81ec978b1ea40638b949787032c36f4bc18e9e1e7c05d80c714561aba5dfc9410176031c3434bbd86360ebc21889e68da31aac36846558676036432a84f0977706840d683108fb306443ec4bb9807a00fc13f4bb790ea2ed606487a881db02b413e40b3816603b25d9c5230696152415886e504f623040dd899a9763148c2258baf8a92241e48385a0975b0afc2dd4bab92822e1a495c41d12552ea64d788429743) (ReplayFast.packedGroup 6 0xa023adc035007229843ad4a778f4a190c3cb4a658b9e16ca531c0c10f55289605c80c30de928762cb85b0817f27143d640b7816e02fc3704133834206b437a40a9826602a24f0c0bd01961df24bcc02d09d122ae11280191155255e0b78163011d25562db89038a7e2a52459c4670f5522ae42786f685770aec17547bf844a213c00c86d882ef1e443df87ae810302040bb486b89fe0cfa233c45908da2a62198c467066121a6112884f00321b82198c84f044a006400d432f86620cbc432c377109e0064186485f80321aba419c03d00820ff2410c03d007e09e21edc3db0d0d1fce43984650f451f6e42d89330fad1efe22c853703b51ee606781bb07ef0ac413c40f181e20fda041c08317e91e860418a628eab020c5f54751810622ca38fc08312050936041824c87b7020c1ed45f5810617d2365c0830d9517fe04185fe8d0f020c58f42e981060ba2334c0831449006604180188c5f020c532410981060422316c08311550b6e04182da8bd7020c4aa408f8106023a2e5c02d07c5127e1f189790a3d0bde17b827c888b164c2ca8a9887d32a8423084531532164c5eb43a58b2e16d21bec49d06fa127a1d1c46b08ae119c4a843a184b209fa1ccc25112ed0dbe40486ad0d52194433f8a290aa613c21b6ca8513f50d962e08a3085c32bcc17842958abe25da121c5c30b61087e2e0858c833b025c2a641679136150a091c0cf04f1020e3d08bbf0105048628c839e81d706ec5c64007800e18b40ce408381061efa046c33b07d1022e20883f8810703ac3ed808d0246208410f8121010617ac1b6808b06de0d940b382a312a22a2c12182e1052d059e0918167104103ae09188210bd603ac435857b0dfe23341494123824219a40914225818e2542091c9af0bd603ac435857b0dfe23340e9836d06de0d944a8822510d2148c2d084410192217c540812310c90896090836506da0dbc4a880c7101e1a1a10fc1210cd22bba0b3c2e50bd603ac435859d10661d441cc83a1074a172c2bd88a30e121bfc2948519115e233417582f30c5e1694160814f088212cc432844502cd048e0b680c1000104861b6836f06ca213a041c36d011628742f5821f01060a5409081170cd2048c1d185150a5608943ed466981d621ac2f5857b0e0a1a3460a87db02d314ac2a4412186ca0db41b7895081070db41b7836512a205a4129829903a61d54046808b010629f406381210e3e090417c416984a60a641b6836f06ca254453e882102d21bfc46685eb06da022c08e82430fb60a4e29582a70b45090e3aa808b0106306210fc0eb10d6074c046808305620a4c3dc8821048619a42f5836d06de0d9435087db12a2045c60a8123043d1ee6075886b05620b443f985eb0af61bf445e89bf0aa61bfc4a189af015e00ac60a86870fb606a431188688bd703ac43585810dfa23f42f585ba8caf1ee414d45eb8bd6195c0e287f28bd7195c3f982cd059e03ac43585eb10ca1604382868d0dfa23f446088330ea216e4279847f098216142a648df8b021bf4437c8bd1017091c16389be8f0707144cd45eb8bd62084437836d06de0e841d283651821195e1b6836f06ca2fec1b6836f06ca254443785eb10422bbc015819101d621ac3c1880b0b021bf447e8b0f0dfe250c45687090bda20cc3a8839907420e945f980c90176219442f868716762b340d485f91396195c43447838bd620843c1886e919709ec5e68278842714541094861890226723c1c2d10b2e096414c829b0eaa0234045808306de2bbc0c280af182d17ae43780eb10d60db41b783650f060ac415c8a8b0b2e1604382868d183617aa3ecc44114d11e0e0758b6710d518ae2c087050d1a13722f5c59709bb2c642da43a381d62dec4354169980203ae1d1882101d605a443787db031f0a9c2f5416982d2074c046818f09ba0944577880f036e1f6226ec3a3104215dc046808b0fe60b8415e8ab9102a165c60d81cf8b6a1454252418f81d61f6c1d1816903a621a4293818f11861fca0c7c36f06ca150c046808b04a22bbc01581b9030a060c13d82df0b2e307414f40eb86da0dbc1b2862b01d6063c43785c110ca0e8c4108577011a022c3f982e1057a071455c88150b2e255c0e7886913361b5c39184dc839f26c459a418f874620842bb81d3011a1e0c3f98861039e2e4c0da875506da022c041836f06ca0a8c4a888150176094c06386870e3e063a430c3a310421e0c3f98869183e148c23e478386da0dbc1b2862b98122bba1d1c78307461fcc07585c310de05a40e98251011a2bbc015862b101e1f660e68bfe8f070e8c3f980eb0b8621bc2bb81d315de00ac3c187db18160a940dc8815030629da3c1c3a30fe62bbc12880eb0b8621bc2e3886515da305443480bd0a4630121d1c78301d6170c4378577038a1f643ed852b054a152440a86e504a623041d147d986da0dbc1b287d91812098a427c0bb12a11e0e3c187d984a62ae4405478381d6170c43785eb0fb62bb4131862b8fb221a22f5c52b116d05a6075855f0ae215bc3f98861038a05a441085c710ca1d64392867f0747266c606886882d315c43f985590abe15dc3aa808d0116020c17282e115722054131879d053200ac057871f112903ae1b6836f06ca25442f5892502d221940758861074620843f98481057a1b8c5fb45eb82d2219407588610746)) (q (ReplayFast.packedGroup 6 0x196c2ea8091008e03dc16d81d7019e15645254aab85721e3c555878c96e327bc3b74b298102001453ecc1714f92b363808a9294fb1e3c3c68a7d15571d7c3b78777054e27be3b989498e022d5a32cc2b1057a0ae43fc841b80f209442cb8b9108360a62002c0050f4e196441dc94116e1196600281130cb21f1434ac1f50ff119c623686948cb32bbc5bb81a91826220a31bc94116ed182e3808b76800b001441d8c1705620af415c860b00f1106e057841a8c17094c2cb8299172202bc20d84bf030a098a267caab05d9110e5c487b0883715c457782df005606143be42138f3602ec0638302812707cc4a08a2d0126098a0f9c7910f5e1c0405d8b2881ff25045778609012700ac5b24073930e133a002cc1905720af4158883b02b22d3407f8637000a106a031c0730f2d00162be87090c8a17b4220820d05720ac40ac8969000a2b34080809303e601cc4b1400582b225a42be87070d862a6c37f8943115a1c2432285ed08861124220820d057e0b0415c82bd056227bc338860b0202274403181f312c60014039c7410f65001607d8101153601cc4ed80450009018e00f806283e7165c12982990b6a07cc10946379076306415c82bd056218dc20dc7fd102a09442cb87ab0b9e106a31bc159169a15f438487070bda1b0c2508637183503fe60c82b901fe11042e785b30b2e252207fc83b02b22d3460c82b9057a0ac42ce80ff0ffa20543f28a710b2e22cc532460984a2226a07fc1590afa1c1c361849d0902128437f88ad15821c242f682c105720af460d809701fe25a406f82ad0cb2182260dc1590afa1c1c361849d09022a6c37f88ad15821c242f682c1057a30564f7860b1829306641d8c1782b22ba260ac0df13e52d363b38b4d16a52d0e0568b431345304e293894498230ac415e87750ae20944606c8f904f6098c056818300561bda41dc08110762eac3b8483b810220ec3c58c0d010225142938aad955a1dca41dc08110763036577893983ea1dd241dc08103522e1a1bcc2b1057a0ae43ba877704b2165c5c885b10b662f9421c837911551a5629c85b48be717cc34a437d88da116455f43258b2e16ca04dc4470135001641d800501be120449c837d064907ae02181ea981701140804c0989fe260218fc31f07b9301622483ad09412fde236853f0b691c0e2e689168a3f2fdc3d244578fee183c3f8414b8e0615bc0e48adb1212160c0a5848f06d2115c28f8a729803112c2d282bd0589293e4a08a4e973b25045ce4bff817204ca5fdc0c10f2521ae153875e8e0721ac3814bf98a4e12925f1c79f03921e925b4c0c10dbd02065b48080853b02e436f40dd857a15ec37e8709053a18ec06e4a5b85322f8c14f45ef917a17bc52d8aa6844f1a84113881693331f9c15187ce8103270c040899897c7051408e4b8b830a1bb2040c08103eb0af40fa4adf834a1b7a0fac5bb03ea23ec4494a858a36161253cc1c509ee236419c8b8a94ef0f4408e4a4f8172030c376493d927a00bc1af49bf835206dc37a404f96b2013a040c081134f03043ca433188ae0cc2333c6670301227601a803704e522460d4889c82bb02640ae429d918222f40e285ef154e224414e422189be16c209bc25311ed037645e82bd038a26fc2f78aa70492092c09b80dd0c122d64110497d8fc60c6c3eb48f5836e06a4362489d836e1bb22fac2bd05721fa2289c57f06362272263c1fd17c502065b4808088cf15e453c85b8887b0cac27e835e883716cc2d8837908cd0e8647a857885bf00f401f8085010e20841d082de86ab089419940818102106a140ca4f09ed02fe26385128103269c2b880bf0b1a173406080c501021e620c4c82916de2092040c9a70ae202fc060898104a2062414084f901021e9453b87a28103260407285f511f20d54040810a8503269c05f818900f2030415c833f0bea1e944be87270d560a043d1418984a215c4542859715be00545778189030a10f25fbc60f0f3d29de5b787a88beb15c407285f493f31f7c30787d6887b15b414f83d3887a0f4a4d3c41b1386269c53189f9018229da4fcc0bf01ca15cc2fa80c10172030c18789670af61c244578797044e1e4a4d3ca63134e2b7c060857b0dfa1a8c4fc87a495bf09642b980e515fa2b7c1d0418b84b2062a5aac47f16a926ce4d9834c810304fc04082de97eb06840d686ea97e706840d686e097d702e406186fa817f2da405f4b9d8172030c3704b6981822b82579c7070d861bf447e8af30f592b864a08aa0817f02fc4e1c0c10f311c2e25d831b173a135a05fc0bf083703043d340bf95c2106c5e68b6917d6030405f85710aee09443858263102a041c4e18afc96d3108c2b8857701822da440a8beb0c861c9c3558281963e0a025f5c0c108221e925e6c0c10f452b8657089a78182269a4e1c183138529de2be8a7914ed2efe06087ac95c303043d5857d0dfa1a8c57089f98902267406780c104a2098c05c80c30dbe27e40c183f695c3030457085730f492b8606087a504a203945704b6984a2098c08389c303062a12579c9c508962bca57ec25907422bf413e4b3584b20a6413d823184622f8a579c5bd05ce12720c5c18b15e52c7e19d879e83170a0c0c5829895e70a0c14c823103992186440886110f12a8605c80c30dbd2a161288bb90b2e02e4061877c94fb0a8c3af42818902) (ReplayFast.packedGroup 6 0x13400b4281968224042fe40df807200cc01b828103bd020e04180df0d8f1f2c0fa87fe81bf020c06f87b1057a16ec39088cd0526189645c879081bf020c0fa818f0f9a037c3fd81b517522b5403c85f984a62bb206fc523173e25140c88ba88107020c06f87ca834b05540248a4881bf15c412887610126168c38788c111fa16ec158827b0376266c3e3809795da063c3d740838106001431280790bf221b43b580f30ae20f5404b812b111618f442d804d16220c7444087ad01be268c4078ba2812f09642b887e7012e2bbc01581a5019a02b457e45f984b215c45d98487831e2dfc108c8e70fc5020e00285f9010618f44644083842209442b8881b0182030c05c808304f60ac4363888b0256121c3f346c786961ea2041c08316161be2041c6c701062ea2363caef03062e7c36c45f9800a0d0c36382510bf2030406180b9101e1b7a2fcc78f10d617e445b46c784a215c4363842110371e3c5d9878a902309ec06781bb02651d863b0852b0eae1eba403c45304491f86531878c8f130cdc1ad4781817202420e8c1d110610a5621082950b0518de21080c307aa0d0431b84ff17bd0eae1d5894c8e3726ec2938c070dcd1b0646084bb15b21b0437946c78a0a163a35dc3a906b51ace2b884210b051aa64d780b901351a860c889f1012118de05c89410d5d182e06087a8860f0c1c18584f089b70f0c046448795de02e457f43c9826e26bc058802b062109fe00285c114621e1c2b8821f083a1dfc19d83c316121dc412887810ef61cac55185050dca182c13f84db019e121c0998a6103861aa433f83c88c1706ec09980cf11f208d440781cc8bf32bb4295877287930cec1e4854d0a9213c41bf83b309822442113c88d144a165c0c28298832f1ddc3c78597172200ac14c80af030a1bda099c33b14c22d1c27b412b8332304a092c1330f9102a63c881ad0dbd026e0d788f4812302440d581a1035a1ae2048c7af03660694362408383061b7a002c091000a18dc3e2408182aa17e2002c08105ca024400288850afa1c24457809b0d421acc44388110f4e165c5bb8a65010604943a5409b8122044a002c091000a06445778694800b0b940488081000a221c04d8079054602a40958226815302445bb80910fc20b940028887013601e41518081107a218c0d28aef0ff2091c16285a50b46113422381970cbe22f432980a905b9065e15182ea81370b940488081000a221c04d81938d420a9c095c12b0cc1026e048860b0fc1020636382e501220ae44088253057a1fe416082bf056202043c486bb110a15f438486ff115e17b445688cd0e361f8404d81970326165c532844116be2b0440d471b81220ae430588108d8f024415c881104a60af43fc82b10d8e1aec44246c781220b9400282b9102202043c4857d0e121bfc45788cd0c16026e44382c1057e26343f08a5f00c2201c226809a8d772bbc2b888f904f600ac056818300351a663e487ab12822a4a0eac1d502011a2e48f8180812302443458c16812302440c882e50102098c12a8b868d1702440c8830515de17d22f1c7cd0a3b1e5405d8701097d0e0e4d78814860b06444d7415b8f9603b659787ac812f24dc131409185ca0f540028091012e02043c78c1705620ae415e88170ffe094c2b8827b0f5a037e1298b2d04c5024e15380931085025e17283d5012215dc040886105620ae415e881504a6025c3ba85711819025e17283d5012215dc43082b9102a0b0415e82b1089600140ac80df116a128424080ed012e056c50083830d161f7c18287d681db22d4240844b02b22a6c16082bd01da0a9c2d2871b0e2a17b434d8b5315823052076c8b5090205642bb82b9102a0af4158844b01da0e0c3d787df03921a643eb438384a628b413187c30f6200ac0d2856f04fa039c36240ed916a12040ac85770572205412982bd05620b9407687df0f9a15bc13e827b019e06ec18287d7009a27fa182c56f081a2932076c577057220541298263005606d40d28bb105622cf436c857101d9037e129844b0d761b1c35e88fd0bda22b44668b41060a2b042d285a1054e098c0158b75139629a44f983dd121a037c1c1851d0bc5218617283d5182e21824a4ca2d12822d92486c7e30e022e52473c7011789233e47385bc90c302440408c1110c121ae435876e90c30014040878f0ede21843ba8c0110d70a9c4f7884290c309441318b57034a06a43b988cf0f15075e4a487e481230204002809114fa0ac415e82b903ae0834435886108961a2e15385a50e3622bc34548618eda22343ff88170afa094437e87090d4617b4486888110c212040678af304fa262c521802b17c12436128857315ee09f20ebc2b9121a05645a68a4b03ae1f94516881494970ae43f388170f5a1c044f1c0bb13c52436486877290d71e3c435878c92932b343d5490d8eee25243b74091810200145948aab012224343e5886b0f9124360ac8a4b08960a9c48685a4949705645a682bf05822124436888d0afa1c2438387050c761b0c3468b550a9230140f0851b008e2442048c2b901220b6e0f987b2812305645a682b90122075c156c7ab0fca2b3440a41d78896056415f82c10afa2a0437f8707115a1b0c1828b55094214642c2409182b22d3415f82c105720af4436876d111a1f9c3d687ff102e15f412887090bda18ec4b482b1055a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f243d882bd16cd054604181f50ffa063c2bd87cd0dfa23f4033851d0fd1025e0a88251012d054604180050926037c0c7828102a215ec37e87090e0a23f4457868d0b762eb42a682c102ba0a8417941518eae1f9206ec0dd02a2020c00284930f961dac424886d111a222c2bd86fd0e121bfc38288c111fa18ec45683cb0d1a266c2a68549037e0dfc5b385b905821d842688147078a10b41eb4151831e054415182110106148c0ea8bf08423084440941d58a460d2c2a4894505ce1b9437888c10bda07544cd415181062e7c44488a3151e297c4b485190a520afc160844702aa0a1a06ec1510d8e020c06e85230696152415e86e90bce1ff206ec8890f8e1d8c42080dd0ff505460418503000a0544446888b0f1e15ec12886fd0dfe1c1446088ad0d1a266c2a681bb07520aec440857313810aee50f83390786288442d841f11a20d620a8c15105430944153886b018202e413180c3052b2b7c3c94151810605440608b9f0f5105463c689ad0f15020e04182a1000a05440bcc5c10d2e07e20a8c083054213ec002836f000a020c15082c902a20a542e4855701060a840d784fb000a182c15d885b14ae156c27483150b7605e439042bb81b20f0c5d485bb0e521c8439388af0ca2233435582ed057622745c185a511fe2a0c1f68155088e18a2305c7ff0fe22ea4305455782a20af43f881af1486295a14ac1510aae0af427d81af052a1e3c3bf886b0c17295c2dd8bd10e4214541c24557852a1dd20a8c4fb0ae205444c086b308162f02228c4510f3d0b2604182a1000a0b242b7840b0b0514d6273884d0a7a14d411242c9859203cc1a182a10106155c2e4860b00ba06ec316405d89f606bc02e462d86761c42305c2bd0bea1ffc516818f0f99172644087f7035e0af45d482ee8aaf020c1cc82a08593020c15084fb000a0b241b7c56f0816163a164c0830542001416482950f1e1dd44358b9285df2a8c32f86848593020c15080050ae21acc3c3825105920cec57c8710859315c415882b900f20964408827c85430b2400282a10b82020c518869710fa215c19d860b0f160bbc3fd8b3d06dd0bbe2b88b090c120bbc3f18ae300f10bbe12889af03ca2b0a164c2a105de00142e08a310106001416485c90c5a0f0c25d86970fe20af42ab85bb048a1c9444d868d13761f5a316c69710a517261648083000a17245c480d910121b4435681910ca226bc16e80788b93170438d87df1136259c431856504ae16c42d986e10a6e201a164c0050b82020c2b881510b160b24304862d17f21f5a164c0830b9215c4164462d84a215c415882b904f601e40f289ae8b9318242e442ef800a0a842e08a31000a020c15086970c5a18dc002808305de1a4415e885e8d2f13fc49546378c6e1dfa348ca4f0ee918b65ce87868b931c6c3ef42ef8b820544430877f0c121c6c3b942c9878627a434b833b0d4629643604151883a3022040c15101010a8604182a100f20b24445884315a90b26041807900ce1c8446680ed0a4627aa150ca2d05421eb40c7879285432cbc0c780c7129106f6305878a833f024c5cf4083833e06f4041800507aa170417787710b9201e415c82a115ae18f43e187b100ce091c16442a18b821724150435586aa2b522e4c5970f7a16c45f284530a66076a177c5c10c9e1aa4150c3550c59067e0de8005010617043488079033e0a843c887af08ca27d44318b6b0b91067e00280830b8206f43488079116a0f540cf82190f6203cc2ce879105de1194610419f8b821a4403c82b901e61f1c2ce83d5083a1eec18d879108ca00742db814f0a2a0bb40cf866290bf16ec47d8a208d23165c442885f0b6216cc5f284530d2122d60de800501061dc43e388b500f206f400280830b8221843d8824714621f0c1e18b32916b1704442879090bf165c50e88630a6e16cc22981da843315c410f41bd810600142e081bd0c9e020c00281bd043217043168379083a27d42ac821e843317042cb88850b6616c45f2845304a61a4429b884f14b608644d746918a86143c129829f015e296a0dec005010606f4219c3d50d220d562e08355086601e44b182a108ca27d456385b70b2a1d5629c8aae8d231704219862d95aa01e21aac53b036a218c499862d09d6164c2ca83548867165c44288b48517213c112885e84ff179431941bd800a020c2e0828b037a240403c82a10f3e1f5c23289f510c60ba42db8b6b0b2a1d5442786ae837b215c3a6882f04fe001404185c1092623d43f882bd0d0a197c33188bd0ca623f431a82b3120201e41238691171a0b742de8a29051a06f4068843316a12406442879e91eb001404185c10a0a2c221bcc96310c6239c2d983790b61239e2c9859512a1218e230853f0b6d0a2e13f804d000a020c2e08505051607d44318b090ff5218e18d8b090fee288419d89b286f314dc431427f800a020c13f8379127217044ec855913ea22d62d885b317ca14cc431c45312a10de6002808310c60de2442c4650649218e282897486f300142e0837910c61ddc54782a10ede1dcc232895513e9218e2cb89f50edd09fe00280830b8221841bc827e90c315c44ec40d38c76273c45785ed0c7601840bd80d301f920f632880cf154d114605d8450898f02cc12c827b166a0a5c2cc84c7147920c64f187ac9037269c3ba476183b207840e18017808e) (q (ReplayFast.packedGroup 6 0xc4c27442ef90aa21ec32687f8834b1304278418f8382064c0a8841509f626040d78ba901922d2428a847d0f2905460a881c1032606940c782a7028607d40f942ed81921e4a0d3c64d0fbd063e0c78b930f61063e0c781f5151e1f3415880cb017a1bb453d81a70b32166c55941a5834a064a159c1af135d07060c981c102a3054440a41c183820aca175c0830f810b9e04187f517260a9c0eac1d50fb90ace0028a8f054e17e43ee41c1857a069404187f4834b133424340818cbe0bb2039c04d0cfa07041758921034a197c3318081117a18d41598072858302f406586f883270b040c982c981921eb2160c2c1176a064a160c19305820b2216dc5cb16d90b260a182bd06950b065cf8193054e2bbc14ac0c9017a032c14a42bf817a2f0a15ac0c90f210a0e2b88a4c839f03243d3419f81921e920c9c193004a067c0e7421f84c609540964219854e14bc4da41cf8106214443c88750f82086443983af0a462a24565419f839e064e041887910ea148c0cf87f5057a064c3ee81ab175211f20cfc08310f2074c128819e839f00940e78083043321e443a87c10332148c3ee8b9b0fea26f440681d58f461c0409641cf8926020c42e883710a221e443a87c10a462b2c318863311fa250c4668b2317ce2de42d083190fba113c3d1842d023e16f415e87f4805f00bc1864197865e0f8a09bc8c10dae1b9439185490a9a16e428c85290766253206ec5c108ba1a5c10f855d0ab2127a04bc527033219843318665128618d434684d903c20d242a74025804a031404b40d397260d2c3fd409781ba2f340124061882a0862012c0dd132500160698005004a01845b34093967e200a030c2b90e821e5a012c00501a6009459387b2800b024c06980970afa1c143468005004a03cc1ea8b670b2e094c2bb82b1057a065c03080e703aa1e52073c9950ae6098c4a0882101ce00ac3be40618b2e094c14c8b91016601840c587950aea119430f8137163a0636288818d0995062e2cb825305322e440c582631282208401580af06e5065e2cb85770f2211942da851517e1062e3048a3d04f1034e01280830d31019e17282b10572106a012c093004a019c2be86fd11fa16ec05ac2b1057a17d45c882530b2e26bc14c802b015e2e2a033c025010607d43fe4025804a2d9c01280050106025c049859d01e60f5405a881500ce1ca445787ab05e211940a780a6816b024c2cb8083004a00143d58465039d018605a83d2804b0ae401288150e7e0182012c2b1000a020c12881d3004a062c06940e9844a00643be40258126074c1588025010603a40c5c57d0e1218ec0cb806081d3165c0e985730316039c0748b91111204ac3f28a7b14e2132c37a8137018e29da012c2b104a20014041802501a615f437e86a30eb6018604b857d0e0a1a342fe80050926024c2ce806081a7024c3d5859708ca187c3388ac71531009606981d30682020c2818093056200142498083012e167406f80250afa1c1434685fd00c100962cb8b911112216409587e514f60fa405786f5005a00941ae84ab06bd034e15881d3012609442cb82990462025c0798b9101660a0c2ad808307aa0d0c28382b512f60aec0c885e90ece034a15dc9791099034e04b804d073a0afc422887f0fca0c7406985ed05ce276a15ac097009a0e7400284930106024c2ce80df00c221fc4448a2106760c6c4d942ad95c21e4204bc09701062d9c3f042a187860f1a00bc39b002d0a4e1728658802f00cc00b428783a61a82121c8210bfd052e203814a83e30c2c15a41b1836207c2000c1d3000105de1c98176834f13240d3422788ba0cc20bdc597048503b612889cc812f0af440d809705722e3a04bc227012e024c15882b902f603b2113c2b9171e025c04980050af61c1434682b102ba165c3b781d588ca13720aec0c102b9065e019803703be1cca0c2c5490a9a0dfc1db417b83a61aa44d780c3128205ec05c86d90322149c50b40ed84b203b20aec2590b2e2e4414c80b9104226bc061818506e2047404480e30fde2252076c59d032e26ba04bc2bd0572024c041878d102a1ff412c82b10b3a089c1314093812e03b40498b670126064c04b80830fca06ac0ae881505462bbc17787fc82bb024c0c9808303ad05562dd84bb0d7d024e04b82b903aa15f437f88cd0526225c04b815d03aa055412981d3012505562be86ff119a2e0c14982c1057e297c2238a2d0afa1bfc46688ff134205544b441d58572020c40a825303ae0a9c5cf89771111057604b808302ba1f840ea82870f6e0a8c5c2428783260304516879283ab020c0ae87e103aa1ddc15187b683ab1dbc04187e10af61bfc466829313dd057604b82b9057a05742be86ff119a0a4c40d8b8f03a62dc40bdc78115dd057615e80830f1a1ff4080cbff15dd0376041878d0106298a04bc083000a124c06e809702ba1f2c3b5886d111a01862bd87050d1a15242a6837f0dfe22b438485ed115e1bf447e8b670b722eb4160801700c20b9c080406180c20e020aec08302ba1f245b3818f05720b6a0aec4cd0106001424980df031e0a040a882ad0af62d9c37e87090dfe1c1415f82c1118222bc2f6863b115a23343468307170615342a480170ec214640bd815d05ce167c6058ac10989057603085fb0b4905461518ad4812f025c5df878e812f0374041809702a2) (ReplayFast.packedGroup 6 0x170c2d941318a56153a097c2cd1545043e152810e82430ed409040d581aa1c242f686fd0d4622f407d812f0262223a15dc2630ad20aea15ac2b5156908c62b7840d0b19085e2a883d88413094c4d782d5136201cc32b40b3842e08ac104408384a2020c2cb8b91053202cc11888ca85b30c0417e82d90f4109ae291826a83ef07dc28641e98876286a0b7c30105f605bc2f5405f83d2017a077c0ad01dd0cc608180ad138d0c9e1bb8019044a213c186831107c50c7e0e184f684ff013413f89b6863b1a0c4f4431989020f0c54188e90d490bc636785a085df26440028784839b09442b881cd15850bae4e1877885cf081c14c42e18ae215bc3f5882501b20a4a15ec36906ea150a15cc40714e50ad64a989e8854f2a5c2d842a3918223f44cd8a1f0b7616e40dd8339056211ec5154293918222f40e288d883a301843f285c30fa1009e01381d081d703ac41687d1054a200213dc183121d061e0c1818704f5097606c87a484b3097453f418b81921f72073c0c716c902ce12c829b01ce02cc0c54283838e001a10cc6790699080e2008353067d073e224831e839b073c0e641f581760244131419f8926173a0c9c4ff15610636304879081d30ddc42780e882f306640ec41358f5a118c443412f825e04d20aec83b0f89052e516894102872d9408fc0c70f2504762ca884e80e7166403940eb93320a9c4c740d3909e033205ac14f13b5027e05c894101821e5c05489ae812f004400486f6810720840608b9102ba02e44a080c30e8e062c071811c80ef2f343c2406784a22792030c193004b01840338419004a074c4a080bd01922bec2af80a904c5019e041829f004b025c15a802500ce01dc34a80b5182d01de04b80610832063c03b8097013e15bc1e680d300ce00940648c170f4d034e15882b9102a165c12c88f7031a0a6204fc067004a03cc16f80d30f8a1f0c04f87b081a7025c064802501e60b7c0338077140a03ac06981f50c361fda075c29315d1016e20c805a81a70af43ca40b5816a01da04bc21900c2025c175802501e62bbc2e8802b01a603340418875023e04ac3ee40d3802a2d0a033c07700c210742e080d305d6249403340d3883a117459285630b261654040c5cb07c60c9c432407781d6034c030814b081a0b94141814302f2020415182a7102a07cc030802501e6219c19c83cd081a15bc06487a90f2a01dc27a8add08f61b7441e83fa82f3173456b408180c2052c172840d01a60a0c0a183cd0ade05e4040879082f303240a14081804a28143ca82bd010101de030802505620af42fa87f904a605e403b8a7b0ada0a6410184ca8287067c01280610296103406982e50506020c43987f502b20af426740d380c2052c06982a3102a094c17085d101921ea43c882e703ea050a173c56f17650b86069819f800a0a8c40a82a70fba1e8c08f82e681a701840a585d1033e034a040c5ef0101067e0a5819f019215bc05e8a8f04a20ac415c88f904f6205411889b8833f020c0308b93173e1fd431e8874813f120404f414b804a03cc03082df012e10641a0819f0296016e27c832b06be0d6405080cb00b5067e363802505460a9c40a8143033e0af406c881f03e5052e36380d38296034a16fc57115de0944164cac3039e2c1a04bc0970433020c3fa81f50f81025e01280f30ae22bbc1288ac30306025a0e7c57104a22b0c0448235154a23e2033c08300cd063e27c898082f308643c9414b857a2cf45cf87fe813f0af430988cf11b9018604f8061039d027e0c780618592018404f81790296027c03082c902f2032428f87a682f305e420a80dc85930184041829f8f46065e06380bb12821bea04bc083174901ce287829e80cf07d43fa4061832e0094033806100e6032418c879e80e701cc002887302b20ebc170406180c20d9404f4073800a2142030c067013e00940398097102a01840cbc083056a1f020c0c5630b2616540cb406180c2060446380610632060617882c880c30d5403080c905e607d43f84097812e020c3e08597164a2fa204bc59701e60b9412980970302214c164885509020b7c37187f08303025c07982e505e20b7c177831d08ad025e2e08b25086616cc5f285b108a614cc398407380ce027c0128181102a025c463807306621f0c3e284810c860564345433180e6025c18cc0c9009a28144234073812e03240c080730f210bce3d2864d0f2901ce030804d0b820e743d287a90e5e1e6c1bc879501b201ca04bc2c9012e0bc6041831910e10b260418850812f170424981810b3a03cc04187c110ea1e8c3f989f5014e16dc2c98595029e1cc4178853f012e1f720c0c59705922c9417280f304a60b7c179818110a6215424086e28303165c1648b2505ca03cc12982df05e606043e2887b009a036448a80c9140906060ac8af50f86120430988dd0d4e060218ec1f517d10bce3f887f705e61fe216fc57115de0b7c561818313c10b26041887110a20b2418cc87305e7056424086668593165c4fa87a280cf027c03380b4839f001443b41c18a621484347409f813e064e0028877031f03243d5415184b2131c13e409f813e03ae04182c910f1027e0c9802505ca07040c7815105662054421809f0e060ae407981cf0d3e23bc32f8481117a1fdc075805c813f03cc17285710e060b7c04f84fb130206bc1f080cb017a))) (q (q (ReplayFast.packedGroup 6 0x10342b585630df61d3c1d781950b86161c3b681ef03da0bd411d80b302fa153439c82990eca1b9c29583230709065600980090022057c00d83af01161cd4001876902fe1d941b686df0a462f1c3b6415f80061da40af806101ae1d120afc08b0e6a000c009800900221d740af819503830184375419580061da420a845b06d202142e3858d0922291c1c384ac82bf000c3b480130012004437d8121083a108404b80050e8a171c0acc0050e8a0f1c06c874f00061da401f803b03f224d43b287390a4e055e5ed89fa8243004c00880090df6000c3b4839b0e8a2e84308874f09f628cc3b2408b80260044004808b07390446002840e81170da409083c700061da404280410076004c004803d002207140ab872d12b2022c00d848f0e9e13e4211876507f204444cd415780061da41e38087010a01f40208013001200f4008812f0eca13e43a7864d009a1d742b78157080e102c37d801b091e0ebc2008ab90ace0f0452e817b0eda112c218831509d6064401086350dd204c45ba415780061da41e3864d0eba15bc0428041007a035c084415394ba05ec3b6412186d2000c3b483c7010a0104009803d02421d3c04580970c9a04bc3ae87650ade054c2c485c70211054e0018769078e19343ae856f009a02140208013001200f4008840b0036123c1d784010ace2b3c273831503220d4455e80208117000c3b48085008200ec0098009007a00444ac801b091e183c045875c824304843b2812f878e07144cd86d512861b7432880030ed2021c042807d00122e3452e817b0eda2c140c888ed04c504861e38041038a000c3b4803b00260024008832909ca0d741af84b907721034279801b02232e5c3ae410d8026002436f40f588b211b41bb4045888e2d82001c07d010e02141b283d507021d142be86fd11fa000c18b83c68007000c004801100261b7c022875d010e021403e8041007a29741bc876d01ea0fe4204874f08ce15f437f88ad169e0f1c382868d119a1bf447e800309261d243a980310b762e0c09c82cd0c3a1ad435b866f0baa14641d9854681eb15f437e88fd11e102ae00286ea80f7004c004801100a31b7c0098b56808b15f437e80090022004c36f83c70182025c06c86a307860fb41e380d91546230445e88d904ce13bc379401f915a1f62001c0090022004c36f80c10afa1bf447e85b9010a01f40438013001200441e280130012004400d83c70006092c1248555012e0fa42bb83d5085600143a283c70afa1c2437f87050d1a250c45685ed0dfa1d243a9801f07b21cd424b8c0b025e28ea001c0130012004400d857d06aa1bec00187070d8601143b6844b114a128422583c70afa1bf447e87490062227c23f837f02410116009800900220f1c2be86fd11fa011418b8804808b004c0048011003615f41aa86fb0aee0fa4215800307f61c1434686fd11fa014402284950b71011600980090022006c2be83550df615dc1f4842b00060fec38386c3093a12841da857d0dfe22b456080050e8a1c1434689430dfa230424183430ea600c402240518afa1bfc002874506861c1434687070d86250c45686fd11821d4c0188515074a110424e84a11582120c1da8045803e0f6439a855111a9008602689b68007004c1f48009002215dc36f8003019210aa001c013012e000c07a83c701a20024008801b02b21d141fd875d0afa1c1434686ff128622b4384863b07d2101437d801f0e6a093c1e3401f807600fc49a873913961d4c018801f03da06440d787650a4e27b426a854f06f60c840f8401f89fa26ec3b24003878e15f437e88bd07d215dc137827100060d5421540038ea6004c00480110036025c0ab803102a608a42ea865b056205643a283fb0eba0f1c2be87090c8a17b437e88bd07d2021c042807d0686101437d81110eda057c52e82ab1722043405580fd0ea600c403d863f0bee17c41e38749000601140ca4003807e00ec39a8051126a000c010801f03f61ce20afc2dd078d04460ab875302a605643a283c70afa1bfc46688ad0e1217b401f803b0e92004c004801108962b040888353054a1ae449a873502be0652088c57d0dfe22b42258ac102a61d4c0ab80310452175432d86210c02056437e87490222227c3af843503820aa21fdc01307d20024008857707ca2e9c21443e987d2004c1f1857d0dfe22b437e88fd001200440428041007a0fec3ae83f908f6106c36f812d133e123c1ec8437083d106e1e382650082004c004803d0022242430b84a30df50fee0098009002229a420743e980260f8c04b857d0012004400d83fb07d21d721fdc041007a0fe423d86fd11fa0f1c043808500fa0fec419899f1226297420d85be883f021403e8087078e244c52e855912ba106e158879c87d31c242f686fd0d460f1c009800900220fa4207c12d0dbd0fee0428041007a157408443e9950603644fb43e3802600440048b68878f1cf41e385710ed200f401f827907c30ac45b343d397ee16cc5eb845906ed0f1e39e800901da2ee21e2cba7124d0e76375839b8026002400886df0026001409643818026002400880050df50de62e2888486df021c042807d0026002400886eb000a0d9649383558192004c00480110dbd08fe0b782fd047e17aa1a6c05901ca0d344a7895686a7112c2d2434d881e22821a4c30105fa08f42f542d58b2e) (ReplayFast.packedGroup 6 0x3e2155c45f01f10aa623280f88537105c07c429988ba03e2133c42101f1093e2e380f8849b102c07c424b882a03e20b6c16d01f109262e080f88483171407c423f882603e2116c41d01f102ae0a981610156022c16982fa827b04f409d8964844f234c0ef80470bbd083e25d8bdd134907ee211893083e3132404241138a56129207cc11303e1026604c80f883e3220c4078b7683db149c5bd41c1925e15fa0ccc2270101065601d829a82df083c2a4401391820cec246801282bb0ca427c84e482271e9c0ae812b0225028e17e822d027a028c018416382a604bc0b1808a8007000c16c415f800608fa0acc0030699054e00183488263000c1ed402f800600ba097c00302dd048600182da821b000c1e441098006255a07ac0030f4103c6001875081bb000c38f40d780062eea05ac003049902ae00186ca811f000c343408b800619a2043c00306190216001831280fb000c1b8407b80060dca02ec0030621014600183668083000c3ea403f800618ba01ec003135500ee00185ea8063000c047401b8896169a009cbd3019e0fdc551401181e20ff2004c55105e1000e018805100f6004c008800907c60e6c375808b0036000c27f86af075e13ec36c83c704ca021c042807d0082161c30786e110ce249c1b685150a46149c37c86b9143a0b8c52a403180260024008805100f6000c27f86af0116006c0428041007a183c07a86e08007004c00480110116006c03d8085008200f400180310d5e183c084403180060174045807d077e01ec020803b08460d82001c01300120044045801b00a20dbc01f803b00f607b402e807d077e000c1e38087010a010437b80310ade1b8430786af06c20d741b18419066e138c40a892702f60c6437c40318026004400486f706de014401f803b00f607bc11d86b90116006c1e3805d010e021403e87490ea600c450786f90a5602d435783af0c1e11e405586e1094a246c37386ef06ee0ec416782cd08fe23343618509124e2e0c2178910816b004c008800900a201ec1b78a0f0df21bdc045801b078e021c042807d03e227243708319124d02ae00980090022022c00d8041007a0ebc30786e112360f4451a405186aa002400980110d8a0174043808500fa249c02880b50d5e0ccc06b80130022002405540d7811601ec04280410026002401e801101ae1bdc06e81098dc2104407ac56f0211037600980090022022c0fd40d780260024008807b0b861be4045801b08960f1c1d78085008200f416183190db21b842b785d7021211ec2c38401159e14544838478816b01f40438085124e004c00480110116006c03d83c707021bac2e186f9016a103421186e106321bda05ac05d011601f41df807b008200ec004871309f21e22028c0130022002402880090026004436280d70dc201ec06e8ad70d5e01341e381c500fa021c0428927000a1bac07a824103be18e430c80b5060103d600980090022022c00d807b15ae1abc1d7805d066615bc03e8087010a249c020803d036a2bb42b485650ad613ac49984010a2a1be423d844b07dd03760098011001201f40438085124e017436c833701ba1abc00480110026022c00d86df063601341d782c306a21be433d85e50322066413186b90aca0f4a06ec07b081a037206bc0130012004406b86af078e01f40438085124e022c00d807b021a13e42c5855906321b7c37c85b10b6614cc07a410d8026002400886c50db2004400480130116006c50383c681bb022c02e807d008200ec1df835a81af004c008800901b9022e03d801300120044045840b083a108437086af0dee035c06ec1530d89035e03d80130022002404584210dee01f40438085082a249c00286eb0b8e107420581590dc1022e0018013001200440e0808b00f60174009800900222e842e3861101ae1abc27d86e10db20cd409080dd16b61be45238a210a461104528408b80260044004807b007a00ec1b789590dee1b141e3808b0d5e193406b86e0812f14142c8408b86de002400980110d8a025c04586d8812f01ec1b785c70c9d022e1e381c5000604bc3c185150dba1b543288943171a205412982630322269203dc0030ed1017603d805d00061da400980090022022c21084150816025c37d875d000a1d142e3810d02b21cd2086c01300ba000c3b48421012e102c3ae807b02a61d3a045c00300260024008808b0381035e00180d70ed1022e008805d01160e2c1c980030ed2171c25b816d021901ee02e808b07160e3c0018769008200ec20e835a80bb022c1c5838f00061da41e380410076004c0048011003601743a7835b06ba103427f84f90eba1cd4503876480bb004c00480110036000c3b4807d010e021402e892701160e4c1c782b90c1e1d7202ec08b00260024008801b00ba1d941d7851506d9017600980090022006c1d7807b068603cc04580030ed20f1c01f85390a7a1db439c805d0e6a04c437881c50c7628fa0a9c64d078d022e0018013001200440e08013001200440af801b01161cd40018769078e021c042807d008200ec0ca875d04921d3c27f87130832108c37d809706320d8c0a9424982be06543ae8013001200440fdc60f003507c6001876900fa010401d800909fe1034389419580061da42b7808b0e6a004c004801102be006c1b58369010a010401f803b007a123c084840115b6)) (q (ReplayFast.packedGroup 6 0x2dc0708bf315dd00fe05b8071020600fa038c105016d00fe05b80e301ea01c401f82f880e3031406080b701c603d4577802b01c20d0c0d581a100a20c8c03880a483c701ec03e805106a60c9a062c0b701c603d4062827504ee07bc577802b016e03841a181e30537093c2c641e38dea068c28040c581c60d6a05bc94f0212015408580b710fe031414d887715de28cc0d78888818b02dc1a180c4816f02dc133405595de078c02a803f04f102de2b8825b0686147c30780b687771044512435b81ea0be2062c0c506b50e760098880852f0f3c02e40fd81fa1e4a11cc239021100a6014812884d3155413483ea83331204233409f813e2eaa03bc077018a2642091c0bd0196014207ec967057d03ee3c880030af21bf446086a301f615cc3d2899b090206ec091899c81f706644cd40038482000c1ce816501ea0bea00bc0fb002e03f20fec32f0d6d0226127808883bb0c4c0b28173011600ec01881fd072a0a5c21c84768337066c0ee438f808e077a1c0c56b04ae00421b1c4fd12bd0ce64608b1315461ee427b422b8b72151c0c9c47b07520bd20a0c52b16f502ce0058bca816302cc3d180c70176050201ec03d015f0184411403d877e0e0405981930f820eec3fa81c5077e0d8c40689af032206dc0ec86fb0c6202c405680af117a230414984f71126036419c82b110e20bec17e82970f3a1004115803c86c70eec3fa81930f8207141b18851147e21bc318436390ee0eec3fa80b315ae13e4438859106c608b20c9c87707761fd405981af09f607e40c989af053e25fc438838f10190efe40780b2877702cc57781b703522c0a1dcc00b0b610ece01f82fa87470a942d14385857216ba14fc4ff027708b42c840b390ea0e143ee829f074501fe12982fb05fa03d403f813b0b320a5c4d7894101650e8e09587c0873b00fc0b9800287370bec17e816501e9025609f8094871f0d8c3c2438592ce2bac37d81b3043e1e8a151c573054504f6168815305f604f4045438197d61e120dac16502e600c20aec3a10f05050640786fa822307141238021123209b204ac233006102260a982fb02e600ea039c2dd05720e02012c577004900be129859700e6195c4d740198a56227a00bc0950709002e50581af002e15dc0128019141604442ca85930ab2158c0db81a9036a00bc00587b503b6170c2c6833f0111002e00b8577004a282c0d48141036e1bac2cb80790322024c00587ea8283282c0d4802f036a06dc00b8019022216542c985590ac6170c2c685b7067e022442786af02820d3413380cc82830aa4093866b05fa2f24372408980a2041c05c80ad066a100418a814d0112050417c402f802e006450585950b26158427c815d09ca213c01742818b86156415c8a9504ce16320aec017003215840ae42278502089a1c6c2810a2d0e2e14088a8870f0a0446a41478502051a1c2c28116890dfe1408b6286cb0a044e8432f85021772194c2810cdd089614085de820f09041b240df96221c2200bc0170686089450581af0a0d005e1128a0b035e06442cb8017102a26fc3e4809300161ff2049c247058e2a7a00bca0b035e165c00b87b306fe0a443d840179416165c27081a9036e15642b280170172201418786af157222442bd8b670e0a0ac4346827d0a9a041c08286ba802f06d40d481b7035e064400b87770dee2ae40058774802f160437e88fd0652024c5b385b90272005c3e78ab90f99005e2c087050d1a1c2431d8a0d03c2037c2a4854d0386011c296851b1096005a194c55916ce0ac45e789de844b282c0d481af0032064408885950b26165c2b0859d09ca00bc42780b9071a0ca400e814f01761e7c11287c914061e32112c5790e1217b43c889db0edd06660dd89de8033164c2ca8a0b09be14e442782250032044439880050dd614545bd8a15137d06062e1817e8113022441c41118aca098c015811103520e2a088c5930b2a00ac0cc84df03220604504884f0032076c08886eb018a2a5419783a30b6d0cbe2e185e9088906660c08a090b26165419785590ac2139427485390b5206440ed80c50b162a542f489888303164c2ca832f0ac615841c284e509d214e42d5802b0352213c0c086af08320e1c0cc43858b2616541978561070a13ac015838f073602f4357439b870a15842c98595065e06a4275438f8b261654197856109d600ac0d485950ac6164c0cc84f90ac20cbc2758387071702f402843878b2a164c2cb884f1516111432e8303036a2abc2be86fd0e0a23f434685b9161e2cec2a4854d08fe2a121c2c5950b26158c28a85390b56213c00c822503021abc0cc8405161a1b821c0cabf109e0064112811086ff002c04d437b8fc625f43eb804d16010de61bb8b7f0fc6170c13587e686ef02ec0638373000a259c3754373800a1f421b8c7ed0f290dbe2b78367849a16321b2c2b90b6d08fe14c85b2833308fc0cc409f83a6027a09ec13f02790d7614c87f286b7124c2124355892610aa0bac49302e90d4e2498474869b124c2384349892611ba19ac493084d0cce24983be8647124c1dd43158926123a189c49308e503e625a80f8862312bc07c430d896603e217ac4ad01f105ce0b980f882cb059407c42f1891603e2171c45501f10b7622980f885b7129c07c417182e203e216cc40301f10b4e25480f88587116c07c42b988c2) (ReplayFast.packedGroup 6 0x1e8c225817d0b42142c5f1403d8f561ea42e18941057e00f408785b70b62159450a88e71136098c27f82b9002e06443cf852712d5043e0e982ad0ede170c3d48515021e0a7c1b780030f3e1e943ca80d902ad043e28a85c30f52043c2d98565142a098c27f819112d61e7a087c941057e0e4c2d5834d057a170c5f285b303a60ab411d860914aa2f5c180813f14da25440ba82dc820715bc126807081f712ec18d82a081cf092c2c640a98f5202a43d681d305221e540c689ad054a005a054c7a901520a443ca40a983a6250457780a9017a1e8c1f080fa81070b4404140e585b2236a06bc78505b21e1a05ac1a301c9020620c80808143165c0058812802f02843c9801703061f4412080d6802f005c10c87e2802f0bb400b87dc8047166412f82e6802f02d42be87050d1a1bfc4568183002e008c157865b0fa6272c0e78215065d00be11c815e80470284011810f0f9a02d42be86fd11fa0c5c3e7879304a602d408787cd0afa1bf4460878303e9008e176810f0f9a02d42be86fd11fa1f8c00580230b6a110401783170f9d00be05a810f0f9a1f742be86ff115a1bf412989770f5e230410b88e08047040c01180b5021e1f340c187d101ce06643c987e300161f7c2be86fd11fa194c2d6813707a2062c3e78119005d062e12382c7051a2c8448940e78f26035e0d387e303de039c3d7402383061f44110851503161f8c120802281a3035c1314023821e1f3405a81830fa21f4c39b84bb03de15fc3d786fd0dfe0e6c45e89430562269426981910046098c122826f04da0344141422183061f4412081070b6e16c416e8593155d062e0c187d10482062c1dc41ef816a043c0ae87cc83a323043c140a18fce005c050418b826e0b74092404f809e077a0c3c2a90b65060e3c980c905ca0dcc3ee4143848216da020c8f30081005e05a801716f503561d088e0802f040c05a8519002e24b40224017816a043c3e6857d0e0e1b0c37e88fd0fa6050c19786b706521cdc5b385b9059a0b3c1bf8017085e122200bc57d0e1217b4002819901b2035400b4143816a24b42268996824b002c2d9410f83162bbc08782790306050a087c0cf024a1f7c08780a1078602d42bd84b10df904960c58aef0ae6061c12c802b0d71043e08786ff0249043e5778191021e250c0c581d105fa09043f38b75160a1f8a0e8c10f02da1e4a0c5c3e10169028e05182fa824b15e405a411f848208fa072c4c906c502d607281250fce1e4c05a844b031502d607287e7024a08643f185230f2602d43e681030fa61cdc2d0870f0e2a1c6447e869b0d9a1b0c08f8b6504aa032413187dd0322073c5b0842f16460e7a05ac0b50fca0bb43ee812506f21e4a05ac1d10fae1f9405a87e309f22b5c2c887df083208843ee40b5816a07443eb82310fc902d605a87af03a21f5c09287e50fbe07bc3ee8419124a281c3e641ef8fbe07bc11587cc83df1f940f78792845703943f381250632040a110c0e50fce049408187e506322c5a05ac1d10fae01843e887e509fe164420c840d0fba1f7c3c980e50fce049408180b506321f320e8c0e50fce04943f2834303a21f8c0be87dd122e27e20e8c7e503a21ebc1a1812502fe15bc4fc41d183a20d0c050897d0433203c0a141d18206013409283af01ca1f9c1a8867b115a275405040e58f26074409281030176039c3d780e50192031c3ee86b904aa098c0c8837a81cf250407340e58b3a03943f282310fbe08643e6812503a2281c3f142198fca07be05d810301e615c4577825104f6050a0e8c59d01ca1e4c0d3c00b0b6216cc22c813682b3002c1108aee824b1f9409287e7021e0b940ac82a7024a1f9c08781590b2616540838aae82b314543f28159049a1f7c12587dd045a1f5c0d38a450fc5069e3f281a70f9a043c1278b1709be2bba0d3c5150fca056412587dd045a1f5c12687df021e093c08180d90c9a055c3d781f90fc505663f2810f049e040c3e98737124a1f340ac85590ade1f7c06c81a70a2a07443f184bb03de1f740ab87d7053e1ebc3c181c505261b7436a8b5d0c6219441e58987071e0dfc13941ef824a1f9c3f2810f049e08fa0e8c10f0fca04943f3824f02b215640d3813705ba16ca0d3c1250fce1f9408782e5054d0566087829b0fc904de2998754824b1f94087824f024a164409b87d709fe13e43d787e3049e249408287cc826f1f94087824f024a164408181370f5e13ec3f1852309761634492856f0f9a1f7c510833b1426195436a83a908f6233446b82f4826f04943f2810f049e040c492836f034e1f32092c7e50206093411687df0fae049409b87af0c9a2dfc3e641378fca08b4087824f03f204963f187e5049a1f7c12587dd045a28cc3eb410f86e6028617687dc80ab033c36d805f02161aac050805509b504160e285230f062b9c46086d708821b94391822a82072fec3b94101867613dc38882cd026d03960e887e681c70a6424f40e1946e288a062c33b0672086205bc2c5021d015623d80f8807f015405c803f15de02dc4b781d301360a1c36c40b7835a2bba02ac1a115dd00fe0808055007e2bbc05c889880e3170c2c640598896258202ac57115de01640ac84ff139207ec2118341127900fe01f80e50ae6253c02a825b02120eec085403f95de074c05b80e1024a00fc133860f00e1029625d8ae480e3)))) (q (q (ReplayFast.packedGroup 6 0x20540ee87eb15721ed414f81f883bb07bc01280d90aee05144e18b09124a13e4126824b103a04d441240d982ae07bc1b781dd053e08b42c8858d124a13e42af87fb10fa1f1c13181c5032200ac36c80b90f160364149863103b107760f7836f036a077443e87c710ae079c0fb878b0c9a1fea0f3c267012d07760f781b506de15dc5ba8b7d03822bbc2af881501ce163413381dd026a1fc455c87ba83bb1f0c55c87f6826b02c401280d503de04d431281b582be0e6c0c18301036a294c11a81e6833b164c0ee411d833a275c2d980cd02e6061c08e413582ae2e1c12681d303ee15dc02681fd04a6205409a837083fb098c0c88b7d016219343fd84bb06360c720fbc157039901ce38e80730b26061c15341ef8aee01840f741f5856e1faa0f7c24f0aee035451c80ae81df01843cc406d81de0cc41fa83f107e6190200bc06d002d02260448016826304c400b413d827a005a0b1c163002d078e106820883bb2f5c00b40eb841a03aa0e7c535002d07062fc8016837f080400b41b994f6005a0d9c20d0cad046e106811a8357226c00b41a78ba6005a0d1c243002d067617480168117022c00b419b94e2005a0cbc2ff002d019603280168327086c00b418d846e005a0c5c21d002d061e29b8016830b08342a1406980d2005a0c1c23b002d05d610681b880d701ac00b41738a7e005a0b3c53b002d05960d9801682bf06ac00b415d847a005a097c241030d036e2ca81fe813b027400b40d7956e266a017c02f025d03561bb8798809f09743b7403592da07140ef896d006a035407981c50af61bf438288c10d1a13dc0ce854d068e013c2f98184806b15ec37e88c1117a071446c80350e0a1a344608307029d035606a80d7038a03641d088c511b1035e06a857b0dfa1c2431d81c5117a23045fe830711c213dc2618039147e2d6454e40d5838a05943c7815d0f1615fc06a86fd0e0a22f446088fd0d1a13dc0b980db0f0a057c3bf833b0f0e035c0b3415f89720cac0af854881b7071426084c30aa205d406d877e82eb15fc0e287090c7607041a281de81b715fc37e88bd0aa609c4384863b0e561dec1a18175088e11341948673067a036c5ac838a82eb15fc37f88ad042d05ce0b2878f0afe035437f88ad0aa2264445f878482cf23c453c41658afe1c1434686fd00061cac3bd814f829e1532092c6fd0e0a230447e868d143e2d2c19e8675071a1522047c3af0c1a15e2001c18305de1de40928167000605d4047816502e6022c1d941758ee21e2c095801682cf1dd40b3878d030615ec37e88fd02ea0c9418b8776830709040c1416782ce060e177877882cf09240b381250f15059e124818302ce005c4eb89030b65059e0c1816704961e141268787045a1dfc12485b30aca098c0c882b48307059c1258785045a1dfc18d824d0f0e0f0c124844105020f5c471869d116227ea0b3c24902ea20d2092c1250166059a0bac2a90edd059e16e82b91155057e28a852b16ea13aa0abc967002d054e44584fb0f95053e460893b02930ebc1da83ad0902120c1c384c110961a2418f400f85c6003a0a2c061105104d606c864682470b7415c8a9882230a5c090410b8aee15bc0308824815712ec59885b88053112c2bb8061103a1c8439388cd0d8616842d288a5029e0c0417e8029102a02ac2958016805316741528017017601b44b3808b00521aba07cc4f90f3d02760058932812b148c2ec406d92ce01b41278095017a02740d9805100fa03241a9409d817a0f5410f8144812b259c085406d888203e404a80b114ce049c18981dd026a0dbc0b28173036a0b4c16d80790116163417d855f056208cc1318aed072a06440d581b3013a0cdc03689d30446145408887870eea1e2c1e18247041d0446091811106e1048e3e187bb0f8e0f0c38541119016044432489fd10a5025606480f902920bec05e896701960f7c091814500f616340b9855f012a01b457685410445052605e8967011605940b0814581960f7c0f1410b862602ec063805100fa0d2207cc08f060208ec0a98079041a0dc407c8ab9117103e603c8ab90f21017e133810b00be03e41ab8590826b093c49282db011d003e00782b90269003e00782a912a1011602281fd0c39043e26181bf09e503de2b7824d0b1103d6047801681e3112c2d040098636148c0048a7481c31c5437487230b42151c2dc84410325037628a8a1c816f120406c81c504e22a9c13486ad0bda18ec07b819b130e0dfa054c1c50a56044c2a482cd059e1b9437888bd0c762ff4113406f85fa0c045368149045e00c2014c1450051001e01e80c70176250436c806f000e1be429180c70606197425d80a907460a9405b870f0e2e28bc0708229059623f40fb8b4b0b0902a600b8609025a12fc22580a5862e242c3904007818e250405d805100f61b642e180070b6616dc2b28166800f03743f685c301e20ac403785bb0e4a19fc4cd81c70d1a1c844a188ad0e46091c25d80bb1282031c181865d03a61104235819700ea18141e186e103921abc5468479014a149c003406f818e250405d8051049e05b41cd883f06020ac411d80f5069601bc0a286f9055204a201ec2850f5202a43d5803d0f5a148c087824f053e0dbc3cf813f8f4a0cec09b87a313f61b244608a1e821f0a14054803d0f5a1eac087813792820afa087c7a90a46) (q (ReplayFast.packedGroup 6 0x1e540e280110f5213e43cf8b1f026601541ff401191c60042019c0250f5a15dc0308799020600543c880330ae21e5406c804f038a08b414989290c6213e400381790f5100ce01287ad0aee01843cc8103005e00543c8858b0b1a08b4282815901b100be01287ad0aee170c077402580da022400a879100be1ea4003852b0f361cbc01287990a920dbc37287a500661dbc017804909f20dc458f8338811315dc036824f01dd01b602f87a9000e14ac482847b09021e942e8879f067e1b4c56d87a280bf001c00a805982561e42019c0150f220f9401985710f2a07142bb80610f321e6c3978267049e164408080f8806715dc030879903f6147c133829a805f093c00a879101ee2c242c8822d01b1005e2a281cb0b1d00562bb80ef002a1ea401e8797002e00bc293824f053e1e7c019856f027d00ce293824f01ce1e8c4fd86c9118228841b387a4805f060c0444017802a00f43cb801700661eb42e1802f0b2e020c471833f0f3e0ebc3d4851f10ce0db43d14033802a005c3cf87a902fa009e09b87a2802f00543d48017068600cc5f1401789fe0d0c00a803d0f2e1eb449485c3005e020c5f184190ede1e5447287a2802b13ec0d78017001a017c00a87a30f5a06042b8856f0f2a1e9428f894b11ca1dba006c4fb049e0a7c0bf8b091246156c1258a27109a00340134015835e017c3d18059002a26bc3cb405f89f606bc1d8851f17b2272202cc44b138a16945f186b10e2d012605480068067148c586402986fa1e6200fc0d30f950076397879b0f4a02dc2408626802b0a9400340119186001a004c4eb0a2a2a02003c157000e2d5c5508157170e001e004800702ae004400a855f014a162a00ac00902ae0482004c02900be0384008801d0162001c11880f302ae15dc00a84ff039a25140c88263135e159440a800900661c8439288ad0cfe29a400f899a80671d6418b87f6802b004400a8a0f142a157c2d88263097606440c584d505f62f24364402980be0384008801d0162001c11880f302ae00a4584858b0abe098c25d819102be135402c86c90ffe07443e5402989fe20c40e6844b012a2b9c00fc7f7038a1f0a00ec51502ae148c00e88310022001c11880f302ae16c42b281ab039a0dc200ec5230a2a0384058801502ae017c00e8481150620c4352801f13ad007629185150022001c1188577110203742d888150aca06ac55c87c2800f055c228801102ae0384058805f003a098c2b280070013110422585b31061001e2bb8015003a26bc40a82630aca004401484cd00be03840588157001216c42d98bbd009a001c0bb4009801220c200ec02901c202c418d806d02ae017c2bb819102ca057c00e89e70c2a1a7435e87211162135c26c84b9061612f40198523106100ce0868815177a126c587852500660124425401d80be03cc0708011002a01b42c6833502ae02c4220844b10620b5408e85b3003a04c405d816101b6158c198830f062a1002036c0e1002200a4266805f01e6157c2b78263066a057c04b40298052157c2b8856f04c62df43fd8bef023d00a60ab8bc500be03cc0708011002a163419a858b0162055c5ba8b7d013a2bbc2b58257106201b4225820308f616e42eb83af005203e2052c4f9178900560708014802f00943cc40158aee018406a80ae802303842bb801100c2005415b80a4802b0384008801517321fd200ac01106e2170c0708157002e005402f82510ae22bbc07f8b7d02ca02e437c80ad13060bdc00e40b984d62f12052c7eb000a1fd200ac0f3002a170c0524015818200543d640a5804a0baa00ac011018603b405c80e100be098c5be815703222fac02c86d880230054008815716ae0a740ab8b86802b004406380c30edd00462bb8015002205944d78815019a001400a8011018e1e64082805f019a0054008800d0b8620c4225852301490416132801500220334082800d178904160b28263005a059402f80c7001a03cc2b4855f09d204142758587067e14540b3838110622cdc55440cd81c2005400880c70f45005607080bb0f46033412b801502432df45e240cd80be095c066844b04c606444b040cd800a02ec3cc80150b8620c202ec81d0b86216a008c0f304ca038402f80cd02ae04b4043830f00ba0ddc2e186f90632112c370856f0022161c20681a70d5e002436c411f96ea057c3e340fb864203ea082c4f90659038614a83d5043e03f2069c7ff01a61e3a06cc79f05e61dba069c8810c9a216a039c005105101be002879880bf07bc039810504ca04d42c6855f04c6057c06c80d302e2058c17e806f0602065c045814d00bd03660f781350b1a15642ae807302ae047c00b812081a704d403981ef0b1a157c131802b0ab2055c06c80d301c220c2069c19d0b662f9409782dd01a504d60ab822d028a157c131802b11d605142af826302be06440f7824b0162099c116810506de036409a878704fe1f0a0a2c1ef045a01cc06c84cd0b1606d42824105828a07bc082858d124a15643ff85b317ca067416e8ab2828b07bc06c80e1020b099c082837081c3148c2c6855f04c6064407086cd160904160f7836f01fe07da039c02503ea07bc01280d900e620b42bb81050f6a052c40a82c7069504160f7802501b201cc4168145103a0bac082864d104d051614f822d020a1ed206cc1ef004a15dc06c81450382) (ReplayFast.packedGroup 6 0x13fc4a0883100c2010c2e18a1501250266009812b0d31025e4d186ae81272f942d881851282019e02c806680e705cc039408980aa030a03dc0d5016101ce0c381da804b00943e4400380061e3a021c043105500f6127829e806301542db401380f6004c4458073105200c41208095033a00f43df407b8026222c03988290062090403d85b3064a16dc2c981850712031203dc013111600c402a404f80aa16ca023c597064a078c50e40318062222403d87c70b021bf4382868d10821d8c0a74013837a2edc018888907c2024c018888900e620a4044802b009e1fec128884105f2068c0c1887d0f8e15ec37e87090dfe1c142f688cd0d1a2e0c2338339002615242a6848507ce14641948693076e011c04c409380620504444404f80622224027881300be05044864089811200c41844089806222240a080731052024c3fd80f5011202fc04583b281270844027c03105222222018c073105200c4445807b0f8e013c12780150f16024c2c6858b045a1412049c8410ec615c402487fa809f009c43a8031111601ec3e3800710821d8c027407b92822f12018c0ad00e620a42e1803100f202e406087bf05fa164c2d88515167100c6039882904c6016403d87c70b86009c00a81910b3a16cc19285590142029c04480bf0062024c3fd82d7012d03161cb802b0187016418681e9002102b612a8bc480f706b40d086d880d315942d9406592820b0201dc06500d200ec0dc86f904c202b40ca406780be01ea002c00500d9015e1af835900ae0cca021ca6b000e270c0618aef00861ed40338a6f025620a2033c2510ae20b22021c0c304a215c40218067073207240c440c380860bac03380070fd62394412810b081a2bec3da8a910ba220a2021c067045a010c3da8afb0abe01645fa82628087019c11682eb000e20643a18043049220b409580a91052063c3f54043800e019c11682eb124a1fac0e28a91105213e44ee854505c218c437281d903be06440218bd10a960d82033c33f103a0bac00389c300ce030c3f580c71052149c4fd80c50d921b3435187150dd2202423c8825021602ac2c68249105a168c4ad870d01a1031e03383d509f606bc15d40c380ce207400380c3018a0e6441440c58a4e27ec36486cd11821ba45108479104d030e2b880070b0620a429389fb0d92230451082a31049019e3da80c300ce2604063850480cf1ed4061881d01920934412833b05d6013400380c506720c6c37288290a921454295882d0016092403340c98186001c40e89c307aa251c19a80c91051031e3da80c30ae2001c40e89c3124a031c124860f104a03265378aee818f0cfc416852b116e044c48280eb056211ec59a891d02a1030e40e82eb067e1fac0e2864d147e2094318863511fa0a4c37480cf0cd609344c2401182520042032c065002101a603480108183049c00840bf82d60042035c06b002102ee2348010817311b400840b782320042057c115002102b608b8010808b0a3c02240ab8abe0e02052c00703ad02762c9809c812b0b7404a40a3800a02c204ec533017d025e12889df014609f204ac24115a501ce172801100e6032443a408982c20042041c2e3002101e622c8010801f003c008404185e2010421f4075858626a2038c0bd01961b82037c18305f101b601380b080cf16bc02ac2a900210096012880f0f8e0954131819100a90096033802500b2026a012c067004a001a033c26304ae1b1402fc0c70021016605d801080ab001c4a285770a2a14ac29387cb0f8e002c2d885c300c21ed2027c52b01e22414387871711821a340a4854c807b05cc083403385560042017c52b08f100ae0b68010804f0324008401d849e0dba00ac0c1002300443d180fd003a1ea400a8058804b00ac0ba401d901e004415f87a2802b009c008c06f002a00445bd87aa802b145400a87ad0a56148c3d4880f16fa095c36f802b005a098c2b484ea802b005400580110f5600745b985b0803b00743cb80110f560f5412081990f4a2d9c15882c70f2a15cc03382591421007600887ab003a1e4401a80830f290076159801580221eac00a82410af21c1434686fd0f361cbc0a787a9002a00443d582410af21bf4460899b03761c1c34086ff12861e6c3c88199024a0d0c18d851313f60ebc28081910a4e0d440c181ea802b1ea400887ab002a1e4401e87970b2e15f437f8943003a238c4d2401d860a1e5a00ac0110f56005401a8794802b1ea400887ab002a1e7c5788512802b1ea41a180150ede04ac07a810905ae063417d401580221eac3d4879b0e5e15fc37e87090dfe1c1446088fd0c76250c34689731336287c08781c3002a04f43cb4015879622b425d85bb0b7201d416585e10bb619dc112833d008e12142a4814703c1004600a8791005e004401987a3009e162c01287a90a0a08c450c87a50ede12041e1801d0f2a2dbc12280aa804b00943d6802f009e16342c58011002a1e4427c879f0a3e19ac20886f10ede18ec33681590f29013e008857700c21e6400a8791004a1eb42b8856f0f2a1e9424c86e5163205ec55c8078806700442bb80610f3200bc01287ad002a1e4448b851f083201c449489250ab213e43ca87a911c6192a008c02f004a1eb400887a306ba29040734011804a1eb42bb80610f32040c3d280150f2200bc019826702e201c449489250ab2))) (q (q (ReplayFast.packedGroup 6 0x1e0078007019e019428380710a2a1b4c0364009801e0164057809b04c6009c02f80670ad203245d286c500a2021c03e806300122a62011c00f0fe2003c464800f00461eec3a6882f006200ce02488588063003c01180350f75008e007894108a1005e02688c1060e0cec1a780170096069418f83aa803700ac00782d9079a00cc00d8075062205741de401b867e0b641e6803300ea172c08880bf064e0bc40728c030ab2010200bc6a3118202342a888ba801f003c00580170062170c11885b10b6624a40598be5045a2c6437288fd0eb201e44344017801e013c00b807f001e1ff400cc6991572205412980a5016e02b41d288b3040a0e9c04e820700cd005e00b8099015e0164109805f0cba00da00bc00f003215f437e870511fa1a3400b807901720dc401a831703b61ecc0118066802f002c26e400f802a003c0188017049e04ea00bc00f0062027c00b801b00a60dc4021878f016223944404053818e0b7a021c0af00b2027c003852b120a120402f86e0803700c4021841900b6030c02b80b500a60da41b580bb00c1003e00a800f011200ec00d80458282024a00dc141008a009c015857b0dfe233445680350bc61fd45c180010882227c28c801a808b026400c80450f95026606a8aee808b0504049809903e60dc414887b28037119c5b38139114e0112007c0150036003c044c767108a01fc446878d0d320dc40548085814a2ae440a400f801e00ee0578830803300ec02380a7012215a4044400f88960064007406580b2019402f80848133024c04c400f80b2033c02f800f0179006e013887710f2036c06e880d054a14ac00d40dd81b6203404987f511be1f0404cc03b014e026206dc8790b021c14346816903a902de12983750b3602da03fc07f15dd00a600580290b650366120800b012a02b42d840b7816e06cc4d74073801601cc1c2404f8482002c02740d78d5e17a437b40d580b2026a03fc07f0721006e607801b1019029e04880af04ae029c0434029816600a2045c00b00e6022c07440d3809a037c2c0400f83e2003a03ac075001d027604e800e801b003400740d18566003a004c009001d00460088152819f2dd400740cd96fa003a065c159001d02d605a800e816702cc007400b8016003a064c2bb001d016e02d800e818f0e6400740c5839e003a04dc09b001d030e21e800e81831f6c00740bf837e003a05ec971001d02be407800e815b262400740a78362003a050c1f9001d027e2e8800e8133069c00740979636003a049cb7f001d02464bb800e811714cc007408989d2003a040c1b7001d01fe0d4800e80e714e4007407189ce003a035c4eb001d01a6276800e80cb1324007406389f6003a023c1af001d010e195800e807713f4007403189f2003a008c4cd001f009c0588011001e00c457780590121004600780110af21bf447e803b062e110a01dc00f0062018c009c14b03e5003e00980110af21c242f68abb002215e437f88ad051e004400780378af21c14346814f0df9004e0098031002a2ab4577401380220dc41488013002a027c3b84013802215e437e88c1002a004c3c18774802300c400380311591003e00a8031000e00dc008800f0b3a2fb45d74011801e00ec3fe8037001e16745f68607004e028c0078043088200ac47e88c104a200c400985bb13360ac40dd82f9119600440c98aee8077003c01880a5001e205455c800f0d3100de018800f004e028c0218007111a09040ce812315a1003e01380b100d2011c00a803100d6019401582d10336003c01b82f90076022c057801080cb01942bd80030e0a1a340158027014e110402a800f102e14242a480130a4a15ec37e88fd161e1bfc45687090c7617b410583dd16c20d942688ac480d700ac038803700d61ffa01bc241006d01ae01a8064807701ac01d407180ca15ec37e88fd004e029c02a87ff062e205a032c06500d300c401380a301a90196023803102b601541208095028601a40d5807280c30a5c040405d80c2010a01dc93f0075011e5958012807b017442c403780aa0c92018c03103da004a011c74b17aa008a018c0a1013201840218025006200dc12780bf11fa16ec158839a806f009c0098031006e05f41d780250a4e03141528a2e806f00f442880130a4e02b4018c02500c2010c04c803d006e093c018824b01ce15742ac80e300c900c6009809900c2010c01b801d0162011c51980311101011e01b803d0062216a01bc061008600f404c8025006e011c48b85c300c9011e01f860f128201c201fc941017a032c3574037804a02640308043007a02c4023805d006e250458a87f115de00fc49281ad03ca025c19a4047875e004c293836c806f009404c8061008600f442d882f00ba214401b8815008e01fa018c09900c2010c127802b00aa00c416a85b30b2606141c48088806f004c16380d7006e004c25d82470a4e16ec06b81550e421c940e386030cfe03ea01ec0610086004c0498099007a04ac01240bf8026149c36486e50e1e030a049c027002604ac05f8093004a072406040c5902a2e044d740c18026149c06088710eb21c843928943119a1a34061cb0502de168a060c0130a4e02b605680f0817f009c04980130a4e21dc07887150d9a1a643118551155102b638b868d1376004a044c3970111024e04c8093004a028609580128127) (ReplayFast.packedGroup 4 0x34027800f111a007400f400d838a00343078011003202bc33586e50de2230447e863b09e60c5c25c8815021a15bc3368786802307143c7804d03be2a1c335400d801e0b9442d803d001603040598be5157202bc1458815023601f404089ae8013001c0008025008e002400680d9111900260008007004a00240688815008e0c5c392868d08f21454008800b128202442d8856904ae170c035802d0de900460008007004a002423c8515008e223400880a700d1002600782e5007a028442c40078002003c00387f10ffe002c2c087050d1a2c642d8866b0481001e0008035000e160437e88fd062e0024005824100e602542d880b303b6034404b4007806a15dc0cc808f000d002601a87cb01a216041448816800f003c19f87bb10a6024401f83550155000600a8371000200240038013002e0644067852b0a921b9437888c10c760ffc010833b0f1a00743c34017801200040428113058e0e0a009c00f105e1d34019877e80030024003800f006a15ec3f8873b0eea1bf438384670d0211ec00b81410fee033c00781d30aee141c01580650bc6006c062808300010026003801300120dc2009c00f0d32009412780a0801300ac0a0801316ce0ac4163806f0f65001e011800903a6001c295802f0da61b944608371060e0ffc01c80a900ed)) (q (ReplayFast.packedGroup 3 0x172001c001004e028c03d4001802a0044004800300020034003800f00a60362007c0110075003600b8011001200042b9801d001a003c3e580131119003e004800104a2002c2d8809501150036004801d000215cc008800f0482216c3e5800d1119005e06380008027003c008885b000200342c08573073a1bf2008c01500120004008801d00a50046000807f008a0002006c0d30001002600a8001001200340088b09019600ea008c00d0012170c01d400d80020944066800f004e016457780af0a5602045d286d30d5d0026000807f000f0004007809900b22bbc05781910102035a000c01506e2001c000800903a6) (ReplayFast.packedGroup 0 0x18005000201742bb8007105a002c014819f00aa18aa003c0010282))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450453 : (runProg 6 (evenMask 217) (s2450453,get4 s2450453 0) p2450453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h24 h28 h44 h51 h52 h56 h58 h59 h61 h63 h64 h74 h90 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450453 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4050,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1056,Z2222,Z3390⟩,⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1392 u92 92),(R u63 Z2388 63),Z3658⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z1658 u92 92) u94 94),(R (R Z2694 u115 115) u120 120),Z3860⟩,⟨(R u1 Z823 1),(R u37 Z1910 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3949⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4069,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1124 u94 94),Z2268,Z3446⟩,⟨(R u71 Z367 71),Z1502,(R (R Z2461 u44 44) u64 64),Z3715⟩,⟨(R u74 Z679 74),Z1732,Z2762,Z3882⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1231 u120 120),Z2329,Z3525⟩,⟨(R u90 (R u74 Z478 74) 90),(R u63 Z1563 63),(R u57 (R u51 Z2499 51) 57),Z3761⟩,⟨(R u71 Z740 71),(R Z1817 u115 115),(R Z2800 u120 120),Z3908⟩,⟨Z922,Z2064,Z3302,Z3990⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,(R u121 Z1280 121),Z2369,Z3615⟩,⟨Z522,(R Z1604 u127 127),Z2583,Z3806⟩,⟨Z787,Z1869,(R u121 Z2939 121),Z3926⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R u74 Z2158 74),Z3327,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),Z2254,Z3424⟩,⟨⟨(R u71 Z330 71),Z4155,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1449,Z2404,Z3665⟩,⟨(R u74 Z583 74),(R u37 (R u1 Z1677 1) 37),Z2700,Z3864⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),(R Z3099 u122 122),Z3953⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4073,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u7 Z1146 7),Z2272,Z3475⟩,⟨(R u1 Z398 1),(R (R Z1521 u14 14) u26 26),Z2476,Z3721⟩,⟨(R Z702 u94 94),Z1750,(R u56 Z2767 56),Z3886⟩,⟨(R u90 Z899 90),Z2011,Z3186,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,(R u57 Z1250 57),Z2340,Z3574⟩,⟨(R u90 (R u74 Z485 74) 90),(R u63 Z1568 63),(R u121 Z2523 121),Z3775⟩,⟨(R u71 Z748 71),Z1831,(R (R u56 (R (R (R Z2881 u24 24) u52 52) u55 55) 56) u64 64),Z3913⟩,⟨Z945,(R u57 Z2076 57),(R (R Z3311 u120 120) u127 127),Z3996⟩⟩,⟨⟨⟨Z290,Z4121,Z290,Z290⟩,Z1353,Z2373,Z3619⟩,⟨Z538,(R (R Z1627 u24 24) u28 28),(R Z2591 u122 122),Z3828⟩,⟨Z797,(R u101 Z1891 101),(R u121 Z2943 121),Z3934⟩,⟨(R Z1018 u92 92),(R (R Z2191 u44 44) u59 59),Z3335,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1097 u24 24),Z2259,Z3432⟩,⟨Z334,(R Z1473 u61 61),(R Z2434 u127 127),Z3689⟩,⟨(R (R Z620 u5 5) u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 Z2745 101),Z3874⟩,⟨Z864,(R u101 Z1938 101),(R (R Z3104 u92 92) u122 122),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3508⟩,⟨(R u74 (R u65 Z422 65) 74),Z1553,Z2484,Z3742⟩,⟨(R u7 Z714 7),Z1758,Z2773,(R Z3898 u14 14)⟩,⟨Z906,Z2029,(R (R Z3206 u94 94) u122 122),Z3982⟩⟩,⟨⟨⟨Z164,Z4105,Z164,Z164⟩,(R u121 (R u90 Z1265 90) 121),(R Z2353 u14 14),Z3579⟩,⟨Z496,Z1580,Z2560,Z3782⟩,⟨Z764,(R (R Z1844 u44 44) u52 52),(R u57 Z2926 57),Z3918⟩,⟨(R Z969 u115 115),(R u121 Z2102 121),Z3317,Z4002⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2377,Z3635⟩,⟨Z545,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3832⟩,⟨Z803,(R u101 Z1898 101),(R u121 Z3029 121),Z3940⟩,⟨(R Z1022 u92 92),Z2200,Z3351,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4065,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1109,Z2263,Z3437⟩,⟨(R u7 Z343 7),(R Z1495 u94 94),Z2444,Z3708⟩,⟨Z635,Z1724,(R u56 Z2755 56),Z3878⟩,⟨Z877,Z1958,(R u121 Z3149 121),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1213,(R u101 Z2311 101),Z3514⟩,⟨(R u90 (R u74 Z469 74) 90),(R u63 Z1557 63),Z2488,Z3756⟩,⟨(R u7 Z725 7),Z1765,Z2796,Z3902⟩,⟨Z913,Z2048,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),Z3986⟩⟩,⟨⟨⟨Z187,Z4111,Z187,Z187⟩,(R u121 Z1274 121),Z2365,Z3599⟩,⟨Z503,Z1585,(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨Z777,Z1865,(R u121 Z2935 121),Z3922⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3321,Z4006⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1388 u92 92),Z2381,Z3652⟩,⟨(R (R Z568 u10 10) u44 44),(R (R Z1653 u92 92) u94 94),Z2687,Z3841⟩,⟨Z811,Z1905,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3945⟩,⟨(R Z1046 u5 5),Z2218,Z3384,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4051,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1058,Z2250,Z3397⟩,⟨⟨(R u71 Z322 71),Z4147,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1393,(R u63 Z2392 63),Z3660⟩,⟨(R u74 Z573 74),Z1659,(R (R Z2695 u115 115) u120 120),Z3861⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),Z3083,Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1126 u94 94),Z2269,Z3449⟩,⟨(R u71 Z368 71),Z1504,Z2464,Z3716⟩,⟨(R u74 Z683 74),Z1734,(R u56 Z2764 56),Z3883⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R Z1233 u120 120),Z2330,Z3528⟩,⟨(R u90 (R u74 Z480 74) 90),Z1564,(R u57 (R u51 Z2503 51) 57),Z3762⟩,⟨(R u71 Z742 71),Z1818,(R Z2802 u120 120),Z3909⟩,⟨(R u51 Z924 51),(R u57 Z2067 57),Z3303,Z3991⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4118,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2370,Z3616⟩,⟨Z525,(R Z1605 u127 127),Z2586,Z3823⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3927⟩,⟨Z999,(R Z2164 u122 122),Z3328,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),Z2255,Z3425⟩,⟨⟨(R u71 Z331 71),Z4156,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1469 u61 61),Z2409,Z3666⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3866⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R (R Z3100 u92 92) u122 122),Z3954⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4076,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1158 71),Z2275,Z3488⟩,⟨(R Z410 u10 10),(R (R Z1523 u14 14) u26 26),Z2478,Z3722⟩,⟨(R u7 Z707 7),Z1752,(R u56 Z2768 56),Z3895⟩,⟨(R u90 Z901 90),(R u56 Z2023 56),Z3192,(R Z3977 u14 14)⟩⟩,⟨⟨⟨Z160,Z4100,Z160,Z160⟩,(R u57 Z1251 57),Z2341,Z3575⟩,⟨(R u90 (R u74 Z486 74) 90),(R u63 Z1569 63),(R Z2537 u115 115),Z3776⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u52 52),(R u56 (R (R (R Z2882 u24 24) u52 52) u55 55) 56),Z3914⟩,⟨Z948,(R u57 Z2083 57),(R (R Z3312 u120 120) u127 127),Z3997⟩⟩,⟨⟨⟨Z293,Z4127,Z293,Z293⟩,Z1358,Z2374,Z3620⟩,⟨Z540,(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z2592 u122 122),Z3829⟩,⟨Z798,(R u101 Z1892 101),(R u121 Z2944 121),Z3935⟩,⟨Z1019,(R (R Z2193 u44 44) u59 59),Z3337,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1099 u24 24),Z2260,Z3433⟩,⟨(R u7 Z335 7),Z1487,Z2435,Z3690⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 (R u65 Z1704 65) 101),Z2748,Z3875⟩,⟨Z865,(R u101 Z1939 101),(R u121 Z3136 121),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3509⟩,⟨(R u65 Z424 65),Z1554,Z2485,Z3746⟩,⟨(R u7 Z716 7),Z1760,Z2784,Z3899⟩,⟨(R u90 Z907 90),(R u56 Z2030 56),(R (R Z3207 u94 94) u122 122),Z3983⟩⟩,⟨⟨⟨Z183,Z4106,Z183,Z183⟩,(R u121 (R u90 Z1268 90) 121),Z2358,Z3589⟩,⟨Z497,Z1581,(R (R Z2562 u52 52) u58 58),Z3784⟩,⟨Z765,Z1852,(R u57 Z2927 57),Z3919⟩,⟨Z970,Z2112,Z3318,Z4003⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4133,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1366 u28 28) u59 59),Z2378,Z3644⟩,⟨Z546,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3833⟩,⟨Z804,(R u101 Z1899 101),(R u121 Z3041 121),Z3941⟩,⟨Z1023,Z2203,Z3359,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1114,Z2265,Z3439⟩,⟨(R Z360 u24 24),(R Z1496 u94 94),(R (R Z2456 u44 44) u64 64),Z3710⟩,⟨Z644,Z1726,(R u56 Z2757 56),Z3879⟩,⟨Z880,(R u37 (R u7 Z1962 7) 37),(R u121 Z3150 121),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1219,(R u101 Z2317 101),Z3515⟩,⟨(R u90 (R u74 Z472 74) 90),Z1558,(R u57 (R u51 Z2490 51) 57),Z3758⟩,⟨(R u71 Z733 71),(R u51 Z1773 51),Z2797,Z3905⟩,⟨Z917,(R Z2058 u120 120),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z3987⟩⟩,⟨⟨⟨Z188,Z4112,Z188,Z188⟩,(R u121 Z1276 121),Z2366,Z3602⟩,⟨Z509,Z1590,Z2568,Z3791⟩,⟨Z778,Z1866,(R u121 Z2936 121),Z3923⟩,⟨(R (R Z993 u24 24) u52 52),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3322,Z4007⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4140,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1389 u92 92),Z2382,Z3653⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z1654 u92 92) u94 94),Z2688,Z3854⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3946⟩,⟨(R Z1049 u5 5),Z2219,Z3385,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1064,Z2251,Z3401⟩,⟨⟨(R u71 Z327 71),Z4150,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1447,(R u63 Z2394 63),Z3661⟩,⟨(R u74 Z574 74),(R u37 (R u1 Z1666 1) 37),(R (R Z2696 u115 115) u120 120),Z3862⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z3084,Z3951⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4071,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1127 u94 94),Z2270,Z3469⟩,⟨Z386,Z1509,Z2471,Z3718⟩,⟨(R u74 Z685 74),Z1735,(R u56 Z2765 56),Z3884⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z155,Z4097,Z155,Z155⟩,Z1235,Z2332,Z3534⟩,⟨(R u90 (R u74 Z482 74) 90),Z1565,(R u57 Z2506 57),Z3763⟩,⟨(R u71 Z745 71),Z1822,(R (R (R Z2857 u115 115) u120 120) u127 127),Z3910⟩,⟨(R u51 Z926 51),(R u57 Z2070 57),Z3306,Z3992⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,Z1341,Z2371,Z3617⟩,⟨Z529,Z1606,(R Z2588 u122 122),Z3826⟩,⟨Z794,(R u101 Z1889 101),(R u121 Z2941 121),Z3928⟩,⟨Z1000,Z2170,Z3331,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2257,Z3427⟩,⟨⟨(R u71 Z332 71),Z4165,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1470 u61 61),Z2415,Z3668⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R (R Z3101 u92 92) u122 122),Z3957⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4077,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3495⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1525 u14 14) u26 26),Z2482,Z3724⟩,⟨(R u7 Z710 7),Z1754,(R u56 Z2769 56),Z3896⟩,⟨(R u90 Z904 90),(R u56 Z2025 56),Z3198,(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,(R u57 Z1253 57),Z2346,Z3577⟩,⟨(R u74 Z488 74),(R u63 Z1571 63),Z2541,Z3778⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u52 52),(R (R u56 (R (R (R Z2884 u24 24) u52 52) u55 55) 56) u64 64),Z3915⟩,⟨(R Z966 u115 115),(R u121 Z2093 121),(R (R Z3314 u120 120) u127 127),Z4000⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4128,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1363 u28 28) u59 59),Z2375,Z3632⟩,⟨Z541,(R (R Z1629 u28 28) u64 64),(R Z2593 u122 122),Z3830⟩,⟨Z800,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z3936⟩,⟨(R Z1020 u92 92),(R (R Z2194 u44 44) u59 59),Z3339,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1102 u24 24),Z2261,Z3434⟩,⟨(R u7 Z339 7),Z1493,Z2437,Z3696⟩,⟨Z628,Z1712,Z2753,Z3876⟩,⟨Z868,(R u101 Z1940 101),(R u121 Z3137 121),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R Z2299 u61 61),Z3510⟩,⟨(R u65 Z431 65),Z1555,Z2486,Z3752⟩,⟨(R u7 Z722 7),Z1761,Z2786,Z3900⟩,⟨(R u90 Z908 90),(R u56 Z2031 56),(R (R Z3209 u94 94) u122 122),Z3984⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R u121 (R u90 Z1270 90) 121),Z2359,Z3591⟩,⟨Z499,Z1582,(R (R Z2563 u52 52) u58 58),Z3786⟩,⟨Z775,Z1854,(R u57 Z2928 57),Z3920⟩,⟨Z973,Z2117,Z3319,Z4004⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4134,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1384,Z2379,Z3645⟩,⟨Z551,Z1641,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3835⟩,⟨Z806,(R u101 Z1901 101),(R (R Z3050 u115 115) u127 127),Z3943⟩,⟨Z1028,Z2205,Z3372,Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z1115,Z2266,Z3443⟩,⟨(R u71 Z365 71),(R Z1497 u94 94),(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨(R Z647 u69 69),Z1727,Z2758,Z3880⟩,⟨(R Z885 u26 26),(R u37 (R u7 Z1971 7) 37),Z3158,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1222,(R u101 Z2320 101),Z3519⟩,⟨(R u90 (R u74 Z476 74) 90),(R u63 Z1560 63),(R u57 Z2493 57),Z3759⟩,⟨(R u71 Z736 71),Z1787,Z2798,Z3906⟩,⟨Z919,(R Z2060 u120 120),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z3988⟩⟩,⟨⟨⟨Z189,Z4114,Z189,Z189⟩,(R u121 Z1277 121),Z2367,Z3613⟩,⟨Z515,Z1591,Z2574,Z3792⟩,⟨(R Z780 u14 14),Z1867,(R u121 Z2937 121),Z3924⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3324,Z4008⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4141,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1390 u92 92),Z2383,Z3654⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z1655 u92 92) u94 94),Z2689,Z3858⟩,⟨(R u1 Z817 1),(R u37 Z1907 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3947⟩,⟨Z1051,Z2220,Z3386,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,Z2252,Z3408⟩,⟨⟨(R u71 Z328 71),Z4151,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1448,(R u63 Z2401 63),Z3663⟩,⟨(R u74 Z576 74),(R u37 (R u1 Z1672 1) 37),(R (R Z2698 u115 115) u120 120),Z3863⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),Z3095,Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1128 u94 94),Z2271,Z3470⟩,⟨Z387,Z1515,Z2474,Z3719⟩,⟨(R u74 Z691 74),Z1749,(R u56 Z2766 56),Z3885⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),(R (R Z3184 u58 58) u64 64),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,(R u57 Z1248 57),Z2335,Z3572⟩,⟨(R u90 (R u74 Z483 74) 90),(R u63 Z1566 63),(R u121 Z2519 121),Z3764⟩,⟨(R u71 Z746 71),Z1825,(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3912⟩,⟨(R u51 Z932 51),(R u57 Z2074 57),Z3309,Z3993⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,Z1352,Z2372,Z3618⟩,⟨Z535,Z1609,(R Z2589 u122 122),Z3827⟩,⟨Z796,(R u101 Z1890 101),(R u121 Z2942 121),Z3933⟩,⟨(R Z1017 u92 92),Z2188,Z3333,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4057,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1094,Z2258,Z3430⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1472 u61 61),(R Z2432 u127 127),Z3670⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3873⟩,⟨Z859,(R u101 Z1937 101),(R (R Z3102 u92 92) u122 122),Z3958⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),(R u37 Z2281 37),Z3496⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1526 u14 14) u26 26),Z2483,Z3733⟩,⟨(R u7 Z713 7),Z1755,Z2771,(R Z3897 u14 14)⟩,⟨(R u90 Z905 90),(R u56 Z2028 56),(R Z3205 u122 122),Z3980⟩⟩,⟨⟨⟨Z163,Z4104,Z163,Z163⟩,(R u57 Z1254 57),(R Z2351 u14 14),Z3578⟩,⟨Z493,(R u63 Z1572 63),Z2551,Z3780⟩,⟨Z758,(R (R Z1843 u44 44) u52 52),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3916⟩,⟨(R Z968 u115 115),(R u121 Z2100 121),(R (R Z3315 u120 120) u127 127),Z4001⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4129,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1364 u28 28) u59 59),Z2376,Z3633⟩,⟨Z543,(R (R Z1630 u24 24) u64 64),(R u51 Z2610 51),Z3831⟩,⟨Z801,(R u101 Z1896 101),(R u121 Z3028 121),(R Z3939 u14 14)⟩,⟨(R Z1021 u92 92),(R (R Z2195 u44 44) u59 59),Z3341,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1103,Z2262,Z3436⟩,⟨(R u7 Z341 7),(R Z1494 u94 94),Z2439,Z3707⟩,⟨Z631,Z1723,(R u56 Z2754 56),Z3877⟩,⟨Z876,(R u101 Z1941 101),(R u121 Z3138 121),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,(R u101 Z2304 101),Z3512⟩,⟨(R u74 Z467 74),Z1556,Z2487,Z3754⟩,⟨(R u7 Z723 7),Z1763,Z2788,Z3901⟩,⟨(R u90 Z910 90),Z2033,(R (R Z3210 u94 94) u122 122),Z3985⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R u121 (R u90 Z1271 90) 121),Z2361,Z3598⟩,⟨Z500,Z1584,(R (R Z2565 u52 52) u58 58),Z3787⟩,⟨Z776,Z1863,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3921⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z2138 u44 44) u58 58),Z3320,Z4005⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4137,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1386,Z2380,Z3651⟩,⟨(R (R Z567 u10 10) u28 28),Z1642,(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3837⟩,⟨Z808,(R u101 (R Z1904 u69 69) 101),Z3052,Z3944⟩,⟨Z1032,Z2217,Z3382,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1123 u94 94),Z2267,Z3445⟩,⟨(R u71 Z366 71),(R Z1498 u94 94),(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨(R Z651 u69 69),Z1729,Z2760,Z3881⟩,⟨(R Z889 u26 26),(R u37 (R u7 Z1973 7) 37),Z3178,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1225,Z2325,Z3524⟩,⟨(R u74 Z477 74),(R u63 Z1562 63),(R u57 Z2497 57),Z3760⟩,⟨(R u71 Z739 71),(R Z1814 u115 115),Z2799,Z3907⟩,⟨(R u51 Z921 51),(R Z2061 u120 120),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z3989⟩⟩,⟨⟨⟨Z190,Z4115,Z190,Z190⟩,(R u121 Z1279 121),Z2368,Z3614⟩,⟨Z519,(R Z1603 u127 127),Z2580,Z3803⟩,⟨(R Z782 u14 14),Z1868,(R u121 Z2938 121),Z3925⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R u74 Z2156 74),Z3325,Z4009⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4144,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1391 u92 92),(R u63 Z2385 63),Z3656⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1657 u92 92),Z2693,Z3859⟩,⟨(R u1 Z821 1),(R u37 Z1908 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3948⟩,⟨Z1054,Z2221,Z3388,Z4048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450453 ok2450453)
