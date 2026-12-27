import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2431716 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 62125695672337) (lf 139103053717709) (lf 3178761)) (node (lf 1187857) (lf 581699) (lf 128108608413863) (lf 3187075)) (node (lf 87421711769747) (lf 6241755205) (lf 132507057873125) (lf 131951865233436)) (node (lf 1368103) (lf 122609976533143) (lf 811059) (lf 139651399532616))) (node (node (lf 4630814725) (lf 30239925518358) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 10403094675) (lf 125907840344261) (lf 62129454227529) (lf 1105999)) (node (lf 121506572181645) (lf 909391) (lf 9298240007368016167084) (lf 136350985551916)) (node (lf 15637880997) (lf 123709622493385) (lf 8389615707) (lf 16913129596))) (node (node (lf 1122313) (lf 1556650) (lf 15101321437) (lf 3309887)) (node (lf 117108525670547) (lf 7896134315035445444742) (lf 136905372803273) (lf 16912449543)) (node (lf 14966579351) (lf 132506252353737) (lf 132507192090855) (lf 13422362691)) (node (lf 15772016811) (lf 6376087635) (lf 69826371108926) (lf 138552827412566))) (node (node (lf 112711552966797) (lf 2089151) (lf 486445941139456036) (lf 3195229)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 62129722712165) (lf 131951596797976)) (node (lf 11476967587) (lf 50583239802900) (lf 508967238280806448) (lf 16107724912)) (node (lf 3288719399) (lf 68725987057693) (lf 17249050865) (lf 139653412798566)))) (node (node (node (lf 1597573) (lf 417827) (lf 9298167940976811344076) (lf 3211535)) (node (lf 360314359609655304) (lf 1630403) (lf 1071984270166769830) (lf 10469212167)) (node (lf 10671579283) (lf 14832771277) (lf 130307900350637) (lf 100067101294636)) (node (lf 10847144907794593103878) (lf 118761685827734) (lf 2040037) (lf 14362992726))) (node (node (lf 13221601413) (lf 104465954168982) (lf 140202699612375) (lf 3244331)) (node (lf 1677893651) (lf 125908377247941) (lf 128108608659657) (lf 14362001415)) (node (lf 6375596059) (lf 1958095) (lf 9298240007367613317292) (lf 13087719478)) (node (lf 127554490237064) (lf 136903762026649) (lf 8389615725) (lf 123159530176596))) (node (node (lf 9740205138888510980100) (lf 368669) (lf 6913040483) (lf 3227975)) (node (lf 954848892909928580) (lf 40136939708425) (lf 9150666052579048063176) (lf 85772107743256)) (node (lf 1843359) (lf 8855446076609906966672) (lf 132507192058031) (lf 1695939)) (node (lf 3288703013) (lf 122060556427418) (lf 1153061708313116862) (lf 131956428636256))) (node (node (lf 253959) (lf 17114325167) (lf 15906709733) (lf 3244383)) (node (lf 118209782145171) (lf 1794253) (lf 59930565189677) (lf 94568469331996)) (node (lf 3020202019) (lf 14564368581) (lf 141303419363537) (lf 16913031292)) (node (lf 4228243495) (lf 105181121531399715726917660) (lf 17248952545) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 417813) (lf 1826911) (lf 3326223)) (node (lf 14026940553) (lf 55531042054213) (lf 1908841) (lf 12214255623)) (node (lf 1286173) (lf 13758931085) (lf 132507057823917) (lf 11543371820)) (node (lf 12282355879) (lf 119311441764553) (lf 1876181) (lf 15302516836))) (node (node (lf 73735) (lf 12416639129) (lf 9371954918371161129118) (lf 3178813)) (node (lf 1946361877) (lf 8412634141899923931268) (lf 16175145191) (lf 15301640199)) (node (lf 423372451913875478) (lf 53331750395921) (lf 69826572574823) (lf 117659958689846)) (node (lf 1400875) (lf 136903761928345) (lf 141304224653533) (lf 136353669906516))) (node (node (lf 10268844169) (lf 1564735) (lf 6913024035) (lf 3244363)) (node (lf 30238247673875) (lf 468418346611163144) (lf 7449960547) (lf 13087473688)) (node (lf 1253521) (lf 6107619411) (lf 140203773452463) (lf 14362894422)) (node (lf 130303739125925) (lf 53332555816989) (lf 17249067261) (lf 126459138850916))) (node (node (lf 1302673) (lf 17114325151) (lf 61029942616135) (lf 3178861)) (node (lf 1677901844) (lf 1794243) (lf 68727060930637) (lf 109961632350236)) (node (lf 6778298373) (lf 47834326425623) (lf 1085498367919587536) (lf 13893173320)) (node (lf 11745452199) (lf 121510733455517) (lf 3195139) (lf 11745452199)))) (node (node (node (lf 1409359877) (lf 34638307680279) (lf 53332690001951) (lf 3162395)) (node (lf 5570207763) (lf 55531042021381) (lf 66528037642343) (lf 1597575)) (node (lf 10537361549) (lf 1695823) (lf 139104127590605) (lf 123156845821996)) (node (lf 12416508069) (lf 136904298930391) (lf 16712016057) (lf 16107823216))) (node (node (lf 1122439) (lf 1515673) (lf 53332622934096) (lf 3326269)) (node (lf 5704458261) (lf 98530627489893313900199942) (lf 132506789388489) (lf 16107044871)) (node (lf 1826975) (lf 101553901283135817486237712) (lf 69826438324271) (lf 131953610063926)) (node (lf 11611234467) (lf 9150593986187708924056) (lf 69827243663423) (lf 125358687682646))) (node (node (lf 95117487743109) (lf 1432213954964602910) (lf 55531981545509) (lf 3342673)) (node (lf 47832446984211) (lf 8560262142083443769540) (lf 15906726059) (lf 117657945423896)) (node (lf 2617548835) (lf 51132995625029) (lf 1974385) (lf 15302418532)) (node (lf 129753983303820) (lf 68725987057749) (lf 17249067249) (lf 139653278580836))) (node (node (lf 1433735) (lf 2105529) (lf 495453140528414790) (lf 3285391)) (node (lf 10268893321) (lf 1679437) (lf 59930162339885) (lf 117658213859356)) (node (lf 11611185285) (lf 51682885550102) (lf 1007715) (lf 126457259802696)) (node (lf 16040452263) (lf 123709890928797) (lf 3285391) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 1369121227842879504) (lf 121510330736797) (lf 3211529)) (node (lf 3288473609) (lf 680003) (lf 131407143297191) (lf 3219847)) (node (lf 10671595675) (lf 7315497029) (lf 139104396091627) (lf 136349911810076)) (node (lf 30239724199971) (lf 122060287959238) (lf 679987) (lf 14227767375))) (node (node (lf 13221568645) (lf 34088551759894) (lf 123710025195735) (lf 3309863)) (node (lf 10403111059) (lf 125908377215173) (lf 66527500738633) (lf 1695879)) (node (lf 990878240020267148) (lf 1712335) (lf 8855504637150434525356) (lf 138550008840236)) (node (lf 15637880969) (lf 136904298930389) (lf 8523833451) (lf 17046683727))) (node (node (lf 40133852209157) (lf 1556634) (lf 15101305041) (lf 3350935)) (node (lf 86321931657349) (lf 8486430125394151096454) (lf 16712081641) (lf 16912539772)) (node (lf 14966841503) (lf 132505178546321) (lf 140203907735787) (lf 13423370312)) (node (lf 1053937981860438178) (lf 14967087323) (lf 140754603065566) (lf 139652339056726))) (node (node (lf 918820095555379332) (lf 12819292335) (lf 468429893160960036) (lf 3277149)) (node (lf 100615985504407) (lf 12175328519692063703106) (lf 68727060930667) (lf 136349643374616)) (node (lf 11476983971) (lf 46734747664404) (lf 508967238012370992) (lf 16643981379)) (node (lf 4228259887) (lf 68725718556749) (lf 17249050849) (lf 136355548954736)))) (node (node (node (lf 1204359) (lf 417811) (lf 8265136760400524181660) (lf 3244303)) (node (lf 1187981) (lf 1613893) (lf 127558852591782) (lf 10470088732)) (node (lf 14698143899) (lf 15906513101) (lf 139104127639725) (lf 11543273516)) (node (lf 11745419427) (lf 999917878962077846) (lf 2040021) (lf 15033172047))) (node (node (lf 13221798021) (lf 101167352037526) (lf 122610245099679) (lf 3178801)) (node (lf 46730922074131) (lf 117111747289221) (lf 15638257893) (lf 14362402902)) (node (lf 4228112407) (lf 1712209) (lf 1957999) (lf 109963377180726)) (node (lf 1044936279761125512) (lf 136904298930377) (lf 8389501021) (lf 125358553464916))) (node (node (lf 9731907717) (lf 1024045) (lf 7181475939) (lf 3342663)) (node (lf 954848893111279748) (lf 44535120437257) (lf 1925227) (lf 94568200896536)) (node (lf 1286297) (lf 5839167571) (lf 140203907735727) (lf 14227767363)) (node (lf 7315267629) (lf 1810525) (lf 140203706269886) (lf 136354475212896))) (node (node (lf 385055) (lf 17114325151) (lf 15906676933) (lf 3277151)) (node (lf 118209782210711) (lf 1925325) (lf 68727060930661) (lf 100066027552796)) (node (lf 6778298403) (lf 990910679573102740) (lf 141303419347177) (lf 17046683715)) (node (lf 7449468967) (lf 139103322218715) (lf 9482770506747171700960) (lf 139654620758136)))) (node (node (node (lf 1597603) (lf 303125) (lf 53332690034775) (lf 3211543)) (node (lf 1712273) (lf 46734143692805) (lf 62129454243941) (lf 12214919222)) (node (lf 6241361947) (lf 15906611405) (lf 139104396091597) (lf 13892943916)) (node (lf 15503581351) (lf 136903762043093) (lf 138555109966036) (lf 15435874383))) (node (node (lf 188423) (lf 16711622839) (lf 1843297) (lf 3244349)) (node (lf 46731190542357) (lf 8412670172895966150788) (lf 136904835915977) (lf 15301927012)) (node (lf 1302683) (lf 62128917192777) (lf 62129856897071) (lf 123157516910646)) (node (lf 58827026554915) (lf 8265118743802991411352) (lf 16980484317) (lf 138552693194836))) (node (node (lf 13490069641) (lf 69823216672815) (lf 1876069) (lf 3260747)) (node (lf 30238650343447) (lf 468418346611146760) (lf 8255299691) (lf 109961363914776)) (node (lf 1843353) (lf 5839151123) (lf 8855513644349823500462) (lf 15033172035)) (node (lf 95119165653132) (lf 68725718605909) (lf 141304358969585) (lf 131956697071716))) (node (node (lf 1433745) (lf 140200551833759) (lf 57731273252903) (lf 3309933)) (node (lf 13745371906056) (lf 1925315) (lf 68727060930605) (lf 10469629980)) (node (lf 10773348923200854310916) (lf 51682885648454) (lf 1153054011731837136) (lf 116561655005256)) (node (lf 12819226795) (lf 139103053766813) (lf 3227907) (lf 12819226795)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 69825498701855) (lf 3195163)) (node (lf 1812127763) (lf 97926090784102505085681668) (lf 62129454243913) (lf 13422362631)) (node (lf 14832345243) (lf 663631) (lf 139104127590573) (lf 125355869110316)) (node (lf 11208532105) (lf 136903762043081) (lf 1153058409375531192) (lf 16643981391))) (node (node (lf 1237127) (lf 2039993) (lf 6510329948) (lf 3211583)) (node (lf 5704491029) (lf 98531217785703672605851654) (lf 16175145189) (lf 16107233392)) (node (lf 10671579287) (lf 132505178579145) (lf 69826438291503) (lf 136351656640566)) (node (lf 129204227498147) (lf 1794139) (lf 69827176546398) (lf 126458199326806))) (node (node (lf 95118293082253) (lf 1564855) (lf 57731139018789) (lf 3227987)) (node (lf 47832447049751) (lf 7969930299079227113608) (lf 16040943787) (lf 123155503644696)) (node (lf 6644080675) (lf 46734814781461) (lf 62129856946257) (lf 15435874371)) (node (lf 1062944631225090188) (lf 53332555767837) (lf 17249067233) (lf 131956831289446))) (node (node (lf 1433759) (lf 17181425848) (lf 495453140528414758) (lf 3309935)) (node (lf 14563877001) (lf 5436448837) (lf 110016382146554406048989228) (lf 123155772080156)) (node (lf 15369347237) (lf 122610110881991) (lf 1007699) (lf 131954818023496)) (node (lf 16040583343) (lf 139103322218701) (lf 3293443) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 1369155862660481040) (lf 139103053717661) (lf 3326217)) (node (lf 5435957257) (lf 811075) (lf 130857454854342) (lf 10200743943)) (node (lf 10537361555) (lf 7315628109) (lf 132507057873069) (lf 138548935098396)) (node (lf 56628540137507) (lf 999917878962077846) (lf 67076786634802) (lf 14228774996))) (node (node (lf 10000375941) (lf 855785096552431766) (lf 140202833862875) (lf 3326247)) (node (lf 84672462880915) (lf 117111478853765) (lf 66528037642313) (lf 14227767303)) (node (lf 1302559) (lf 1695943) (lf 9298240007368015970476) (lf 139649520484396)) (node (lf 101166211170440) (lf 136903762026697) (lf 8523833435) (lf 17047347326))) (node (node (lf 40133852274697) (lf 12752076954) (lf 17248821469) (lf 3178821)) (node (lf 117108525670533) (lf 8486466157489704943750) (lf 16175145161) (lf 17046683655)) (node (lf 1302685) (lf 132506252353681) (lf 132507192090799) (lf 1695811)) (node (lf 1417261) (lf 14832853147) (lf 140754603065534) (lf 125359358771296))) (node (node (lf 253969) (lf 12819292319) (lf 486444291670442020) (lf 3162463)) (node (lf 118209782161559) (lf 1695949) (lf 62129722712109) (lf 138548666662936)) (node (lf 93469629776035) (lf 414377900465750036) (lf 508966138500743216) (lf 16644595832)) (node (lf 7449485359) (lf 51132995575837) (lf 17249018097) (lf 138554572243056)))) (node (node (node (lf 1335431) (lf 3691405331) (lf 9298167940976811344028) (lf 3260687)) (node (lf 14026940557) (lf 46734412161093) (lf 1071984270166769830) (lf 11543085063)) (node (lf 14698111123) (lf 14027432077) (lf 139104396091621) (lf 13087637548)) (node (lf 12282290339) (lf 122060220711062) (lf 2072805) (lf 15034081376))) (node (node (lf 7231862348606289805445) (lf 104465886920854) (lf 140202699579551) (lf 3211569)) (node (lf 46731190509587) (lf 125908377182341) (lf 136905372803303) (lf 15033171975)) (node (lf 6375596055) (lf 53331750395977) (lf 62129856929895) (lf 13893025846)) (node (lf 127555698213000) (lf 123709622395033) (lf 68727664902236) (lf 126458065109076))) (node (node (lf 10268778629) (lf 1024029) (lf 6778806307) (lf 3162443)) (node (lf 1237015) (lf 468418346611163204) (lf 7449976939) (lf 100065759117336)) (node (lf 1286289) (lf 6107603027) (lf 140203773485287) (lf 14228676692)) (node (lf 3020201997) (lf 53332555817045) (lf 141304359002353) (lf 138553498501216))) (node (node (lf 9961593105864873607174) (lf 12819292335) (lf 1062977070777794724) (lf 3318163)) (node (lf 6715326495144419672198) (lf 1794255) (lf 62129722662989) (lf 10469531676)) (node (lf 3020201989) (lf 1761367) (lf 9445818464107210014928) (lf 17047249022)) (node (lf 7449600047) (lf 123709890977949) (lf 3162371) (lf 139654889193596)))) (node (node (node (lf 873787397950718084) (lf 3355738132) (lf 69825498701915) (lf 3277079)) (node (lf 1204243) (lf 55530236715013) (lf 66527500755045) (lf 1597447)) (node (lf 6241361941) (lf 14832738445) (lf 139104396091565) (lf 116559775957036)) (node (lf 15503646887) (lf 119311441764505) (lf 2039929) (lf 15436734566))) (node (node (lf 319495) (lf 12416639129) (lf 53332690051153) (lf 3277117)) (node (lf 1677893637) (lf 1630279) (lf 16712016103) (lf 15435874311)) (node (lf 1302679) (lf 53331750363153) (lf 69826572574767) (lf 125356540198966)) (node (lf 1342097980676988962) (lf 9150593986187843240088) (lf 140754468831452) (lf 139652204838996))) (node (node (lf 13490135177) (lf 69823216672799) (lf 59930162520133) (lf 3293515)) (node (lf 47830836387863) (lf 114912455614601) (lf 4501501009324950700074) (lf 13892780056)) (node (lf 1843345) (lf 102157552558725185994768402) (lf 9372026984762365821102) (lf 15033983072)) (node (lf 129753983303844) (lf 51133398294557) (lf 17249067257) (lf 136354743648356))) (node (node (lf 1695889) (lf 1564857) (lf 61029808365639) (lf 3211631)) (node (lf 1677901832) (lf 1925339) (lf 62129722466349) (lf 13892812828)) (node (lf 11611185315) (lf 51682885648406) (lf 1153054011731804368) (lf 123158724870216)) (node (lf 16040452267) (lf 123709890928845) (lf 3252619) (lf 16040452267)))) (node (node (node (lf 4630585349) (lf 34088551858214) (lf 69825364451415) (lf 3326235)) (node (lf 5570224147) (lf 97926681079912863791333380) (lf 66527500755017) (lf 13422878792)) (node (lf 121506572230797) (lf 647239) (lf 130307497500845) (lf 126455380754476)) (node (lf 12416508041) (lf 119311441666201) (lf 8523849851) (lf 16644694136))) (node (node (lf 1368199) (lf 16711622809) (lf 6510329936) (lf 3244351)) (node (lf 5704425477) (lf 98531217821735768159698950) (lf 16712016101) (lf 16643981319)) (node (lf 12819095707) (lf 132506252353741) (lf 110620845065368920025317422) (lf 138550679928886)) (node (lf 15772000427) (lf 6376104027) (lf 69827176546366) (lf 131955757547606))) (node (node (lf 112711552868493) (lf 1564847) (lf 59930162274341) (lf 3277139)) (node (lf 84023517438318590189256710) (lf 8560226109437932765320) (lf 130857723322538) (lf 125354526933016)) (node (lf 3615787041520735256611) (lf 51132995510293) (lf 508967238281003088) (lf 15436636262)) (node (lf 129753983254668) (lf 68725987057741) (lf 17249050873) (lf 136354877866086))) (node (node (lf 1695903) (lf 1597507) (lf 468430992672604198) (lf 3342703)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 110016824881924623630434348) (lf 125354795368476)) (node (lf 15369281669) (lf 122610110881943) (lf 1007667) (lf 136352864600136)) (node (lf 1071961176664260774) (lf 123709890863261) (lf 3326211) (lf 1071961176664260774))))) (node (node (node (node (lf 1335429) (lf 450611) (lf 139103053652125) (lf 3162383)) (node (lf 5436219409) (lf 1614019) (lf 130857454854310) (lf 10201653272)) (node (lf 14698127515) (lf 14027432133) (lf 139104127639781) (lf 139648446742556)) (node (lf 56628540203047) (lf 122060287959190) (lf 2072825) (lf 14362001487))) (node (node (lf 11074117765) (lf 104465954168998) (lf 140202833862871) (lf 3195179)) (node (lf 1220629) (lf 125907571875973) (lf 132506789404901) (lf 14228185172)) (node (lf 2080595991) (lf 1827023) (lf 9298226494919463764140) (lf 12214362166)) (node (lf 127555698213028) (lf 119311307448473) (lf 2072701) (lf 117661971955796))) (node (node (lf 9739988966106397196292) (lf 1392794) (lf 9445746397716005191888) (lf 3211591)) (node (lf 954848893111279762) (lf 1646665) (lf 16712016073) (lf 17046757502)) (node (lf 1302681) (lf 8265082710607389065360) (lf 140203907735783) (lf 1597519)) (node (lf 7315234859) (lf 14967070875) (lf 140754602934462) (lf 126458870415456))) (node (node (lf 385041) (lf 17114325175) (lf 486445941139210276) (lf 3211615)) (node (lf 118208171532435) (lf 1679555) (lf 68726792478821) (lf 139648178307096)) (node (lf 1351717) (lf 50583239688212) (lf 132507192107217) (lf 16912449603)) (node (lf 4228243499) (lf 68725718556701) (lf 17249018081) (lf 139654083887216)))) (node (node (node (lf 1335443) (lf 417829) (lf 9298167940976408625308) (lf 3293455)) (node (lf 1187977) (lf 55530505183301) (lf 130857387475110) (lf 11543830572)) (node (lf 981871590655615122) (lf 15906480325) (lf 132507057823949) (lf 109962706092076)) (node (lf 15503515811) (lf 123709622509781) (lf 2072789) (lf 15301640271))) (node (node (lf 1105927) (lf 1515703) (lf 8265145767599913156766) (lf 3326257)) (node (lf 5704425491) (lf 7822338331541218279556) (lf 132506789404873) (lf 15033491552)) (node (lf 6375858207) (lf 62128917192781) (lf 69826572574827) (lf 116560447045686)) (node (lf 127555698196616) (lf 136904298930329) (lf 17249050861) (lf 131955623329876))) (node (node (lf 13490004101) (lf 173731159048220) (lf 7181492323) (lf 3195211)) (node (lf 17044108140563) (lf 468414498119122952) (lf 7315742819) (lf 10201096216)) (node (lf 1843357) (lf 5704933395) (lf 140203773485231) (lf 14362001475)) (node (lf 7315234853) (lf 68725987057755) (lf 141304359002337) (lf 139653010145376))) (node (node (lf 1187975) (lf 17114325175) (lf 1892455) (lf 3342687)) (node (lf 1253401) (lf 1925327) (lf 62129722662957) (lf 13087506460)) (node (lf 6778363941) (lf 52232641470535) (lf 1153054011731837160) (lf 13422420040)) (node (lf 4058562945784431853606) (lf 139103053766869) (lf 3187075) (lf 4058562945784431853606)))) (node (node (node (lf 1089541) (lf 1499191) (lf 69825498701911) (lf 3326231)) (node (lf 1543675923) (lf 55531042086981) (lf 57731273498697) (lf 1105987)) (node (lf 10537361557) (lf 15906480269) (lf 132507057627309) (lf 117659287601196)) (node (lf 8486322024707295297670) (lf 123709622509769) (lf 16712016089) (lf 16107044943))) (node (node (lf 581639) (lf 16711622839) (lf 53332622934096) (lf 3309885)) (node (lf 46730922074117) (lf 56630687899719) (lf 15638257865) (lf 15436144742)) (node (lf 1564831) (lf 62128917192721) (lf 69826438324327) (lf 126456051843126)) (node (lf 11745468587) (lf 9150593986187843141784) (lf 2089087) (lf 123159664394326))) (node (node (lf 7379382255801213173892) (lf 1432179319744348190) (lf 59930162520101) (lf 3342667)) (node (lf 47832447000599) (lf 128107668906183) (lf 16040960235) (lf 116558433779736)) (node (lf 1008893188419813520) (lf 1744981) (lf 9372022478413690945710) (lf 15301640259)) (node (lf 1062944631225090188) (lf 53332555767885) (lf 141304358904033) (lf 138553766936676))) (node (node (lf 1302663) (lf 17248542905) (lf 61029808136231) (lf 3244399)) (node (lf 1677885448) (lf 1053962173398220994) (lf 68726792429645) (lf 116558702215196)) (node (lf 15369281699) (lf 47834259308566) (lf 1153054011597586640) (lf 125357748158536)) (node (lf 12819226791) (lf 139103322218709) (lf 3260675) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 34088551858198) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 3025491222364862709779) (lf 117111747322053) (lf 66528037642341) (lf 1695751)) (node (lf 14832345229) (lf 778319) (lf 139104127393965) (lf 131952938975276)) (node (lf 15637880999) (lf 136903762043033) (lf 8389615723) (lf 16912449615))) (node (node (lf 1630343) (lf 16711622809) (lf 6510313552) (lf 3277119)) (node (lf 86321931657363) (lf 127008023060679) (lf 15638241481) (lf 16644104312)) (node (lf 14966579355) (lf 132505178579089) (lf 110621361574202983892762670) (lf 139650191573046)) (node (lf 11745452195) (lf 6241869907) (lf 69827176415294) (lf 136353804124246))) (node (node (lf 95118293049477) (lf 1564831) (lf 486445941139456068) (lf 3342675)) (node (lf 84023517546408279781031942) (lf 8560262138234951729288) (lf 1941613) (lf 126454038577176)) (node (lf 11208532131) (lf 50583239802948) (lf 508967238281003056) (lf 16107044931)) (node (lf 1433647) (lf 53332555702301) (lf 141304224686305) (lf 138553901154406))) (node (node (lf 927837191354318982) (lf 565315) (lf 495453140528185382) (lf 3252619)) (node (lf 1270064574955225115) (lf 7315529805) (lf 110016824868412175078228012) (lf 126454307012636)) (node (lf 125905692565637) (lf 119311441649815) (lf 811091) (lf 138551887888456)) (node (lf 62125695688749) (lf 139103322218653) (lf 3350935) (lf 62125695688749))))))
set_option maxRecDepth 524288 in
private def p2431716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd247fc3ed037a246c0ec435b86b60d7a22ac2db04960f2c2ca83570b4e23fc493892f0e121c6438784550e3624341dc86cb01722114463836702ce15ec1a5828b0b5a1c5c26f846d0e1e1a3c25d84ab0e3e0b0c1998383082210da49dc5d90a8e15ba22ac4a308a924e63558411070924be16d83570b2a24341dc892f007600fc35786870172231c1a583890d5524be2d38357081a24e40a6892e9273169c1ab8927126e20ea2c9c5111225156e295856e85b7092c2c9855b121a0f2c0a7824d0d921c0405c88bd06c20d9c0b3857b051616b426f84eb05b61bf2498c0b90dcd0b6e25f846c8347068c16d464d837a09021c5c2bf0715156e1258593058e0f2c486855b0e161c44384871f0d9602e4422836106ce15ec1a680210b5a117427184f10c9a0b8a2adc55b126e0f2c4988039007a1abc35d869310561acc24f84548ab7169c1ab89270796094449b883b04c21abc35d86c70b3a16f42d6855b10b124de2d38357029a1032496c2590c7f18fc036460d8cf218322c9c3cb0b26243449b892d007224e4029893092730f2c2c9890d126e24b401c85a706ae249c41d83cb121a24dc029892c926f1c2436580b9108a059c1b083670af60a2c2d684df08ba1c6c25c846c925b164c48685a706ae249c206814d125a169c1ab840d029a0f2c2628931007a1a1c0d48935817224ce0b388bc9263169c1ab892f881a249c08d814500fe06dc122492d898a20ec01e86930d0e06a405c8167108924361ab890c9257105c4774929878a090a493c2e505da1022486c5a71219248e103821c8b27164c491483184a223bc363883a8b27169c1ab8595098a20c42c9492581721b22159c2870565248e126814f0dd1248612686e8923f12bc2a38574923b093437544418882055440382710a96172248dc11d048d2466128824088ab081c22a884506ce0d8422e88df8af616b222ac21306b6237c1af85a908aa16121adc57f06b6118a48bc18111d5245626f846c922705ec236448d86520c94246491182ce12ec236490f91a201fa486c14b02a61032485c499094a1de2484c3c307050996295881484c70994131807e920f03941c34905817622ba481c329064615d2480c34b06ed23fe17382f10811103e1998564881b103c174840c81c7089c0c8807f01c608a247ec0cd08220e1a47dc4db038523e60ba81b903a523de0ba818f0372059247ac1930a92121a479c053035923c61a8841306e523be2ce85be91db1a042f6800091d7094410e48e983c2157a471c34b11c5239e02a81ac91cb035c46a48e38172231a470c0d101e5237e1ec88c711bb16b4109889291b7151c2424839845e20e246cc5870fd9235e18a80628caf195c17148d5840e0882469c33505a123460c88226919f02e407b48cd85220d8a465c05505bd0a4e24d8293119211f423c81850a5a2002464c44f08a22002463c3d906c1231615f8484918715ec1b048c181a603442fa48a78522229a45fc33305a522f610a858306c122ee208838c9173035c10f462b840618ac03646098c1201b245bc2b7116b112423c48b38a3e2252458c195044d22be1a58360915b0ccc21f48ab81d208aa328c65105c522a61a5835e914f112422f48a58522128423348a381762272450c291105b20b4231489f852220ca44ec3db11370a441b3489985160d9a44bc0b906c5194e0c682268bf30b8c2fc8652912b01840ee48938af211820edc1bd03b512a615f84a90915224625581a6911f00cc01a8220911b096c121463f8c1a19e431f488b8a0615b2444c5410909221e2628576910b0d0c03f464d853a193434086448bdf17bc32682e2910714c420b85c091031124230487f8d0617c243ec3370ac921ee12183c70b9521e609f83c7086121de1a5837490eb160c1b14873889211ea438c57d0b7d219e0db886690df07dc0d6486d8a621572435c2bf071921a632782e290cf09b41204865884e171a41dc25d1075218e20b85be90c304cc427c243048e04dc427485f84de08a242ec23f098e214242dc58f0e0909c6134827082bf06b40af81ae90b30f6421f485784b608a242ac17b035d214e128824290a30ec42cd484f83e601fa426c5150aed212e2a385c490930afc1c44847826e09ea422c2070429210e224849508c5210613385c4907f005441ec28705120b7a18bc1d303aa0c5c031483b84be01fa41cc19104c6089241bc2610b8d20d617082df060e0aca419c34b06c520c628883410bd215da417c2bf0915186e341861a905b15fc1b1482b82f612fc0d4482987b60d9a313c6830c4d209e11c81a48e9b1d3400a48258d4e1e1403f482382a61f12410c13f021d207e299852d103b01b417186090d06193a40dc4ab090d206609d80a301d9205e20b843a902b10442dd4813832a122a1f6c3fd07da0bda408c167035d203e03680490c0e1a04300480d8206090a405c05b03b9184632585ff80da17fc308480982c6065a403c14902aa01fa138c27100fd201625d81af012215da2fac00100da17c434186088be700042fa85f290070a5c400c00105c617cc33f86508bfb00042ff85fc8c57181c340862a8fff152c2e247fd896206540d647fb85220d7a179c2f300291fe606b83768fef061c299847a8feb0dd42c1821e8fe70cbc1ef843e8fe30f44209843a8fdf1fbc3e884990fa51fbe24f84950fb5) (ReplayFast.packedGroup 6 0x19ca4e0c5390b7926fe29785bc937b0f8c278c4f10b5926ee18d831f086d26e6141827f06bd26de4478690936b0c6c190855c9367011407b49b18a5a11e24bfc97712fe13b432e40cf8156033c07849af89da138422e86570bfa0d3c0558362935b1e84009800900221bba3a1c7850e85256628c89589357145428f89a88a33143428c89a98f32004c0048011002925663e987910a26004c00489588a37145428d49a78e3e143438d49a584aa094c30449a3825603c24b3c56512ce0cdc30446638602198a4d0c3cd0875267e2e885e30f9d267618d83210ac5266e17e82fb06cd146e28d87d28c6f000431b499986360c7c21e499786060d9a4cac32f07ae10da180c36106020d8a331c5f90cc60fa24c9c5e30bc21f224c5c98b083d2646141827f06c5263e2e885e10fcd26362c687d893170d341de83608c27184c06f49898c0e182432285f1069e0d841b183010539261e190831f0b75261614182850b09260e29785ba92cf15942af832f12cd260629a85bc92ff25dc23382970cb925f6276865092f714c42dd4979865610f24bbc4e1089611824bac34d079a0d824b9c52f09c2157a4b8c04101ed1d0e004874286ff0dfc115476980121da2018c033006203ca4b7c0cd01e51a5639680130012004434a496d81660f6c1b0496b8522118a4b4c3cd07ae195a4b3c52f0cb925962fd86490575258e2c687d492c314542da465f8012197a4afc415083620724aec34f01a2027a4adc7130e3e144c3b6c0090ed92566008867e92af0d3c1b048c989de2292434c819070d20f6197881c9013104415a83848edb0044009866c8ed3004c00886808e87004c3a14765882210ea3b0c66b083d1d7645c88cb04a210442e3465f802600443534611863a184415e45f580b6074a13ec27d0cbe17d2326c64d00210826104820b0be51d66085888c8eab1d241214751882a105c32b85f90c1617f422685848e9b081c10f4749821a0bc23a3c785037206f4004874380221a3a394c1b70372198403f461f8052018a0b9c8ed0be6187c32884f702e51c3603b883c802b1aec00a46af8d5e1d0a377c6c30e511b4634386d08d4f1afc38646958d261bba347c6a70e991a2e35586948d071adc34146818d161a0233fc6b30cfd19e636386788cdb1a3c33646658d3a199217bc6a305ed197e350865e8c8700bc3214289807e0a2213ec69704f91a6601e8808858b0c9416242c1864a0b02161c325058519863518660857b0c7415e42bb863a0aea15cc31d05710af614082bc85770a0415d42b985020ae217bc69905ed004e00982f68013002417b401180220bda00ac76100291d0e3aa80148e531da400a46d18da20052386c76500291bbe39480148d2b1d4400a46838eba0052340c6ef002919fe3ac80148cf31db400a466d8e1a0052332c743002919863a480148cbf1d1c00a46438d2a0052178c2f100290a26144801484fb09f400a42e785ce0052143c287002918e632186388c5f190c31746258c86189230ec6430c39185e32186168c0b190c30242e38cda0b8a036c66d00d9000633680008bef19e42fb43558cfe0d52324c67f0c91197634188688be31a0c2f8465b8d061982303c6810c0d186634086188cab1a0433243558cb60d52307c65f06a9182e32e835485c71954171406d8c1e01b2303c60700d917ee305806c800317ec00045f78bee0002460c033118111062f484408c9f0c843274861850a232241ec07d10c120d641e8834901f00c44074955898a23ca489c4ab1225076e28581da92a712544404855897621520c4c03503110d56141835486730c6c19c429d84fe0a7229ec3210a7914fe190853e88430c7c210441f863e107a14dc27f053501260188048808f00c402342bd806e0af215dc03705750ae601b82b881bf00cc06f40dd8066037247ac4b111e90abe14382ae80af00e402b434786460d1a1a4c323069103b601d80ec901307c440445538652154a0cbc03d032d10c6193843085630a1c158455586521552217c327085d0b1614482c485830a2416045578652155a161c289058523ee0fa88fa90f30c9c43c4819807620624a8c53110e5253e1c6878891970d2c06b837490ff0afc465460d8c1a01b2309c00110fe184a31fc52b0b95095e31f8256929b12ac242494b832607f22f8c5f10001252629885bc928f0f642d6494587b222f24a1c0e9045117b600081730bda1a0430f4447884e0d041cb844692830f6446f88c6927f0414121493d819a06041104937836e090233ac1b90481193e171853d0c9e1a0c33a445588220e0a222c22f04f50a4e1498455088903ae0758228888b096c2d38357081a08bc222827a81c708d40714455829e1152497c03b007a0892493c5430b8924762ce85ac923713ac2d6445585261154487c03d0076096c11644558b4e0d5c493829308aa08bc486c14d028a243a47fc309062615ca22ac5a706ae249c49b826287db02e445e42db8a2211b2149c24b052624840a784548593043c121429388aa0b6c1f683cb121a0b6c22a814f049a1b2437880b9117a0d841b381670af60a2c14885ad0dfa137c236829309761c02149c3cb017222f40b3836705160a4437e84df08da0a341b0834d069e1bcc376868909561bfc14982c9119d0fb6395891d0e5a1ca41f681bd123623fc0e984df0a0a14240b38739114a)) (q (ReplayFast.packedGroup 6 0x92c3844aef89462bb61488a5895d712c42ab4ae984961cf2573c3d906cd2b7e28185b49593017c0ee45998b7e07b42dd41c184ba0704120429395be1a4c3968a3b029a046c2cc85e50e760a4c3978ac915cd1666349872d1476046c0a68599159320ec0e082448b332b7c0a586cd07962b9c39780b90b32137c52d459995be2b9c39782930e76053c349872d1476046c0a68599159215cc2b784c1068d1666349872d14762b7c573872f05261cec18485730aee07ec2cc827a95bf1cf42f083ff080e2b7c1f986950b1a1cd4574816702de1c240ea880b09b615cc2b784c5068d2ba61e5873d080a1cbc0a583ed0d992b9e20183f10d292b7e1898ade95cb06842b74ae3836e074a570c1070485136626c824095bf0fcc56ec5030d292b6e20b89db087610f429783cf10790dfe1bf859a8a03143c28089ac959307ec1214a8f8a2e14144d64a7d837a14142a084dc94e7041c1e44751930a1d424f3c22f151d278614189e693b30a044f0495d81562572294c03d007e1222290c52105d614a23a8c31f0ea126264c889889303261c4c0499d94e6276240fc99d103d279e2bf89e6948b29fc53e4a0f8476283a506c9991489126e24d8a0c942b0c8450a483d863620f24f4c0bd13d109f6321827c92bf0c7c4af49e1863e2782486c22f12192a961178ac8853709fc14d484b8b9a212a4e2c6f3138929a62558a68916f124c45b427384e6286a4aec20d12b91d560058754914f125c4534a8d897e2a9251fc5d9151926ae25688da8c2300dc308495b8a32256a386c0710e19269e2578a3e8a33142c4d545078a0e146228dc51b134d25862f089608edb1c4c3b6465f8f3a197a502c03f1409187e188861e858b00fc16242c3807e0b0a56ac7a500122b524d8c34d069e17f43258657057226c256cc1bd048d2b5e199849b05990a5614a817108c52b563d28013002219e24b8c971035d2b4e224849708c12a4e12e824702c2070a3aac10d001e001417a87551526091a568c49b056e27ee4fd8376959f065456348cd81722332566c25b044d2b2e2c787e8905f065425b882e93c3105c20a89e0959309ec0a68262958f12ac2454ac58796226a561c5870fbd29560b58a54858300fc1604ac184c603ac03f426d832209b41134abf882e280a55ec4070b692aee2c3877e957305bc2778a88956f012c0d74a63893614c453140e981d20e324b5c497089225aa55ac1050245204e19a82d286ff204c0ca803f06fe0b02559c59d0b752ac613d826914752a661758a9886f7236c2a382c106f6170a557c03b007a08aa556c04b155705e40d74aa98b0e1f32553c5870e792a9602782a705b9243612d890c95470afc462826507052a860be81ae953f0c2c1a44a9d8b3a252254dc4c7075628b254cc2f508152a5e18782b2952b17942ee87e4952707cc0e14a9184b609ea547c26712192a3613487fe951713ac5444609934a182420d85be951311242498460950f057c0cb4a858b0e1b92541c4eb12392a062ea85e50fcd29fe19483270b8529f603f827114f704e42e34a7993e60dd253bc449092611ea53ac055035d29ce141827f06c929c602981ae85af121c16b848e94df02d402180f694db10942e3402380460aca535c0bb01621b5a534c17d02ee0a242454a678fb21e0445187b48ed31bd43b44a658af616ea531c2b7082e11e42bc85ba94c31e7428985030cbd297e0f981f702c9297619283270719296e46185ac94b30d8c52bc57f08bd295622e89af069a0d8a529c58108c129461e88a4f882a10ea526c6510c16168c2c249c78896271a525c4df14930f2c2da484b909609a40a1429b91da191414d4a478aa209a42e24a4583c610fc21d8087025e17ea521c16b0be5290605d889e9477053451d4a3f8a82231251ec541090d28ee0a2807e94730e441c148858a2205ec48981dd0052164418882ae8287247c0a188848ab71354262855a946f020c0428564946b099c13d4a33884e175c2e141438a8e170c0a185c49463021421e4a2f80a60b72516c23b0bce166a515c2b706f128a60a080ec944f035c15b83770b060882512c3d90875288e2c18376944313ac22f4a1f891606044914a1d89d6251a50dc1350451204e25a881286fb171c1be82289433130c2cd4a17836a135250ac5350a5e2072509c333093621b2508c18108fd283e25e817b035e202c236802300ad283627588a685a3126c15b82d09417124c29888b492a3124c4a848b78a6222da504c5790b59281e4a4857908f12816162839b0585280e199843c93fb168c4fe4a0186960dca4bec4e112f927fe29889490b82168c4af49fd8b4a20724fdc57f08f127e62d285ba907b0cdc41e49f781ae22e42c1837493eb0ad41bc49f38af6276a065c0b31139031e0638005019527c631b824e93df07ec2a949ed8fee23021c9c3930705279e1a5834f08fa17c432382b883e307c44f349eb82e208524f4c01b0429279e0b181c293cb0e641c149e381ae03c24f0c2b90c9219424efc0f111fa10ea4eec57d0b79276e20b85ba93b30d9c4ba828d1039275e22f857f06bd275605c836093a70cdc42c44d189a2161240fc5650abe0cdc197881e93a31dd415f87b6939f0d3c1b149cd8a8a15ca4e5c12d087527261a78584938f194422685f2938b1a24376881c930319744d28981103913ee27d89c385c6) (q (ReplayFast.packedGroup 6 0x25e19b843e80fb01f404b878904a2096c39683930e99025e03e809704b61cb204bc07d012e09440a98a5f0da9025e04b807d04a20c94194878d11061e5412d872d1246060424742ed8c72093a03ec49b0e5a0bbc23287a5064e01f404b8a5d0f120bb424684b70ee2054c55f878c85db1e5404b85310e8a1a7c0a9814b0f1a1bd4441841713b6294412a8253087a168c41e407d85da01f412180a30296043a193c49b064e2064121432785de0c941948327091e1e52193c49b08ca1e9419386d5012e14c452e87890c3e1e3420b8a788c3f053c37a8395816203c2193c6d50e5a0c94193894e863317f432542ef8936187c120814b0dea054c3c686990d461e44396820703020c941938923044203341778395070a1e141ce88a30ee10bbe3c480750f420ca41938b130f4a1cb41298255012e1d1434f831905de1a640f886a3038a054c3c8814b0f1a127c37a841714a210f419b883d0c5625ca30fc1810e5a1b5430f88e50f11187e1218325064e20641c6449b812e01d43d089710f4a08bc45887950a62126c0c08a771621126e11782268727033452e407580ea11943d24075812e156403a85b70b4e0e4c2f5824d029e1bd21c9c39316361cb21c9c3930f12093437a814b042e0c94193838d019a2064429874c8727167404b87450d3e093437a814b16361b5439680d70e9a0954129814f15b61e3204cc22f044901d647580750f1a02643c48a9b0ee21e6404b8589116e1e4203ac0970f321674298807513b61e2203ac325064e0e0c192832707261e143cc809700ea0e7c1cd877109361e4425e890309be13cc389817b141e11b430f81dc92070f6448e4799864a0ca43cc879491d71e9419483270baa170a3ccc4b509091ca602b81a48d470c94194894c8a4f0adc1b94465864e0ca413085ca86472a4c1214115822a10ea172c41710ed08462bd897a81d311340ae4099864a0c9c4f240978f3202641948323012e1794261856c81330ca419180970f3215c4248879d012e1e641918329097612c426287910f2a1dc42b985d90bd217843d2878d0f42112417682ef05ca11943c2809904960a543898527049a1da407482110cc305e456440e985ca0bb4177824d0ed211243a2869f0632025408280a5019a03a410a816b0be617dc33083cf07ba293420b8a2a8cc3167434f84a7923a13dc27384a681d30c941938207041e294c39685ab01d2205c3c4452785da0bbc17285270422030412687688a4f05e401281dc84231a8c03e80750cc21ca40ba81d4813302642d5821315a502662ce84490d3e247427b84e7052a08442c28099094f1d4421d446587b20a4444d821310850dc61b8847c872b0c941938395070507461488466812f1e6404b879d09862c620cfc8eb0481025e3cc81d1094e0bb428c8a8f012e14443c88b150f2a137c17782e512a6059c0e9824d0ed2017c123810502ca198204bc799012e2c6c0cf81810e5a248c128827a812f06043cc84a70a221e441768519151e074417782e5049a1da423280970e5911960ca825b0f2a0914224849502322bf204bc4df0f320bb42538519151e14443c885d90f4a17a43c682e505de09343b4856b03a2081c491822104a2094c1228105012e112c29383250646254c23084650f2a128c14588f70ee20b740278660812f0b9417682ef0f32129c28c8a8f0a221e4426f824d0ed207441228105040e16742d683dd07b20f3c3a2869f0a4e254c10a87950c9e025c47b85bb0cc2005c3a8452782ce04640e944a78f32129c38985e104961e82253c7130f320bbc19182e50652129c2ba87910a4e12c453f8794833f067c4814b178b0e1e820e8c79905da0bbc0e8851912b625640f88b1714ff0f842c3879c87c3137c0b7895283a31e6417782e50f4207441f0852692e30c9c19485ca87c30f84253c4bb12050f8626f85d90bd21e943c6859d0b22251c3c241d1894e1e643d084df03a214443c88a7f120617642f287a50f3a16742d6827907c21b544a9821312e129fe3d08799094e137c288856b16361cb4248879108921d1434f831914fe1e942ce84c509861dc43ce82070b0a254c453845f052a16b40b58213051e0efc1f086d501e2034406b83550bee293258dc22f15212c662f28902894f1e643ca84a70f222c6425881950919129e1778511094e07c42464b198e5a1e843ca879909be0bbc17284530a4e07442588329064615d458c87a50b3a0c9419385ad04f20f840d786d5008203d4066894f81ae253a58cc32511b50f8617682ef05ca054c0a5878d07c21da258bc795162b12c42464b1384c217442e44b118b1a1e42587c5d114fd2c362c487d69617053441d827a96130ccc2ae4b078f5602e436e4b05941625ec15a845491fb23f42df4b03937202bc2f84b0181721b8a57fc2070e7517d62fa867495fb07640e984df02ce118252fc207117117d60dc800d02ea17d41238a5f027a01fa57dc4eb08cd0ec61cf83b105812be6529821494ab02e44f58a5504292bde055895695e709841204af184ba0912149c72d029a1a4c41d8293029a1a4c396884e95d315d4185856e85270a4c57b8ae904f216d439e86930e5a28ec5798af095d31a4c3968a3b15e61c2413d85e115d12bde08386930e5a28ec579870909b21a542898ae895eb08ec13d4af3836e0914083811903b2145c282869495e3) (ReplayFast.packedGroup 6 0x113a2e7c6d5036e2bc2212c4250b9d2e9624f8afa883b02cc4f140d986962cbc20e86511002192406c82bb06ed2cbe1a5887706e603645974ba386ea0dcc06d8230974316ec2e081e313f92d6e25d8b5a86b70a44251882d015e02f41ae835a963300ec58c4b9f8d06125433f4b9d825a1d325cdc2b7093a11f2287c50f0aed2b5e56b86f89733035c3e04b978e1a01fa4f3c51f13cd0a8e262817b05460b6a45dc8bb14052c26263870e95af2c241bc47418b161bda140c28104fe1d0456b875a972b162c38a4a4382e2290a5c9c16b16750d761eb83cd06ba062a4adc03f071a1aaa091c08b0245146628c895b0a061c7a5b9c0b916e500b6025817900592c3658689638b0e258a586cb0d0fd12a9e553873a8fff01fc13887fe96830d0c44345d787ae2d02283c50712b2140c3e944478bae111a5c8c08100912e3e24c847a971b136c0fa855297170d341b043fd8e0a0ff43e64b77867e2dda52ec31f0f0d280652e87208f0f0c74500878690430f1c4104b8989b607c25c3c4111195261e4c3859d0f3d062e4b2846282cb062c0b24b6b820e2daa5c2c5ab06cd2dae5b5812296bb0c445ae4b838bea1a0a5bcc2a116f12e0614884a303a2084c52c4b7f8016000c3684b7d843a087c0c38185118127de20b89f6813702a404d80f096f720641e44b798a1e11b2227c44f08f1288e06b8a2296ef145c2bb4a23944622e25bac02b050d2c0e0b4880095bb144c56e4a8f806e00d423e428584fe0a143ab849f08c504a649f8682824f04a40938871043d0d9614b84ed06c926c61a589b0938f02f458141d18946074243fc4b710fd0c26184830b0b691fc64cc87f08cc71674331433186420cc217fc31b05fd259614289c690ff0e7443f4231806e2592072c23101c90c962298324925f145454745018a1a1402158c311056108d62c686dc81c708d449780e28cc7168c2d2857b0cc52dce52a8a588f3b0044004879c96e30fec28f85b496df147c34a4b6d84fe0a1422f4b6b80b6146a5b4c4c514ae06440d34a57898a29c403f436594ae0d925b3c49712c52d9626f895296c70a04142847896c307c4164c2f505912d7e010836696bb00a41574b5b8a2215da331c66311852d6641480f7003a0ce25abc5130b6919660f4847a86730d9c21f80f7010a266c16583390092181432c4b558c66093a401c16b10052d4e14c820896a328c407a4b4f84120d542c24b4d83022d2e02081a8969302e44224b4781a61d3203ec4b500f92d162858b43837a07525a0c29706cd2cfe1eb832f087d2cf64ba8800967717c430180489133226423646cf8b4a10542df4283850609fc3a588970d9d281e2988a06967317f43074b37820e0fcc1e448b5892a22d24e7c0bd13d5270e05789ce930b05e40d448fd91fa1d3233ec7670b3a261209ec241027a091a327c58d0e350cc641e853d0c9e19f419885fe85ff0bfc4e14b35854e11b2592c53116492cce2e085bf0b4a28524abc0af12ad04f609e810e9663140c3a149dd83c207944ee821c9387270c27e4223806600d411142b180520ac2597c31905752cb614b88a9060a119a595c71b05221c3a2dcc5850b7211ea594c29110852c9e0bc8678964b11ec2bc897a9647130c0d6421184220dd2590c58d0f892c7e02a8b1d854612fc16f4b19807203f2515c87714552c5e09583748fe30bbc3f8881c962b021c21e49a1882a2682588c7e715721c92515ca2b0ee5220e2c787ac844b24bc4418224961f163437e474f85020a0c3a7841706e52c2e2038ad496131bfc56dc2b70de12b26019803706f124161ed8904813f03fc04f4ac1882e28024b2c31d12c91aa6019803712021aa21adc29106b6226a558c1950962122a557c16b0be12a962c687de94f329e42e34a9382de1c6251ac009002628d248fc343123d29fe2c787b094f310b403f414782a2051c03f40e581ca215a4a6c4b10add12a64a68702864f12ac1ce82bf00aa12a442482df031e03841934a5d8a3a142432f4a3b847e0e7c2cd4a3580221b42519c0090022004c33f45c984a214ac20885c890cb176c43245cf8b9e170a514c16b0bf9283e2a6848e93cf142c32f49e58a561294584497187720e224a7c5d1146920260668808901b203403f494d87e6101c32f490d845e1d165578744916f22dc3e984a30ef523ae25b848a845b09bc11648b7894a127c3bb48918b1e1f7a441c19100fd213e2c687ec9097002400880130d1520ee008800900261aba418c01100260a1a403c0110026002434147a58552147423642ab88060aaa3d0c54714651e7600986648adb144c19d856c8f3300ec01f83888f2b16343bf4791825603d23c6c25104491e2651483828f0b10fc1de842080eb01d4585477180ea2ac22fac0750be91d1603a890c8e5b01d4560471380ea2a9237ac07513cd050e03a81428dab01d451d46a380ea212a004c0750011004603a80108c9b01d4326401380ea004a131c07504c509c603a8270888301d4220469f80ea20c2071c07501c5187e03a88068a3701d4427449b80ea20ea03fc07500fd1236392824b0fd90aae06282ab06d511965348890872702440d6437f8982166a194c0cd10ad0c9e1538286864b146c39185110fc90bf62c687aa85df10ec17e843c846f162c3d9407d846e0dfa03ac07d0f3a01d458b407d80ea1e8403e8b0f0f49)))) (q (q (ReplayFast.packedGroup 6 0x10143d683cb0ffe1f6c3c9875b0d6a16343e885870fba0fb41078310817f019c35b824d04961bfc38e811b0b9d019e03383a70fbe02fc3ee81298d6e093437f814d09362bd2033c7ff0fb60e9c3ef80bf0fba019c2ea87e1049a092c37f871d0b161eb41ec812902fe2a0c3e841298bea1adc094417f8bea1adc55a86830daa05fc57143a78caa02fe2df87ad11221de410987ff017e1fbc3ed87d10ef213ac2d083a70dfe1e4c35a8afb1412118400f83dd12ca02a43dd47798ffe1f6c05f87ef074e1bfc3e8877909d61f4435b824b15f21c740b386d50b9e04645714779977e16fe05f87d10ffe1fbc3ed877910ca16fc1d386ff0fbe059c05f87d102de1c7445980670d6e202c2858b6b100d202e1d386ff0d6e202c40645bf8ffe1f6c4ba882d052e16fa432c3a70dfe02e43ddc14b0dbd1de61ec84eb11ba10d2322c17915c510d61ec84eb14b50e9e3ff80bf0fde1f4412687df176e1eb408b87e10ba209845d343658bf6260c40e411781760f6c3ff87db10520a644518779115e1eec1b289751186255c3c9875b0d6a045c36f839d0ffe1f6c3c9875b0d6a10fc21d83370822106c50a85bd12ce241c39b411781760f6c1b085831186255c1f68311148625cc2978a0d0b7902fe05f8b34818b0e9c58f40bf90ca1bfc35b80bf0dbe02e42c687df07b2296c12584df13821c7205fc86500d7052c37f40678ffe1f6c0628b830fba019c03584910fde242c0bd80bf018e030e02a8239035d01ae03587e1018a1adc05f86ff018e08e45d885d1167902fe03386b7022d01ae06287ad014e1ffc3ed897500ce1e4c3ad86b500d62cfc0618435087e0f6c37f8aa50fa2243439b82070c8a02fc36f464581ee29542b2855d010628522dfc7930eb61ad44bb882d0ca20a641048214886b031403387ff0fb61eb403580c3167e16fc20b87bb014e25d43ad86b5066e10d450a88c306ce255c32285bc9307290c4bb46458fbe07143d680a70f261d6c35a858d0fa20a644b3873701ca19124b3c845155e2692322c7ad0eb61ad436f80c707da0444303ca4316a9030e35b80c3177516fe3ff87db018a1eb44ca806b014e25d43c9875b0d6a10ec21e83db066e1bfc5998a150b7627f4129890d0e6d01ae06287ad00ce1adc20d806b022e1bfa067ca430ca101ae1ed843a80cf03143d687ff0fb6029c3c9875b0d6a1c743228bc112ea092c3ef85d10fc2181c4ce80cf0dbe019c20d899500d619742d1898280d701ac323862105762b043dd80e50e6e211412a81690312248a033c6b50eb61e4c3ff87db019e1b7c4ce897500ce16fc20b87bb01ca1cdc4228b0302de05a40b685351311033e4ba80cf00ce16fc5818535142a259c1eb89e8960715742af843513d3072445e45bf932a16fa033c067177916fe50a8ba10abd033e4ba841b13462cfc07b80cf0b7e21c42d1821513d22c0a303c4ef0c0d26763ff87db066625d43c9875b0d6a15942ae81ff0402267420d8a02933b14bc4ce83d714292f065c187dd0ffe1fbc38e824b1549191638e80c5014e1adc5e080c700ea08bc39b8845049605bc3224bc18d6e08e403a82490dfd2ef6100896697072b0c0628b830d6e092c38e8bbb818e045e08b85ce97072b0c061c24b049a1c7437f80bf817e030c5c140c5818a1c742c7824b0fbd194e12d8652818b031437f8bb7849a2242591c22f10ad031606280c11705203624d893710192a1e24d880c906308f441847ff88661adc5dd8a870ef2131459186ff049a09243ef871d0b1e258428a8a99168215bc49b87ff0aad2c8e35b8bbb150e1de45918074976b02e444d4a878d6e2edc5dd8a870fba2ed425187930eb61ad45cb86df17821bfc5de87ad01720a441ad889b15da270c0e78a4307b22d525dec58f177a1f7c125871c97831adc5dd8b970dbe2ed412680cb177f220c3ef4b9784722ec2591c239098a10cc13a8b23088e2eec5708241038207d4574880696471adc5dd86d50dfe093412487df0e3a14545a08b96950f130c11d827b093601cc0478a87164529e61388a78977b1adc4e085cf0a2e14140838806977717845dcc7df0d6e093412586ff0e3a17d45dc868302f2017c57186d49773092c38e824d0dfe1adc08285ce976f1adc58d85e10fbe093412586ff0e3a219c36a4bb5976a1f42550c04d15412ed6552824d04961bfc5da871c8253016c02f849b02512ed635b851113831b542e781b702320762432c24d154919562c387dc8c8b1f7c303c58d0fa116862d083cf0b59111e039807b02ad110606980f085970984432429d8882111a00ec3db016603dc078882912ea230c21d8bb505960214069801d05f60a7432286550c0e17bc210825313812ed61ed843e97671f7c126814f0dfd2cf612687de8ca708bc3294b358b221eb2267c4cf0b09282650484608357015425b81aa8623127c05c83ed02e205ac5b9829712ae2cf2159c4bf166900a60148311056503860708388976309ec0a8849a9063130442840dd8442087409580dc8347068c16c42a5854a0a7c4184baf9246034c12c47fb87b21fea53dc0b113c51ffe1388a7b0ffd288e05c8a22975b02e444f4a2387b2226a2e4c0d7144627ec2e48378918f15ec4634bab882e232a5d4c59f09ce16b25d3c241171a1712536c3430ae927be20b8378926f097449b4425884a27bc536444f8a5a) (q (ReplayFast.packedGroup 6 0x9842e2403b80321afc261803d007200be11d81ac803307dc1038019086601bc01e80390d2e1a84017800d0006002c13e86810076093412488450d8619b40b385e30b1a2dc4359806302e205ac0ed82f7013e06a41dd83eb16fe02fc248896109be163c35d868f15da296434e829708b212dc033842513621b1c08989d484fb053c00c418b87a62e2a05ac5e30b6900ee05881530d0d0066006800b000600ec34780b5003207dc05d884502ce027a05ac0190006002c0068404813f00f401c882680770c4c00c800d0006002c1268404803300640068b7f013e000c00586af0b2a02d434783b9058e07dc46780b9108a006c07880d10d2e00bc01d8411144a28c4361858d17261aca01dc03b12b502d62c780b50006002c00686af0d86093434080190d56027c1c8869d049619b40c5827d05ae0d4435d851705520bda1a8c03f007622ea16bc69d001a000c00586af0076141435d8a030822256a13ec00d0006002c35780190d56027c1c8869d031609f4154c06f14e61044214869f15c109f644a81d5037a0bda0c5c3cb07e2100c45682f70d7614145a140b5801a2dfc00c86ab013e0e4434e81f714de000c00586af02ce2114054858f0d861a84017803b12b6164420886b308760bbc25183cf0b5625942304019801a07dc5bf80d701ea00340fb8b7f14be165404f836d076e006435b803f007a23aa00cc00d0006002c35781f716fe035c2ca809f06da0edc1da80b506ea106420887f9031619e413e801911aa094416386a103d211dc4078083010a158c35d84c506d200fc01c82dd0b8e15a42e5427d83ee11cc46a40b583ee0034001800b0d5e062c33c80d70b0622e41108251016a104420c836f04fa03d404180850552019c16b8591173d0b5e31f89fa8553027c01f803d05522b1c29585470d661aec24f856284fb1a840f4802f125902d60fb85831172035c11081e906a20d4c2bf800d0006002c357818b0cf20b1c1bc82d7030a2d441f7827d003202d4079401983ee006400d884487df1a5c01789a30f22006459d42d783d20b1c04f803f007a1a5c35086b70576192c32486250552151c35d8189158e0564359849f12fa1182154c03d05ad062e0fb80d7082e27bc1ba85830af608844ed84770a561adc25b8528813f027c05381f7001a0fbc5bf879913c61aaa04fc09f0f321aaa04fc06f00f201dc2008825001a0fbc5bf81f701ae062c001800b0d5e081c52f822103d2205c1548067030a29ec04f83530b7e04bc21d45bf8d2e00bc12c863d01e203d400c85f2813f07dc06b82070442061452f81e9007e00e43fc8375056e1064209869d013e2c74359859f816a27aa154c00d0006002c35783ef16fe062c40b867903ee297c06b8207044207a41288697005e16fc2a386bb055215ec1ba84110832104c2e385d10d86167c41e843e85530034001800b0d5e0fbc5bf818b102e19e41b6806f00f201dc200882503ee297c12885bf0a8e1aec01f803d141e186c21782f70b8e1744361824d0b5a1a0427584030d660aa41b5461b801a000c005858f0d86093457086808b7f00fc01e848e880300341f78b7f03160a7e05c88ae831700341f78b7f0006002c35787990d5607dc20080a701ae0f2c03c807700de1a5c350802f001a000c00580b9104a163c2c8836b0d861acc145820714be02c405a80a907ba0f3c125896504420944340866d15c209040de82f7053e1a74251818b08be056427381728b6317642e3440193c607da1f7c00d0016000c1f7868f0d5e16c420080bb080916c6006800b00060fbc34786af07b610160a586808193052c0644401807e00ec457893908750fbe00680030016052c340824d0627163c361422d8b121aca0fbc90f0d25027e01d803d001a000c0058679045a1a4c34b802f04b218f431d85f30c3602a4068809e817f01bc00185e316e216d40ee83ff00c5012e025898480cf019c3e38153017d04a62e285c7025223ec1204129801e208412140bf9772220c05f8bb8822f02e41488b8515dd02fe2c681f70dbe02e409487d1062602fc4b0871d02de211408b40bf8fa2019c3e386df0bc602fc3ee80b902521e4c3ad86b50fb61fbc2da84df15f229640b8816b02de0a5c22c871d045e2dc439b8807040e0eec21287e1022605fc461895712e614bc4c183a78b7a078c26a86290369044e1ac85850b46198c400811312b90c4e3e881f700ce1f1c36f85e3017e1f7405c83130b6a137c2858af902de1c72189c5e315be1fba0fbc0670f8e1b7c05c87930eb61ad41e583fb07d6201c265858d0fa205fe45e83671716255c0b888028253019c3e38bb30b1e019c3e381290bc62eca094c7ad0dbe02e403387c70d6e04a413d82150c3e059c46781f700820692094c20715221cda05fc5870fbe04a403385e70f8d01ae433814680cf02fc36f80670fbe0934035406780ce0f2c0bf840708020c5418986ff0f5a092405d871d117a059c0ee417f817e1b7c03383cb0d6e05fc08882490e3a0e9c40383ef0f5a02ec45e816704722ec42d881d5036e051a1d3c067037a142c5a281d9004e054446b417f8dfe02fc3dd411b84b6090208bc22f0e6d02fe05f87df01de019c1e587ff0866046c37f858d0fa2111c0bf87dd0fde10ec208858f0f5a2a6408b855316261f820bfc0bf1585046e05f87df00ce101c1f988070996) (ReplayFast.packedGroup 6 0x121c2f08503091215ba07cc2530a6a23a44914067949222f2001c0f90f52000c3e6806702fe2c6c399419f832a08b4115804112dd05fe05c817e826b04d4076417f8d5a1d4c3c5884502ce16343e2816f0e32258428a83cb03aa05fc1b388c30362112c148845d0ab61dd207dc491092a12da033caa90f9603e400187a90f9a1f240338733033e098407d419f8e661f2c3e786ad0ea61e2c0cf8b2113aa15fc05c88c312ae2114103849f02de29540b5817f148614bc1d38972833f02e442282070d5a1d4c3c583cb0b6a16343e2849f02de273c0b58b730e320a5c22c850b0a3e044c1dd883a81f703ec3db8b870b8d03ee05c884502ce03bc2e285c7085203ec2a78447107616344598a930f8903ee10380b90d5a1d4c3c5858d0f8a295442289cf119e03c45c0816b01ae03443db85f10da2180c5c840678f92000c03382670889019e03387ce81f3000c36a86da81cb0f2c4b040038f9a264c4cf80030e66019e11787cd04b6089c07c86988007000c36d87a900ce010446740679552000c10382170f9a019c0c0821d04a203941f7824081cb000c36d820715521f2c3d481810442035c3db80d1019a08743e68993133e1ab43a9878b01f60b3c072819e859f02e44228167040e264c2f086ad0ea61e2c3ba84c90b1a1f1424f89cf16e605bc4b3828b0e32020416e8a9f06920c340ee419f95521f2c3e68b81164103ee212848112e1019e3d486db01721f2c4228167040e264c4cf86ad0ea61e2c0d48067090a10943e2877514aa2bba033c4910f521b6c05c8845040e1ab43a9878b0a62014403380e594aa2c82033c5310922081c35687530f16157c2ae80870b1a1f1422489cf0fee2df412a862a80a3073c0e4855e80071f344c985d10f522aa403380030e6603ec0728051075209040a581470df606dc124871881f71ccc103818107de067a072c2390e260692001caa90f961f344cf89930ba2019c11c80e50f6e00bc3ba805501f606b425f87c51572000c38c40fb8f9a03e60c08951164100be2988499056e284401740678f96019c0c9814680cf186c2c687c504721ea438687330e26019c3ba81a501f20a4411c81a50082014416783a9056a090c0a580fb10f21bec1c28a410f6d1c4e0b388450176052c37d470d84722b3230dc49f164106fe1cd8b05080a186a0dcc9c3017a25920b2c04511a504f60df8164801f003c0dc85f502791bfe126824b0e0217d438f439f849a1c02064c0c90b1e09041d48293029a1c02064c58f073e03242cb406b8e1a01fa001c00300d51bd6001880c8dbf000c54346d580062e5a368c00314f11b1e00189c0853b000c14e45cf8006173a152c00305491b0e0018b748d7f000c5d846bb8006295a35bc00316d10c9e0018326828f000c0a34075800601d235ac0030ee10dee001837a8d67000c396468b8006291230fc0030e25184e00186f48287000c0a1459780061b52294c0030a5114860018748850f000c14342f180060bc228dc003107d0bce00182f285cf000c17342638006098a138c00304e1126e001851a8753000c24d407f800601fa064c1b701910e7e3808293849a1f92064c5910a4102fe001861e80f308bc56640778b1a1f4a037c0330c2500f637582930e7100ee20d843a807313141a18a2e805f0adc24e853115a203343c68a0680331e241c4400d94960d9a005c3d909d6237c3fd40038016000c006801901921abc01c803d005e131c332806f0da201dc01d87990d1501de00c8597005d01be0068003001603243578039003200bc2638665066600f425e867f092201e403b806f017e0e7c1d4868b104a0adc01fc291059900f600c803f007a11cc1a8401980321afa237c46f171906ae2378ba680cf06ac033428188de0a02355c46f15ad1a8e44480668d432b3c033469f9562019a193c32700cd1a7640d80668d3322c40334697923e019a349c94d00cd1a1e3d080668d0721fc033438b8716019a232c46500cd01f603e80668cab20bc033463f94fa019a31dc86b00cd189647b80668c372a8c03345c9958e019a2dfca6900cd15a6523806686f70dec0334557910a019a2a9c46f1409154650f80668287050c033454d918a019a2a4c9a700cd151e51e80668a8326ac03345298d46019a264c9d100cd12de49d8066896b23d403344b39296019a258c91300cd12be46d8066895b212403341938326019a241c48300cd12062408066831f063c03342bf857e019a255c54900cd123e2a880668917153403344898a82019a0cac19500cd121e2588066890b12ac0334473896a019a212c4b700cd10162598066880312bc03343ef88de1a621e9c46f0aa5065e2378196876f123c033436f8912019a1b4c48700cd0d4624580668627121403342f788de1fba16bc54700cd0b1623782c4858711bc2ab42a988de132213ec46f058508b63fe806683ef12b4033403b80761acc25080190d7e0034001800b14c60adc33c85d503ed00ee00c86bf097a00ba01cc03b0d7500be01e8039003200bc35f41f7845a019c2e481f6845b006435f803f007a12d424540c980321afc06483990f31032600c86bf0d56162c00c86bf001a000c005868f01920eac1d7869d16fe02e444f822c8193003400580030d1e006435f8153153628b45bf869d097a2eb435940bf80321afc11e858b0006002c0648b18813f))) (q (ReplayFast.packedGroup 6 0x105c29e867b866e10f211ac18f05e1039611a816f0d96039421d45b98b1e1eaa08ac11510890dbe0c0821b13ea0dba29ec41715920db43a78abf04622e8c47889f308eb0bbc50a406d882e035c1bc82b504460864110818104220dd42bd89db0a560dbc129825515922d44036867b0c4608c42bf818902b2280c248853d099a118424284870fa5084611184170422035c10c837506f208842bd847713b508662c1821906e90cc6198822086e3105c2bf847506e50cc61b885b884230cc4108834b0446105c43b8ac10432086c23a85b9092a241411a86e102961c0211ac2cb046911d62bc847513b50846111841704210cc6111841706620846108849904362c92198c58f0dae0b2c3d74223882e218c2d2822306da1d3c2e085a30fea036c438821d03d615ec1b98477066210f2293c41706da0b1c29386ab0af615fc431821b17351e3611783210f1a09ea3e2c54104f51d862ce88ef0b7a087c297812d0bf21d823ddc5ef0c0112361178195159912062d3824d091a1204383475b892e1d6a3dbc49b021201fa3d6c25b111a1ea6051822f045112062fa85cf0232041459384808a1b17843d4850d0b1e1ed42da83cb0b1a1f640a58931113514363d484df0a1a14543ec872502de163c3da858703a21faa3d4c58f0f6a16343ec87a90e4a05bc30f814b0e7e2d2437347a98f021ea41a186f48f531ea428188868f5317843d487ad16ae2b523d6c107048609d403a47a987e62c2a0e5c563039615723d1c26311a21aca3d0c4b50b2d1e7e0c981ac860f0b8418382de8f37109c1cc83828f330ea4120479787d60fec3a1479384c609ea3c8c0810e6d1e3e26383ab0b351e36001826283e707740ea808b026e07ca3c5c149000601fa3c4c51316611e1e262856e8dbf2b7c20581c10dbd1e0e1a082e08ee308ec2f2877100ea1bda0f9c1f300fd176e26285da8ef3109c2e3477580a606a23b8c5870edf09343d9475b84f60dde00183a886a719dc29e4123820e048a168c3c7085d06ee0dd850b03a9033e2858b6e80870adc19982d106ee0de40218353083217cc2fd40bf817e033a0dcc0bf0371007605f801c822702fc0894365817e0d9206cc0bf01b11d4e05f897c862302fc188435d817e0d723a4c0bf10011cde05f8b7c8cc702fc3314733817e27f2396c0bf12c9095e05f82568e3b02fc4d84719817e2952315c0bf0c551c4e05f8a4c8e2302fc4b44609817e1822386c0bf13fd1bee05f892c8de702fc4f646db817e26ba368c0bf13491abe05f881c89f702fc27d46ad817e25fa171c0bf05c517be05f85ee8bf302fc2fc465d817e197232bc0bf0cad17fe05f85fe8c1b02fc306406d817e01b2328c0bf0ca117ee05f85fa82e702fc0b946a1817e218234bc0bf11811a1e05f880e8c8b02e410a461b96021ec22f5c6a1032a22ac16045df8642177a2f4c3330a62284c0e585628a6714cc0ff85628bcf02fc33486670c92197415c844e8bc70afc51c45df87f616d22edc3410aed0d6e0c780b4807f00fc1ad43a784c20e9a2c9c4c5059d156e09b8a1a81c30e74070454f8bca20c21f8c3f114e510ce25d8592886310cc2f543b988660ee21dac4330769055e2198156881710cc2054409886610221d9c43307650d1e2198346869310cc1a4442f886610c2206c433085d0556219840c8007055400141498292000a211c42300050fae1f5800282a7054c001438f871e000a1cbc39700050eb61d680028887110c0014345868a000a1a0c3410005109e2138002867b0cf400143f587ea000a1fdc3fb00050fe61fc800287ff0ffc00145418bd2000a1fbc3f700050ebe1d78002895f177c00144978bce000a1d1c5db00050e661cc800287430e8c001414f829e000a190c5e300050c7e1d08002863b28fc2cb431b8912222a05fc0bf1332000a165c5e10da902fe05f814f0de6092449b8710816b0afc1a8403f816a1e0c4cc8003063e1e1c01f898705961e8a01fc0b50f06125c3cd831b063a00fc25282cd05220c8205ac0b509be125c3cd803f094a26d205ac4970f3600fc2528999000626d42a784eb0f3e0fdc05a403f9332000c163803f0f2e121c2a087a30d0e12ba2a0c4970f36261c18e831b0b1a1e3c25182cd0522163c3c144af858212ba1d5c3ab000513260fb85d30a820ec42cd4497892e08ec01f84730992166c2c587830ab6000c1cc8a5c8993169c2ea89870f450a7611e85d510a100fe01f84c900060a743cd861b0ab70c7c18d855a8c37162c3c144dd89d6157201fc29d0f36162c2c487830f1e2a6c01f876e89930a743cd84978b0e1e7a01fc31d0636125c01f429d89ba000c18f831b053a1e0c264879f0ab70f6421b429d853a11242a7c5910f1d137614e84490f1e16343cf824d029e1bca264c29d08920c862c6878e853b0a743c7849506410a7614e879709320c8214ec321093a1dbc14e858d130d0a763d184c90b221e0c14e8a5c8993000c4dd858d0f3e0f642c8878286430c741908478865b0cb41ee843e819f033c27d448195c6165a223cb4116ca1a5a186ca3f0da1000e18686fb049a000a186c30d0bea165c2e781050232191435741238246126a222c4c514e90e9e2ec8a3f0b2e04a21c2cb6102350c3638c824b00050b3e11c88e681c30afc070422d85ae170a115c3910959000e3e6858f000506c624484dc82ff) (q (ReplayFast.packedGroup 6 0xf8a132c26506421c8c2a0871f07461c941c582b514161fe438d438b84ca0e0c2a0871f07461c9419087230b3a10444bd426586420e8c39287230b3a1d14384854d04ca0e2a294c529037d1ffe3bc800304e11ff607d87228ec309543b047fb88a62cac414440d829e03c405986e8827f04fc2064529892a127c294871e8ff303ec39044d38932207a268c4d309a11fd6212854c8fdf255c2f889c716be21123b0c0d3024e106c09842d1827e0b42253c68d0e1606fc3a2870901f61fbc103859f094603142ce84a7079e16ac3b047ef81521f7e06880f08fbb2ea42d684f70cad1d862ce891d07ba1cb42c284611452183a320c72d0e2513ee3ee8722896f2dec1c342ef8e461d1438481bf049a0c7437482ef0e490c76126831d0dd103ee07d80bb0dd202e41f3c14b0d9503ee07d89410fb90f8e2af87df0ab908361038a5f0ec103ee07d86cb049a052c3744173841a272208bc1530d9503ee08b818b01f5045e3f7828b06ce2b9c1f3814f0dd103ee1f181bf09be1c2c07d871f09f605cc3f0811682e70f8c38580fb09f61d143848ae708ba211207dc7450e1203ec2ce870b07c617e4335865d0d1a13ac25b8a9d12f6095436889e313a6107a07dc1bf0e4a03ec38f87450e1213ac25b84990e160f8c17186410d1a21142d58af706c20d9c2bf80210fee05cc0c28baf11a912de3a287090e36137c24288450b56059c44c40fb87c61c2c32884df0ab213ec07d8487096d03ee0df80fb0bb21fd42628117822e1c3a3fac449037e19242b7852b08f2045c3a2870913c60ae23f7c4e70e36138c38f84df0e8a1c2448888448e8b08bc3a243e387c6265a3eec14f12411d1612d87ef0e8a1ba41268723129e1c943ee894304521c5c066827b05ca0c823f7c74515221f74374824d0e460c844828717159a03ac1c247e18a82176a3efc0870c551f7638a858f0e46243449047db830221cc0ca479b8b1e1c52390c5910e29132624f85910e3512f6212835a88ab290c32843b1895a1f741c141bf8e422e5422a87db0e4612f40df870f07621c7c00584c8847f0a2c48a41bf8fb61c8c25e87210baa1c942ce823f07621c7c22a879b0e2a238c38b8589037e1c6a3eec141085d1e6e2c58720897b1c8411d87db0e46093403a86e888ab1c8422a85870e45115639084970f361f742cd8b0908aa1c843cd84970fba166c25e871b09d611cc2c588a70e291f7639085890e420e6438b83a10e2a0d2c1d5870f047e233438d479b84761c8222ac721092e1c7c22a87170732153e11d8a1888ab1c7c3908497047e08ec261859b0f1e0e8438a834b0b122cac44b423f847e1b2a1d8c5e50e4108fe1d88721047e12f438d8449098e130c38f84910b161c54595858714421c8a1d7c4550b7508fe39085870e4208fc1d7872309922e543cd872508a60f643ee871f0a9e17945958a3b11521c5a3eec3d915051e6e2ea879a8993132439043b18e420ec4264c5890e350ec6390823f08e60ebc2c587150fb61c8c1d8870f10ba132414e872489930f64390859d0bca246c38f43b18e42162c38a823f08e60ebc3ed872300161c7c26487250bca166c51d83b10e2e0c4c20b852b15650ebe39083af092e166a3edc5870e411e6e11f885d0b16162438787150e361e6c23984c90b0e166c38f872300160eba3cdc5890e36162c38a885d0e1e09f42c387230fb61c5c3cd8a3b0016130c38f47db8b121c6c42e870f0b161c5444f821312d50d5604e80d706a91e8e58a862a831b08bc3d1411b81c601e408d87b10322063456547d184f610c43c542c9871e0e2208dc11b0fd206440c6c24d0b2e1c0a08dc6e3017206340c8822f1636165c3c5806b02361c0c2ad808b07b60b240e189330b5f16bc0ee42c984b6090c16480a310ad04ee09d83c88f9b092c3f44699845e098e0ca84250d3208bc47982628f07131402a83ad0f0500ae01c802b0d7509be1378241048620843e647cf8b221ed23e6c46f0b951f2e0268aaa8f93092c3bf40e382a2038a3e3c4171649038e13180e28e9f1ef43a787c28d571aac3de874f92a21ee2355c417164a1ebc48287008cfb0f0c206453d913a1dea293c3fb07d626a21c5c0b5071611de0c08475819a2352238c59105ed0bbe062814e8293031417786c906e21bdc001814900fe163c382824b126e1ba21dbc2ed0cad0de610980f086e3035c05c80f085df03140a942238b221bda10cc58f0ded045619086d481cb168c26840c5822a093411182110296105c10c8ab304961ba40a381b70a5609441b684b3058a149c07286f1018a1bf208ac06d0446084410b8207136e19f41298255082e052c0a3843b05de10f438283d1022a059c1bc87e5076e0dc411c84450efe0adc5cd821b13dd0ede3f281670472121c0c981a686f3105c19b84750e66276a10cc21100da0864198c7b3120a052c3824219849a084440b83d902961bda108c219049a0844364814d0dea092c3654211882e0864559852b0446035c10888d506f20adc0c082b5076d086603684170dca035c46a837506f206042bd82b513b614ac23b83b68423105c06b8b5106f2105c10c825304aa08c41b8847108ee0cc2072c417044608641b884950662086c23b837880db105c108806d0a7a039420b843b0596052c38083db0b1e1eba072c6e101ca04543d086c88a7b0844111825304aa) (ReplayFast.packedGroup 6 0x113403a82390dae02a42f8829b0c420bec0c485651246080436842fd8f6a15a42cb42ef8b1a2ae43d542ed8b1a1eac55c8773084a17743d885d10f6a0c8424f84ef0e9605bc060846105161604226890d042a1cbc00f806d01f21e9c2a680b50d0614ac0c086d70aba157c46a80870d2d0a9629882b90c961924152886d0abe021c19785ff04aa1c32152c4e509ea27644fc865083ff13d42ae4123801a163c2c387b102461cbc3c6861f045e253c2f087b50f5e12942f4848c82471ec4352874b024617442f083210f6a1ebc17e81cb894a0ccc0b784ef12ee030407c8565051e08040e0c95f1405048e3d8812307e6101c0e08742824701d411c86d7040e1a943a585b50b1a137c3d5816f094608542cf8ad308c2029c0548579089a112c09185f30be21e2433b87af029e0ccc0e58565040207fc304853e837f064c0d240fb82361cea060c16f08cd003607d879b001a02e40df80fb01821c3c152871f0bc2163438d812909be2b142da42a58e8a1c2410380c10e1e06fc00680fb0e161a3432782778e3204a2006c3e7001909964ba8748825302e457740fb8e4603ec38a85910e4613ec00680c10e1e052c365871b0252129c38f831d0e4904a6060870f09f60ccc0df84a50e461d143848207001a052c365868d0e36167c275840f0b42157415581e5088203dc022862a801b099438a86e90176030438780fb0e4606fc2c6871b1656128c3fd8363064215fc006845e822f19a410387f3115a280c1e886410841030608b872304ee030438b87450e121a34103824d05de1ba438f814b0d96035c15281290e36167c27585a101e20aae10980a9141211841ee872c825304a439042a5837e030438b811702521c5417784c90e3d09de08b84fa82531ff408bc1bf01821c5c3a28709025203142c78715022e1d1438480d7081904a609487250ba2163c38a87450e12081c06087170eba045a094c58f0e2a1d1438480c10e2e1c9448286e90ba2081c3ae83e68227104c59740c181820e4438a80fb0e460e74365839706da1d14384870b0d1a044c374821b0e4a1744130812884370f6c05c8207003a0fb43b0859f02d620a44ba8af7067210fc36d85f308b60cdc07c85fa822703041c8871501f61c8c1ce86cb072e044c2e885e10e4a1c7c07d87230d1a1c2c0df87450e12044432780b912ea1d8410382a5093e1c642eb8253049e0f8c31a852f0bf1044e08880c107221c5407d8723073a1b2c1cb81bf0b1a1c6c089821b092a127c38f8549166e1db428c8abc843702e43a28709040e03ec385868d0c8a175c4ba821b15ee181a10dc7450e12081c322816b02e202e407d87230e161a341e585b509be296422c83590b0a026c2d188370e49026e3a4809b12b9044e3a28709037e02e407d87230b1a1c6c08882070e161a34208811305d20be455e84df0a32127c220864502e205ac4ba8a5908760d6410d80ff8e92195c4ae861d01fd086e34684d107c6077c2cb411381f61c8c2c6871b02221d1438482070e161a3408983cb07e61db426589cf017219140b58b8b15ee175c3a4411381f61c8c3a287090e161a342da8113078e214c15241138e8a1c2410380fb0e4606fc385868d0eda1464265831105da1c42060c2770e2a1ff415586cb04ee1c54060821b0dd2193c05983070b6a0f2c1b3811308ba019a183c4df022706fc13b87150182086c37482ab0d96193c1838449092a1d14384846102ce117c14c829701661c2c346820702d60c8c4b683610ffe0f540898724864702cc163870b0d1a278438e81810e3e03dc2628b4a860f09dc155864f08a61d1415f8425095a006440c80050936014c41a42ab81821b5210dc14b0d960aac0a782770e2a02e43a28709040e163438d81110b4e1c2c346821b0e4a095412786330c62186410a897501fe2574521421b84a21d1438480c10b1a1c6c13b8715017214a42e2852b0b2e03c42b4821b10e50aae0a586cb0e8a1c242c6871b04ee1c5408885a70e161a34152c0b9040e087c10a80d10c0d09de2c782650e8a052c060827715c20904121810310320e1c0a78597085e07d404f42778e46094413087250b3a1d1447e870884cb1ba42c7824d0e45030606087250ba21c8c490826501821c942e8872301f61c540df85d90e3e1d14384870b0d1a052c3658261127e090c00c859110320afc38d83870932112454584eb08221fdc10985a108821e8c26940c184ca1d142db83070e3e1784391824d0dd2052c060827704860b4443440c1860e1c7c2f0872301f61c5412686e901820bd41f8810715c210ac191825d0d750306183871f0bc21c8c07d8715049a1ba43a2870906b60704152876d06d60aac05380c1108a19b40b3813d0b2d0d6e07d871508061db40e0c1c10b2d0c1e2e085b704ca15641c58307057e1d541d8430784ca0c1c15f874500310c1e1ad82bf0d06038402a82390cda1b0c18382e1156e0d221c5c7450e1206fc2be8499071515f60df85950b6e09942ac843106da0b1c3a287090e161a3412a82530c9e1264298857d14151706132836d058e1d14384870b0d1a124425f84250e3614c422487f70716282c12a857d85720f8c32484e109da1d4c4ec85a512f50e2e29889490afa281c10f88090b81099619083a30a821c8c392871f04ca109429884910e8a1c2434684bf0e3613ac54e825504a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa6405b882c804b0eac1bf400d804a00320bdc17b001908b6116800c838b1f2c0064123838a048a067c0cf001906ee0dd800c874f07141d341f383e60032007c00f001912c6258800c8097012c006457d8c4a00322bcc63f0019155e2ab800c8a9324dc006453f96b60032016c02d001914f6571800c8a5b279c006443388660032151c2a3001914a656c800c8a4f07145c44525968a0032291c7a50019147e497800c8a3b2bf400645198cea003228bc1c50ea91456556800c83e307140f845118e8e0032285c64d001914264b0800c8a0b23e400641db83b6003227fc867001913ee42a800c89eb213400644719056003218bc3170019016e02d800c80b3016400641bd837a003221bc1c50a49108e285800c88331424006440d838a148a02fc05f0019070e0e281c283af075c00641d983b20032030c0610019017602e800c88131474006439f8a3e00320eac1d5001907760ee800c86c7141400643398a2e00320bcc515001905d60bc800c819305d400640ab87720e1a03bc0ab11c10056064870105260d8c370807701921c042468739002a02c442280f70036163c3d783db067100560648321073e1ef41b186e1002a1f8c03b848d0e72163c3d7870101662114078824902ce0334006858d168a1f4c29385b509be146409484230c761dea1cfc3630dc201dc24687390b1e1ebc064841d0e010d8e0648701052600543f180e30e7201dc06487010b1e1b543d78321081202ec3de882905161634341853d0fa501de1cf87e501921c042c787af04920e7c3f2840d0dc21b541b1832101d61ce4064870101760f6c422882906c2008420c877b114601da20cc167001a103437082390d720b1c02a817b034a1f4c0c0816b13c10d8e00a87e3073e1f9420686e10daa0c840648701092212741b1877b0f5e02ec1ed88bd02ce030a1cfc0c9073d10360648701052610343f3898f04c206aa206c0150fc60324380875f0d72163c3d780eb0e72086c21b43d384a21e441d4421b818a086a1b1c01508e21f8a0fdc1fb07a5032606487e502961b840758739040e163c3d780b9042a03241b187e48193032403a8015081a169c218814e881b10643f2824b081913c605c894507b2233c00d8338883316dc064898f0d6903260a586e101921ebc05c8419049600340a788c7045910663f2814b0dc203243d780b9045e1ce4103821506c705342c686f508321f4a04dc0b90af6168c1b183010042026a064c58f0fca13c406486c689e3092c006436983420da21d8c5f5001900561d8823b0e02005424b8074802b13ec11d807509ea2a5454083d909e20052206c40d001913ee2c5840489eb13d411d807489eb2a54125800d020a173a278c59d0b5a092c26f866100190ec62c3829283db098413d41b7836e00320e9c5d1076100960e9823911aa03340a58151062e013401280fc83d707ac0f6892289cb04bc5ce44d183a60032264c5ef0ce213fa253c5a3137d11e6038849a802b1bfc00a44778e0a16841ee89c488b71b2406b86f8887b1e1421e413f90f604fc2e542a5889214c450587f7065e0ae4152864b0c9218bc3a9855d0abe0cdc101407b80e601ec0ab4447898a111c0b3877481b3081c24f89cf12ee2cb44a98461089a0362227c437029e1b2221bc2490837003449b878a883305bc006441588021532209c511001907962b281e50ab905ee25f817b0185103649b8596845b251c26f86c682630b5c116841112f215d2093c41b04aa272c09381308813263c0628320880b1dc43d7440380260024008828887fb035c48043fb87360afc20284ad08ee0d421f8c41704760fc4465873c87e32434382859501c61b9405883f1161a162c3d9889f0efe24143c743f1892e162c1f3c9050f650efe42283bf01ed0e4e0bd800c812315d45748347072601cc048815f82be065a1eac2e705e210221e6c3cd07f60ff21e6c9ad07fe1da21bdc419162d0d7e1ee84f086072bdc298832f089e11e4503847f0afe11440f4803b06c20d7c41e80b70aba0c0c3a442db85b60032021c2b702ca289c06b8185030e010a0a1c5d303ee28fc0a1837a87832ddc006437f8bca0dfa1dfc04110210ec611c814704d209ea1c5c53107c50e162c38704821f112414882970e3903ae2c6822f04b6089c0c08b1b0bba046c486894f091a17843c682f701d61d3c087800d070a1f1c1248700870b2c443ec410f96361784117825b111a089c0c0894f0bba123408d82f70f1a03ac0c8890d0ca601ac2ad838b0b1e1aaa075c22f04b6223411381911636243432986b301d6250c0878385011614840bc85ae87171774040822f01c62b340c0848d0bc21b9c4c7876b0e0e1f643d680b10cf2043c00b8aad07760aa453b80f70fe60b1c29687bb00910d6e27484f90cb90c8e191843e86b30f041df8436865f10544fc4323877a10f218ec3cd06bd0c461af834f069a1d22183c1ed0cb108fe1ec894502ce296c11f8ae6808f28dc02342fd840221f2177c49f0181084610886d88247163c09142ed8b0e1ec2091c123001a0bb43d785e10b1a1dc43d587b102de1e8424a82ef07fe16d426f888085df1ebc3b985e10b1a1eac17784df157a16d41f98b410dbe1d0a177c16f0ee2254c3d842ed82461a943a5800d05da16343d5816f09de0bbc2c3861f0f621cbc24f82fd108a03e42338461003e) (ReplayFast.packedGroup 6 0x90412181b7021a042403f850b00ba077205bc04b0dee02762c7809c8157012c111404d884a015425e80e10a35012e089804b02a61b22025c113009a1c1405b80ab0e0e16744de804b0dda1a2405c818b091a1bac106884504960944129825502ce1e2c07b8193036e01040fe81d5035214ac26f849107c5044e005804d0e0a02ac383859d016e287437e85590862012c24286d5124a08fa055c04d0e0a02dc02581130d9202e405583d915ce10d452d824b05161bf426f84b08157044c364826100960e8c2e3877908221be446580aa82270134382804b049605440a38271091e034a04fc5d9013d02de05b86c9009a04c205bc04d0e0a13c402687050e02012c05b824b04ea1e2c25580d3836e12ca05bc7010096121c05b84ab0f1502de2a08575068a0ea43e2404d80960134055c48d0dd501b60898748809b002c381804b0dda1a2410380ab05961b540e9870106421c1c03686f9009a085405e80af0b1a1bf424f803f06221bc41458682809b012c0b3804d02de2c3a026c23902a2051c0db81bf009a0c5a055c2070d9202e410a85a70dda1a242c686fd02de093c31987df1485012e05b87050496002c38180b70e0a1bb434481330d9202ac2ce804b0f160f64278843b115a251c24c8b3f0606138c4ec404b8156002c38180b70e0a04cc36480b901e2033434481df04ba06dc41c86eb108a034c0b381d509be012c3808499071502ae0058703016e1c1409986c9017203c4376870704c202ac1d1878b0ef213fc22d86ea815702e40c583d909e2238c21d88ad09322cfc2f380aa826702dc098c23d0e0902de2c686fd016e1c042f086d501d61b24015864502d605bc09840df89fa0b8c33940b78dfa02dc2e8870700161c0c24a832112a206042ac86ed0d1203ac375806d054a0b1c1488b2906660aa40b38b4b05a502de37e86d501d61b2437580df14ee061405b816f026502de005870308921254376868908c6254c05b810f09be16d41e589d4826703ac37580df14ee0614098c0eb0dd61b5436485a70dda1a2405c817101e2093c068863681bf14ac298809f0e0d002e11d800b0eb50276125870480170e1404e86f10b121bf4012870100161d0204ec5890dfa131c1c2858b0dee0f64012870109d6027448e8706813b175414e859b0d920e6c47186f88127083c109824d047a1b242ce8689049613c407880f70036024c378832d008a037c04e83cf149d037e2ce80c5082e07cc495409d819a1a24376809d0b0a037c0688b230079037e0ad872d0bd9027604e860f0c16185c31785fd0bfe17e406f820503660564129853903dd024e109824d0e0208f436480f70036010427886f701e2083c0b3824b0b3a1a2437682a3098a1bf40d7807b02d608bc2d685a1007a0f740a480d1148617dc320407b849a13dc27385a90b5613ac34486ed049601ec10580a9042a115c2c2809d01e101ee5278651041210ec05f83ed0ea101c6117848d0452254c06683788097092c126836306721da428c804b0a42090a025c24b083608f403d824b06c6093419c87690ab20094381823d0d92104c37e837f0056167c01e83bb09be1a24376813300e204e40ab80810732012a038c24b06c6093419c876909be0f242d883cb123a1202025c24b049a156411e800506fe00f428c807101260ddc02580ed04f206040cb857511aa04c4295848308b612041c6859d102904ce1258363049a0ce43b48559004a1c0c11e86c908261bf41bf802b0b3e00f428c83bb09be1a24376813310320f1c0ab808101260ddc13c83990aea012c0c08197090623541c6845a8733124424382ab12a6112439b80f102d60c1c34b437f84960d8c12683390ed21464446875909fe148403f822f06ef09ec2b58514847b092c0fbc549028d07ce2cc8256835b08bc0cf412d84921422055c12d084101f601287eb09021fb42f0850d0e0e09242c681790a121f642c785490f6a02ac03e85db07d61e0456a82910af214940b3884280fb12043f685e10a1a1c1c12481790a1215242c780ab00fa102a055c2eb061223fc575857680fb12043f6850d0e0e00942f0824902f2163c075873f0a1203bc49483c304a20ea452f874d16821f0c06680aa80eb0cf4287402b840e00f2012c23b035a00ac03e8075004a15642c58a23080901f601585e50b12093411e407586ee1f12012c02b0ab201f41bf83a5080a00941ec81f70bca06b405c824d00ea22bc37c41ad805617940d6824d00ea1b2203ec02b0bca093403a86f0805700ac0128abb0bca153c03e802b0ab206b41d08399080a161c3728bad0f81023e07586e480fb1654586402b8b2a2c3404784670bca161c261802b07e21f0405c81f70efe165413d81f300fa0efc55341f3914e25ac26f816702de07ca233c1ad150900ae01588d88767161c1bec4810fd908f603a86fc835b17940a1c23d0d7d023e2c58770805728fc3c5823b0ba628fc34584c30b12050c16b802b011e057a0a1c5d30b8a09c40a18345098615d20a1c5d30b8a09c40d688410476130c0488142835b1304536415f82be06b20fbc39b06fd050e2e981f70286166a139c16703b900ae119858b0a9e038c1338143147e0df4309855304e6055c1d98071168200e40158a9687571a140718690815b0d3c056836086bb0a64087431192ee119c416846309da0d742268310816f)) (q (ReplayFast.packedGroup 6 0x47608e80028207040c00141018202000a08cc119000504160828002853b16dc21842798b6e10ba13bc5b7058509ce2db855480fb172c03e42718b8601f2137c5c700f909ae2e2807c84d30e8c03e4267891601f2130c26b00f90976134807c84b710a403e4259885a01f212ac48f00f908fe130807c847b099c03e42378a9601f2116c54300f908a616b807c844f176403e42238b9a01f210cc5d100f9083e2ea807c841b15fc38e420b8dbe048a0ddc25313b9032606481ba840b129445f41fd869a0c720f9c4ef05dd0166243879e805b0164016418b88a6062a0f7c4b916f106c628181b083db05f415941eb804a29820f0c5630abe0ccc279877e83bf163c3b341d38dc600943704035806600d446a869083a325d410a882d16a619420e5c451171d017602e807c838b0fbc0eb41a5890e0712055c42700f90036071873510462114006807d03a602aa006c4c70faa038c39a842502ce124402a8239018a14c43dc8051073a06940c083ef001906fe36e8333087e0f6c05041b38b3a06aa086c5b507fe04320d5c24d045a000a0d0cae1000501ae2f08179032215240354191868615da0c5c5070a021f920c3c7c1018a1cf20adc3f30005053e0db878a825b0934005412382460fac0a7812d0005052e3d380d70e5d04fe1f585b48253137c0944133890e15da091c4af004a048c248813314c2176c2bb877d067a197c5b3817e8267163c0918559026605fc09f851312b21e24009800900220a240bc84a30cca1a7c3c18add089e05260b78b48827f04cc0bf8123092212bc2ed85770b1a0cf451984a30f3904ce09184af0ab2127424a85070bb616343bb4123824612bc28185b50f16110c4e64123804a048c53085df0cbd04c622584e908c1049605c80668247048c2ef812302a6113c25785db0f3a169c2da858d07960f341fb8797146602cc44d41238ab205e44ac8125089e04c40998add02de081c09141338a260024009801105121a7a098c55912b20f840bc41258a26163c3c480130012004414382890ab225640bc84df02de0744440879d068210041d682d88247191404f411782ea14f2089c6830e61043e2cc8352821b092400140f989ca280a055c23d0fad02763bf8a630f8102562c382368127009400a407d80fa0ecc3f5407d813a081c04986e700fa02ac04a864502de106a055c7d90902213a03ec0930dce01f43f380ab093e1f643e780930dce01f43f380ab093e1f6424880b9047e213a00dc207042a03dc00d839501a229ec220816b01ca290c2f885f70cd2045c301843d066e0122055c09d01261b9c03e87e7015612043f6876b0d8a02544c680e58882081c10a859f04ee1c640b58071016e1a5c34380f2816f28dc46740ab81261b9c05c809481270df4049899f0da9028e1d88002809b0e74026409389021fb44c680930143052c001409381261ed404e8207014200544e7849f08a61dac36280bb07b624144148a67108a0d843e1828b02d6043c34140a189020b2c3f6409f8492048c001409d86fa03ac39f40958f6a024e2c7837c80f70fe4001404b817625d2005c14f0007000c005804b0d9208e4089870504961afc0a98079828e10c402ec1b715e5012e00187010156002c38186fd093e012c2cf81710b02081c23086eb09d603ac382404b80161c0c02586f700ba0944130825b00f21c1c37581490df20e3c47e859d10b5017602e824280f3002c38180030e0202dc05586fd093e012c37b86ed0d120944130825b07521c1c375808102921d8425386cf040e0f4c491874d0df20334068822b0de20ccc00b84ed0d5e060c3a4405d8006002c02e848d045e03ac11381910fa2217c051826e80bb03bc40c86eb00961bdc02e809d00061c0405586fd00161c0c02586f700f21c1c0a486f9071e0e1c1c483c710420ad428580a114160fd42c784ad06d61c1414582b1061e09cc5d2407980060e8c0d5813080bb1bac00187010156002c38186fd093e012c37b868900ba1c1c2c7870509d6092c2d0807100f20aac220407980061c040558af3037a06dc00587030dfa012c37b858f0e0a13ac2d0849f0dda1a241f1852b027e172c43d842d10421da403f809505f202041b2407183d6157c0f081e31245017607788190dd6000c38080ab00161c0c37e849f00961bdc37686890b6e05243b082d10df20e341c382b507221bc419981cb02ca005c275885a802f03e431585648007002c38180ab0dfa012c37b86890ab20174383810d016e152400182430f160b4411e86c9002e01ec2d080710dd620640a487610df20e1c1c886f109460aac0498844802f043411e86c9016e000c28c82430ab202ac37e80170b3e1a043d4802a80070ea400183a90102096c375805d0e0e043409984e50d12167412885bd03d617ec2ff874d0ab200ac2d380ab0dfa012c37686cf0fba08f42d586c908ee0d54072405d81561bf40058703013e0b5c24a852b089211ec0c0805d00f21baa02ec0ab0dfa002c381809f05ae1254295805d0df2112423d8181116a2b6c2a585d90b6e1bb43448207030e06142c986c908b622e42cf844700fe049412c863d01e202a42f9405d8bb2098449385b108520c343b483a703da0ce41e0805d034207720acc4c514d904ce128826111de1c1a098c3a30ad21e2a089c04b04310436025885b0ded04262ff866e81c3) (q (ReplayFast.packedGroup 6 0x1b743b0820700421d5c05c8975108a087c0b681c9054a1f4c2838013020e0f4c12142a589be1d5c358855909a6076c144c2bf084a0d44189819309ae09ca10fc02108460e7c0cec2ef146504ee36a86dd026a1d5c358819d01d6163c39a813b0f5506762dc81cb0042087c0ce85590416141a0cec23f0daa1b7405c813512c6008426f87d306e21ee4422811d039214ac26b81db0ac2157c206832b09220bdc187827b057e02d40ce82dc843f0084211839f1466082e11f81a083b71f4c3bb88b7081d04fe124800a823b08fc1354067804609ba010c58f0daa1eac09f84cb05ea0bac3ab86b10dba2c1c01087d30246292408e806702d205b457b897506ce1d24105828d16821dda08ec0210fa6048c3d58b07027e0bd4175850902aa0b7c086c11f03b900863d586dd160e04fc26582f505d6043452483ed02ce2bdc1b385b502aa0084294811d03b5008601089750eae1ac40b48b3f0e9104362da86dd0f5604fc1e5810d126a149209fc5b9027e28cc16185a7161a087c14485de852b0c540ee428987b609d621d823f0551087e2ef82c30eae1ac436a86dd0436072e0758734827f087c0e58735027e0b442d387570d62163c3d58b0d04361b5436e421f8b6a0f0c11f826e839716d41e2888c836309b43c541038936040c03f419b829a1e4a0c8c14d00fd009e0ec81d5004e018a0bfc02302fd02ae055826e831f08a4135417f8452089c135407982c21cf43bf81590ece1b040bf80790dc905fe45680b1072a11041ef83d114de03dc12480d10d4201143fb86f30c561abc0c281cb099a207a03cc249047215642ca80790d7d058e11f8147036e09020b0c0e3045e1b94194839482831dfc3eb8161028212fc16741418efe12fc0a041618fae1dfc0c081950e7a05843e081630b220cc40a9416391ca1b920b0c1950e7a1f5c25f85590ece1b0419386e502c60e441cb87b3027605820b1c1950e7a06040c74159893212943bf815902fe1b940b18181032a1cf447287c1072e063e23a84ac82ff05640a941638932127c3eb8491094a1dfc0a0c0b50f821b9434c873d02820ff415a835082b312943bf849f0fae12642488159016a1f0416786e50d321cf406b85c9056a24040a041598932064c0a386e5093212943bf849f0fae12442ac815902c31b940ca873d031e064c0c088d51246033406b82510f82153415f81610dde07b454684d7061618ec139825b13590586082824282b312640ca873d093e1f5c3b386c1027605062c887b28277107400e41378b161fa209ac78b001609242a44133814209240fb40fd81c61cf442280a70472165402a8153018a1f041ce80fd019a23540c086bf0b260a72085c1670efe165414e84c5034e000c0c0877f0d761adc0c9873d089211f406282b8811b081c039c48d0e790166058820708920db403986d1008a002c19a881306460162039c36d040e112414a82c704fa1cdc10f8045019a0b24367881300b30a3c389403981c61b94117818d10ae03341ca814c8047098412e807e80271784002822904d6098412e807f038609c4009825b05820a92009c5e1000a08a4135826104ba01fc009817f08060a92009c513067e15ca004c141027500160118179000a023400482f50bc21004009810b096a01fc0ac816104ea0902009c49b048e01cc0b08158800b001404685e104f604dc20080390aea0b5402c8012807312ac241895500fd004e1a1884700fd00160468401062612ac0a3808d08020c4c25583510bc200140ce819b108e1aea002c58f004a048c04684010b1a002417483130046159c00983b506a20bd40bc81f10d3e0b7454b8005026a0e341e382468047023420080090bc206442da83c50935004e16c802305c1002604684010bc2004c00481330d4600e2099c58f011a10042f08133090615b420185030322082a099c0130012023420085e10a8e00e61448010802702342f084010266004c2a38038802710040b18483036215b40094133811a1004189808d0bc2122401cc289002500262c7808d0072178409983430676082c00441338802178418d813300110a2619d81338a2604ca01cc08d004a0bcc14482870d4e0b9c16b841509561a7c01c804d00fe04d409c838c85af0b5c0914279845609e42f142d79096031434f8694811b163c04682d702f20be612482ef820e0b8e0a6849a85af02342f082d104920b5a16fc16700cd0b5e28483cb02461784099832b087d0b460ad85b4811b05fc2f0808d05ae1e72046c5e1011a1d0c3c482d0811b17842c68559011a141c1688a32811b048c2f0802505be197c00980110012190c243803f02ce05bc0bc84f503ba02341a342df8bc20b5e28982d1861204ca161c2a30b69070e2008a6c837306e422f414f829e09020b0c527038605843ba42b390ea085203dc07b06d5014e16f82d900a60d22101c4eb06be1684249824b0aba0cdc249855f089201c453b8203030a18b43138a170cb90ac606b841705620dd42958a648563035c20b89f706de2352155c38904f3050413c42a9882209ba030c06103b907ee13881fb04dd0a96243831282af08dc13541118222055a0aac11108150516088815480c7044403140c78222031a001c1450005016e02d8002823f047c00141218242000a02fc05f000505360a6800280c3018400142a3880e000a083c1070005) (ReplayFast.packedGroup 6 0x8fc0a3825501a501761ed80bb0ece1b0424a8829052222f43bf836102ce05ac1ae84450029011e10781430fd1008e0148023008e053c036800d00ba1b5c3a586a514d603ac397801b002a05e4284884502ce08fc12081dd12520c54288405d829e0f6c10c8274808f008c0368029029e011c033805d05d9019e10c823d023608cc13d405d8b0e1cec1ed8a6b04321b8c152884502ce08fc112826f04b614b432f82950b69011e17680eb154e0f6c023855914d608644228167047e09ac137846f027213440458110808f024c00a81d302f21424152804705aa0ee413e81671212077418a8154808f0b3c10c8b4103d6019a011c239043209ec0a880228053003401480470d821d9c3d9805d044e1f9405086e50172039439e823d045e04ea02ec0a100b9033e1048b5480bb1b943d987670d820b84117873d01ca005402e81170252070a02ec73d040e1ecc37287670c8a05c40ab82510f22008a029c22900b9011e036814f001a0284029801303b6086407582e1008e1cbc06785b302b60a8c3a1822504ce0944011892300b606041b481dc819f08642da839f0846082c3a1404781d6033c1e5815b054626e402386cd0d221a5405c895707da132c2eb897508a9011e07580cf079626e4151815b0026005406d8013002a08643428a35040e273c1128267008e098413886d30fea19f2067c2190b6a0e7c21180cf04161a52067c2190b6a137c5b68013002a033c06dc03501c9033e10c85b508460e7c26f8013002a1a1451a807102fe1b4c11686d90696033c208867b1745033e038827104de14ac12883e301b61d32029c14f014201b400684950b2a0b642ac80530456104406783cb0875033e10c822b08221b5c17080eb089216d426f839f0846117c3a1828b04b6053416283b502961e9c1a481a31455014e2ca80eb05b2156424a8449151e0864170811f0d9a1c9c15c80b9024a175c4ba816702d6018436d88a708be1cac106828b13aa292421180cf00a607ea08fc2d90ab2125408f83cb0eca08ae224821904e209bc237802300b6147208fc219092a16542248a8f05b215642da84df073e108c453845f16da07ec14580e505c228d4369805384b6053416283b50692068a014c20f00da053c006822b0ab2047c05080290b0e046c3d886e30c36014c3be83b9175a1efc56285b50a5a096c25b40538b0e046c371842500a609ac2a6825104b9014e212811b0c361b8c3d880fb04ce12a42da839f0a5a08b43df83b510660a2c02982b507f908b612d8b7b0585047e107822d0fd100a6036822b0142161c08d85870f62053c371806d0c361d8c2ac820f001a2a9c57f82d708de00a413e877d0772227c3df838304b614b42da811f03b10b5e1358251004602044e78736805301b4170861b0ab2053c237884502ce075403084d1084614b402d802903f60d2412d82c5076a068a116c23b05c108ae1078093002a00940bc82e10a1212a4086822d15c9083e10782190fd100963f480250fc9064606680d704561f02036c24900d9045e114805d0efd01b6050806d001a05bc16b82dd029e06440ed8015049613bc36087670dca023416f8af90b3e118417e873d0152113403880010d2e188c0c488d480db092416b858f01420a0c006816f05ba004c0ed801509de053c230844d0b0207cc4bb821915f2027c5c0801f0c8a0a5c36980eb0d0a1094366806d023a045c36c852701690b9e126877e85af0bac173820f05ad0b9e17387cc85d70b9c11d87cc85cf092410c82e1047629fc11d82cd001a05bc1ab82d085c309ec0a6802285bf08bc0df426587b602cc056826485bb00341248ab905b3064400a42d7847e09ea0c8c227047e055e0ab826f0272064216ac0250b1e0b4607d861b10890b3e10c8156859b092405042598b1e1cba042c6030cce012421080850871088e0718112830b06140ae415f90de057a092c95309be0492036c845015e01b20f5c22304b609640f58b4100fd0b2621280b48587096c31d417f852207f44eb83d702fd006e24f80b10035081624f8291066607f410282cd008a0af430886490ea60792037c3db120a0e5441483ed15ee272c14c816b00dd039605c849f01c90ae614c817110850aa614b89d6808f127c148803f138607f4102816b148623b43a98601008d017e0ee81d500b6017c1f78728854b1efc14f87b084bb1efc39d8aff1171076e0ed800c829f002c124823f029d0896133826a83b7127c00a41c384521a4a09bc58f026d06e6529864482ff0a4425181b915dd055e12e815680bb089c0e1817e801b00343eb824d00b906c611781b08397125c11d878e837f09b409ac14d0205017600687d70496017208bc23f0481030e117819a80bb0534001807f075206dc12281050232045c282867e80430534001805d00fd003601082190d620c843ab800d026a17743ea80eb0e6a086c2dc400d80420c8409a85e10fa616e436e80bb07b622f40b381bf0eee00340614135826a072a09dc14d000603c40668224826b00842ee87d50642086409a8761027603143dc85e10fa61d5c358809f017221144ba81c9039e134c0ed8425043f0afc1a8854d0aa2149c48c419d89ae153209dc5b9026a02e442281670a4a0674030c39f00c104d605086dc8043072c2dc86d50dba04ec09a89630eae1ac410d813b12c604d406287b90daa)))) (q (q (ReplayFast.packedGroup 6 0x4e00d80c50002007c11c8013034a1f04026877e803f08e410b801f00aa13140af881104f61784033401f85961dfa00cc02700b2024c012801f0e5e0064036848c8033009411d877304c600943b9800d09d6006c2ce85310032276c3d34019898e08ec00c816714e2063200fc0590126007c01380250dae017403684730d4a003400d874b15060f741e784a100be0db403985350a5e195c32e8647057a05943688b470bfd01ce199800d09421372036c00d09d6284c00d405d80b2024c00f8027004a1b5c3b984c700ba0fec02fc01b05621e9a02ec09300361d2c006859d0a62080a02cc01f0f62009c30d8059004e1ec400f861b15cd0166006801b0b3a251422e8946804f007c0068027012608ec02c84730b0e1ecc37280b900ba1dfc046829106660b4c02081af02ce0aca02ec0270036007c02c85870dca1ecc02e8bab07f61f0202ec23b0b0e098c39e4059804e024c00f800d0b0e1ecc37280b900b20f6c48280cb0f821dfc1cd89de80b31b9400d876704760164163809d00ba1cf4136814d0d65017600688a709be0b1c05c8001042e017403d805e80b308ec02c81bf0e7901663bf84c7017208ec10b884502ce069c53883ef0f31009e000801f001a1d8c3d887e90dc6009c009801500da032c039805900f7059c0068001114a093c27086390e2101ce5da800c80db1df400d8013002a1ec400f86e301f61af43b1800d0172081c03689cf00e605ac2eb807b0a5e099203dc01b065e00340b5820707b6273c05c800112da175c05688c30db615fc1328a430b7a13543148253036901ce1ed83ec80db03ec00f86e30f62006c5d587bf097a1094000806d00e605d4353810505c501ce0308a710a4a197c1d481a080db000402c81990591017644d800c804f1fa40138015003e1b8c07d87b10d7a1d8c006806d0166124c422816b00b901b637180010fd203ec05c884502ce016202ec3db12da0d741b3405980c21494177865e804f000400f86e302f214242f08a49054a009c13e83b905aa24240b381dd062a055408640278bc2000428481790f0e2d04443833b00b2000400d8155004e0bd40fa827680b314240bc84a9019204342a284db02ea01fc0ec82f301ce040409080a4804b003427589030035008e45180a0803f00040fb401995120032000c24b000204fc0068025011205bc46484ef12a6006404f8072803300942ac808903b600340b784ef003611842c081f3051e0ccc0f282fd12ee2db444781c080030064000801f001a05bc012808909de01b44a9848c803f0064000800d004a13bc044855903b605bc0dc844f01c600340b78025011215640ed84ef0e7a04540dc844e800300340b7802501122114053824903e60a2c000809f0efe1ecc18f807a8003003401285590112076c0b784ef00361184226884503e6007c0388b6d040e223c55c80b9015e036400085f70c4618540c480dc80330064011877f01d61caa011c019004a022400684ef02de254c011805900da027c32a87c080b30034044802509de006c0b789530ab2076c20b88930b7614d4431846105fa15fc1b9837b0461008e0068089004a13bc0b7855903b62db423089770b02008c02c8645011d016634880590d99008e00680250ab202240ed816f09de006c0f9828b16da254c4d086ad0c8e0aec5608222803300643bf8023013d0066011805d003602240628217004a0034277816f12a6027c3e081330031017604f87b28047003401284ef011215640ed801b00ba085c0b78207108a273c05789a10045023600684a115750226124824b0111022e2a6819d016a07e41394089826e02240548095011202e4054800d02de022c2c3808d042902a600680ef02de0b42044c0a10111022e0068ab90049022654286e2810b02cc1ed8b58804b0924012406d84b21cf2032c045066a022202ec3d709f20aa2012c24b0049016605c85d700c9009600580590142009402e848d0079017600d8015001a05bc10b8207018a001436087670dca1f042438761029221142cf87b3015200643bf84a3026201b426f84f9038e02142d2832f00ba14ac2c2857106560d62042c00d09f2081c0b7801b06b619443a4872d0c8e2d3c0ae82bd03060594399406d801a128c0b7889308c20304147805c80330afc1c882790a2e006202cc00b004a028402c82df0079019605c81d080b3006c0068495089205bc10b8207018a254c422884309f2007c13f8035038e019404f86e50f821ecc0548185053617c42fb85f300b1019e360801b001a00fc07e877e80cb00340b7801b092a210c13f82b908922a3c4a984e909f2081c42280af038e26840c2874880bb006c006844b089a1cb43a885f3021e0cba012c24900ba092c012405d802a00340b780a105a900a608c82448043089c170401b80360934010402394a611844db872c8037008c2c78021005200343b386c100da053c02e80b100ca059c11f8085044e1f9400d8066810b02c407787670d8209ec117873d0036278c00a87c104de04e412d81110a3e022c0ee4065908a019a02ec0230b1e1b94036816280931a5c0798b4d11a9011e0328048804301b40104029826e008e036814f001a00a401187b3008e1b940a7800d00ba019e0b0873c80bb1d9c36083db040e273c14f80bb10521914148816b0fde03dc220804b0109011e023823900ba) (q (ReplayFast.packedGroup 6 0x27400884bd00961a3c11f80e0801f08a4113811c8013008c00780c3001e002400b84df001a092c3d986c10ece1cf403480ad051205643bf89a1066603e417e802c802f005c166800e802f0034007824b0f661b0437287670e7a02e44228975011a059c0b4816d0392073401b809b0516087c4e183b90efe17c447e80650da1003e004800d001e137c01f8059016624741ec8742801f00240078011801a02a405e809c801f003c054809d0102075400f8287037a0042004c009004e005c0048033053a1b52016c55d167e285200bc009002e009e28b8239011a024c11a806a802f002417480a7001a023411c809d01260aba004c2f505d2003400483cb07860f1401384df123a00d43d986e50e7a0a7c09387c1002e10dc2438243043e145c12f83b901da0e1a00bc7c1001a1ecc26f803300da0a240ac806f016e0ccc00b4027804e030c00483c50786145c016800d07720e1c23c80ec805b003404084bd07a9009e0068009028a000a004c00d05ea0ba405f8009086e156412587b30dca02141774009801202bc06082ee801302fc01982f5001a009c01c854905de022c13980c707720c4c004807f0afa00b4178852107920e0405240bf85f202fa061c24b030d0306126839517321cf205fc00d013a0a2c1778a6b049a20a43d94009885600241c3406180c202f65ae81dc816b064c04440b3807e01644d640af84221b32014c029002900160028140800307bc00040ad8316000203ac075000102a61c98000814f05ec000409f9402000204ec4b10001025e2918000812b0014264409395420002047c5eb00010236242800081131a74000401d800a0072043c557000102060f6800080f714fc000407388660002037c795000101b6192800080d7119400040698a020002033c5bf0001018616d800080bf13ec000405d88e2000202cc419000101560bb8000809b05f4000404b854e000201fc409000100ee1568000807311ac000403788da0002019c413000100a625d8000804f11a400040238b1a000200fc2a10001006e25f80008033201400040138b120002006c5910001001622980018002007c00c8001000a04da000c00100261d2c013824d03bd00161268026800304cc013801300021b5c535824d0f660014075872e800b007c013801b14a20e5412680130d4a0034103884501a227ac01180048003000407580270036007c12686e5001a0e54360822f0072123456687c1092a156c08887db082e035404085370a761fc2000c58f004e000412686e48003007c00d800d004e093405886c10e7a081c10a80f114a2167c06880010047127c3f980228003009c058801f003603c4068800d040e167c12686c1042a05ac2fb85f10026294453d8b390be6059c07b87e50052112424a85850e26168c000402980821b04243819103521dfc0c080450da2248a000c00107be117c17d843e8003007c013801b14a2000406f82ff060a10fa013c001004b05340184003800605341d4807f036e00a40ec4013803e0d5c0098005007e0d5c0778283004a00fc00d8027001a007c01d8033006e01a435482e514161954102869a8077009410b803f0036009c006801f093e268402583db016625b4414809711861fcc2c18299007628542de825703d2078c0f389730abe099422e80e88097012c0758024809700942ac80270b2a007c00d829d0185009601f8027001a012c01280db0d21012e01f80ef06ae0a0a012c03f004e003400f80b901ca01bc000800d007e009c072849f0096004c01281b902ce018429282ef0d29012e013800d007e004c06d873c807f006c013800d003e127c01f83db012e26e4056804b0176175c1b088c30afe00ec0268217075628541b285bd060e1232026c027001a127c01f801f00360f6c05d88c300760d9c14583610afe175c48288a30096025c4dc80ad006a28541b285bd060e094c36681130e5500fe01f8013011e038c01fc035009a015401f80a10d9900fe0068171003e009c24f89750bae26440098023007e270c22c817280ab003400f8027093e25d42eb8991002600044bb83b6809b00d410980bd015e007c013801b001a127c14289a112ee004c0008311052e0eda01ec0a10dc9009e00f8357004e004e00d859d06ae007c0068a1d002500c62a48102804b003400087190b06225c14c80ce804700340b5801b148617c43a487530a5e129c4b9855d010e1b4200fc0010835004e002801b000206ca002c015003600642ca800100261ecc284800507960b2c00f827d0772008c40b87a6804724241558382803f000400f40138032005400d800d0b2a00040098023058e128c14888a303fa270c01283b9050600f4117819b0bc21b04372804d017220cc0cf88a10bae00fc3e0827d017e14dc1d74025801a228c071803c8047004c000801b003200540068023004a02e4042803d045e06b401882830bae25d415c819b089212542f0803f019e08542c2816b02160d3c18c403f8002006c2d183b68047006c11c80e30e7a1cac2f0800504f60154262815e8027000400c8015001a085c1038035139e004c14888a3007e270c0b58023050627c2026c00d094605fa011c0230019004e103800d0036273c10b80350002004c14180250172086c3b088450bae25d40b5824f01fe026c319844b02e6290a012c0010dca1b4c00fc4c500d5) (ReplayFast.packedGroup 5 0x19439b8253009100760028001006601cc05481dd0076075402d83ef00ae06a200dc99b03fd0026002849900a20fb2000c023003a072c01b802d003a000400486e5001f02c4134823f01561f0437281b113c61cf2004c02d0dca00243f28005000200b43f484990a620924002801b000202c4360801d001e06c405480310e7a110401c84df010207540138062807301c41f14009800200741248008803b007401bc0010492029a00ec01d005a1f04000800d07cd0076016801d02c2000200ec0010dca1d9c360836d0e7a003400e87b2805b0934000c0130002002a004c0330fc1000605080090f9a0b7c004802d0002059c12586e516921cf2000c0050072006c163824b0d821d9c372873d017200dc4d6884512ea00040e481cf002a1264220881e806f00142658207017221144ba816902da0f4c01e83670516136401b403d87ae1c443a480ff0c0a011c03b40398a2e00e402a804d05e100e600281070a2e0bd400d803905e2013c0d4819703e22bc201cc10705ea006c09e81030eea07c4123400985be0022018c005003602a4282853d032e06a43ba804f0f6e1bba016c00d05be1ecc1258008804f0fbc3ba400f8152006c01f800e8013001400d80a90a9200c405181970ee90016009800500120654046822f011e019c0d340098d320016011800500721fa2002c023000a0024016878a802f02542d184ce802300cc0304005802e002401c873d049200343d980050efe1d9c3608087002a129400884df016601c41dd802702a61b92013c4a5017611041f1852f007a0d9c461828d004e260201ec3e50d5e009e02288ce800b02341638005002a09240134039849a005a013c541068200cc2bb40178016002601180090fd2005c125824d0012007e001820b013d005e00487e9049600243f4859d001a06ac3d8400980460022007c01f006d0026004802d001e005c39e400f8012003c013802d002e1f0448280a106e21b92016c2550169009e0138035040e09240168015049600140ac83330072081c03882fd0aba14ac0448181043a088409586fa807300f410381cf0c8900b611482270112245c0c74027806a009c008808709be0054016824d07b622b4002402d805a028400286e502b20ccc05c80b700e21594220862a805b0f6452d80a1017222b43694027811a0b1c029854d002a09540028017849a04d2007c00d0f66081c004800f0496023400680170ee60b0400880870626137c4f28014802f003405386d7029608840c0805d008203d2007c24b001e0054103800d002e137c01f80590e86096c0138773094a0ccc2ae852b047e01f2013c2c9127a0b0a00bc0a9001a))) (q (ReplayFast.packedGroup 4 0xd14169804100be06a411783ef03f2065c0eb800700c50046091800105cd002e0058003804600443f4824d00221f340088003003d004601180050022000401b82df0046004401680110006000401d80250f92006412586e4803300d4125873d047e001400084990502010c199853314060c8c20884e5084201f4335852b0c1a08040f04011804600440718011000600540028227000208e40148091046e051a008c0110492000c16c4011807e0074149801d000600443b78227006600041178029015201ec00c8097068d00760018011002a08bc0104011802200343b74011802a00a400e80108007008c01387e90062240c26f824b049a000a013c02b004e00b6000803b014100ae01382cd0062009c0718357000a000411c8015005202a40398033034e2d740e24027804e00ac2ac829d000208bc01d819a8057009c015824905bd00ae01f8030804f00140188001004e14c424c802d006a00f41998563005601140d9873c808b03e40dd862a8057020c42c88cf0dc9009e018835700020a0c01f824b04921f2439e86e5005600a405c8026807f0d5c008c001002100f600081b30efd00ee0028037849a01e2018c023001a1ecc12587b3049a0092008c0a9002a00a4008402d800a126412585e90efd009e002884502ce05b40b481cd0392) (q (ReplayFast.packedGroup 3 0x14c4227801500460014000877f0e7a08bc0174015800a000406b8ad100dd001e125800500020024003800300461264298800d089e1dfc15b8ad1140e11fc06680d704a2060404c873c801b000c09640098006054c0088003002a0924011800d000a12642988b6304961b943d980b90cc6006c00485bb12920ef4097841f07d2196c3334015800a002c0018023002212642988001001a29ac5b1824d0d821dfc37287b303621cf41038441007226cc00a857b0b4a0c0400b4015800a14c42dd89491316094c0844011800e09240054007800a002c00180150022127400280330a8200a4039807b015215bc03a828b0656) (ReplayFast.packedGroup 1 0x98001001a008c3f440018006054c0058003001a113c0008023001d000600181530012000c0088007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431716 : (runProg 6 (evenMask 217) (s2431716,get4 s2431716 0) p2431716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h64 h80 h84 h88 h93 h96 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2431716 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1198,Z2372,Z3351⟩,⟨Z334,(R u37 (R u1 Z1672 1) 37),Z2630,Z3866⟩,⟨Z626,(R u37 Z1910 37),Z2780,Z3976⟩,⟨Z917,Z2214,(R u57 Z2927 57),Z4113⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2408,Z3500⟩,⟨(R u65 Z418 65),Z1750,Z2659,Z3919⟩,⟨Z696,(R u37 (R u7 Z1974 7) 37),Z2801,Z4014⟩,⟨(R u84 Z1011 84),Z2260,(R u57 Z3111 57),Z4129⟩⟩,⟨⟨Z141,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u80 Z2465 80),Z3611⟩,⟨Z473,Z1813,Z2690,Z3935⟩,⟨(R u71 Z749 71),Z2054,Z2833,Z4079⟩,⟨(R u93 Z1064 93),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4145⟩⟩,⟨⟨Z293,(R u96 (R u93 Z1583 93) 96),(R (R Z2563 u58 58) u178 178),Z3743⟩,⟨Z523,Z1869,Z2754,Z3956⟩,⟨(R u65 Z843 65),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184),Z4096⟩,⟨(R u7 Z1135 7),Z2345,(R u96 Z3305 96),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 (R u26 Z1244 26) 57),Z2376,Z3384⟩,⟨(R (R Z360 u16 16) u136 136),(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3897⟩,⟨(R u93 Z637 93),(R u101 Z1933 101),Z2786,Z4000⟩,⟨(R Z940 u20 20),(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2974 121) 122),Z4117⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1390 u89 89) u123 123),Z2420,Z3521⟩,⟨(R u26 Z443 26),Z1755,Z2676,Z3923⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z2000 71) 101),Z2805,Z4037⟩,⟨(R (R u84 Z1019 84) u88 88),Z2265,(R u30 Z3167 30),Z4133⟩⟩,⟨⟨(R Z164 u20 20),(R u30 (R u26 Z1517 26) 30),(R u57 Z2490 57),Z3645⟩,⟨(R Z491 u90 90),Z1822,Z2694,Z3939⟩,⟨(R u96 (R u80 Z794 80) 96),Z2061,Z2839,Z4084⟩,⟨(R u30 Z1087 30),(R (R Z2325 u105 105) u125 125),(R Z3262 u123 123),Z4149⟩⟩,⟨⟨(R u7 Z311 7),(R u96 Z1588 96),(R u122 Z2578 122),Z3753⟩,⟨Z535,(R u101 Z1891 101),Z2760,Z3961⟩,⟨(R u26 Z869 26),(R u122 Z2157 122),Z2893,Z4100⟩,⟨(R u7 Z1146 7),Z2353,(R u96 Z3310 96),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u30 (R u26 Z1294 26) 30),Z2382,Z3390⟩,⟨(R u71 Z367 71),Z1726,Z2647,Z3905⟩,⟨Z652,(R u101 Z1938 101),Z2792,Z4006⟩,⟨(R u84 Z948 84),Z2251,(R u122 (R u121 Z2980 121) 122),Z4121⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1426 96),Z2432,Z3598⟩,⟨(R u26 Z452 26),Z1761,(R u84 Z2680 84),Z3927⟩,⟨(R (R Z728 u16 16) u143 143),Z2026,Z2811,Z4042⟩,⟨Z1023,Z2269,Z3198,Z4137⟩⟩,⟨⟨(R u84 Z184 84),Z1553,(R u57 Z2503 57),Z3665⟩,⟨Z496,(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),Z3947⟩,⟨(R u96 (R u80 Z801 80) 96),(R u57 Z2076 57),Z2850,Z4088⟩,⟨Z1109,Z2333,(R u96 Z3294 96),Z4153⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1595 93),Z2600,Z3810⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R u101 Z1898 101),Z2767,Z3968⟩,⟨(R u26 Z884 26),Z2185,(R Z2908 u88 88),Z4104⟩,⟨(R u71 Z1167 71),Z2362,Z3319,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1353,Z2389,Z3441⟩,⟨(R u1 Z396 1),Z1732,Z2652,Z3914⟩,⟨(R u80 Z680 80),Z1958,Z2796,Z4010⟩,⟨(R u84 Z998 84),Z2255,(R u122 Z3093 122),Z4125⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 (R u84 Z1437 84) 96),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3604⟩,⟨(R u26 Z456 26),Z1787,Z2685,Z3931⟩,⟨(R u80 (R u71 Z740 71) 80),Z2034,Z2821,Z4046⟩,⟨(R u93 Z1054 93),Z2275,Z3226,Z4141⟩⟩,⟨⟨Z285,(R (R Z1577 u29 29) u32 32),Z2551,Z3696⟩,⟨Z509,Z1865,(R u101 Z2736 101),Z3952⟩,⟨(R u1 Z814 1),Z2122,Z2859,Z4092⟩,⟨(R (R Z1126 u88 88) u94 94),Z2341,(R u96 Z3299 96),Z4157⟩⟩,⟨⟨(R u71 Z328 71),(R u96 (R u80 Z1651 80) 96),(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨(R u80 Z577 80),Z1905,Z2772,Z3972⟩,⟨(R u84 Z902 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2923 57),Z4109⟩,⟨(R u71 Z1174 71),Z2368,Z3324,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1203 u20 20) u32 32),Z2373,Z3352⟩,⟨(R u7 Z340 7),(R u37 (R u1 Z1677 1) 37),Z2639,Z3868⟩,⟨(R u93 Z628 93),(R u37 Z1911 37),Z2781,Z3977⟩,⟨Z928,(R (R Z2217 u105 105) u123 123),(R u57 Z2928 57),Z4114⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3505⟩,⟨(R u65 Z424 65),Z1752,Z2661,Z3920⟩,⟨(R Z703 u94 94),(R u101 (R u71 Z1988 71) 101),Z2802,Z4015⟩,⟨(R u84 Z1016 84),Z2261,(R u57 Z3116 57),Z4130⟩⟩,⟨⟨Z156,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u80 Z2476 80),Z3613⟩,⟨Z477,Z1814,(R u84 Z2691 84),Z3936⟩,⟨(R u71 Z751 71),Z2056,Z2834,Z4080⟩,⟨(R Z1072 u69 69),(R u101 Z2304 101),(R (R Z3258 u123 123) u125 125),Z4146⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1584 96),(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨Z525,(R u37 (R Z1888 u5 5) 37),Z2755,Z3957⟩,⟨(R u65 Z849 65),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184),Z4097⟩,⟨(R u7 Z1137 7),Z2346,(R u96 Z3306 96),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u26 Z1245 26) 57),Z2377,Z3385⟩,⟨(R u80 (R u71 Z362 71) 80),Z1712,(R (R Z2644 u113 113) u123 123),Z3898⟩,⟨(R u93 Z641 93),(R u101 Z1934 101),Z2788,Z4003⟩,⟨(R u84 Z944 84),(R Z2221 u123 123),(R u122 (R u121 Z2975 121) 122),Z4118⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1391 u89 89) u123 123),Z2421,Z3545⟩,⟨Z444,Z1756,(R u84 Z2677 84),Z3924⟩,⟨(R u7 Z722 7),Z2011,Z2806,Z4038⟩,⟨(R u84 Z1020 84),Z2266,(R u30 Z3178 30),Z4134⟩⟩,⟨⟨(R u84 Z179 84),(R u30 (R u26 Z1518 26) 30),(R u57 Z2493 57),Z3651⟩,⟨(R Z492 u90 90),Z1831,Z2700,Z3941⟩,⟨(R u96 (R u80 Z796 80) 96),(R u57 Z2067 57),Z2841,Z4085⟩,⟨(R u30 Z1091 30),Z2329,(R (R Z3263 u123 123) u125 125),Z4150⟩⟩,⟨⟨(R u7 Z314 7),(R u96 Z1589 96),(R u122 Z2584 122),Z3754⟩,⟨Z538,(R u101 Z1892 101),Z2764,Z3963⟩,⟨(R u26 Z873 26),(R Z2165 u105 105),Z2896,Z4101⟩,⟨(R u7 Z1148 7),Z2358,Z3311,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u30 (R u26 Z1305 26) 30),Z2383,Z3424⟩,⟨(R u80 (R u71 Z369 71) 80),Z1727,Z2648,Z3906⟩,⟨(R u30 Z662 30),(R u101 Z1939 101),Z2793,Z4007⟩,⟨(R u84 Z950 84),Z2252,(R u122 (R Z2998 u90 90) 122),Z4122⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1427 96),Z2435,Z3601⟩,⟨Z453,Z1763,Z2681,Z3928⟩,⟨(R u80 (R u71 Z733 71) 80),Z2028,Z2813,Z4043⟩,⟨Z1036,Z2271,(R u122 Z3201 122),Z4138⟩⟩,⟨⟨(R u84 Z186 84),Z1571,Z2541,Z3666⟩,⟨Z499,(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37),Z3948⟩,⟨(R u96 (R u80 Z803 80) 96),(R u57 Z2080 57),Z2855,Z4089⟩,⟨(R (R Z1123 u88 88) u94 94),Z2335,Z3295,Z4154⟩⟩,⟨⟨(R u71 Z321 71),Z1598,Z2604,Z3816⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 Z1899 101),Z2768,Z3969⟩,⟨(R Z887 u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2909 u88 88),Z4105⟩,⟨(R u71 Z1169 71),Z2365,Z3321,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2392,Z3443⟩,⟨(R u1 Z398 1),Z1734,Z2653,Z3915⟩,⟨(R u80 Z682 80),(R u37 (R u7 Z1962 7) 37),Z2797,Z4011⟩,⟨(R u84 Z999 84),Z2257,(R Z3103 u123 123),Z4126⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 (R u84 Z1438 84) 96),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3608⟩,⟨(R u26 Z459 26),Z1788,(R u84 Z2686 84),Z3932⟩,⟨(R u71 Z742 71),Z2049,Z2824,Z4047⟩,⟨Z1056,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4142⟩⟩,⟨⟨Z287,(R u96 (R u93 Z1580 93) 96),Z2557,Z3701⟩,⟨Z512,Z1866,(R u101 Z2742 101),Z3953⟩,⟨(R u1 Z821 1),Z2126,Z2862,Z4093⟩,⟨(R Z1127 u94 94),Z2342,(R u96 Z3300 96),Z4158⟩⟩,⟨⟨(R u71 Z330 71),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R (R Z2616 u59 59) u179 179),Z3824⟩,⟨(R u80 Z590 80),(R u37 Z1906 37),Z2776,Z3973⟩,⟨(R u84 Z903 84),Z2201,(R u57 Z2924 57),Z4110⟩,⟨(R u71 Z1175 71),Z2369,Z3325,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1208 u20 20) u32 32),Z2374,Z3359⟩,⟨(R u7 Z341 7),(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3895⟩,⟨(R u93 Z631 93),(R u37 Z1913 37),Z2783,Z3978⟩,⟨Z932,(R Z2218 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4115⟩⟩,⟨⟨(R u65 Z66 65),(R Z1388 u89 89),Z2411,Z3506⟩,⟨(R (R Z436 u89 89) u105 105),Z1753,Z2664,Z3921⟩,⟨Z705,(R u101 (R u71 Z1997 71) 101),Z2803,Z4016⟩,⟨(R (R u84 Z1017 84) u88 88),Z2263,(R u57 Z3117 57),Z4131⟩⟩,⟨⟨Z159,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u80 Z2477 80),Z3632⟩,⟨Z484,Z1817,(R u84 Z2692 84),Z3937⟩,⟨(R u96 (R u80 Z787 80) 96),Z2057,Z2836,Z4082⟩,⟨Z1076,(R u101 Z2311 101),(R (R Z3259 u123 123) u125 125),Z4147⟩⟩,⟨⟨(R u7 Z304 7),(R u96 Z1585 96),(R (R Z2566 u58 58) u178 178),Z3750⟩,⟨Z529,(R u101 Z1889 101),Z2757,Z3958⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2142 u58 58) u170 170),(R (R Z2885 u64 64) u184 184),Z4098⟩,⟨(R u7 Z1139 7),Z2347,(R u96 Z3308 96),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1251 57),Z2378,Z3386⟩,⟨(R u71 Z364 71),Z1723,(R Z2645 u123 123),Z3901⟩,⟨(R u93 Z644 93),(R u101 Z1935 101),Z2790,Z4004⟩,⟨(R u84 Z945 84),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122),Z4119⟩⟩,⟨⟨Z87,(R (R Z1393 u89 89) u123 123),Z2427,Z3546⟩,⟨Z447,Z1758,Z2678,Z3925⟩,⟨(R u7 Z723 7),Z2022,Z2807,Z4040⟩,⟨(R (R u84 Z1021 84) u88 88),Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4135⟩⟩,⟨⟨(R u84 Z181 84),(R u30 (R u26 Z1519 26) 30),(R u57 Z2497 57),Z3661⟩,⟨Z493,(R (R Z1839 u44 44) u164 164),(R u37 Z2703 37),Z3943⟩,⟨(R u96 (R u80 Z798 80) 96),(R u57 Z2070 57),Z2843,Z4086⟩,⟨(R u30 Z1093 30),Z2330,Z3292,Z4151⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u93 Z1590 93),(R Z2590 u113 113),Z3756⟩,⟨Z540,(R u101 Z1895 101),Z2765,Z3966⟩,⟨(R u26 Z881 26),Z2170,Z2906,Z4102⟩,⟨(R u7 Z1149 7),Z2359,Z3317,Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2385,Z3427⟩,⟨Z387,Z1728,Z2649,Z3912⟩,⟨(R u30 Z671 30),(R u101 Z1940 101),Z2794,Z4008⟩,⟨(R u84 Z952 84),Z2253,Z3052,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1428 84),Z2437,Z3602⟩,⟨(R u26 Z454 26),Z1765,(R u84 Z2682 84),Z3929⟩,⟨(R u80 (R u71 Z736 71) 80),Z2029,Z2815,Z4044⟩,⟨(R (R Z1044 u5 5) u29 29),Z2272,(R (R Z3208 u94 94) u125 125),Z4139⟩⟩,⟨⟨(R u84 Z187 84),Z1572,Z2547,Z3668⟩,⟨Z500,Z1851,(R Z2722 u181 181),Z3950⟩,⟨(R u96 (R u80 Z804 80) 96),Z2086,Z2856,Z4090⟩,⟨(R (R Z1124 u88 88) u94 94),Z2336,(R u96 Z3297 96),Z4155⟩⟩,⟨⟨(R u71 Z322 71),(R u96 (R u80 Z1638 80) 96),Z2606,Z3820⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R u101 Z1901 101),Z2769,Z3970⟩,⟨(R u84 Z891 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2910 u88 88),Z4107⟩,⟨(R u71 Z1171 71),Z2366,Z3322,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3449⟩,⟨(R u1 Z402 1),Z1735,Z2655,Z3916⟩,⟨Z687,(R u37 (R u7 Z1971 7) 37),Z2798,Z4012⟩,⟨(R u84 Z1004 84),Z2258,(R u57 Z3106 57),Z4127⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1439 96),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3609⟩,⟨(R u26 Z460 26),Z1791,(R u84 Z2688 84),Z3933⟩,⟨(R u71 Z745 71),Z2051,Z2829,Z4048⟩,⟨(R u93 Z1058 93),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4143⟩⟩,⟨⟨Z289,(R u96 (R u93 Z1581 93) 96),Z2560,Z3703⟩,⟨Z515,Z1867,(R (R Z2748 u113 113) u125 125),Z3954⟩,⟨(R Z833 u145 145),Z2135,(R (R Z2880 u64 64) u184 184),Z4094⟩,⟨(R (R Z1128 u88 88) u94 94),Z2343,(R u96 Z3303 96),Z4159⟩⟩,⟨⟨(R u71 Z331 71),Z1659,(R (R Z2618 u59 59) u179 179),Z3825⟩,⟨Z596,(R u37 Z1907 37),Z2777,Z3974⟩,⟨(R u84 Z906 84),Z2203,(R u57 Z2925 57),Z4111⟩,⟨(R Z1177 u88 88),Z2370,Z3327,(R Z1177 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u26 Z1239 26) 57),Z2375,Z3382⟩,⟨(R u7 Z344 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3896⟩,⟨(R u93 Z635 93),(R u101 Z1932 101),Z2784,Z3979⟩,⟨Z935,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122),Z4116⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1389 u89 89) u123 123),Z2414,Z3519⟩,⟨Z440,Z1754,Z2674,Z3922⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z2804,Z4036⟩,⟨(R (R u84 Z1018 84) u88 88),Z2264,Z3158,Z4132⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2482,Z3644⟩,⟨(R Z489 u90 90),Z1818,(R u84 Z2693 84),Z3938⟩,⟨(R u96 (R u80 Z790 80) 96),Z2059,Z2837,Z4083⟩,⟨(R u30 Z1085 30),(R u101 Z2317 101),(R (R Z3260 u123 123) u125 125),Z4148⟩⟩,⟨⟨(R u7 Z305 7),(R u96 Z1586 96),(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨Z532,(R u101 Z1890 101),Z2758,Z3959⟩,⟨Z864,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2888,Z4099⟩,⟨(R u7 Z1143 7),Z2348,(R u96 Z3309 96),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u30 (R u26 Z1293 26) 30),Z2381,Z3388⟩,⟨(R u80 (R u71 Z365 71) 80),Z1724,(R (R Z2646 u113 113) u123 123),Z3902⟩,⟨(R Z647 u69 69),(R u101 Z1937 101),Z2791,Z4005⟩,⟨(R u84 Z947 84),Z2250,(R u122 (R u121 Z2978 121) 122),Z4120⟩⟩,⟨⟨Z88,(R u96 (R u84 Z1425 84) 96),Z2430,Z3551⟩,⟨(R u26 Z450 26),Z1760,Z2679,Z3926⟩,⟨(R u7 Z725 7),Z2025,Z2808,Z4041⟩,⟨(R (R u84 Z1022 84) u88 88),Z2268,(R u122 Z3195 122),Z4136⟩⟩,⟨⟨(R u84 Z183 84),(R (R u30 (R Z1524 u29 29) 30) u32 32),(R u57 Z2499 57),Z3663⟩,⟨Z494,(R (R Z1842 u44 44) u164 164),(R u37 Z2706 37),Z3946⟩,⟨(R u96 (R u80 Z800 80) 96),(R u57 Z2074 57),Z2847,Z4087⟩,⟨(R u30 Z1094 30),Z2332,Z3293,Z4152⟩⟩,⟨⟨(R u71 Z319 71),(R u93 Z1592 93),Z2594,Z3757⟩,⟨Z546,(R u101 Z1896 101),Z2766,Z3967⟩,⟨(R u26 Z882 26),Z2181,(R Z2907 u88 88),Z4103⟩,⟨(R Z1151 u151 151),Z2361,Z3318,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨Z35,Z1341,Z2388,Z3430⟩,⟨(R u1 Z389 1),Z1729,Z2650,Z3913⟩,⟨(R u80 Z679 80),(R u101 Z1941 101),Z2795,Z4009⟩,⟨Z969,Z2254,(R u122 Z3092 122),Z4124⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1429 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨Z455,Z1773,(R u84 Z2683 84),Z3930⟩,⟨(R u80 (R u71 Z739 71) 80),Z2031,Z2817,Z4045⟩,⟨(R u93 Z1051 93),Z2274,Z3211,Z4140⟩⟩,⟨⟨Z189,(R (R Z1574 u29 29) u32 32),Z2548,Z3670⟩,⟨Z503,Z1852,(R u101 Z2729 101),Z3951⟩,⟨(R u80 Z806 80),Z2117,Z2858,Z4091⟩,⟨(R Z1125 u88 88),Z2340,Z3298,Z4156⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1639 96),Z2613,Z3821⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),Z2770,Z3971⟩,⟨(R u84 Z894 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2911 u88 88),Z4108⟩,⟨(R u71 Z1172 71),Z2367,Z3323,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2404,Z3488⟩,⟨(R Z410 u137 137),Z1749,Z2658,Z3918⟩,⟨(R u80 Z693 80),(R u37 (R u7 Z1973 7) 37),Z2799,Z4013⟩,⟨(R u84 Z1005 84),Z2259,(R u57 Z3110 57),Z4128⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1440 84),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3610⟩,⟨Z467,Z1799,(R u84 Z2689 84),Z3934⟩,⟨(R u71 Z746 71),Z2053,Z2832,Z4049⟩,⟨(R u93 Z1060 93),(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4144⟩⟩,⟨⟨Z290,(R u96 (R u93 Z1582 93) 96),(R (R Z2562 u58 58) u178 178),Z3706⟩,⟨Z519,Z1868,Z2753,Z3955⟩,⟨(R u65 Z840 65),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184),Z4095⟩,⟨Z1129,Z2344,Z3304,Z4160⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u59 59) u179 179),Z3854⟩,⟨(R (R Z623 u5 5) u29 29),(R u37 Z1908 37),Z2778,Z3975⟩,⟨Z909,Z2205,(R u57 Z2926 57),Z4112⟩,⟨Z1186,Z2371,Z3328,Z1186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431716 ok2431716)
