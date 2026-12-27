import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12081004596) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 128106595147973) (lf 132507192090855)) (node (node (lf 112711552868493) (lf 16107724912) (lf 112711552868493) (lf 112711552868493)) (lf 97318390243469) (lf 132506252353681) (lf 7315628093)) (node (lf 99516071190675) (lf 33538661834773) (lf 1008927827197329612) (lf 3309867)) (node (lf 51129505521685) (lf 12953575583) (lf 1071984270166769830) (lf 13422878792))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 1794253) (lf 508967238012370992)) (node (node (lf 1302673) (lf 15034081376) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 52232641470487) (lf 140754603065534)) (node (lf 7822230218758660702340) (lf 531458844581478422) (lf 140202833862871) (lf 3211591)) (node (lf 1302559) (lf 35738356260913) (lf 860233) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 13893025846) (lf 1105927) (lf 1105927)) (lf 468400752277372964) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 6510256153) (lf 3252619)) (node (lf 118209782210711) (lf 106115288703129) (lf 436900847076114464) (lf 3277149)) (node (lf 35736342749209) (lf 565315) (lf 7449960547) (lf 139648178307096))) (node (node (node (lf 92919001325701) (lf 131954281152576) (lf 92919001325701) (lf 92919001325701)) (lf 163830319898658) (lf 1827023) (lf 974935)) (node (lf 10403094675) (lf 132504104607917) (lf 6241869853) (lf 3326229)) (node (lf 828746454143238280) (lf 4362575925) (lf 7315431461) (lf 10469212167)) (node (lf 11476967587) (lf 117111747289221) (lf 131957302051020) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 1597612) (lf 1106053) (lf 1106053)) (lf 810742502000967812) (lf 8560226109437932765320) (lf 140203907735727)) (node (node (lf 918820095555379332) (lf 13893173320) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062946280693907620) (lf 8855446076609906966672) (lf 7248511036)) (node (lf 117110136283283) (lf 32988906012692) (lf 1008927826794610844) (lf 3309873)) (node (lf 3394471143134332141588) (lf 140200686117047) (lf 7584161895) (lf 14227767303))) (node (node (node (lf 4630814725) (lf 13893009460) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 1794243) (lf 132507192107217)) (node (node (lf 1433735) (lf 16107823216) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 122060220711062) (lf 141304358904033)) (node (lf 30238650343447) (lf 855785096552431766) (lf 140202699612319) (lf 3195211)) (node (lf 4228112411) (lf 292768064666468384) (lf 7584161833) (lf 100065759117336))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 13758931085) (lf 974947)) (node (node (lf 11879456905) (lf 139653412798566) (lf 11879456905) (lf 11879456905)) (lf 11216124826914795094032) (lf 794649) (lf 3350935)) (node (lf 7896026205551422750854) (lf 864792845495992472) (lf 1153045214564942032) (lf 3318163)) (node (lf 53328528777233) (lf 1614019) (lf 15906726059) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 1695811) (lf 110511187435657) (lf 110511187435657)) (lf 11611234467) (lf 62128917192777) (lf 8523800631)) (node (lf 29138736029715) (lf 132503030800529) (lf 6510321693) (lf 3326235)) (node (lf 1270064574955216914) (lf 1564735) (lf 59380205125668) (lf 1409031)) (node (lf 29139809902627) (lf 954875284410613892) (lf 1957999) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 14228488276) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 647245) (lf 8855513644349823500462)) (node (node (lf 385041) (lf 126457259802696) (lf 385041) (lf 385041)) (lf 1062946280693858444) (lf 6241820741) (lf 572024230805094462)) (node (lf 99516071190661) (lf 12416622757) (lf 69825498701855) (lf 3309885)) (node (lf 121506572230805) (lf 12819292319) (lf 7584161895) (lf 15033171975))) (node (node (node (lf 13221568645) (lf 126455917625396) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1679437) (lf 132507191877809)) (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 6510272597) (lf 141304291786976)) (node (lf 84023517438318590189256710) (lf 104465886920854) (lf 9371950412022486253726) (lf 3342667)) (node (lf 10671579287) (lf 141300197695665) (lf 132506789404841) (lf 109961363914776))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 101716168335497) (lf 8707854109071898083468) (lf 1007667)) (node (lf 1204243) (lf 132503030849709) (lf 6241869907) (lf 3162383)) (node (lf 2214797333) (lf 12819194011) (lf 140752589668560) (lf 3285391)) (node (lf 53330676293649) (lf 5704851525) (lf 7584194667) (lf 109961632350236))) (node (node (node (lf 7379382255801213173892) (lf 14228676692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15771984035) (lf 123709085556937) (lf 1040507)) (node (lf 29139004497941) (lf 8855301943827497287824) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 14698127515) (lf 69823350956079) (lf 4353927054535982596166) (lf 12214255623)) (node (lf 3557105701) (lf 127008023060679) (lf 69826572574823) (lf 11274936360)))) (node (node (node (node (lf 1597603) (lf 16107536496) (lf 1597603) (lf 1597603)) (lf 88858040197222780681601030) (lf 745539) (lf 1974385)) (node (node (lf 647199) (lf 14228774996) (lf 647199) (lf 647199)) (lf 4228243499) (lf 121510330671253) (lf 141304358887647)) (node (lf 117108525670533) (lf 279253416822489110) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 120956816408724) (lf 140200551833775) (lf 57731273269289) (lf 16107044871))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 8486322024707295297670) (lf 7315497029) (lf 141303419314353)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 712777) (lf 3162371)) (node (lf 100615985504407) (lf 106115288719529) (lf 6510338081) (lf 3260753)) (node (lf 14966579351) (lf 140750441922736) (lf 128108541313192) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 116561118134336) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 778319) (lf 1745077)) (node (lf 5570207763) (lf 106114751766697) (lf 122060556427418) (lf 3293455)) (node (lf 101715094446217) (lf 12752076954) (lf 811043) (lf 3187075)) (node (lf 2885984291) (lf 97926090784102505085681668) (lf 7584194637) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577771) (lf 132505178579089) (lf 8523833435)) (node (lf 46731190509573) (lf 3557187603) (lf 123709890928845) (lf 3227943)) (node (lf 14698111123) (lf 11732417495893667069982) (lf 131407277777095) (lf 548871)) (node (lf 95119098552483) (lf 1646665) (lf 69826438291503) (lf 123156577386536))))) (node (node (node (node (node (lf 548869) (lf 12215222326) (lf 548869) (lf 548869)) (lf 99517145063557) (lf 128107132035269) (lf 140203907735787)) (node (node (lf 95118293049477) (lf 17046683715) (lf 95118293049477) (lf 95118293049477)) (lf 130304007577765) (lf 8855446076609906966728) (lf 8188166236)) (node (lf 117108257235091) (lf 29140480991253) (lf 1008927827197329564) (lf 3178801)) (node (lf 51131384602653) (lf 17114341567) (lf 127558852591782) (lf 1695751))) (node (node (node (lf 1409392645) (lf 13087703092) (lf 1409392645) (lf 1409392645)) (lf 127004935774371) (lf 1925325) (lf 508966138500743216)) (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 52232641372183) (lf 140754602934462)) (node (lf 7822230220957683957892) (lf 105015777091751) (lf 123710025162911) (lf 3227975)) (node (lf 2214846487) (lf 35738356162593) (lf 860201) (lf 92369177608216))) (node (node (node (lf 73735) (lf 116560447045686) (lf 73735) (lf 73735)) (lf 468396903785332744) (lf 14027432077) (lf 9445818464106941382832)) (node (node (lf 9731940489) (lf 131956428636256) (lf 9731940489) (lf 9731940489)) (lf 62125695639569) (lf 696393) (lf 3285391)) (node (lf 6715326495144419672198) (lf 101716973658265) (lf 123710025212113) (lf 3211615)) (node (lf 53330676293663) (lf 581699) (lf 8255299691) (lf 92369446043676))) (node (node (node (lf 110511187370117) (lf 139650862661696) (lf 110511187370117) (lf 110511187370117)) (lf 163834346455083) (lf 1958095) (lf 974903)) (node (lf 10403111059) (lf 132503030833297) (lf 6510321749) (lf 3211543)) (node (lf 101165338640520) (lf 4362575901) (lf 59380608024644) (lf 10470088732)) (node (lf 11476983971) (lf 954875284611965122) (lf 131957302050988) (lf 11544100904)))) (node (node (node (node (lf 1204357) (lf 13423181896) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1044945627757707400) (lf 140203773485287)) (node (node (lf 918828891648401540) (lf 116561655005256) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707655931444491223180) (lf 5704933395) (lf 2089087)) (node (lf 86321931657349) (lf 29140413874196) (lf 1826911) (lf 3326257)) (node (lf 3394471143134332141580) (lf 140200686117039) (lf 860263) (lf 14228185172))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 100617059360931) (lf 1925315) (lf 132507192107185)) (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14899929238) (lf 141304358904001)) (node (lf 47832447000599) (lf 104465954168998) (lf 140202699579551) (lf 3244363)) (node (lf 4228112407) (lf 35738289045536) (lf 62129453998121) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 131953610063926) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 15906611405) (lf 974899)) (node (node (lf 14026940553) (lf 139654083887216) (lf 14026940553) (lf 14026940553)) (lf 11216124835161333678096) (lf 598041) (lf 3227913)) (node (lf 1253401) (lf 833265998702641304) (lf 123709958095056) (lf 3342687)) (node (lf 53330676293661) (lf 1630403) (lf 16040943787) (lf 105563585773596))) (node (node (node (lf 110512261177481) (lf 1597519) (lf 110512261177481) (lf 110512261177481)) (lf 15772000427) (lf 62127843385361) (lf 7986798679)) (node (lf 29139004465171) (lf 132504104607889) (lf 6241820749) (lf 3178785)) (node (lf 10671595675) (lf 35738356211759) (lf 59380607778852) (lf 1409159)) (node (lf 2751766563) (lf 1630279) (lf 62129856929895) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 14362706006) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 630851) (lf 9372026984762365821102)) (node (node (lf 647185) (lf 131954818023496) (lf 647185) (lf 647185)) (lf 3288719399) (lf 51132995510293) (lf 572024230804963390)) (node (lf 117108257235077) (lf 101167217803412) (lf 69825364451415) (lf 3326269)) (node (lf 121506572230797) (lf 17114325175) (lf 62129454243881) (lf 15033491552))) (node (node (node (lf 10000375941) (lf 131953475846196) (lf 10000375941) (lf 10000375941)) (lf 6715398561535624495238) (lf 5436448837) (lf 141303419347177)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 712789) (lf 141304291786944)) (node (lf 87421443301523) (lf 106115288719541) (lf 1843297) (lf 3178833)) (node (lf 12819095707) (lf 106115624272048) (lf 128108608430249) (lf 10201194520))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 1695823) (lf 811091)) (node (lf 1543675923) (lf 106114751783081) (lf 14967087323) (lf 3211535)) (node (lf 144128933447761928) (lf 12752076954) (lf 140752589652176) (lf 3309935)) (node (lf 87046200935750735069642768) (lf 4899512325) (lf 7584194667) (lf 10469629980))) (node (node (node (lf 7379454313395251101828) (lf 14362001475) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 132505178579145) (lf 1007723)) (node (lf 29138736029701) (lf 8855301943827363070096) (lf 123709890978005) (lf 3227941)) (node (lf 10671579283) (lf 69823350956063) (lf 4353927054535982596134) (lf 12214919222)) (node (lf 2751766533) (lf 7896134315035445444742) (lf 62129856897071) (lf 13892911144)))) (node (node (node (node (lf 873787397950718084) (lf 17047060606) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 62129856946225)) (node (node (lf 647215) (lf 14362001487) (lf 647215) (lf 647215)) (lf 7449468971) (lf 120960574849172) (lf 141304358756543)) (node (lf 117110136348821) (lf 531458844581576742) (lf 123710025195735) (lf 3178821)) (node (lf 120956816408716) (lf 140200551833759) (lf 925801) (lf 16107233392))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (lf 62125695688745) (lf 712729) (lf 3187075)) (node (lf 118208171548823) (lf 106115288719513) (lf 53332689952801) (lf 3227987)) (node (lf 14966841503) (lf 1153027620231119024) (lf 131957033337000) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 117660629778496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118005452542083208) (lf 909391) (lf 1736884)) (node (lf 5570224147) (lf 97318390276241) (lf 1810525) (lf 3326223)) (node (lf 828746454143238280) (lf 1392794) (lf 7315677253) (lf 3219847)) (node (lf 3422904355) (lf 117111747322053) (lf 893005) (lf 123155772080156))) (node (node (node (lf 95117487743109) (lf 15435874371) (lf 95117487743109) (lf 95117487743109)) (lf 95119232770189) (lf 132506252353737) (lf 8255283293)) (node (lf 46732801187861) (lf 3691405347) (lf 123709890928797) (lf 3309863)) (node (lf 981871590655615122) (lf 11732696719620923834398) (lf 131407143297191) (lf 1597447)) (node (lf 99517145063587) (lf 40136939708425) (lf 110620845065368920025317422) (lf 126455112319016))))) (node (node (node (node (node (lf 548883) (lf 12886310976) (lf 548883) (lf 548883)) (lf 99517413499013) (lf 1044949476249747652) (lf 140203907735783)) (node (node (lf 112711552835717) (lf 17047249022) (lf 112711552835717) (lf 112711552835717)) (lf 130303739076749) (lf 8265082710607389065360) (lf 8188166204)) (node (lf 99516339626131) (lf 33538661720085) (lf 1008927827197264028) (lf 3244337)) (node (lf 51131384569877) (lf 106115691372719) (lf 130857387475110) (lf 1105999))) (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 1794255) (lf 132507192107241)) (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 1237015) (lf 105015777091735) (lf 140202833862815) (lf 3342663)) (node (lf 4228128799) (lf 35738289143856) (lf 7047028777) (lf 11543969816))) (node (node (node (lf 188423) (lf 117659958689846) (lf 188423) (lf 188423)) (lf 468400752277372936) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 11879456909) (lf 139653010145376) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 696345) (lf 3293443)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 141302345490653) (lf 3244383)) (node (lf 35736342732825) (lf 680003) (lf 4501501009324950700074) (lf 11544002588))) (node (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (lf 96218878664867) (lf 1712209) (lf 8523800679)) (node (lf 84672462880915) (lf 106114751733905) (lf 53332555767837) (lf 3277079)) (node (lf 101165338624136) (lf 4094074909) (lf 59380608024612) (lf 11274616839)) (node (lf 93469629776035) (lf 918844288368394372) (lf 130307833036972) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 1409103) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 1044949476249747592) (lf 140203773452463)) (node (node (lf 139271) (lf 117661166649416) (lf 139271) (lf 139271)) (lf 1062946280693907596) (lf 102157552558725185994768402) (lf 69827243663455)) (node (lf 99516339658901) (lf 32988905898004) (lf 69825498701915) (lf 3244349)) (node (lf 3394471143134332092428) (lf 140200686117023) (lf 7047274569) (lf 14362001415))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 127005338427555) (lf 1925339) (lf 141303419363561)) (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14430027926) (lf 141304358772929)) (node (lf 30238650327059) (lf 104465954168982) (lf 8265145767599913156766) (lf 3260747)) (node (lf 6375596055) (lf 35738154827808) (lf 7047028777) (lf 10201096216))) (node (node (node (lf 1237127) (lf 139650191573046) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 14832738445) (lf 1007715)) (node (lf 14027202705) (lf 97318524526761) (lf 1794139) (lf 3293449)) (node (lf 18143619768329) (lf 864792845495894168) (lf 140752589668572) (lf 3211631)) (node (lf 35736342700049) (lf 1613893) (lf 130857723322538) (lf 10469531676))) (node (node (node (lf 110512261243017) (lf 1695939) (lf 110512261243017) (lf 110512261243017)) (lf 11745452195) (lf 62128917192721) (lf 7986798647)) (node (lf 46731190509587) (lf 8855301943827497320616) (lf 6241820701) (lf 3211553)) (node (lf 10537361555) (lf 35738356211743) (lf 1892455) (lf 12080021511)) (node (lf 3557072931) (lf 56630687899719) (lf 69826572574827) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 15033794656) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 745551) (lf 9372026984762097385646)) (node (node (lf 385031) (lf 139651399532616) (lf 385031) (lf 385031)) (lf 4228259887) (lf 414377900465750036) (lf 572024230268092478)) (node (lf 117110136316053) (lf 1499191) (lf 69825364418591) (lf 3277119)) (node (lf 121506572181645) (lf 17114325167) (lf 7047274569) (lf 15435874311))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 6241787981) (lf 132507057856721)) (node (node (lf 3288473613) (lf 131955623329876) (lf 3288473613) (lf 3288473613)) (lf 8781505959783715651750) (lf 5839167513) (lf 141304291655872)) (node (lf 100615582834835) (lf 101717107974313) (lf 6510338141) (lf 3211601)) (node (lf 14966579355) (lf 1153027620231119024) (lf 132506789159081) (lf 13892780056))) (node (node (node (lf 22541129293829) (lf 12885549120) (lf 22541129293829) (lf 22541129293829)) (lf 6789194545579406164104) (lf 663631) (lf 811059)) (node (lf 1812111379) (lf 132503030849705) (lf 14832853147) (lf 3244303)) (node (lf 101715094462613) (lf 1556650) (lf 843875) (lf 3342703)) (node (lf 1335331) (lf 5704884293) (lf 893035) (lf 13892812828))) (node (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (lf 97318390292645) (lf 132506252353741) (lf 1007707)) (node (lf 46732801155093) (lf 3691421747) (lf 123709890977949) (lf 3309861)) (node (lf 120407194820755) (lf 69823216672815) (lf 4353900032388126785574) (lf 12885426183)) (node (lf 3557072901) (lf 8486430125394151096454) (lf 69826572574767) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 1695949) (lf 508967238281003088)) (node (node (lf 9961593105864873607174) (lf 14362992726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 1761367) (lf 140203773386943)) (node (lf 117110136283269) (lf 531458844581576726) (lf 140202833862875) (lf 3227973)) (node (lf 990878240020267148) (lf 9371810785588483047582) (lf 7584161865) (lf 17046683655))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 131955757547606) (lf 3288604689) (lf 3288604689)) (lf 62126769446959) (lf 6510256201) (lf 3195139)) (node (lf 118209782161559) (lf 101717107875993) (lf 6510321697) (lf 3277139)) (node (lf 999903581552459926) (lf 140750441873584) (lf 1925227) (lf 126454038577176))) (node (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 1712335) (lf 1040503)) (node (lf 3025491222364862709779) (lf 132503030833321) (lf 6510321755) (lf 3178773)) (node (lf 84122707067016) (lf 12752076954) (lf 7315677221) (lf 10200743943)) (node (lf 3615787041520735256611) (lf 112713432342661) (lf 132507057873069) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 123709085524113) (lf 8255283261)) (node (lf 83418980732527781374738436) (lf 3691405331) (lf 123709890863261) (lf 3326247)) (node (lf 1286173) (lf 12953575607) (lf 130857454854342) (lf 1105987)) (node (lf 99517413499043) (lf 44535120437257) (lf 110621361578709332567638062) (lf 131952670539816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1409091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 810740302977712260) (lf 936859236700815496) (lf 132507192058031)) (node (node (lf 112711552966797) (lf 13422420040) (lf 112711552966797) (lf 112711552966797)) (lf 792728653582860428) (lf 8855378520966094717072) (lf 8188035132)) (node (lf 117108525670547) (lf 32988906012708) (lf 995415378645057692) (lf 3260721)) (node (lf 2213753419977885646860) (lf 106115691372703) (lf 1908841) (lf 1695879))) (node (node (node (lf 4630683653) (lf 12080242740) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 1925327) (lf 141303419363565)) (node (node (lf 1302663) (lf 16107044943) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 14899929286) (lf 140203706269886)) (node (lf 30238247673875) (lf 105015642742935) (lf 140202699612375) (lf 3162443)) (node (lf 6375612447) (lf 35738289143840) (lf 7584161865) (lf 98966247473176))) (node (node (node (lf 319495) (lf 123157516910646) (lf 319495) (lf 319495)) (lf 468400752277356552) (lf 15906480325) (lf 1007735)) (node (node (lf 14026940557) (lf 131956831289446) (lf 14026940557) (lf 14026940557)) (lf 11215908654132681310224) (lf 794697) (lf 3326211)) (node (lf 7896026205551489900678) (lf 864792845495992488) (lf 141302345490641) (lf 3277151)) (node (lf 35736342732817) (lf 811075) (lf 16040960235) (lf 98966515908636))) (node (node (node (lf 92919001391241) (lf 13423370312) (lf 92919001391241) (lf 92919001391241)) (lf 11745468587) (lf 62128917192781) (lf 8523800663)) (node (lf 1220629) (lf 132504104607913) (lf 6510321741) (lf 3326231)) (node (lf 1269787) (lf 1423172670715232284) (lf 57181181870116) (lf 11275395112)) (node (lf 1351717) (lf 954873085387358340) (lf 131957301805228) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 1695916) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 1044949476249731208) (lf 9372026984762366017742)) (node (node (lf 253969) (lf 123158724870216) (lf 253969) (lf 253969)) (lf 1062944631225090188) (lf 1744981) (lf 572024230805094494)) (node (lf 117108525703317) (lf 101716973625493) (lf 69825498701911) (lf 3277117)) (node (lf 86322065875085) (lf 12819292335) (lf 7047274537) (lf 14362402902))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 127005875298467) (lf 1053962173398220994) (lf 141303419363505)) (node (node (lf 1695919) (lf 117661971955796) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 122060220711062) (lf 141303419248833)) (node (lf 47832447049751) (lf 101167352037526) (lf 9371954918371161129118) (lf 3293515)) (node (lf 6375858207) (lf 141300197744817) (lf 132506789404873) (lf 13087473688))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 15906480269) (lf 1007699)) (node (lf 936845489248239752) (lf 106114751783085) (lf 6376104027) (lf 3326221)) (node (lf 2214797335) (lf 864792845361676440) (lf 1153045214564942032) (lf 3244399)) (node (lf 53330676293657) (lf 5167980613) (lf 1941613) (lf 13087506460))) (node (node (node (lf 6198790635083801870468) (lf 14227767363) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15772016811) (lf 101553310987325458780586000) (lf 7986667575)) (node (lf 46732801122323) (lf 8855234388183685070992) (lf 6241755165) (lf 3277089)) (node (lf 120407060603027) (lf 69823350956087) (lf 61029808365607) (lf 12080701492)) (node (lf 29139809902597) (lf 98530627489893313900199942) (lf 62129856929839) (lf 109962437656616)))) (node (node (node (node (lf 1597587) (lf 15436447846) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 876623) (lf 9372022478413690945710)) (node (node (lf 385055) (lf 14227767375) (lf 385055) (lf 385055)) (lf 7449485359) (lf 14832804037) (lf 572022031244836926)) (node (lf 99516339626117) (lf 30239992635415) (lf 105784551419033653416149022) (lf 3309887)) (node (lf 86321998758028) (lf 17114325151) (lf 7047274537) (lf 15436144742))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 8486322024707362447494) (lf 6241755205) (lf 132507057856689)) (node (node (lf 2214731785) (lf 139652204838996) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 794711) (lf 141303352131776)) (node (lf 118207768879251) (lf 101717107974297) (lf 53332690051105) (lf 3244369)) (node (lf 12819095703) (lf 140750441922744) (lf 131957033582792) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 13893107776) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123428) (lf 647239) (lf 549504032302579762)) (node (lf 3422724115) (lf 132504104607919) (lf 14967070875) (lf 3260687)) (node (lf 101715094462601) (lf 1556634) (lf 876643) (lf 3252619)) (node (lf 2617548835) (lf 5704818693) (lf 925805) (lf 116558702215196))) (node (node (node (lf 1207006482650996740) (lf 15033172035) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 97318390292621) (lf 123709085556881) (lf 8523833451)) (node (lf 29139004465157) (lf 3557187619) (lf 121510733455517) (lf 3211559)) (node (lf 14698143899) (lf 69823216672799) (lf 4353927054535982366758) (lf 12886007872)) (node (lf 10773132748219717271556) (lf 8486466157489704943750) (lf 69826438324327) (lf 117659019165736)))) (node (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 96218610196643) (lf 1679555) (lf 508967238281003056)) (node (node (lf 1187975) (lf 15033172047) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 6376054807) (lf 140754603065566)) (node (lf 6641530511650192507012) (lf 531454995955236886) (lf 123710025195679) (lf 3342661)) (node (lf 120956816359564) (lf 1581121) (lf 7584161833) (lf 17046757502))) (node (node (node (lf 7231862348606289805445) (lf 12214460470) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 139652339056726) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 794709) (lf 3227907)) (node (lf 118209782145171) (lf 106115288703145) (lf 53332555735073) (lf 3342675)) (node (lf 35736342749213) (lf 1597507) (lf 7449976939) (lf 131951596797976))) (node (node (node (lf 92918464454789) (lf 126456722931776) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 1695943) (lf 974951)) (node (lf 10134659219) (lf 106114751766673) (lf 6241869909) (lf 3227925)) (node (lf 101165338640532) (lf 35738221977629) (lf 7315726373) (lf 10201653272)) (node (lf 11208532131) (lf 117111478853765) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 16107044931) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125901) (lf 132505178546321) (lf 8255152189)) (node (lf 86321931657363) (lf 1482805) (lf 121510330736797) (lf 3260715)) (node (lf 51131384569883) (lf 12953575599) (lf 130857454854310) (lf 13422362631)) (node (lf 99517413531813) (lf 114912455614661) (lf 110621361574202983892762670) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a43534a8d87062a3255ac6ab0c0a18f2556caad01392ace26184bf111d077610681dc95631a442f48584955f19c432b4aad8da21d643754aab8bd218f2554ca9505192a9e3568a74954b0da418e4aa388c211742a84a998ce2136c54c4aa186ca290254fc2910b920a1a54ec12500a6057254dc6711533175c341437b86f61c5638a809c8daf1d4436b44a3894615d254bc26706b12a562e786829527079c4744a9185c224124f4c65d13d12a3e25f84c50f752a3648582d69517039c4ff4a8988961402543c2f511f92a1625f8a83896622e2540c4d506ad29fe33086631089241623f890494fb0bd418d4a7b80fa065a52cc5df0c81293e5278a5894f30bfc4d443e987920fa253bc369077129d61c183b894e716bc302864294e307c44d24a6f8c0617743204a6d86ca03ec4774a6b85ea23e2534c3f1094d299e135835494cb0d941844a6383e20c2a530c36906a9297e09b84aa94bb04f4255496b865a0cac09c896a94b704d40ad4a598c86191422585c7085d295e0db80b094ab134c25349d98cba2762529c5e912350e161c383850161294622f8a20922b1fb448a87c2921b24342d685950ff5293e1e483cb0809243648687ee85a70b94169439987320e6c0584a4d88fa1542525c13d02c5292603380ce948f118c22e8642948b11a43114509932a0c1a281c5090842140a521c64b061129063388686947f049451ec50b095528ee2e58272947307e41348286946f09a40f24a3582da0662519c2270c0e15fa518c2e900d60972517c995061128b618d86510d0528ae3388692945301f40cf4a279332067a35cc7590d72001a38ec7570e3928961b4831a94470d9434446cb8eae1b2a510c6050af9287e38182c8943b13a43434a1b867e0c4a50cc36110c51cc6398841a942f196445b4a1581e20c22509c1f10b3e091a508c20b0661283e17a831e941b0d841834a0b8cb220d2504c3690661281e31986b0940b01b42054a0387e215f2500c129024e1b024ffc1f111d127f61e889e493f704ac337831c86a705ac1a949f987da15d246fc2df059e02c2163c2c711be0272369c6d3013927de1f689f58aaa15c24f9c0e7061127c6078830a93df198c18d49ed84520caa4f5c1cb075927a6331884c8e571cac20d49e7838a0e9a4f2c5550ac5278e09e84ac93c3082c12049df80a6091a4eec13d0659276e1b4832a93b3197c46449d7827a0cf419649d581ea0c2a4e9c369056e0eca4e8c5b50c891d06110832a8e5b1d04361c41b0d861cb24e7c555139b082c2ba49cb810e0a424e4c64d0ac9271e135828e938b04f419748fd8cda23f24e1c045008e0c7a4e0c6670ce225f24dfc5650c9a1a122ccc2130b32090a4dec0f5061926ee1be83569373038426a817a8e2b1b5c3a88714936f175c34246dd800e03f435c87590db926d609d84aa9367146c25349b18d5e154a4d7c36f07490b5616a80b0935b018c1ef840a93571814114857e85af0bac16b80b08e4f12042a846bb8d761c9c20d49a9891e196a4d3c13d12b126962aa856493470fdc2d983f2934319c4342499f817202dc1d5499d8b7e17042b14697836a135c29746958d2e191c34a499b8c961944349499980fa264a4cbc2d91305265632886869327261c058899182d60e441ab498784ce261a4abc33f12ad263e1f884ae931b05b4072498b84d20d4a4c4c7290835261e1c7835491c70e5447149858a421a8a4c1c1f904a92606134835a92ff0e44196494786fe251a4bec50f0d2525ee16680b092f30e4c1964977872a0d524bac225071e0ca24b9c4710aa525c61c5838d016125be12e81df04bd25b61be832c92d70894058496984d20a224b3c36906ad25961af830c92c7173c31f496186de1a424afc1ff05ba097a4aec39b0659256e114825a92b30fc4256457b8af61a9a4abc2d903fe097a4aac221065d254e110825492a30e24350494f8aaa162c2b3494d80360f241e5840a929723a44214949850e0a242278088928f0e04058494588ba117c20642d385a602c2104c25f04ba077c104494387060d5a4a0c3630d1124fe1f88582927b16d416e8258927724ec16c82dd10c124ee40282e7103124e60818160926f147c26c493586860d1440f487190e2006a499c47b081924c63c58899016124be23d855291b7219c3c088da8dff1d4437f492d86820d0c3f4492b85ce190a494c1b502f5249e04e841b0da61d6c394492586560cbc0db81449247084c2cb8240924306c40718142923f17c430f491d838a0eb248dc50b0d1d24661148582922f06cc26c491589fa13d4217491389762232488c4ed0d0d243e0f3825e921b165c448490b82d60d5a484c66d0ae6195418f490789b61a0a36dc7250d93027436486da920b01f4067490382660392480c1e3047123fe17083b891fb084c18d48fb83ce0c1a46cc66d11b123e60f8830691ef073c1d348f580fa0a42479c1cb074d23c619f83b48d83001c04e86bd0eb61b4a35fc0070d821afa477c2f5061123b625788eb824a0c72474c2f50615239e003841b0d7e1d5c39548e5868a0ef2471c3970161238604e82c911bf1b443ac870291bb0d4414648db83f6080c00d442b8856006a46cc2130ae6195418d48d7842e17cc2b948d391a612dc46ac4c71119234e45c84b9111d234645784b71161233e42284b7108d23362cd858b118d) (ReplayFast.packedGroup 6 0xbc2435c00f10d52dce42b8b7296d3003c5b44b87970e12b25c8c37106e61b125c7c5550b1e15925bac82916e92e362e386109717037c0a24b899082006400780170f152e1e0a0852f094d2e161578234970715f42c182b10c252e061e8856696ff11942a74b7d8bda1cba4bec66712f92c263328b0896f719b4109858f0aaa15d25bcc50d0a22249a5bbc0590b56091a5b6c00f16d92dd600c8017001e1dea5b9c019002e003c3c0474b8dd21d2a5b8c467124d2dbe1f584a896db005c00c874896d70b041d54b698032005c3ac486b803221aa500c20f041a28025b3c60b0af9062627481cb03112d962d187f896c706c4071814896c301f41434b5f857a174c4934b5d84160c7c092815d04a2057a5adc67114560e9c1d28687034e133c28b80bd0d921d2a5acc60b0b992d5e2a9869b0a952b5e16d82cd15ad2d5613481f9044207925a9c103026a04cc0ad897500ce02c25a8c37d06760ecc46f813906592d3e16c834507652d3601e8b1296970b8435783b89693299c00b4b47914213243da4b39967222825a2c889098e22825a1c49b01c20d5a5a0c7af09761d8a59fc4c911892cf63e784c90f5d2cee46284b7117d2ce625b889c966f20f426587a8966b1f04265889496670d441d7828c92272ccc48987b0966712e426587b896632cc43dd84cb111d2cc62648b2f898e1ec2596c06908fe033a595c17113752a3617b82f90d7d268e32e89d9045e1d5a4c4c16b07220d6249bc39306a9240602f80ce910b05dc2798936859f0b3c16f83528dab143428787310d861b5436385590cad22062eb87fc826704cc0b980e486a7251c1a980b090fb1a2434284e109de19cc395487983e21f0a43ac2f5063921c60bc842890db2264134826b001e21ae00b876a90cf099c134842f0161214601b808890471afc2ed872a90130a3414385dd0032003c10347ed90ae09ac007885704d209ac00b87808f371aac546401b8f36006a3e7c79310451ebe3af87ae8f171dcc40447818eee1fb23bdc76f0f9d1dae3c588708ec71e3c3bd475b8f2e1d6a3acc7630eb11d5e3cf87568ea31d9c3a847498ed61d2239fc7810e7d20ee22f89a28e771e1439d471980821c621e5c05107950efe3be83be8e7b013c48043f788be0fda1f9c45f07e50fd622f83f4885f1e1c39e43ef88ae0f0c1f74019803210ba007c00f085d005e00b842e8037220400d482390f2006a3d7c7af0035202641d801a8fdb214400d47cf9046006a3bdc87500351d6e43e801a8eb31f3c00d4757910a006a3a8c7ed00351d26404801a8e7f219c00d473d90da006a39dc86b00351c663bd801a885310a400d43cb8796006a1dfc3bf0035107e20f801a87930f2400d46c78e321b1a389c7190e251c2e38c870a8dfb1c6437e46e98e321ba2373c7190dcd1b8638c86e08d9f1c64367441b8e92106a04ec7490139001e3a480068d9b1d2436647398ea21ce2246c75709191be63ab86f88de71d5c37946df8eae1b7a391c7570e451cbe3ad89888d7b1d6c35e46d18eb21b42246c73b09191b6639f848c8dab1cf4246441b8e5e106a04ec6d901391b46368809c8d8b1b5404e40078d8a001a363c6c7000d25ae19e896a949f291c5274a01808a2802394c45b0e51235e33688d6946316d451849158fe62452594c58b1349268e1e589a2843b011c10e4219808e086210dc047043512361e2848c8bfb116c2fe45fb88b617ea2ffc45b0bfd146622c85188a2f116428b43d987820f6202dc04300b50fbe02483ee88df11542374131808a04c2519c5b114652a161c986a680e7012c039406f809601ba038c04b00e1121e22e8486890b1174242448988ba1222241c45d090505160268144829301340a44143809a050a0a3c04d028d24061548900846f013c11b4235809e08d2308c4630c2108ce02782328473013c11c48d1950a2342297c4610a5d0f8e1e483e287cb0f241f243e787920f9a307c4630c1d184e23186128c2b118c30a453188c214c2296c4610a590fde1e583f687e70f2c1f9461788c6185a1fac3cb07e928ee1568a3a937306444dc469788c21a5a490c04d12412c36230845d16192c9e2f88b258aaa15ca591c6470d0d2c8635683ba963f1ab458ec5210a992c6e1b28b1989da2902502c3f114091b5e36b809c962f0be417b81ef0d7d1c56348861f05761c5258ac48b0cad1c56347861f035e0b0c38a83789627178414846bd8d7a001a588c50b14552c3e02f8254961b152c4504b0b84162aea584c5f10d212c1e1e38656960b187431185ed0586249a581c4e30d052c061e8856a95ff16a42b24afd8caa159257dc13f065915ee2bd833095f3159432a830a95ef0d94561c4ed15852bd616d80b095e711040674af182da0d5a168c2e305a202c2577c26706a92bb61348354920b01a44824aeb8a161a4a394c41b0bf61ca43ad874c95d311ec2a54a9381ce2a4a383c7070ea21bba4bfc13912fd2b9e28584a695cb12cc26287b895c705041964ae189a61a8a56fc44b089a0a3256ec3650d0d2b6e026804f06612b6609e84a895af02c456ac04d009e0ca2569c06d02c92b463388682959f07c43d14acd81ea0c22565c0c9007d2b262e386a0951b2a3453a4ac782f60d5a562c3830d492b0e07d8a2e95830e0c1aa4abf8a2a144c4934abd8416084c55dc58511492ae61f584ac956f)) (q (ReplayFast.packedGroup 6 0x78c11a4b818aaa16345c04d3b84d60d6a69cc5cf0d1134de27984f9003134d61e981f50acd34ce4568019002e1d5a698c43d090d34be2aa858d0ac934b603d802f04ea033a695c4a5080d34a61be832a961f08045874d278b9e313a692c229127f16cc49f4c318a1e14346184d238232041c3bd49259a1624921f9c05107e53486112838f0655347e111857e8c5f08a42c0862f04ad34760b6819c93f316342aa89f89a37330c63c4d19879e0f4c4734d17865e06dc1954d158f4e344e1b087aa9a2319c43474d0f87261a82686c03104a9342e026804f065d342616d805f1a0f080412f4d0585b623d2681c229065d051607181449a030df4196832b044a0ecc17280b1036226ea67fc5f10bae162430f4cfd87e2280c52984a699f719941b885f90d2133e63388b0899ef175c4d04cf586d21a4a679c44707d133c6385873099df1b242ea85db0e6133b61be83b499d70e2c674c6090d41339e2eb8ce58aaa16242b24ce38cca2c9a670c5d71605337e23184610d3d33762e3861699b7107422e845f199e101266cc06d04bd335e035825e828b06c40a24cd58a3a1a8a56ec67109d22b72669c22f065d33460af802d02c5333e01883e889631fd43fc84b10fed2bd61528af4999b19c450e4b698faa2da2665c36119930b041d24cc785560abc0f24cc583e20be4074830a998719cc2ea86849983082c12a4cbf83c609525f9c55717e532f609a89389977175c3444cb9945e07b40fa80eb104532de2748365192303c45174c7b8d5629cc302847f1921319e2708c7a8e370d94186830701d603dc32882f7132a1afc34284e109de319a35cc6b90e360f6265ac4e9196132ce1b289a099630d942844caf83e20c324adc33d12b5308e1f88c22995b0cf409c816299570a5c1498572995308a419e832a994f195447c4c9d83da07d45468c9c994b03ac1844ca3860e328632a8566993f07b435f4c9d861203ac35e4c9b83e20b2264cc6011405325e173833f04ad3256300857e99270b744e549618ce22582648c6ab12e21a82226c199032e11340454c8f817202ec3114c8d87120eda645cc710d09322629086a90d3d285617a8a1492bb04e44ae4b5f85ea0c1a381c2dd0c791b461b5836d0da21c0c5af84dd09ce31741644b5f8da21c0c34386890cea2d7c1644c8785ea27ea5afc5d916bd32160dc814295730c7c2ba81251571320e2eb861e99030dbc3348a7c98ef0bd463b83a498ff043c24d4c7d89ba31ee33a868698f31a1c342843b09ba1caa63bc31b047a0c1a63ac3a5075a30e41b581d1124d31ce15f81d1075931c6326856298df0c341838c6d81e62a32635cafd060d29c62eb8a7098d3314c2b14c678baa1caa632c1f10ad5318e0f8824098c3039c1864c5f86e20dcc4934c5b8ba6316a62ec2bd16be249c62dc6730d0931662fa85ed124d315e1868b17061131562c486650be227d2593c589164d27de33385f113ed314e326868298a3009c36e4c4f879a158a626c22f0661312e25684a70372037c0a14c4986be0e9a623c44507d131161f68576988319dc6204c4387a62a32620c679124d2dc609284a888db11b45b84b8f83e22e3a61fc3ed0ae130f617283bc98770dbc5844c3986da070e0e183a6986b0aa461a4c3783ea0c2a619c669186530d60f1827285ab0ba416a4c3385ea0dbc18e4c3187de1c8c3954c2f83e2159a36dc5730ae2084436d83ee985b11ec2074c2b8ca21a42614c337065d309e13881e4984b0bec17e86bc94b304ac190447985c611e452c4c238a42129a610c6830ce619d43984c1f8426091260ec67118370dbc33486929833199c287868e982f0b841de4c15856208ca609c4df0d0d30463e481170f15303e09f8958923b0b0448e45c18b82195a606c08b033d302e1b486a497c7227c5f14c0987e22882603c2df11e92fa65f08be8980b0d341894c03876e0ef416f897098030c3c1484bff822e04143b54bfd853e0a5c1204bfb852e1ca25fcc5570ac52fde301869e97eb0904105832a97e71cac2ac86be97e31d843e6892697df138c5204bed85862ed25f5c557172617b415d82610b892fa65f3892703820dcc1d34be785720dc41d240958e621c2c3638043008e023404a82cb04892f963ce8883124d2f8e3c88877124d2f8615f8bdf839a0eb25eec2b70c3d2f6e265888a97b317b4348472d87662b8c46f44f18e5a13c25ebc7db020a045c3e74bd589d62f4e2ec868297a302fc3114bcf93861dc25e6c45508b618725d8c55917612f2e4068769100e249a5e4c38913092f1e1b483a6973b0ccc1de8b9d076d280618d8a0106392f160e686c4978707041d34bc1848e075c1224bbf843a09125dec08708a121ae44c886a977722a400c800f002e006a5dcc1cf07592ede331881c976b0ddc1ba86d2976707c457c4bb183d615925d7c2f705f207bc35f8b9096fb188c5be846d0da50086120802104892eb608281170f5d17be35e86bf0da617bc3954bab80b2090a5d4c45508b618825d3c2bb053a0a8412085610c3d2e961b48b088e871d0c28b41a5834a069c3494ba388b611643474b07878a2c1a5bec6230c3e119c5be4b9f8fe62e7a5d0c20506252e7e0078019002e1d425cec38705ad2e6e1b483b29733082c5924b978be219943474b9581c204822e8c5d10aae15925c9c5ed0ba2187a055c0ab0142) (ReplayFast.packedGroup 6 0x26e44928b59003211441e683db0b4a361a492c34f01ce0e7435989250aa62e1c1f88d9b15f20c342eb836110c108b6576836915ea35146ca8db90cb2004c134820b03be08b41178287051e0adc16785cf130206cc0588c631b9937461b08dcf8cc631da631c5a318c5373640e881f0b46198c1d5831b06420914328814d0d061e9c26d810f1451372e18688e91b930d8441b4d959b2a2bb26a2c2231a8936e600982690cb21f946dc86590fca359c134828d050e20242e781e70ffa166c6db8dbf89b6352432a830b01ce067a6dcc2b7059e1fa41b083551b230da41d24af595ea2bb24bdc01314720b6c4bd4d49851a0a1c2e781e70ac92bd66ca8d9115ea359c13486591a920a3414388090b9e079c6d2837d15821ac427d819f01ce36fc6dc8ce7109536e64748ce71065352657a801304d2196415282cf130206cc6c980b1019a1adc6a486b29b2336540098a3905b60a946c8898095eb36540098981036636e457a8a389b7319646ca89811b2606cc009826903aa16246dc81e7050e0adc15282cf016202cc6e28dc786d235b43f28d970fd135b61b481f10eda208440f883119f2197c2aa883507560e4c40e88fd11b2235c10982fd0bd60c840d18d6c9b8b1ff40f888329b7319646ca89811b2606cc009826906d236e42e7828d056e0b3c2eb88331b2e21826dccda511be36e26d2c3691b7a0e4c6d28dc38ffa33943fd4da59b4a36a44304da59b4a136c0cf80e71b7e33946e0c83311d2212a6dfc83111d221226decdad1b7736ec59488c69b7736bc4188ccb10bd36be67c8dae9b7316241be8947077a0d2c0878a2909b636de4e486829b6b1fa43f38db386c22d7a6d8c361134136be4318ccb106936b63fe8ce70ff536ae27d854a9b53217c2c9881e9b4f1ff43ff8cf90ff536966d08da306c21a226d1c83305821f926d0cd97103a1f9449188309b3f06cc15280b1019205740b2832516c5364e134835506b606cc6ca80131ace0b446c988089b3b1fe416088c29b371e9c419882516ee1f920e7c1cf07553666417885d1b2f0d841d241cf839e0e941b087a69b2b09a40098d67010e01f400c894711c60d6c0d98993073a331c15982850b99364e134801303f22d841ad8cc71b2306cc0584809851a177c4044d8f90662c244184d8b854a362a2c4c5890b1e167c46345898ffa16243fd4d8d84d2004c66382871b170b3c1ce45a58b4a1fbc3fe859d1b1116966c5859f0b4a224a6c5cd8910660d841864d898bae15aa6c3c8610f56214c5bb87e89adb116c369809d0d7a1d4c01082c10bf935a607b8a8c9acf05c44c04c118e1e0d9a601c5a900b22ddc1218ce50ad62ec415d83d305031af437b821c82df05bc32c884282df0a040b749d38be22c244e9861e850312fc423877310821ab4601880282df3044189898b1096359c0cf8803050201f40b783b29acf2a644264c11821a359a600c43d09352d2e32184410c79262e6b687731082200c170879b109a19c46c38b4b0766211c4c5881d0cb20cfc4218b030b9e3044600819f010e020c6b44c01831e3002608c19906b209a4608498b85fe29e44218d89010e020c4c58d690331262e0418107031e262c3c54d89833e043c08c8107069628e43c54d8790060b846b687731082251c03e819b11ba05c42ef85dd171105be3b98841033e06641898087010606cc13d81fd050a02c43c582b302de17345c44d6982e235a45c44d8586d228aa6c0c27106b530460be8d810f163044085834a9b0303fc082834a9adf180c3524d6d9ade35b26bcc16b032d35b66c086af1af2210c6b6881d077a0d046b34d8381060a426c0c8471af235fe25f88429afb1a4c150868e9af71c4c1b34d799ada35de32c881c9aeb02743a94d6b86fe35aa6b9c035032d35c61de83b705d625c26b7c2e1100535b63b9884114f2210c6b28d6d10060b842ee826b051a01f41a94d6d94f2210c6b280a30ee621044a38d6b84de0d526b4caf106aa09c43c54d67898a1ea26b2c4ff09ee2e226b1c7a9098a210a6b0c267050d357e0b883569abb17241aa4d5b80f2067a6acc4db15a1355e1f1803e94af012c1de83b7054a032452b4d55820228d2637c36118dd354e32883069aa3176c6a7c4e70d1135363388cc313421a1c2ed84dd124d31b61b0830d060e31b468d4d4b83de07a435f4aad955a074a6a4c4fb16ad351e4cd88fc9a8b07e451b4d4385ea19b4109831e9a830adc4ef419d82e20672300c26b0bba18042e64d1982e21362680c59b0c41324e1a28c3180ce056a36acb070da92d361f08b4c96a700445a945e7878630c22f1c45f08c61602179c5e30846179a176c2ed01460bca36ac4590da91c565d1871498bb0b1462e4b05979a2c12368c3a10da117be22d85ee93d70d7c4f54ba78b3e2e9a5a6c037169931661e08d1894b3116c62c446d88aa11b2337c66f14b12afe22c8abe96a70cf45a94b7988b22de2618c459186129c619c8d008b27164c53846b987821ae25f2c8ab17c92fc63e98bf093ef16244fb4c138bbe324a587c675182506261b1818893fb0b6c587458d8b1a27f266dccdb128933ae3558cea9347268c4f44c998b5e32625ffc11b17fd2eb60868bac96db203c5b64133820604ca428c44910a120ee028883a87ef01441fb43f580a20fd269fc19f0332020c0b687569a6722b40078d329a7b))) (q (q (ReplayFast.packedGroup 6 0xa0c14682d1051e07f44bd8aed0ffa277c6ec87e485073654134801306b605ac4bd8283124a26043f482cf15520a1c4f787fa930336541348013130207f414382cf04d226040fe81e504162bb46ca8287056e0d6c0b5897b050624942e78369045a21645348a2d9b1a20dc1a68663021a067c26d8a2c9b1b0c4c0868cc7898a1eaa534c937045e218c67f885e930336541348013050624942cf898113c3079c14382cf03e2207a4c0c9250506260440f8dd91b51260649280130b9e36541348aed059e2aa41be8980934b339c424498199ca352442488310c9a2602492c2830026359c00c85dd0b9e3654134835b02d625ec43082cf15520a1c2c488c703ce2692141cd67003217742e78d9504d20d6c0b5897b15da0e7c14187fd14d2168c49281fd050e079415b89e0924b09a46ca8369106624946ec868b1b7529a66b38aed04d236540f3828700320d6c0b5897b073e17746f380cd03ca0a0c6e2822d116a0da453489370646232c35983130ce219744dc84bf11862bac2a74a6984d236540098d6700320d6c0b5897b0bba079c0f2820b15da0a1c15b8cc7050637143fe8369045a212c6c6823714d204343df85a3029929a645a839f033e0c4c280834d1b3e148425384c307e2224a141c39f1ace00642ee85cf1b2a09a41ad816b12f62bb4116828313be31346ec87e70fca07f414381e51bce3634066820b14d1361e3fa810d1adb13143d14be3821a0c4a534c36914d21944323831a94d31fd434184db09c62d5c3fc49df8ff6277c4f7c1e719cd277e1b4826903ca331c11b89371b4d268e29f8ccb19f220d229fc1f1106110ce1cf8daf199620c2141c28305820e7c6b380190bba173c6ca826906b605ac4bd8aed045a10cc2ee8589073e173c134835b02d60da40fe828703ca379c66380cd016608dc49b83230d660c4c4dc82c1001a00544d183ab0c46187c2a985bd0bde19c456886930bea069421a853f099e2f8a2f7caf5116d10ce2c4826903aa36940f38de7016635b2141c0131ace00642ee8aed06d209a46ca853b14d20a0c47143fd8c322aa46a282691b2a07f41478de70a760a0c534414d87560c640a682448643167c0f983d71b110c66190864b06310a0e05985d70582167c0ea86630756277c311861f050607946c3820b03e627bc6e68321048a194417e8563008a068c34183c108660ff42f786b894d3004c134835511c60e5c1ad800d1b2a08b46798dd9189a2aa46a28843103a07f414380c9019a12fc4238de506260d34261815d1b3e20f46958a689bcb26e45ab453b8bae167c6ec8aa91a8a3654134817d1bca14ec6f3c28703ca0a8c178453b83ce07f429d88349bcb313455480a30142378e1ce8aec9bc3363457645ef89be17ba6eccdd903e231346ec8de11bc627261b08b5f10960d842eb89c90d09378e554822d1bbd378617f8d929bbf29e442c4dd9955235146268d950fd21f9c17a836104d20d541b488fb050e0adc1d24dc186c22fba29dc53b15d93136134822f03ca07f4116865a82ab08bc626815506552aa6554837d15d92aa61348d95002608b46a282cf050e07f455487f514f21f92554cdc1155209a46ca8013045a0b3c14381fd03ce0a342e78ac1073e05f46ec8821104e20ac41a859f1b6e268426f84eb06ce1c3c2e886c29bb323a453c88429b832aa40098d6704d20b3c6a28d95050e07f440481e71b812aa61348d950026359c6a282cf050e07f44048dd901ce067c26d8aa89bb32b04326867111961ffc2cf8d489297004c0068d6704d20b3c6a28d95050e07f41168ac1002a37640cf80e702422d444a58671106a1ffc4ff884c9297004c116800d002a09a46ca82cf050e07f46b38dd9033e04845a880e703ce0a342e7894a9bbb168c3fa494b92962c0c6edca79105d252e4a5882a9bb32b7c2804dd78b4a332a6eac2691b2a0a340098d6700322bb45ac8d8a9393167c2eb89c89ba7112c0cd4dcd8caa192418d4dbf98aa2e5c1f58ae69b7328fc3494613854e184a6cdc12510e9361e1208b87841607924efc28d050e173c0f389de95eb12fc46245a586d22bb2116cd6704d2365457a8d451b7219642d2880915da08b40f281e7051a173c2d183690ada2e1c419887f124a19c432e8db714561a445fe8d4918ca133c2ab84370e51249641985a306d2232c492893710c237444254b878026359c1348d9515ea35146dc86590b4a2024576822d03ca079c14685cf0b4605f45c3853b106a2b04471881f0582277e311846513be033a29dc3690d1619746c386b3103e2b4416083ab09b6188c51584650a76142c2a7882e9b0f1974338882710420da41cf8ad113420d9c51586910e1e133c2f68d89086e1b0a5c3c2691b2a2bd46a28db90b4a08b40f281e7051a173c2d18b871b7e2b425c3caf51a8a36546dc801304d22bb411681e503ce169414685cf0b460da424781d502fa24945c3893711c602cc665877510aa213c41b866305ea23a443a8c6501a6009c50086dc970f332c431492595820df44268db7124a23a24c0c9ff0d06249607384db033d16961348af5045a07945768d451b2a36e432c80131ace0adc1678283054a26040d980b105a203342d183690b4a067c26d84ff124a2d6400c4925924a2e1c631cd9710652e1e2eb8ad11b2e20d2492c863153621822d2c1b303ca079c00a80e7021e) (ReplayFast.packedGroup 6 0x22a440787f305ba173c52388ad13420d8442b86d50ad2210236ac33906fa0eca2b4c5cf115210944078a47115a19c434189a106c2215c35788a109c6137420e842706ca2da431987f304fe0bd453e831f06d20dd41ac816d0daa155c32b80db0ad22b1436c812b155115a622f845d165215942b488a50b420f346a288890812019421746d5883a1094213880f0b9e26841b28b6904fe0d640b682f50ce21a0c27384e309ba0d8442b87f310d21e0c2298731158a2ca418588a50e52034c6a2868f085e007436a4ac590d21e0c0f681f50d8e049c554cb4f0f69291e434878308a6118423186ab0d52215c45083610d0a1a2466186510cea139c18383090e6207b40fa8a850d8e21044d1c0d3063d094e452822910810936129824d148d25ee1b489c08bc70da4353439d8d160e721feca8510810ad62d885e284ff203c1fe88a90b9e1094213841d04d209e413f82b5148e25ec35586af115a22843388b031132196441489a10d060d9426d89a292f715542e7885712f616942c586591052158c344868514d30f3426d865106122946073849a92f722642e7858d12f50ad645483fd0b9e18cc15a885713921132516c66d0b0e1554454886908a61184231823b0b6a22242c6856311320f3c2d286851342330c3288675115a1cc4352870b06d20c6c1d383a5052602f416442b58b9e09e4319827f13de0ad445649ef88c2118c56242b58ce20ad434149e185fa049c18f49df88c2118c54288ad1392215c6768333067220a45c787f2939319c42c385550d0a169444c856309221a0a307c5b51112163430789a087fb109c20e88a9114a179413f82790b9e118423183fd150a22b433889250c661a0c4e482b510ad27262318461150a22b433885cf0d06136c22e8615134b1524450492588c6117c2be43fd9082229445485cf084e10742f2826904f209fc1fe87f30b62118c22e864314a222b433885e304161094213841d0d06136c492836f10ae1abc4508b0309d222644d1cb690336067c0b68119085d2496338868309b62494586498988ba11842a549819132130c4bdccdb1111249633886631606226453e853a8c2b2c0c342860f913216961b0853b8cb220a21fec427083a179413f8279115209a442088a50b9e02bc11d82330bc618cc1fe844d99be22b21fec8a51152178c2d788890b46198c43486710d0a1a0c15a885706de0d843488a2b1052133c32c889907a213ac5fc85630e520a7c6e6435389961ed215ac4db084a109c22e8461083a0ee42a783511142066c2748b68854b325c19f8633182d0a8e68b8d2101610a0e234861c829b02ac009800d016205ac22640ab82b237646268aa91a8a004c1348d95045a0a0c055835506d20e5c15a82a3054a0d4c4258861106607f4143828f03ca0adc225820b02990d4e116865b0bae09a46ca822d050605646a28aa9189a37641aa82a506d207f41fe81e510b2082c51642a58fca07f4147844b1b0e067a151c01304d236541418355072e0ad40ac8d450b3610ca055c1591bb231345548d45050609a46ca82a506a607f4143828f03ca177c15180ab1bc510ce2d187fc86a7168c3f242a582b231345548d451b2a09a4152861906a607f414380ab1bc10d4e30c81591bb2351429d87e4854b05646ec8c4d155235140098d6704d236541418431054a20743b688210fca20cc40f88350bbe0ad4404836f0ce219a4147816b056e079c5158691048e066c5fe899f09b613f43418d990baa2de2152c1fd050e0a3c0f282b70896177c105884b0ffa232c430836f029b05343df810d033d056600982691b2a0a0c1528989056a16940ac42b585a2177c14641599b2a09a4152898912f624dc1418423045a004c3078159056a07f414785cf089611043598353116a232c3388b030aa6230a1a9c353116e067c2a9810d151d0d4e3388b0911662c0c2a988c0856b0ad46d68dbd0b9e0a3415b835310be218c67c886086a710cc63142b583ce37141438615134627820acc37d02b10a96141801304d2365415282cf14720a341438adf0b9e177c0f381fd033e039c15a89a510950ad66e189ff10663394418415984d2365400982cf050e07f40ef8283051a110456f822d001a00541d982b506a6033c0cf815902410a9614182691b2a0a940fc897b051e05ac6e942a595da36541348283054a260415b83690fd224942ef828f03fa365c3f2498184d228e414685df124b277c3fe461585a2369a152c2a50c2a2bb2152c2a5050609a46ca828d050e177c0f381fd10c227244194615854a08ec14182691b2a0adc30a8925051e112c2ef819f118e212c0868dc51245249615b836903ce07f4492885f124620da492c23b1b41185600982b7054a0a0c116800d04d2365400a8615051e079c0fe81211b1a065c0b582d08c2b0adc1b4823b0bbe162443088c710961efc109814c854b08ec1348d95054a07f414381e5054608da152c01304d2365415289e10a7e07c440e8615106a0dbc67c4615802609a46ca82a513c208ec30c82c10b1207541aa88e30166371a152cda90582375c4f742838026359c1348d9500322bb41ad836902d60a0c147828d0b9a079c0fe82b7059e0b4415289251302185449b8d8d14d236a26c6c8c71246212a534cccb13df20c4491881c93030a0c134835b02d631346ea492584d2004c1ad816b1b2a)) (q (ReplayFast.packedGroup 6 0x28ac2a741cd908207343f9830f113a144c2a7430f88be118423184a9024a2af418c41cd8b6a0d0c1a98888812f2284454844d012a21a4229845d08c6073404b808f061e0eac15b86410d5222b43498691035a16fc5fd83190d76084c50f430f834a153a0e6c8a1084e109420e8b69023a22a42268587061e07342a7c6f1115907361d5886908a61a4c34885bf0d761b0c37587470a2e0734048829f0cde074a0e6c3ab10d21e0c2298729124e267c0e687b50686307c3f9430f91522284226809510d21e0c229845d08c60adc32086a9115a1a4c34885bf052e249c36182bf0e8e1fcc28b85b506861274489410990d21e0c229836318ce291c456867106de26bc34889a114820e9c2df82970876069405e8926806b22a451288a1031e02543c38425015a0294213845d08c2107401a8363101e2da408e8109061e041408b886705120a3c31c81950a9d042608e83370f6a0cd43f98587012a22a43c380af015a029408486d5134a2a8c1aa8aed10ce020c14882b71552082c47682349553117c2308331094e0512551c32306a207941478083085d26963c380ad014a0d6c4338083032d1b560b68af1064a039208ec09500e20c4c084c20503fa10bc0b6835b04f6065a038c787015a0294082811710ce10bc0fe86d5051d00d64548095014a107401a87f30b6a0cd444489a5101e07fc1898aa30986226408a811d021201c4044842f04aa078c1454aa383fe02940868105022e01c42178cbf0511113632e844d0d5222b201ac60f084a109c20e86850d0e196444c84ed09be2da440788a91142183c34384db148e22b421d823b10d21e0c22980a508c217545f487b5021a0cdc574819f062600d40fe807314b610ba530c6390a9d291e04a88a908ba118423186a90c821a94516c2b71b21289632c84bf113127be4f781fd040a10bc082816d1a3a09ec1ad49ef8f0e02b405282910512020c43381051469277e1098318939309d40fe8205148e0d624d2c2dd101d063e04a88a908ba118c42b818f0fe616d417386410d5e2d124c0c2011b052496434878308a6346c54683088c2b13742aa865f10d21e0c2298d350c2a346c6618685151a0c1c32b81ed01b2208a30ac681060a34ba129c1ff1435063e42b8095115211742318253031e2282129c5330c2a094c5a348ed848a16bc02c888884a722a442b82531082249425b889d11da20a41a0896d024a2e6c18c496d88be118425748ed8cc6117c23082f516e20c7a389ca791131185612988410416084c452845f08c61612204c45f08c223b2129c85704a610243da453b83fa0814217440988be118425d840884a70254454845d08c6094c0c7c6af031d0ad619d827f827a25b2129c45f08c2094a0c7c9250c8102560c7809510ae22a415a863304fe173c29d88a50c2a2724456453b8b5e222466f88ad134216942618898889b197422643d3864e161204ac8a90b9e063c15a8633084e10742f289df012a27bc4564095856a22a42e786330ce2268434184db134a226451288a109d2137415a88a90b5e22242e7818f0b0e2ec431b863313022104331839f10d2114c29d85650ad6155c1e983cf012a1cc4389836711d2034c53b8874944b11742308548934b136c22e8461160626924efc8a5171e20a44f788ad0ce2277c34188a109c615a24efc45d08c219c44ef4981930222945c788290666305a4c0c58708be118c2d78585045e183c4c0860f08ba11844efc68309b615224c0c8890f06114c2128427083a228458188990a762ec42b2856b0d06155c26d84e909ba31645b480d1085e1b660418119033d0ad60c785cf11521b644c086ab0d5e22b415a88a10ce22c0c44c8b290a7707c429d498188ba118c321892585c2203a36cc18f04fe173c454845f0db222b430a8a211149185642b865f0c2a1944307884106aa084c51246158c2a2284378c6a919bd1b6642b85cf0ce21a141b088290cb2260215ac92511490a965518b3884a72b6459c421583e2090a0c7c8a9101e09fc0c782a50fe6094c42082b5114a162c32f85550b9e21a42298b290d0a194433a86730ac61a2401484370d761cac37886d903ee085451283548db300a4434878303da23bc35f80d314c221d2152c8a904fe1fcc4078425031e094c42082b5114a0b742e78427083a2ca40f3828713be28b442b82a510520d945b480830db1291e0b6842e945b22a416e846308ba28b432149df84fe1fcc454880f05ba079c143818f014a18cc12c802b12921b661ad816d03ca10ba129c2b5114a0b742e782530c66183c3428b2903ce095c19c833510ae0d84414460f88c2118c3388a851159094e16e845d08c6190c30785b50d0a0294126882903fe0cd41898255005a01c40868948849b0d8442b833919d9063e454880f0fe60b742e7845d08c6063c32185b1114a1b6441482530499183e338844c84a7118c22e89df0c85093616e846308ba190c2d888a5049a094c1058461108229f41b486a5115a183c1da88568db30b74231845d0c8616d444485b1114a16342b4c65911311026253889c831f1fcc454880f04fe10240c7882888131fcc2b482538cbe198c129418f8c660b740ff8425015a0294143818f1292002c0bd835a831f07fc2e7845f08ba1964041889919e60d6c0b6818f085e0c4c1118251114a10242c688888dab063c1ad45698416) (ReplayFast.packedGroup 6 0xc741d283a719161a240d182c5057a10dc493430f8c1e26dc01a42f183ae1b02057c5d91a9d02962ec868880df00d4204884108c6215c160806f10520d8466589af0c7222b2037c80f014a08ec01a8619015e118c178885707fa01bc2128427083a14ec187836316d222241ad4463815e08ec2048569012a01bc4a188ad006a2104331845f08c61bac55d456980de0d6a204c409006a215c2eb856910520d8430786848ad3183c01a823b0c3202bc05285d70812215c178868507fa01bc2128427083a0d8c5b4880f06b614ec444440980de26ea1fec06f006a1094213841d061e0ff41b2836116d2215c4a188ad0ce210242eb868309b60662217c96710e910262138425083a0c3c1fe836516d2041c38943fd87fa20a40688569006a16a4434878308a6175c5d883210d061b1c3268c2107aa158a1fec829061e00d406885a910d21e0c22986811762196444c84df09d60c8435f872b09222fe2187c0350bae00d403789a1115a0d5c4a183691992215a0f0c5d909de1a22037c0350bae01bc0f08829015a10940bd80d1083a109c5b4830f06c6215c32c83d3113222b42768ad087a7118423183830d4d0c3e01a85a90bae2ec4434878308a6322c4df887d00521afa0f0c0ad084a05ec068841d084e2da401a88690f06114c230846306ca316c63381e1115a2a1442082f5060e352c43e85d90e55078667b803480df0ff422f846303c220a4187884100de0da45438b0b14f901be407846108c61a9c456867100de05b4450868309b62bb4204430f83c220a42308463150a22b41e9837d061d0f4e01a885706f3175c6d8430f88c6118454288ad0c1e0c541fe803502da01bc2d4861910d21e0c229839f06760edc1d986b1056e14cc196813d113a0c3c45285f116122e5c38a8621035e144c2ec85d308361aec38b873306f2024414e8c4508dd0c3e01a85a90656082c1178245085e014c085816483c301bc086816d006a117c231866f061e0cdc18981e703c2339c1aa83d311490c3e337830f115a0494037823b10821e1c1b4836f0de2215a3c3c671006a117c231831916122c2a187c46108c62a144208b630d4e0da418743fd88c2118c32e866307fa22b2378c10d006a186405780a50f0d19be01a806f021a08ec30c80af014a19bc378878786820ecc18989c905dd1bc60b680350476186405780a505e2203c29d888906a919be213841d06a200d4037810d02da18642f0866f0682057a337c0350476186405780a505e21bc2037c0350b521ed4434878308a619bc41488a110ce079c3c388ad0cba2b446628d8915fa2ec457c843701e603d435e86b918062ddc5f6806e9143175c01a48678f6a00d42d4866f10521e1c45686710cba18643c1845f084a109c20e8463101e36c44d0885706ca2da40b68867062a0df438a8aed0be210bc45280830b0a082c0f88241056e2c4a433c7b5124225b425d889c8f0f11842318a851082198c17a85e300dd19be3da866f084a02b43c3817b01c6196444c896d096622723c3c8a106aa1e1c05680a515e20784476811710ce203a476c23b006a117c057846108c60c4c1998841012a1a9c2c28663115a1bac45241e1815e109c0f048a186aa00d421280af084e107442b88a916d22bc445081e183c214ec13948a986c62472450c035014a08ec30c80af05e21094056817b101e222601a86190f0e02b40528427083a219c0418b128cdf1ed401a823b0c3202bc052836906a219bc42b82f1006a18642128427083a17845b581c516d205b4378c80f0a760a22337c3690f6a00d422f846306fa0e0c4208921115a19c458488a512da161444e820b0cdd1bae1098b268dab0cec1d9445d9ad20c32077c0ef06111026217818f8106042c0cf409583c608ca037c40913f6227201ac80f031e1ed404a88a908ba118c01a863f08be029416e84cb11122514202803100dd073658b89bc831f118c22e8095115200d431d863f031e1abc35488570daa227440781cd05ba1fca36ac8ad10ae1094213845d08c2107436a836316d236ac25988988dab11742308a4109b6152a0e6c45f08c212a409e8841039a0c3a31cc46108c6178a30ac135065d063e22f8461094e2ce2084c35f11e5025e02d86cb0d8900d6407818f006a20a404b810909b626222a7c3070caa11362b38353879a126a084c18f006a20a404b8361012a21a43c3878308a6109405680a5084e107445084dd09ce13a42718b6902121944339860f060e0c24395884103ce009436f8c75056e0a24148808310ce034457880fd06d223da084c18f0b0e00d441488a91142025c1b081090fe616c42da88a51112155469a8615124904260c7803510520d8445488a110d21e0c2298109114a346c0f88307061a253c08ec027151904262c388a110d21e0c22985af1112346c0f88ca71a6a2a34183409786c22c8c1b0846108c628bc34486871482265433a86730c1e22b418388410bc60094434878308a629f443a81d701a6208a01ac18f115228944508035108207344078109023a025a0e6c46108c60da41b788ad0d521a9208ec6710a9d04262138425083a063c51288a11152113401a884102122da426d8095115211742308a6113dd025e0c78a25114222a4226803510820424341811d0bb6025a08eca251142109c212841d031e22a42268035108204245b4811d039a)))) (q (q (q (ReplayFast.packedGroup 6 0x15242798a4e89830c9432f83fd114a231a25acacd11650c9619289e907fa0c3c323866314fe26dc4cc884a864b0ff42608325096a181449f44b5861e12d4644893e930713145ed493f8c8e192c18489b701ea22d225ac66109690c9626082a504520ff4187864b127e260c30288a50649260e15284c107fa08a449f830f0c9632244c183258612206407883250fbd260e1fe88a4927f1984152864713e115e62c2883b0afd130632e8661117e0a94114814b127e2cd225ac64b159a22ba1fec3fd0cbe14ea1fec3fd0cc637221fec30f054a19740a58a1907fa109c229832514f22aea192c8e30a42129c11484ab027e050425a86a707320c9416d89fd1b560f2c0658982896b13ec306857901620b6c6d5841d01960f2c0fc8258861f0a9432f8663096a2a8c25a8663061e0a942608a25108d13065218663054a12d403884c110852aee1b088589553242c0584a439486197c15284b50cc62a8e424878786721e1c0278d2894e3197c33088ba948712d43318a711486211a538c663096a0c3c1528cb714861f24531ca631006046416c820101060a1c1358d65033d298e40183831a8a2bc43c54a4380e20a92512c22912e30e2419c832a80e308a403844b5861e0a9432f86610cc612d442f885b106e08a46928853114221742d08663106e218435b85d708d218742f48d0e896b197c32389710f2a230443d88a3096925c63318647144a211c3b88839107e12d625a80f301d20d844b84a25944a0a940a58d25166128961b08661061e0a943238a7f045227c64db88bd114316c445049ab8b6226aa4c4c5b10c0a16043da84a515090ff6330865f07f925ce2cd85a1112523b60b88a468f6b0e4c19843fd94fe22ec114839307fa0d5a25ac36114850ff60a28330861f0a944f489d9045201c432e88c50cba218c1b088ab11061e74323864b13110a9632e82a5061e1ffc33086630fee1f9c1c483fd0d5a2612226c11909fe356a1fec30f09921fe2187c2a5096a113435683fd0cbe198c53c830f071229fc42488430a42192627986490c161a7a324c4f90f6a003c00b83cb094d0ff615284b5089a1ab41fe8389163a29fa1fec2a5096a1134187c6ad07fa2614330830f115d0ff635689850cc6198432f86ad19aa29fc3c68873117625b40f88a5707fa03a44b9888d0c922892226c4b50cba192c0f888ed089a13ec4f887e091db197447646498bae300a226c5a303e2192c185864901ce1132530c6ad14c101fe03f819e92e713e44b94a618706261252bc00f002e00643b14a47802e003c00c87ce91e732dc3ee44b591e6198c32f82a5099223044238b65139212d44614a279316212a512c66114fe272445e4a1f8c1616124fdc42f001d27be00b80190791275647f881693931aac3028950935f005c00c89a5801e1d6a4b6c60b12a124962d484b58c9212d2217c4ff085d0a964b689250cc226943fb865f0ff60a944cc87fc854b269415287e8934b198432f896d124a132c4b5885f10b6308c42949998c0a32224c9c6050b5e18ea4b6c96d099222c407a83fd0ff125b6323864b12da1fa43f887eb0eca1fe41b08989861203cc074897198da327c68d496d8c92192c32f896b10be07c42d183fd01ce0c1c2b38565079a175c4308409093525ae325836111f1252e2d78c08928f0f7c24d494580321cfa492c65d0ffe23de32e864b143223e2479c65d167d23b618788b691c7013402884ac91bf0fd425348ad81ce22761e6889c914b191c4db48a18c0a15fa44ec4db093522660f887e291133214253486985820eb2151c647143900d601a82a2829b00d40a640ab806a02aa0acc03502b1219e01a8dd890af00d46264841806a252a414c03514ad0b4e01a82d2901300d4404480f806a362a3f9c0351b251f5601a8d708f6b00d469b422d806a08b23cdc03518f51e1e01a8a7085ab00d416a472d806a1cb23c1c0351739003e01a800e802f00d400b4733806a2d2238bc03516a51c4e01a88de8deb00d456b42cf806a0b3a00cc03500311bc601a8b50870b00d41c24399806a0e62363c03511c51b0601a89708d7700d43cd466f806a25aa168c03505a118e601a8a2685af00d416b460f806a26622d2c035132515a601a8946816300d4058453b86c2217a25ac1f10bae1592231c69709551186043828715be117e01c819e88a70d84402442f82320f861f0849a884f0d941b087ca884b07b4411441d84020964018802d093510261b287cb100a13dc27f860116e50ff63258a6287a713d468c430f83e2192c4ea42a58c8e0d844db424d858a2f7a0a3c1d1058a0eb20a1c92106ad01c619c8d28806b00d4456807107a6215a037c365136d00d601a85d70c321a2c03786b10a663564586406f828620a4038885700de0cfc0a383bc828700d4338807110ae01bc0a18841136e09340a3c2d9101d050e0a1889d0cba01c442b806f101e0b64472831508be11842578125124210ba0a1c49d054902b600386f503ed01c6038830f108200d42eb88690f06114c2cd86630d0a194432686730cea158c1fe8689086e0dac1b68c5d124e2f441d64071806a1864213841d0bc201bc056836106c620a440787d503fe169444c807106260cd41a187b5028e050c4b684b51139051e22f80ad08c205b407284a7028d01be03787f287fb00d42eb830f108221a43c184530b36) (ReplayFast.packedGroup 6 0x234c41688e30ce20d8429c836910262b542d24cd58386234465fc56d027a12b4197832d16920fd41158ca58722325e25a8162991324943eb4c45827a057a0e1c337097e070c40f8859188a043c642c7cb084e3332622c1c30ada273c504c4b710b5273e09e8c2284ff10e435c41c3866e070c13f813d139d09fe19b81c30fca165c13f89cf896e20b2452c0090b4909fe25683eb0956142c5158369139d070e25f81c30fea09fc073810f0f860d7c3e9c4e9145d09fe0e184b70fee07be09e8c44838712fc2b6827f01ce22942138be703863334184830d0f9a1d843e982f705f207bc35e8c730da5229608782a302b2204213fc27f027a22942138ccd14112aae1ef803e914b0d8425b88d10a7b290426d88a5102509fe25f827f0d6a109c666853d141312dc3ec453d999a131c2cb87d70fa212b4338868514820fac2e784db0a7a14d4504849b075a34443ef8401056e2aaa63dc4b7102509fe25b8c4511a2234c409827f045a0d84520876309b60f7c63f4c458ada308e6118c45046931b62608bee98c712cc42d4c4d857e1b1229cc6930a720e9a622c391071e12d40ae49cf939e0cc2504c5f10ae215dc326820b14122c2261ec3690469308e1fa89e298431d342fe4c0983f2095416682db0161300e416835f0fb13006112825497db042c5f64bfd8d7a1bdc10c4bed81fe1f3a5f4c20b13f12f7e030810b02b52f6e6e0882c97a337043e344e586c613945204bc99a4202c25cecb5510251a36326868d0ae52e165c28c2896d719643fa4b67821a18e25a9c537074d2d4634b835a96970b441484b49865e2e141964b4786aa0cac5a2c2a91a792cfe1d283a7057e2ab256dcadd0fad27661af898913162f9c4ec40b7816e2ab211acadb04692c9e25f88ae963f09ac2e644b5809612d2585c01102da29ec0584adb8662078c1aa423586620d541548234959f19c41b1868709da2b1632c88b094ff0d8c53f4ab586c62c6253fc3a703962fbc3eb4a718396276e4ed83a694c7042c3bd4a0d81a61b724ecc9c9075a0e9c15f8b90939306fc0e386c49317352c22e498985f232924bdc1f1048d070e1b981c292e31f1c492c4e911ef0d8c520445d88ba0c1a000c00101f92296087827f045a18e40268009009e1d8c4bd83309083020c3b5464b821e0a8a260c361100112161b087e4889b35f4394868e864b03fc0858762854703fc085876a84ff04d44c64231856e0a1a104c231071e0cc2065c13f08c60392038c0cb14e2197c331884900e21ef415a80cb14e2197c331884900e21ef409e89d904120cf44bc4161867a04f44f183f500da24e40b0811312aa1d6a104c0cb0cbe1fec17f853f141a217a065c66300e20c9413f80cb041229fc3d487e70a4224944cc884b05460d143568b1f0aa210fc61e8486854708243318dc9114908261048229089a0a8c1fec13d067a0cba151c3250196113429083fd133201c415187be87fb1ab41fe42a380e2344c4524209819609fc192866100e21e8c4f887f6819709fc192866300e20bfc4208a7f0f521f9c3b9892505460d14260884b0d56181417385b1156a2d2c3218ad717120eec24280cb0bba0e2c12f820900722a8a260c66310820c9453f80710f5209fc3f389250546211c3238b0b0bae1a1453184c08547198c4208dc9108e0c9453f80710f5209fc3f38925107a191c32584bd136e210c42588030c0a16c416e830705461a140f387c90b9e2b1431f4841864a21041148971108211344c4813d11ee2c9a4c4c8410452113419280710c8e344c4db89890f7d2106226827f0ff209fc03888410f451136192839300e2198422687b8924b0fc403685b3140a2d9c206843d1712149c25348f787260c92420c9a70c93131c3f7444d8cc209fc3fb8229067a0c945938741026a1d8c1cc89fd102509fe22688f7064a09fc356866314fe148458f8a790c92210a226c8f7064a0e24038866104fe1ab4226833b076d11363568389130a1ee213fc64b04fe23e447b866306ca1f244c58925109509fe226866111ee0c941c4833b15aa09fc3788812889b01c419288f70cc61ea42268647139226dc3df444d87120d943d087a5165621045338af115b62af43d785a514f211343db4abd801e006455e496b89ea13f452b48f791ee0c9433186610c9625ac42d8837027a07c41838837084e114c1c9886715b62bc456787809673136c31c4a0d8c962832567c5a5021601740ae48f7847601c456780710c96344c1834325864a197403887c10cc222fc15a89e8864b197403887c10cc222fc4f4813d11ee0c92598c9050b490c9619287fe964f0cf41148328964714ac3514b17894a1a9a589c5270d4d2c362228500961720f425e88428e0716c43814ad78a4e1a7a562c10f1a0a121427f8c00957b005c3d74aa382be059409d8067016129861b582bd0749290e5408d18944b001c3a94399867a0e624f8c13d0a4212aa482c2e312090e6668583990cdd24fe02e816491c701a40b244b580d202c2192c33d1a050c3e2df8bfa854b03fc3c04071861e0c9432f866300e21ab41528a7117922122152c2a5064a01c41878a61096913061b287c8896b289453f4071864a0a944f4807113b10ff61c486a2864b192c1fe83250cbe12d4192865f0cc6212418789d914e2148415284a711c612ac1fa814109821aa42da847b05aa)) (q (ReplayFast.packedGroup 6 0x1f9c2428b538ce20dbc5208b53183504764ed8771107220fc6e486710b4607c465386850baa31e41838dcb023a159a538c5f114e1300e52c8c410d212fa6031803e974306cc0bd4b7182222e82592c13b0951276e1b789da941b0834506490982da34ec00b45778426165c2bb890907d62dc20e1c1c302a92bf61098b2494ff0a4c14b896998560c6a433c1fd12d1070e0e18c0306de05f453f41c3838623444338c0306de2bf43fa8671160628ac2e7850b0fc62f6c05588810ea20024102808317d1308e2aa858f0426277c09284a907d615d24a9c1f312a52bf624e8867021a300c1b7814b097e1e2444b8c6d1bba28ac28588111562222c57e8bdb0156079c3b583130956055c31c4afd8a1a142c1b78afd18460c7257ec6510caa0bec17e8afd0d22159c2df8c5898db0ff44594c518042016a611c12509552ac61f8898f024a2ac2433c86711a1305614f831a90cf219c25f87f490cf300c25f886695630c6418e820b0ca22ac2433c36f1792052c24e83fd10de20ac4598c3314fa2f6c4ff820d1022034c36e8867003a1daa601c0cb1afd2fa614889b505a12f6e07f88d897a30afc0e383aa979301140238318978f19644174b518cb2207a5a4c50f18392c360b5819895eb00dc1f249db86c231da4cdc2050ed5263608580ff0ea10a9608582a491b304dc4c646e5887615aa0efc5830afa077c60a46e3817e2ab2251c2130b2e351c4ef8dcd094505661b7821311fa351c4ef88d905f60bf40d685f902621b8c37281590d79254e1eb85668c73020c0cf8197007e1354586451187a2202a1fec59706de084c47e89df11b237342ba82fd1336011422d85f90786144409886e30dca30940acc6d7057e0082065c0cb02b20ff432c8835067a218c46286390fc2072c1af89530452276a4a9c0cb10c605641fe8659106a18e43f0835f118a072c19e8af500da0eb415b8b4901ce040c089830d0eae079c4a94b4980da234a49cc06d067a04f44f18c4512aa24e257ac8c90cb220d41af81cb067a22541fa89e3117e0e9c1b48be9065518e606583fd0c722cea1fec1590cb2032c41a80cb07fa231459d89a7098e2252567cca7060e0c3469a8a5b85ee0be436e43fd8196218c0ac83fd1675243e183830d05ee0be462843fd918a206c09e84ab0d2e0ff43f081cb06be0e9c1b4835d0662099c69e43fd827a043c6114159819622dc57a80cb87fa032c19e81590096019c32c890f045200d2487c0cb02b201b452d415987fa1964065833d07fa243c0ac88d094e315cc3268b9682b30cf409e8c4513c625540ac4a5b87ea278c468490f8202296a469c33d02c90ff61fe882f10ba1e4443b889f01960cf4338836114e22b3c3ed8b4911a601b434285d7102a230c38d85b505ba243a5a4c33d027a31144aa8b198206044c3e74acf867a18e45674a71867a22c44688ab3027a262e036816292e30cf40b143fd87fa207c64280cb0c7228221fec0cb067a25c468583fd1316234419e810f14e204e446988e317912b6e2f4857892e325c466d897101960cf44688acf91a6043c5694a71821e0cf40af497181960cf409e8c4513c618e44aa83f500da25c449cc93902260f2a4b8c971097e2b6a4e7c1130f01262e25b898a87530adc1d4498b84520cf46018a710fb10ff611483fc90af0fac4e64639867a311407f833d027a31144f1895502160f2a272c2c119fd032e065885d09ca19644588639156a1f6a31cc337021a205429ec313040a07f43e7813502bd1396065885d105e139445887f90f2221dc44f89d90fb6043c5a444e586c22c643ed881501562fb44c544b18202056608883ca8197032c0ac885f1412269c151c4c710a5055625f88588197056406582a30ff6055419b81010222045429e84b082ab0a8c3f281590ff6032c25f87f5021e044c08187c30ea2072c1af8bc702a90a8e065815905460cdc080810d02220454272853d11a113963ee84e5116514f609e84ad19a60f2a151c0cb02b22494151810f0226040c29e87c70eb20d84520815506d22d4c51542a3924a0a8c5e887d68547042c07f82a310561dec0558c6c8547370415180ab102114f63ca887b114620c44ec87dc88c712fc45940cb8196118c19b8c4519bd118e0658cdf027a032c2428ccd14821f0c26d84ad00a218e43f140cb81960cdc622865911a1032e49280ca83df225c3c4886f13b1032e25b815901961f743ec813d095a0fc426387d0838712fc3eb40cb8196070c41640cb81962f6c45783610a79032e09e80cb139e0d846e08a4109b607bc24d84ad079a014431c88990b460826653856683df204442b876b0106067a0e1c991027a308c256820900a202c40ae80c308c6065a0acc1c310ba07bc3fc8159105e0cdc08681150fb622c42598791113e22e409e832d06d219c41b18cfb16b505663c88877113e15b44ec87db17da056440a41ef83de22e43fc8b51105e0cdc3388cfb0626079c65f8acf0fb532fe33883370f261e4443b856d168e26441b4838f1652176c2ea8693016202cc55f4b518f2221dc44f89d90fb62d2640a898b8f260d8459c8a40845726244c541c3845628240e18cbe8a730da45a3422b99aa14e40878115038615b466d813d065e2d24255822b1a7a2d4229cc1c30a72335266fc4b70fed14e632c8c450a72336e25b87d91806333229ccc45096e) (ReplayFast.packedGroup 6 0x29043e184db0156299c6af8b9f010e26340cf45d3898a0b041b9837106de0d843388a0b0a6616a44d08ba30ba617641d68911148202dc26f8245008e1b8c5568621016617c45df86f70e5e1df441c87cd0b4a201a1d0c3a11066271e26289c6959b02ac6cd4a099b161a4a4e3c7bf0ce2282c48887df103202ac50484db09ea13f46c886830036173c1028083138e003a504c0ab021a35546cc819e874313141d087e50f4619c4440868515a20d8c26d87e30f86355464e80ab123f067c04187508cb7196c6c940b7808602da1d0c3a10ce22f5416085a317461a2c1cf86b31416247c349850b0bae2b4431184db16fd247e1608b93123d08b61b483371a5e079c116491f86e20dbc16085d715a236545d8862309be1cc437e821d048a010c05d8acc8cb713f45ba43a1898a0e82272c4eb19c90e86272856d0b120e843fe8799114e21fc0ac884a874319c42f88cf70cb60e84348465b8bae247a272c65b06c6282427288330f7e1f7c19b813d021a057a272c56d0b1217c46d384e51b46320a272c33709c9369e3d182c119051396338856d09ca04f45d2832c941315b42c48a0916cf12cc45e4a098ce217c464183a11611139627287a28cb7123c32d8cf70f7e2ad45208819066e1f7c26d8d0b16cd15662b18bf90ab2373439786f704350c6637b831906390af61d283a7058a0af45044da58df208624a2c017001e25120e6c3a717ce07340e0431986320bec10d4da183e61afa68ecd1d010e24226cfc351032d2f163b783630f8e02ac5318d9309ea13f46c88b750ef609ac0418809032e2f060b582d0834f069c55641c183822f125dfcbc1177d366e0cc819f02da3666041801a9b2f186c1d24d9587820f1c2b14d938156067c0cc808302da1dea5f0c16d1b220662566c2c11726317a0e6c1cd15992ebe5f08acd175e26f26c8c4f509fa24226c6c1a305e1362e5f383a7034e2cfa6c3c493061913963df84e50f79360e2da82d519ae089412b4cd78b6a0b5466b80b09aff04340b24d7d81da12526b8c3f7126535a6338880303fe2f8c48887c89acf019c0b24a6381fe298a048c09103a5359633886909ac3057c0b28139096912c609e8c4513c625542584cbf8fa232fc4054d4f87ee22f4499c5b5126534f61fa8ad91119215e09e8ad910ae30a2488c363122134de1e183c70ae12b1e2168ac683f734dc0ff81fb04061d2269bc7e3040a07f43a84d2f9a0a2b54189810d02220cb4195835706aa04e40f1842902f5341609a832c9a0702f414b88e094171a2c1cf8a0a99ff04fc25549638bd2258a679c31301562eb2673c5d50d0533962ed868299bf345c16a8254993b1f0c3f180ab020a045c3a84617855a185a626c29d0ae52fd62f4863e91eb169417188f496a71c741ec4b3b8aae1712505c0cb151d03be17c80ee8dcb2a3c45846799616067c04187ae8a1b19e428686928d2f10dc37245ef89922a3c3db422d86d20e845fa40cb845a17bc50585ef045a218c065884d1432231453587ff1676131c40d889500da2d4c036879f06d20d5c1aa8aed0d2e099c52f84ab0eae04ec089820107be02c403d803e96a72d4c3f0810f1b360572178c02510ea034c1784ba1820204443ab4b538212231256dc06d07ba00fa178c3a5074e29f405e829305e128fe1d6822b189917be11685ee8adf12fc45b422d845a2d4c5e3822d10ba032c4238a3f02391286338836f0ade21d42508a2a947f2e8446082f50ce20dbc51f8ada97431e4444f83610ce20dbc2b78875145633ec2508b5a96a708b442e80cb108e2d4c08e4adb86de3204348820b15b515be17a836f0cae32042b7869096a72d4c4584b4986860d8c5a4810d0fb52d4e3c8889f02962ad43ed87f3105e0d0c0868b4999aa20523f9c36f05ea0d8443a87f3190128260df845c91b307e41118258919f079c5af47f3874a0e9c1848293017a068c07d8aac845b337c32c80cb0fe620dc66f881f096e216c467836915ba1f2c1168804919f2e8442d47f399be196406587f31692282446747f38196337c08e87f3103a2d4c1b789250f8e043c338882710421db426088d901561dec00e80610402020c01f83cd07be20942d08c1b0a1a28fc348865505f60bf44ce88230ac51fce66f80cb023a1fcc504c36116a51fce6e4867115ba29043e484db021e126c4d088d90b9e26dc42588030fe60b74504878b006e0a425a4cb491039117636986c5193a117266fc11d019612fc4218859124a1f5c5a9836119b720ac666881099ab07fc1894ccd868632fe0ff8be298db162c4fa4a8388b6116434a4a09840207e43c544a3859a358208ec4a3023a2f1c08e885d0ff2032c4ed884689470474458885d0ff2032c42384a3150622c2251c36f1456142c0a5889f10ee1e440ac88c115622aca0acc36f0b2e128c0ac49fb81ce043c21388ee939f040c4e741c39b7221d208ec11d038627ec3e58add16a127ee065811d038628243f4883716a22e841b48a6b08a608b61aa8357045a09ac0b889fa97430bd451f422d97b608b43c043fd86aa2e841ad411d8386032c08e83fd18d932160e58c7786c60e9a636cd770cb22d265a4882c87fb04740e183fd188319643f243fd8386047406583fc947f0c7451f8a2a87fb35dc32c814b07fa0dbc4188a2b0a162ac4615c4c710490ff61b784a307f9047606582ff023a))) (q (q (ReplayFast.packedGroup 6 0x2c34310822f114a0dbc1b480b70f1221bc421882b0ce2063c34285d7116a35c43fa81f103de243c104418f8b3637746b888b4816f0dbc1b480b710062ad40c740b78cba07341b48d7113362ad405b85a30ece1f8c59887c2816f2ad41b48d710ce214cc32e86850bb617545d18a4109be02dc5338bcb0ece1f0c0558d5f173e021c5de819f07ba03fc20f4bcb83e2361c10440b7900e0dc41b98bcb0ed21f8c44c82bf016d266e33889111b19188611788a506de0da44cd8621108530be2c58ddd1b5622ca4cdc67106de14e4401891113352c6e036895e8a730bfc29c48a58cba1edc0e683690f4a2ad43d08ca50156021c5de83dd0f5e05b40cd422f873e08bc4528d15161b0d84567c3631b192296117836f06d222943d48843103a200c58d818f831e1f22452c22f06d222943db88970f1221bc445882b19522b3c3fa89d7097222ba567c1f113b22b3a452c22f114a0da46cc83730ce2330c4d08a411222139426f8d8d01de12cc32e8671174632a42998daf1bce0f1c58687eb078230ba6f3cba30e5e1d0c226420983e208226d7cca90ada15540248daf111a275c09e82349b5f15545c08d3503e207b441187eb13ae21ca6c6c8010f8e02ac6c648a58cba073411783690eba1eb43d987a50f4e19c458d8685161e1e842ed85d5194a317c5de80b3114a0f9a654c58b0b4616844488ca90fdd35563d287a1015632945d68087033d08be1b7822f0f52210c4018ab513371f240868d55015636ba117c369045e1edc310c8111a0a2bf40fe899a845f12cc1174539866e14e4310422f85fe0da46cb83371bca14e43dc8337045d379619b89dc9bc7071463b4de1902e02ac484875a9bb317241ad4dd7986a0cc26eac92109b10c3e4d08a410876133c1874d9f887613c26a5c4810a95315e03e8d9f16c107060e0836118de352c0748c569ba7082c6714dcb83da07d41b083091b62330c63382f91045371e08381190f9d370e154849a9b83176c62f4bbd88ea177c5de4dbd81562ffa4a3c113128d36ee15f8b5a807b00f41e440b786e20dcc4ec80b7075935c619e806d13ae27b46b84d4f89ea13f40074d0b8226006a49fc113127d328618383cd194132965338d5f15792d1e08381190f5d28d651a8abf89fe28de27b89088c431884117cab50cba282c55f822f188a19741178a0b19e60c4c67280ab17c208142598762845f043408081110f8a1d6411781fd146d2afe40b87dd17c602ac086820517c21d6a42bc1110e7d188655a87a10f4a02ac5d68313040a26444c38b0b0f5d14e631085390cba3664505856d0966130c42b813d096227743f7838f1949215e3fb888d00da353a29cc5390ce2165c1b1823b19f615b432e8d0b168e0da41c783910d221a4c05885f70166142c32e855509ca012442b8dbb021a0c4c6b081e7170222344328abe9b771f3455f87d8816f02dc12345398ce22ad432e8ba30b2e08ec2b68a0b0a66155402485391411012602480470ae9188632e81cd1b761e8c6de83630c4136f63d186710f661d7432e8a0b1b32203c1b489110cb536ee338856d0476165c48887a10f4a342c4c88b470c1e02ac2aa82d11a922eb46cf4db984520cc2090c16d06a2048401c8b609b5f067c041878a9b5b0f041e3859b0acd36ae19a89ec9b5305b43ad4da795e21d6a6d1c65d0399366632e8d989b3712d42034d998c3207326cbc4c30f6134fe0d181a50ca20c7266fc0fb06be23ba601c5f5041e25a20d3c3a7074a02f40d342f1860a0bc215ec35f057915de33685768cf302ac33c4b018b422c022c7c66d0b1d28162d98a04947f0d7c51f4ad59506300a0e1c07103852ac63348ab094e3342c66f440986c21022396cad50e5912c619b84b08ccf199453844a18cce12825f9c3c717e500d668580349a5f02ac69f462f8b6218ba57ec3371a5d1a36323868c8b1f163c57e4c0980263022375c6650dd5283e0388a0e8fab1aac3ea4d05866e34124fcc66b13f121d6038887494fb01c453e4a63821a298a2f7c5330bdd2bd61a08be28553112457a4095855202526c6ca631b25362e03382549ad3130c4124d038ca612520c7caf115da063c3c54cf389661f62672c4b31025284e05b8a1299970be41844c83896622ea624c043008e1d941608c338b5209125dfc4b310592ebe026814101610b161628b5b838e0eb24e3c1c518910de661983a711de36345af41cd898a0de44e3883306c2229c3cc81cd0476203c1bc87bf039a2d9c1b4836f13ae212a4e3c379138d203e3388691141614cc40783a5052e2d6a407c67114561a441d283a70a2a340a2e9c80f05110de61bc85d2961b1eb4654887a8ba71314345839f0d66174c5864aad8ce22ab43484b7f8b9e2c7a586ca0b1456142c2eb8ad109b61532556cd970d0919e658686788ba707341b4836f156a174a4c6c06d1afd174e50585d30cb708ec310833d0dc61f1c4008d5f16aa299c531865a8dc734bc68281fa8c431e9c2ecc7a10f4a0cd40ff8cf28ba71ea41d0c81d068635a20e6c3a106c2174c3fe8799114e21fc31081cd0bb118861d085d310fe229c3cc87fd06c22ebc2ecc3a10ba6229c43f87fd0f3227643df87df06c2290440c84db01562b3408580ff0035174e2e98ccb0eca1fac3f883610ce229045ea84df074a0e9c0d28c5c8ba713142e987a306d20d8433887e31222) (ReplayFast.packedGroup 6 0x28d25a6c22118112bae32e848115d615425a5c67106c636ec6338dc10d092d160d68874967f19841f685950ae92c76199832a938f00e46b9424d90062c7459f8b4d167e271c5a286a90a4220642558125101a201c3b48663049a2d2c53086d30cb2200417a830916be0c7c07980e903ae1af25bfc45b1aea17f25a6c65909812d2e1b68bc2938f271c5a2414f874e053c43a4b45899220524e3cb3f138e2c7625d8812938f196440089c706d226124e3c9c70f8a13ec58e4b3f898a2042598c08309fe067a0cec4f703392aae0418aaa953f020c01f8a9f16992ac61008ab0923f080448f4aab80ca2aaa58fc4f717752c6e27f84f7148d2c36395867518f12ba60fa8c9e959f0cd466a4ab5822e04143ab43d38a3a0f4a558c0b105b6315a556ccd70bc10ab61ca8355055a1a9a16ac2d505ba004400480130e912a5629384aa9507193457f405f80be080401f4a7f81621b1c67449d188fe2742531c8ef108d276e477884a933b14a4351499b8d5211ec2908550931b1e5c2d2881692d7136c4ca496587260caa499c4d706ad24a61a7832c8c23172c1568610923f01ec14549158ac21a12452cb0f11cd203e53386108c5f2f3c413862e8ddf226c37747f389ae24a2383c5df03dd1bbe439878d124d1b8e2e58c348cf32c3c661892709d6196e2ed8688814b13ac052462f9042249a310c8e105921de467845d38f8e364c40045bd8ce22e8a2b3cbf30acd156e03580ce843f087c0f24539866a360a28ac6570ab61a0a258c58d0fa10f760bb8b68874304145f041ef8012020c1028b4a834b2d141aa418181561d6a05bcbf50d1d00d604881810fea00d43eb87b7073e02dc55d8cda816f19c40c08035016e063c29981ef034907362af89a0834b19740d24181812219740c787b7006a1f5c3c48897016e14cc345839f0ce228244088abb105604340558be10ed600240418205033e065c5f184db09ea13f40b583370d0621b42e785d306a900d604887b7016e07344378789112e00d44158363074e1c6c52081811b9500d61b1881103de22d43fa8343045e0e8442184b1006908be1a185b5163500d6457836303de22d4338886f112e19743428a410b9e176c2ea84e10e6228ac28a803483df197455640358cba1a442f488af0fea07fc4218789112e222c1f981ef116633ec4fc86c9041602cc01a41ef8c5e1c0a0e6c09110de1e2444b80b717a219c41b1868519860e9c5f38c670bb606fc493415990620fc44164091845e02dc0f781590a72063c55a83dd0cba07341b080910b16168432d85bd0fca1f8c3fd87c30c023274055891517c2247a2dec3610cf21f1c4008acf106213d427e860116e902461ee83610ce219740e6853314561a44272850b0bd21884261865b0b7a16d40368c2d079a267433c88210f8e20045678831012213d427e8ab10c02295a33cc06d0b6a0d0c4c6895f0f8918862f4865d06c2155426185bd0c4216d40368933185a0fac1e68575129e082c0f3825b04b20d0c16e88008c4320941a18cbe8b7b1f8c3f7847b0a9619e448a43dd8a6619c432e8bc9150628ac34883dd07490e865418bc90cba0e941d381c7037e29fc470422f816e07bc0ac85390fce1dc441f8d990cba0e7c4078dc90741056629c818f0cba073455a822f0cba2a0c5e481591ba228ac28584c30cb616f443d8ab1096621ca2dec5330cba18845418bc902b23744261865b0ce21a442f48a2b0a16139411d85bd178a1b8c55886ef0fb218044b58ae88ddf14cc32e8a83179205646e884c30cb628ac28586710d22139404885d50d06136c57446e38fba04340558be115d21d6c27a84fd001e19e62ee8b1e8b7b142c29987c5102e2ac4574881309ea13f404885bd16d9196e3e888251016224408680ab17c2180439f80831a9e067a048ca831b32144c28a86c317f61ca437780910755056632e815907862dea310cbc9150619745f383a71a7e2cfa117cab50cba1f24338822f0d22200c40e85e9021a02ac5f0878b0106067c26d84f509fa1a0c5bf8b888a73063c3d485390f661d7432e85330fe6197455a87a10ce21e8c6cc87bf0f4e188451586910f4a142c2f482dd09861ec423d85b50c7e173c2ee8683157a136c68c46218f4a07fc60945398f520e7c11d834d0cba063c33889db12221e9c3d287a101562eb4189820517c21eba07dc0fb12c90f7614b81a683df2ad405b818f0a6607bc117865d1b3219c41b081a58d220e941d38297017a0694164870703a508be2d18361179629020f7cab503de19740e680b7031e14cc1ee88270eda1f1c11784c1159e2f14055865b09fa364419e8a630ef60e3c6b080610402020c6ab43dd8a7207be05b818f0a661d743d98ab503de0d84117c6710cba3664504880e83df1e9c55a87a10ce219740e6818f0f4a02ac5d681ef071e0e4411682d1016219e403e84db032e2a5446e422d802200243d741ef8f421e9465284fd1aa902de0c7839f016e136c117867103de20ac55d868683df0dbc117884303de063c05b84db06d20cdc6178a41045a1b8a117c18f016e08bc1b78369156a1f2427a84fd1006299c5c4422f83de063c05b836907ba136c11743dd8a7207ba117c65d039a19c4520891109820d8432d8bc483df063c05b83690f6e2ad43d084fd194a1e920c7c65d0d160e7c0658a0b0f6d02de11788a50c42)) (q (ReplayFast.packedGroup 6 0x23241d08bef1166205c0b087dd01560ea45d1875a8753186464f86d90bbe177427b89ae8743042442f86ab119219c40d288310c320d943ee881701560e843ad8c9f0b9e177c2ee8b03135e22cc27b86d887430694418881706ca1f7442f8af106fe0e0453c8b0b020e22ca051c47f014616d43218cdd13a10de61be86d4838f01f404185691b4d0586084885f034a20c43558add11910426084839f034a14ec4184109896e22ec0e38849097e22cc26487bd02c204f40d2883106f21f7461e810886f3071c42484c90f7a205c2638891120a26320e3c1c7034a20c403888a310f61e541bc41c7919212fc45981a5106230e41d087dd13d604240d28831096e22ec1b5836909921ef417a83150c32205c6c88a95075223ec0e343a9834a27cc41841c7902e131c44887dd09921ef415b86190a66228c3ca81c70ff623842da806d0166096439e828b10a2103c24d84730a090e8625f88b3034a20c417a83a90f7a2ee41838309056e079c073881707a606741d043a9897e22cc0d2883105ea0694418881707a623ec1d443d3902e1e5c041807d010e37843638d5e8753043c3cb819d1af20b441d0c2910bbe17744d741a58cb2286c46081a5118e0ea442f899b116506966e481a507421fea0d2c3a910be069442488a310f61e5458084c51b1a1ef21d0c3a910be36644648a1b1182069442488a310f61e5c3ca85a916021f746c3881701560e843ad8d7507a6175c041819f09b613f434189af0c9a09ac2b18355050e0f3456586c696030d8c6744afb8cea13743414ae386ea300a505c02f019d237e26d85cf15a10ea61d483411b950ea66e484c50752282c1de88df0f2e15a2556c67115592b1e1c082d69417196445987bd07521e5c50d88c10d5e231c2eb856914161f740868af503ce2c0447188909417282c4594aad8706232250dc65908c5282e35786ad118e2324388c4ed15350ea632c88b307660ea4276835506ae09cc3cb88c70c22175c568881711921c4c0da86a687530edc1d988b3097e230435786ad1192231c2eb88cd11660adc1cf88a310f6353c56884eb09be2e4c20d871105fe0d9a139c2e1102d080e3898816834b0ea41be8273066626ec0d28a0b04420cb40a2813504062bf2505c3a9066634a24f8c3bd076e0e1c16948df85be205a139c3a9066627c457d8dc104e606961d489f1034a2c72139c3a9066627c457d8b1d0f2e1d04112875b1416045c0198ae305a61d0457d89bb06aa2b1c0bd87f304e6108446f8aad0521282e50d83a893e30df41d444af962212ba1d4c3a91182282c32c88b3098a1ef44f88659190622ca6c6cd8d0fb937a632c80349417232442f86591166024626280908753217c1d485330cba282c6e443a991920ea46e5c7bd098a37221d4c33707521f740868d8d170a370418943a990be071c3fd83a903fe205a1d4c337075233be08083128753217c19b81cb06c6071c3fd8cef0e82362c1b483a89b9319644594b85866e005409a8b850659080e101875a9b8335d440b4daf8a7e1fea6c5c33d0442362c1cc4cef862604443ad4a95918e0da458986090a4e1334451887b0f2e1e5454a84a7027a04ec1fa884901620db41b580b3120a1f74274836319de1a226c8c5dd0bbe26bc2938b130c4e1a8a4cdc48f098a12cc2618035117622444cd88c89b1b333440b4d87823604346c1c8b3098a1ef26bac20503fa1d6a6b9c365102e1f746b8c4fb01561b643ad810717c135860d6831c9aab03c46a9c36511dd353e67b88c69a7f041c3ad4d158ce223224d2c0ab0726299c5788d5f1349071e69f81c50f7a071c0df8d4f1a2a22ca6a7c36318ce330c2d188a310f61e5427686790d120ae42ed872b074a08ac1b4836b053a20c4424824103ce2bf269fc36318ce330c2d188a310f61e5468a88b309da2444344864d0bb61cc43678dbb075a0e9c4a9829500ee249c0d4818a9a2b196459cc39f114621ec3cb8795106214fc29d8b5f1092205c183871b061a26543ee80e7167131165748c6e8b3b175c2ce8562846301a40ad415582aa08c45a84bc1866e31125d6c80501562eb469f4a3781d2332a452c0ef11490a9622980ab054a34fa118c1f10b461ddc40280ab04621eac2628859175a34fc26d84ff09ee28d43f687811b6e020c2e785d7032e0a345e088608463201405582a50b4601c417f823b1a7e29e468a8859019613fc27b8a370fda1e0449b8083068e0594029802f046225ea69fc0ab033e0664041816d0f01345653c84fb10b132e603685b304b526ce26886568a131a24343867318ce32e2224c4db0a110fa603884a71366149c0654037806e11241f446d785760b0c36b4cf1826e12b2039c073070a058c09c82d7077504c618f831b035604c2674ca6103c22d6c1b68bf496b7316c63381e1124e31745ad49ef87be0f6c4f74ce78fe60d6266dc77706c21dba66ac0710cc220b265fc6051a1d32a60f3893b04bd29fe3638a7f0d4606d41ab4c9f9276260264ec2c30576249a62bc67319cd30be1aa86110d412d1e23f86428c372d1c05587a4861f19c432e8a2b0d220e944d0861b061d0de61b7837895df0dfc5774c2d9abe1cca5facc67074a0e9c0df8c5c97c715a46ae4bd184d60b3c1464bcf8b3636225e2c5d71787354c3424bbd8f0207f440245e5884210b42f24bad8232041c3c04ba3820e) (q (ReplayFast.packedGroup 6 0x1d9a020c77300a2013c02687b50f3e0cc41b4865d095e013402787b50f3e004c008800906620df43c0865d06d20cbc3be8785008219c404f814b019630a419e85330ede336c3b389d91411027e026804f0f6a1e7c009801100120cc41be87810ce21e3c32e836900a208b434885e9014e1d6404f85850f2d029e1b18108813f013402787b50f3e0cc41b486710cba1a442fb86930a2625f4262877d0f0a05f404f8a411b3e268204fc09f0152029c026804f06620df426289310cb2336a084c01313ce08b2039c36514d500be4c688b3034a20c4284802f118204240c0885f0f2e080c46386af0a7626c449784810a7e1624073811311de212419d80728b130694418853f0ff6080c463802f1182060442f86af0a7624bc486898d1166142424d83cd041114fe10188c7021200bc460818110be1abc29d89b109021e5c1a282e70ad20eea29dc02f1182060442f8203118e1abc26d85091482232440b82e114e9080e29f8203034a20c4284858910920bd4183853b1b5d1c9e5cd88748a7704240c0885f068a175c29d45898302217c08487970de2205a29fc18110be18641c088170a1204240c0885f169e2142101c18110be1e5c101453b8a1200bc460818110be1a144d08aad16422322284c02f118206944188d73131a22ca1f0c3070ca22f2c3434181902e00bc460810907c206040558be10eb6020c0cf84f509fa003c135835507c200bc4608109030202ac5f0875b0106067c27e839f034a20c429d84fb029600d446489a5109235e43cb8369072a373c55887fa88ff330c63388ef16be03dc075850903da13bc473416198ce316c0b043e1902e1f740d28831073e14ec01788c110f61e5c23f83e106d2221427c85890d8e11dc5ab43e1910a042401788c1034a1e5c27c8aed07c21d6c081813306aa0d5c13380e3167202c40ae80670ff50f8608983e088ff1f741cf802f11821e5c23f853f0f7a22143ca88c90d661c9c1b78849130e299c1ab89af02ee13cc6a580b08f2b00bc46087bd114621ec3ca86a9118e2c044248987101e2a12442c1a510620e7c29d8ac311651ef61b4802f1182228c43d87950e4e1aa41c988c716022122393c1a510620e7c29d887b0b1114fe23f81a510620e7c29d887b0a7e0da434d85888a7f24cc45d447f805e230423f853f118e1c9c3de8885117613cc2a94885805e23043cb836903760b44448855309e626bc53788c91a2a2baa3dec72708fe00bc460853f118e0694418839f0a7621ec3cb84810f7a00bc46087971176221426b8a97016122ee4d7873304d6339a393c47f005e230429f88c7034a20c41cf853b0e4e153426d84f30d0e26bc6b78d148e4f00bc460872711230694418839f0a7621ec3cb87bd86d21b1c2c4c30f119111fe084814b005e23043cb88b3006a232426184b3112222ec290847f130914fe0d288310fba0e7c29d8109005e2304451887b0f2a2c044248c5b03c2319c3958bf504560da43fd835714ce1c5c4d787f309e6153223fca4d0d8d11ce17383b882c30784115872a821306944188d83005e23046b987bd0212194418480e701e21f7427d8473102d04260d288311b0600bc4608d730f7a228c43d87950212205c0b087dd04e703c42ea85db146e0c2418682f703ea239c0e3c4e1145d05860178d71118104260d288311b0600bc4608d730d0900be08488c7005e058426d8cba805f13243de8161034a20c43cb853b06ca09cc3ee88170156071c0cb8d7909aa05b4389875b005e112c4d7826b050e080426487bd034a20c429d827302c20d943ee8817038e065c26a8d79015605b43ad802f0b9e042426d87fb0b1214fc6db402f8f2e1c4c0e381610a6611fc14682910a02099c017843f019e02c24e0c42d07f9266e33a872a931b069453c883091f70df41aa41c781561e5c0e34851918e175c42848f580ce0e62428c1a510621fec29f8bc282c3058408488c7034a20c446688510fba132426384bf0f7a22444598c7f079a175c63285630ff61934479853b0d0923ce1a28ad290a3042446381a510621f4e2eb86d589d2288a231c06d068a097a0b0c16108c512f6574872a87530ef41db82df0ad109ce0d2883106ca205c3ee818181fe042c0c04161902e05843ee80e7034a20c41b287d282c3046408381808213069441888a310f61e54084885f02c21fec0f8871b102e1f7405583a9112212f445982730b9e11fc36c8d3f08e511fe0558797157e13fc27b875b135e020c5e844738156066436c8da884e7042442f8273034a20c40b087fb03e20ea444884bd1166168c35588c90ce2319434188ad15f10ea60d2883102c21fec0f8810910be09cc2d188a310f61e5438d87dd102e1aac464867108e60c2c07383a90b9e17742ef8683135e136c1e9c17103310ea60d2883102c21fec084885f03e2228c43d87950e361f7440b80ab0f2e0ea41e98c0688e702ac0d288310ff607c43cb865505ea159442485cf11ea16941e9c207005e2a421d4c56915de2aa2139c10910be2754084885f0f2e09cc35d88c9034a20c4038836906fa212443a89c11456049451e88ba87430edc56383bc84e70e84084827310bd0e863ee83a11192069456e88308743042453a885e82c3042442f81a510620b9c0b088e50f7a23cc3cb810910be058417384c711220ee435d80a30ad10586084885f0d56) (ReplayFast.packedGroup 6 0x2d7c42349c1826a25e24b6c5b519b1172640a84c5116225b42e4820113a9172626288b112da20544e088c305ba304c2e489d5902a02ac5d187ce8b932054041811913020a1c2e4819d148d270626288b1113e21dc3c889c107f22f1c212c59b0bae13141b08bc50d0a07d40f6864d0ac628dc21284370d71270626288b1113e1e444478659105e0d845e28a3718b626dc0f6864d0cea31642ce496d8fb625b4417879110ee227c4d8c0f106c60c2432882730d091e7e111879e935f129c352804d013d21f62cd86850c9a158c2b2868903c221f401484ed16a516e61fb85b88f1f08a419c8a31070a1e3a4d5c2a10bf9269e222843f081d269604f86a082430e0c3ed856907020dfc055807d024226940cb8b0b06a213543e78b610402081440486b0934b1f6c0558bd71b8e26764178a79116104863ed856900fa02ac0cf819b17ae2fb46e3812093330b3c389827702d6066a4c9c365131f13b434442a7854e0bba4c6c3f119e1261604f869e92db1314562495b888606924acc6c1133a02c24a6c03d1a19252e0338162927324e402689e2926321c41ab492f8fb602ac6e3491f8ad20d5a48cc12510e924361a283af05a60ca609c832891b30ecc1ab816b05a5233619e878e8f7b0cf411487bc918f02ac5f68a2903321b1c0b5885186aa099c058479b97be0bc609c80b08097012c178426d9ba20db41b5835f147e08ac4e441ab8c221e6c48f40b98156006c0838acc812f084c17a8071063e2a1c0d58923042a0a5405c8096843f09b410f480f85ca292236ac2d91471113e36a880f119619c442885cf0cb220cc17985e10842112c22788c9003623340cd88c6919b232c0b68cb30fbd232600a826901560ff242fc36510be1f7a0a2c1451bad214646586590ce237642e4842d10a220cc2e7816d118f1f7c1b2868491831f7c32c8d551065214600d885f07f9203e430880f10a2173c47d884b0cb220cc46088cb0ce2002c4e089071143356c45048c182321f7c1b288c090a3203c43083550cb220cc2b488510fbe046403c8d5b033a112c5dd485190a2232a407c5c910c2203c463844b163d231e08c85c91ab615a46af8bbb089e067a407c80f0fbd230607388ee917715a41d9480f901e232a428c5cf1965203e2e78659196620ca36ac8610706214440786ad15821b541ab4009801227c21d4c00907510e8600483a0916700245e848a3801229fa450c00917c5224600489ee807b002401e4539801214e2444c00919ad22160048aa285a7002416947d580121f522dbc0090b6d1e0e004878290e30024438471380121c4a1e4c009079110a60048428906300244a6442b801210aa167c009059d107e004841e8de30024378438580120e12363c0090d8d1b0600486c08d77002435d466f801219ba168c00905a10b5e00482d68b4b00242d24569801215a2058c00901611b562e488c307061b545788d5f02d62eec225883110f7006c42fc0ab103120c600481191ab602c413382f28dab1f7c2e786590daa20ca407c86107061a8c00488610706203c42889431592135c0da8bbb0896111c5a1849b0fe6046c08783b710620ee2428c861158221441798279154d214645a84bf1185212653c88b490630b4c1a5481789d21a22407c861126e206413c8aa71186203c41983330765203e430881915da203c3df8d5d196e1f7c5958af11776006c53c844b0db222d2407c009067625946ae89370de230d239dc5d71169183e004843f0896020c0b5871308c20a441338d2d016115b641b8a270f91156e262876b0ab619643bd455b8ab60d8439d8719077e10922adc00906c20bfc262876b02960f2426d84cb167a2d0424d873f0ada039c08f8749001232bc3a885a50c1e0b6c23e855a884b330c51b89950d0e1a2418380110cea109229fc4430a7d15b61e588890959028e2b680a28c2f15b430b47fb8ada2e12308c56d0c2100be65f802e8fbb15b461747bd997200ba3dac9ab005d1e7e450802e8f3715b45c647979b7200ba3cacd1f005d1e4e6d5802e8f1f27b401747858ada34f23bec8d9005d08d62b6823483bf077c0174777934e00ba3b9ccd3005d1c0e381802e8af715ec017476f92da00ba3b3c993005d1d7e50f802e8eb7252c017473d933200ba306ca05005d15e62bc802e8c17263c0174409881200ba303cd25005d1806300802e8c0b15b46c745f79a8a00ba2dcccfd005d16de3cd802e8b67280c01745b1970600ba2d7cc99005d162664a802e8b0b256c0174583981e00ba2c0cb59005d15fe519802e8afb29cc017453f923200ba29dca21005d14264ac802e844f089c0174223844600ba1f8c3f1005d12be303802e8953183401744878c1600ba114c229005d110e2d8802e87ef16cc01743f58ada16e2197c5af005d08e62b6873c846f15b411b422d8ada08e2101c585005d06962c0802e830315fc01741098b0600ba054c57d005d029e2b688cc813f181401740518ada0fda027c56d0b6d01362b683f48097068c1d340418886121a009cb290052158a008c0f3186d00260288013001201340088041095a2d02020c04f0cb21dbc02082f5009e123c025801300120134008815d01ce192c5328758809f010433180510096004c004804d00221dac25984bf098a1e3c3c9875f0952142c290879f14560dbc3bb816306820d140ae876f1516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3e06587f910ba07c41b080cb0ff2016c18680e7059d0fee4a7859907f62dea224c82f03e20c3402d881506ca24ba167c1f106c2253c1e6844909350b2e0f8871a84db17a42c7411d823a20bc0f1c65900b507062eb816195061a0a08ec05b102a05841b287db0156371c08e86d90c69047640a816106ca1f6c08e885d00b62c6c1358a99158223120b0c0cb0ff204862eb81f11785047609080cb073e016c3fc8815118a197408e87bb11521f6c4ea816106c22f1a0b0ca4109b61b62090c0cb0ff20484423805b113e21dc3c881c10fb60d8c32c8161105d07061c9805b102a299c2d280ab163601f46e3819e8243016c5e3889f10ee1e4406587f904da0d8430c8d9d19920eb4530836d0382284a02dc8b1098a1eec09088c5102a016c26d84ed118e1f6a02dc05b01961fe446185a903c61f6c02d88c30bae22c426287bb102a02ac5f680cb0ff2227c43b87910d06193457f856303ce0f341e883d5111e0b2c06887cf01062fa20f1c05b1186078c42e82618bae25020f1c121118a016c46188b101961fe440a889f10ee1e441c18aed03c61f6c27682610f9e24c40688733086216a4165c5d717620c8462b86830d7e266a130c8b1102a0984547827986822dc2130c82f1162078c57b87da83c70484462881507062bb457887cf0106078c142826704c2301c058816b1285098640a8121118a0e0c5768af10f9e020c0f1828504ce09ac13c826115022a22142c2cf050d078e09088c5102a0e0c5768af10f9e078c0efc8150072020c0cf89c70c1e077a130c8150106067c0cd802d02d605c40588af3148d078e40a80ab04fa0a141ac816d02e21f3c544845e831f205414889cb03c504864588ddb031e0484338805b118622c406587f917aa19742d48d9910ba227c43b82ff0666211c57185d7136e2b445d8836709be1c3c37f86c304c217b459d418f80b6230c38888b0824322c402d88c30d161ac440a8d990752217202dc6e500b61f6c458812110ba052c0c788c50a7a20bc086881501560b2c1cb83950d8e2c2c3e7820500ba18e229ec0cb0ff20d8429e81f107c114f60658b6482431b9402d899d102a0b841a08c1702420eca165c81501562bc41ab8d5f14ce1f3c0b58707148d078e40a80ab010601f43e785691859077e40a8197116623b202dc8b10a7a20bc36d836310ba016c46286d5151d016e40a86db06c62174170853d105e22c4276861901961fe433881df0b2e1a0c2e78867151e052c1a081e316e2211c3e7855512a6084c2c781010bf20c4c0f388bb1702248c12180b30596016c366870883bf22c454788150db60d8c42e82e10a7a20bc45884ed0ce21a0c2e7886706822dc43e7810115661b6c29e882f06c621741a0831303c6032c19781df07e2234236dc8b109da1b6c52088c48db722c4276853d105e13143dd8ab307f2186406587f9113e1e4434588d109661a1c4ca86470c9a19cc36a885d1b761d6c3ea8de5108e23f41b6836b16fe165c36d47d581961fe41b4839311fa211a36ac3410fa914f657b88b083c7217440a86d50a7a044408087cf03c623ea36acd2910b9172616d82cd0161094616c88f0819709443ed88150196217416c85c9001a1b540fc826915820a244a488c5018622241b2882f067e255c50383bc9113173c4d045c98196217440a82d90b9220bc0ff833f0cb222c457788bb01420ef41d983830d62222455945c984a21f6c1b280cb10ba205416c8a79116217245a783b30f760ce40788a628fbb0fc462545c984a21f6c065885d06d20df42b488470fba2c642e447dd908e0d9450a87ba8b930bd403880cb10ba23ac6494251902a032c42e817d01561724128882e8b9320545eb825284a32054055885d05b229e44588dc7146a1f3c10080830db20a1c1358b1a819720542e487bb04a222e4065810f0dea08040308083153e35e425182db01611bd640a80ab0c6b28d43e741ab87261f72065c635105e01c41cf85c90f76032c12888c3102a227c43b87910fb61adc5808847067a0e4c4bc8b5512ca34844e0822902720e6468787cf0dea06aa45cc8b10c6a20bc1b082511186227c43b879101de316c58780a50e56175c5748bc28c6b094446185c90f76205432c8ccd169222c43ed85fd89da32ea128c5c90f762054128882f0cb208bc55988b088ff0cf44e042518b921eec1b088b9067a211c46785c90f7622e419e884706c2227c43b879104a20da4025c2f500e22d7c184804b063909462e487bb11720cf442382f506c2205416e889f10ee1e44128830901ce11fc3ed80ab15e21f3c0308083130209646bc84a30c6a240405842518b921eec45c833d108e01c41cf80cb0d16186443b8791041609442fe879f13cd27ae1b08b5f03da0094661847f0dba1a2427588a493cf0bd40388361102a227c43b879116be0c2401281ed01ce0c7c23f80d30fb61b742478af10c721f3a2fec2f506c201c42c5855516be0c2401281ed14fa0c7c2b98cc306d6034c51285fc917301c41cf85c90f76032c40a82dd13ce25b444789eb108e0e4c4b289dd119a082c4fc88b893d701c44f3839f0b921eec0658361102a227c43b879105ea23bc23f80e70fb602ac4f5812510ea0c7c1b4820b15e2095403087ce93d720540558c310d8e2bc45ef87ce93cf01c41cf85c90f76032c1b0881503ce07e410087cf1382) (ReplayFast.packedGroup 6 0x217445a8c851112233c468488785fe22e40b6807d0ed608141478b6108960b6c28087f5110e1002476c4bb13061324457847b0a361522420c36f029d06ce0b6884115e1064617f88e702e205b40c8814b021a204405588b900fa33343b587f5040a017401f8401088a14020c8c1b3032223ae45c881091cf2044420c39f10822aec4154841908202ac5ff81b3029600d445b8a7b0d8d21060558391071e02c403e884110562ffc0cb4841873e2aea1a6c0ab0ed506ce1cf8361102220ac05588b910820d440d9816d03261dac1028287062617241a64841902202ac1ad826711ce02c40db819701ca2102473ca7b1021103623d840c91c3120402d48d189021902467c5df0bba21aa36dc5b50db5231e29086a2918b0b54321446d98b62bec23648c380e22ba42ae82f90cae036418448b981562ffc398c0ab0332067c0b68840886b19c433486910bda28ac35685a90c321e24437873b136e2b4426784351162023c05982c30e6215a4278836310b110d621b84350d2e158c311823d1b9922c65d886ef0b7a06b418e865505fa36842b248ab897622ba454c363198620ba453c4fd09ea221a452c13d0676058c034838513b9227e26b852e8dab0fc4253832f0da9226e17583b8912f139c447c3d90e3a16f2444c5a5056e0b441d285251815221e0a5886b09b60e7c055890910da34ec2ad8193040a0a3c44485cf15a222da200c4fb105613ec27e84f510d6136c11d8811080221b469d81e71bba064c14785cf110e1a0c1e68c70880321ac11d80ab121221b469d8a67006a1dac0c988b7040a0a3c49b83950b9e171c1198b29110e0604101840107c52226055886d17fe24dc602488790d600d43db88b7021a02ac484886d06aa34ec3b586c70326017401f409381262c3225ec09309790b2e04982ca8097024c025487d812627aa212c093084921de04989b08d5f024c35740978126025a139c09304e521760498b0090ab024c45246d781261b5a423c093193920fe0498b5a8d63024c358482f81262d2a413c09311cd188604986208cf3024c33c45678126159a15ec0930579208e0498c5e8ab3024c2ac41a78126069a22ec09308b9205604988e0901b024c4ec47f981262fca3f8c09313910b1e04982c68fb7024c6a647d58126346a3e7c09318b11c6e049871a8f77024c62e47b3812631e23b3c09318e91b4604986d086f7024c1bd473181262df2397c09314011cae0498b908e13024c5da46ef8126249a278c09309e1106e049841a8d87024c36146d381261cba364c0930e611b1604986c88cc3024c369409d812602722dec0930e5514ee04986c488b7024c411445788ea154a20bc09110210c5e32a83170ae9105623e8406882301f42b442cf85a20a420efc10d031e131408b810501561eba0c7c4c50f49026e0368163077604ec169409988fa016a049c18f08b60b3c0ef8897082e1054208809b0132024c25984bf09861bbc44383f1065e11ec22b840d199e11142a94457865e077c44b8417082a104404d8099012612cc25f84570ddd11661f8840488af0fc422ac47b0809112629084a6859f077c44b84bf0891077e0ef80710e11077e22d84170126026c04c8411082a077c25b86ef098e221c38482cf065e16cc2de809f1155077e0ef844988b222ac2d2845a83bf14ec3308659104e11241678455110e229c23d87670fe2077c2be84568ecf1124443847b059e19840f885bd115614942be876705ae0b442e7845317851b5623d851b07e216bc44884048cc3105c20a841101360264049865d0cc21b54455418f8b16155432f818e8a77116c29d879188f6016a29dc53b110d1d6e23a84f90a911cf624086c08a771124384445b914e115622d84550bae14ea384c659104d116622c845b0ce21b3237ac3f1094d1b962908bf68db711ec32246d58a421bba366c65d0d1d1ade206840b087a003a35ac5210d3d1ac61b18bf48d5f175c43e46ad8cd22b8a354c04717f918e61a28d6680130ce400445338a661ac231ac5330d69141629985048a0314cc28045518a661ada244c5330911120e29984828a5f14cc297452d8a6614b2281c5330a05016e2a8805a8a97152c02d454d8a9a016a2a4c54900b5154e2a9805a8a37146c02d44f589ea016a279c4f300b511de23b805a8903120402d447d88fa016a23dc47b00b5150e2a1805a8a47148c02d45478a8e016a292c52500b5147e28f805a8a3b147402d45218a42016a2a2c54500b511d623a805a89f313e402d44fd89fa016a238c47100b51696354805a89f713ec02d45998d5e016a29ec6ad00b514ee2cd861c88bf0fc408444498892169c2eb8bcc8893131c02d84490fe20fe416788a70886117c455873d07e614ea22fc0710b79112603884cb0f6616b41fc84c70972016c22484578b7a22aa224c89b0a4212ac092813d107e21d41b48449114e2ea415b82c110aa1ab41dc44498a421aa44d742cf8aaa01c42c5818e83bf0b7440641bd82d614ac09d81bc831f115c22d8570823b0b7460989810bba34ca065ca190241016e06587f900b6196441781df031e04744618815113e21dc3c882cb0fb6180437a8083033a10bc52341e38d8e1a9a0efc0cb01ce1fe40f18448831f016c5e382cf01961fe40f88815023a230c17082ff01961fe444f88770f221c6c5c787db0b9e02ac0c781df040d)) (q (ReplayFast.packedGroup 6 0x10b413589090eae020c45982850bba079c10088cb0ffe00e426d81c0807302ac0ca8423085a24243ab826b01060a144598039114106560ca899904f61044699846182e2066c03e891e882302ac043819b02da05ac3ab803908c200b414882670882033c058427b9a5e0656307827b089634cc2698195148610440cb41958c1e0654468427b8c1e09ec603856911e20d6413b88d084f70e7c476860f06b209ec468460f82e234cc055816d0c1e1d5a478c0ab0522020c5788756863f0bd410a8a9d063d1e3e23d855284e71e3c13988628f1f0d943ce881b11f623c40f381f103da07d43ff82d9125e161c2d0859b0b162254465878f08c6213450a87c0925f0d9434286510c9a19cc33a83090ac61a244c980eb086e1f3c35c48fb86ca220c3ce85d50bb623ec441879d0e3509ce441879d04e6249e38d89238bb617541b288fb98ce262425e427386ca220c3ce88f103da23ec44a86af04e6232a47dc3650b421a14328864d0ce619d4184856301d61f3a139c1f10ffe0d7c441879d11f61f0407883090ca209cc34248fb90360b742da88830f3a052c03688fb109a0cf412f81e70e3523ee1af8c6711061e744778b5f01ee03ac0f68cc310fb116c43e48f186ca2f0a476c0ab10c615a403e83810e2623441a8816d02e21d5c2308d3291a302ac0cb819b156a20d44768d3309fe2342476c4f711a329e445b48b9898a285a458c7f90ac5221e50b8887115313143e042e585a60b940b5891e914f166460b488790d622544438659116e0d0c435889500da35fc3f084ed0d120d8c431881b04a608bc16c8ba11192064443348898b6a11ec20748878bae232c117881a90d71964428c4c3116d162622182290b111a663698c208b2b00a4013830c8a8b34bc40d4503821603fc3ab426d870609b435042479576048202ac2c300aa091a228c595187d07ee28581fa886b15a41aa43e78902190a1a6c51d13090cd61058202859f148c02d427d88f6148402d40a385d2028a03ac075102109d6222850683df07fc19a822908860b7412b4191884210b42f0408f87e2295203ac19100ea216412887b7011e09f40f788cf116e19c434184db11d907be0c888b700ea216404782e104a21edc0f788430cd209d213ec07510b2023c17082510f6e064445b81ef108619a42e78275877219c4264816186d20e042b48691090217a423b408f811e1f5c39d8160811f22d403a885904a21edc39d808e84a30d041d44161832222dc6ac88b8811f166c0c888b700ea21640b0878910de2b4426d84ef09d21384047836904a21fd40f7884306ee1ab458281fb88ca15220f7c3330751023e0c888b70cba166c56884e109d213bc338807510b21e244378a2b0d2217d42f686c30e8e07bc12887f5011e296445881a110861c4c1998cec811f023c25d851683df01d442c8191116e0df442183a9086a0cfc3fa4075832222dc03a873b15a2268426d8363036722e43eb4075832222dc3c4886f0ce200d403a87f5030e1f5c05588b91b7a136c52086830366173c3b581ef010635e20c3c8a91bc501d60ff82dd04ea1f5c1b181c503f6378c148836906de01d41ab884302ce2b3c073818684eb19c445c84db14821a0c0d985cf13020d320fdc5cf06c626820c8c1610d4606440b0898506d20e5c363838307260b4442c884303f61f5c1b182750fea07fc1d381c503961edc240834300ce15241898255137208e41ad427586c631dc0e5848111fa25ac2a441fb872e0b443638395015636f40fd820516161daa0fdc0ab16c20d44228419182c222d43518369072e0e5436383830726216413a87d7015601f40c88dbd074a0adc160845116160d440fd828684eb22d40b086a30f1221bc1c1839310b22174421416182c20f9c167851d11920d5c36384510fae09d4687884304fa259c444885887cf142c0b08967116e0c4632e8a2a859f058413e82cf10b20c441ad835704d20da4363845107cd11de168864088a32ffc53d43e7990a1f5a188c859116e14bc26988b919110b3e0dd835684fb05841ab8161128622dc1be88430cd20da42858a2b116d058613e827502c2221c36382ce84fb142c45b827d0ce2197467a427d836a135c297827d0a160c4442c88b70ce20f9c5678c1b10850f9e32e80350f1221bc3fa8a2b11521f5c45388b886231c4c1dc427d9372038445c817a82c306d40b08275110e1b1c42842758d3a09d20b0c1fd040a1dac0b687d703fe1fd40f3827d10b214f435584e9116a1cec0b0427d836a1a6c1aa8267016209f413d81fd040a1dac26b873302da1f5c1888363016610c434d878910de0f9c26487b71a0a23c442143e790de169423b88b508a20f9c1fc86ae8623140c2a2427586ae135c1aa826b10d606d413380b101022bb434c88d110b20b3c10282750ed623ec07187d706c60c42167c35709ae0d54135886b036a099c058808115da0b3c0bd876b11722ffc47d844515950b3e1ab84d7036a0d54135886b04ce02c404082cf116a234442c878910de03840b687d706c621744218acf15fa1fd448e87b6859f233c16743118bd2079c0ff87f51bba0c4442189bf0e76163c4d2431186220cb247dc8b915e2112c3b58205052123c62748363190a30e46338c5706d61bba468c71314e9221e3508d0f1086135c464836907060d4442c88870fae22263c4886f06c6) (ReplayFast.packedGroup 6 0xd541ab87f306f1017e2a3833d0af6089c45e84430b6a204c174805f0496080430a876280bf151c174833d00be20b41cc832513821d8a192c1110c21017e2a3868b0012216c19e8515091223d43b187d9070e0c94041805f0b090ba60fc82e8844f204c11382290a8e0cf430a88f50732345c4fe8b4d0ec5089e30c857b009e01b42a3833d0be60e640508b4d044e11fc3b1861180f6017a113c227164d17ce30c857b009e01b441d8547080e11f41cc457b8a8e1a2c19e85f307320284033857b10262d3468485150ec515ee2a3839900ce0cf42bd45f38a8e0e64036833d0be615ee114857b04b917ce03680510815161619e879a8af70b6c40945478012216c45f85470e2e22fc2a3833d173a1d8c113806102c9151e04888ae89130cf4244868b0a2a0ca42c585850af6151a2c2c35f0612039c2c2454791ea21cc3c6865f067a19545468399072625943a0820b0ec615cc1c9878d067a17a43538d0f0a8e072c3f885a50be6002a2a3c35f075a0adc263854702ca00cc480458591ea234a2bdc4b90af60cf400e8763044225922bdc57b097222fa2bdc33d027a255466887568a2b0ca419e81350b0a0e6428a857b01c916161948067026a0cf423f815b0a2b040c428432986521c5c28a457b82e625d405845158012214c0a5847f006a22521c3c2cd18010de63088a8486530de444a8329067a0e1c110873f0732013c684880a870f0de444a833d12c90de600488530652224c19e8d9911160e1c39f806106f10ca619483870e7d0ba66c582e907310e1e5aa880a865300244298329104a21943bf858b070e225440582dd1b6206dc2e789810fa1122609e8978870f018419e8387111a1e1449c8521097e222a1c3c4b311160de608981648653236c194833d06f2044439f822114e10de619e831286530024429814b00ce0e646f4889484930184683400980120cf419482d306f104be240804e80130df40048249025d0ca61c38328849f12e43b142358972204a113c10302261d8a004c009046a0cf4244816300ce093c1134489846a0cf409c8327070b0b4c1d9435d85e2057a11ac33d121a09540338227870a0eca099c067198104be19e83b28017089c45a887f0f320d84097835d0ffa08d432886711032002c18383091196212c0f380e7072604cc3ef84e9081f248c34442358f3221fc1b0812f07ae224c1ae87fd044e22d43ea86870d0a2064005871d09ce212c20784890abe08d463787be8913230c651440f8b2a0f621ebc6870b42139c34285d507ae230c3d9435d847604bc1b082ff10fe1e646e2840f178610e42ea83070b2a2a34049412f844e22d409787df09f60d74566881886bb04bc3ef8227116a0464083887a825f1e6443f812f10ee1efa097c12f044e22d443f879912e620640db87df09f6043c566412f844e22d41b0835d09f6043c63f83cd081e2b4c19e812e881f1ff4219820886bb002c42587df044e22d443f879910320d7411a81b78e3607d40f681b686bb1f7c3fe887f0f320b2a11ac587014e01b419e8585197a08040fc801a844f089c6d188cb096612fc29088bc844f089c005884b098a1efc09e8b66844f002c4258da3119613143df8b6712f20cf41c98ad9046a15ea097c84b0017206417a82ff10fe1e64005836111de0c1c02580e703ce07b40fa8dc506d204bc45a81330fbe06de491892e826702ac578801b01062cc40ce8bbb04d60a1c1ac816b0b9104be17a8361060e07d40f688ef1986131458780ef10f9002e4b388bd12e610cc053858710320bd417f839f10fe1e6418a85f712d61efc03689930fbe0d7c66f88ef060e22d407380eb03ce2ba4005801b0266172412c820b044e02c40598a0f14fa04bc1b5853a8017161c005894707be269c01f840f00f612242798bbb0a2a09ac5b18149036e0d724c9c7bf00da0c544c980351196266c418810b010635e40a4815c933703fc578839513330e5c585496b9032131445a896b0fbe264e1b082f511de0c1c07381e7155628d400d496b86be28524b3c587014e25cc284812508be255e1058a0e9293088c22f460b88be182c1058125141d250e5ae82588a2b058c0ae83470a2a029c2fb49418226018c0ae45158206342a239c4810ad105860b084bb0f410c7e2cc847282c305843e38659063d09ee6bd86c882c31d843e681610f8609ec3e584270e0109ee3e282d9169e0da413d856882c312dc0b0831f89661f5a106c6770b81058653589ff01ce109c2d1823b10f20bd40a587610f9a198c247831f041a19c43e28161079a009c24d86dd09b6036428a41618ce231946c485cf0fbe16640b088fe92630dbc187463b88f618ea47dc7df1332206246cc34511b1186e30d87a082ab05543e548f18cb21eda476c6590fad236617383b291a30d041d948b3925a1eac19f87a291430d1446c42838bd20a0a380c36f00950afe15f8c1e8c1f16641da441b8b3200220b7c81d02de1f22208c3cd07a222dc27d8c7e87af2f0c2ea83071946310c049431b867208a469442fb86ca0a6640d80390fc1098e48f81730161076e62b82850bb6106c2de88270e0207740ed820d04c60a6418d40f981f20f5c681895283bb1afc3fc81eb05f60772142cc5717621a0c326856312a60f54413427b868a019c43a8a7d024a082c6498a9304a9065616f807b052100e605581950846))) (q (q (ReplayFast.packedGroup 6 0x200c43a83690332065c1d984ff018a022a43ec91902b521ee400834110f61f3e3e7880a90f7238c2b4408b8056022a43bc2550fe3019c2b446678cce142c2bb41b5836a227a3e7c4c3006220423cdcc570d06176c364443d8f9e167215ac65709a21a1a138c51b1baa12aa137c271158100c63cd82b50972204c26587a5098e0fe405f88030cc617cc40d86710fe2126c32c880103860da41b788050a9a154c285851b087a1a3c5b683e50bd20034018835502ca05741378345094a08cc3f1889907f6080a15ac2b50f3717cc3cd881a856b12e440984cb0f4a131c1fc80bf100617cc40d86710fe2126c32c88010552070c1b788050b3220644db836505691fc605f880301ce045408788011aa61f123cdc4c709b613ec3e28a410d6b0d943b145f38986204425c881309961e9426383f9017e200c40387690a42129c02685f310321ad429e880510ba1f1427d810f0936152c69880c7033d1ad629086b5090e153427c876f89e62db22f9c5210b4a2fdc04f875b15ae2db22f2c6730b5b19d42de45ab803e0094121457b85fa268a163c61f058e1872296c3691456142c23985488a530b5c53b442385fa2c521f0c68f0d220ddc28b42b5833e1f1211ac5ad175505162cc83b6817f051405f84c50b550516408876307c205143b488070fc60b2c3e282b51016108c11a42b5817e204440c8515096e204c15a852789921e9228ac5990a2313ec3c74423817e0ad426587a4828b051440d80bf00e220442cd85d715a2136c211831b0fc6226457f8c650caa0f34528830a884719c405f839f062a1da467c85f1172e06bc38a861f0c3a0a54163c0c1058d05160a283e18f0e02fa0a2c14507c2206405f88070ed21f8c2118b6d16561f14115c36503c208aa211c3e1017e226421688190fc616a41c488070ed2164c2eb82cb18ca07043b784870f8a10dc29e86a71322144429682b50f49051605f8787017e0f8440c81450862108c1c48937186a0cac28a85118fc61da444c85d70af5051621180bf0a7a0e2446389bb191a24dc19d814484570d94633822b18b616f21f0c81107c202fc355838900e2201c3b489a512a217a4301855516da1aec3e28511196e1e9416580090fc5144635589a5118e13e43c7881308a2202a1f0c0bf0d560e2403888070ed22b8435189a519d62544293852909ae25642f4881305ae17942c5855508a215cc405820b13a20cac19887e306762e2c16581990f8902fe2f980bf0b4607c43b4851107c2114c13f43e18be602fc2d181f10fe20f82288c79b0be602fc2d181f107f221dc2888453194521de2d181f1100e1da42298209060e0c342ca82f705f20b2c36e479b8be602fc2d181f10ed21314229872b899609fa2bec5a50af9102e1508297074902fe05f818f10221e9440285f3100e1da426484bb10261e6c205851b1a321caa3cdc4c9100e1da427d872b90ee1f12205c40b017e1e940c784cb100a17cc18a88070ed21cac21288188e57132c40584bb1026132440887e3100a201c3b486d50e560f343a0c5550b16132c25d807106c2253c0fa81ed146e1af439086f707de096e2b8825b0ae91cae25d881310221324265880b0daa15542c5847b0b6a201403888070ed2126c444840500ca0fac22988770f8a041c2ba827f0ab6082c0f38c26881702fc0c788110f4a12ec40984cb101613243f188050be601c418a88070ed22db444884f908e2114c24d842501ce181c40c858b0aaa16d41848405146e09fc17b83eb03ea1af42b885750dee096e14f8218817f1f8c19e88050f36202c03687f1017e08a41fb88cd145a097205fc7f10fc61e6c405806d00be127419e814b100a17cc18a87690b1601443a0881b006a123c43d825b0b6a206467185f104fe079c0f68255056e0eb41d28d01017e0dc46d2872a84ff0c1c6518c6b05ee0be42ca827e84b7096c20581e7194121ee036833d197a017c24e8051041608846718749103216d44d647418fc6017c19e89c107260e643a08749127e20ee25988108fe3114c2f9479b8fc612e402f47638cb2200238bc51309e117ce40085f30d2b1964408468d88f61522108c5f904220dc467d868d0d291bf61fb89488be717cc40046118b4a26922f9c18f066e12cc2618813101608964ee89c5044a0c9a2d5c4b309861e9440988a51015167e24d83cd129d15ee662859f0af62bfc2b58bb10d721954008457b8bae16ac6628bb118ca174457d87ce8a8f041c08c841e847b08f430f451586761e92095c0db02561232206c5b5081911fe16e896c86bb0d7450b43798bb61bba1aec225098622541ae84b3117d0c9e19382af192d0d7619b8de5138a292c15784b4864b0cdc0af4225866e25fa09cc64b0fad04be19e8489027220044a58067067a02845a685c9026a11fc3bd82291a1201ec09780ce8273052c09c80350a2904e619e82250226040c3bd832506ba04e41bc412f88fa04ba1aec971064b017c03684b91049099637e86c8844b0cf4469806706ba234c030833d044a2004192822503f209940f24515873220d2206c06d0819122625b805e88ff04e409a833d00ce27f45a6877a86f32d3440043258c2a1dea02fc2e900be04f419e89c5044a08a44a580b1131606ec0268ad885d3275c02fcb9d00bd092e24080ce80bf151c19e89c100be0f242a388f500be00ec46942278726) (ReplayFast.packedGroup 6 0x12fc03c8805098a1e94400808b06821fcc28383bd123e03342a942e581360934408827d103602fc1f884a70a1201e440284bf098a1e94238855314f211144008d2b068220a213ec079100a093440884bf013606f205fc079100a13143d280bf100619c413e87c514da20041a083a1076e2e9440c427d80f2201453c808a849b093405f8079100a00ac3b182ff013609f41db834b05ca0ee213ec079100a0da41c1881b0ce202fc40181c30ec5093612687c4813700c404d84bf102209f4153c6b50f8909f604d8079100a12fc408802b0a4d093635a80308137127403c8805017e200c33187690a7a166440d88190ce2026c2c3824d07e20fdc3f185d715a209f42f482a714560da410180bf055b02541aa42a787e22b9a13ec68f0d22187c0d784cf0dae1d1c1f0424d8b0e02fc40185f1049a084c333424d8be2161c03c80bf10061da42eb8cf906ee03d61ba82c68137026c03c88050b32206429e881b01ea0fac62a40f58136129c03c88050b32206429e881b0ce2142c5cb409b80f220142cc853d07e2026c045845f0b6616c4371842d06b60ff40718508813701e4402853d103619c405f88030cc616cc529860a806302fc401809b10020bd401888110986202c47783071132026c4008031102201e440280e701ea23cc3d241bd8a42231c04c86c0813700c44088079100a130c25f880b098a12cc3d28813068206f440d853d04fa148404c86c101360eec15386a4837b01e44028031102212fc26287a5068212cc40984c3101633dc40c859908f60b3c16b83bc806300c43b1413b8c3224ec2da863c806304ec40c8cbb017e200c09d881918b60bd41848307004a00c41fc8079100a201c3b489b70d5e114c0f686750f8a10dc413802b01d21e9209dc619017e200c17a830703ce0c24018813b103601e44028899127616d423187a501e21aec3e2414d8d560e0c4d240318062202a09dc0bf10060bd433188070ed201fe33889a10baa176c1838a41118615744d985bc80f302fc40188070ed201e409d881b06de01fc09d8417103504ee03c80bf10060e7c4038769055a09340a6836d06d604ec40c85510bae166c35085e908da187209dc13b0be6202c12684bf10221d8c26487a5096e204c156807902fa02fc4018663100e1da44778b5f004a079c44c81ed0b6a01b436e857b041609640de82d4849b17cc405807902760bb440884fb049a204c25d87a518fe0f3422988190b4a1e3a229c5d70b36322a126c2ed10220ab42f9880b017e200c3318521049a129c353881907d60fc42f4859b13e90bb615680790966204c46385a51032175c2cd86850c9a1a242488562855b17cc405807902760da4363814d08fa063c26d84fb09ea13f44088b6d0966204c2e08cbb1031063e2a9869b0a95053603c80bf1006201c3b484bf102201fe025876280f304ec1cf845309821d8c40884c3098a063c25984bf03be202c01a8813103614845ed82ad00fe0e5c36384b511c611f404c83430a96169417684f509fa033c5b68079032636043a4407f873e114c3b18811098a00d440d84b31026130425f8521055a04ec0ef8d5f0d4e0d542e58a3b16da053427e807e8b8706fc377424d88f61a5209dc5c3049a1da405f8803100e1f1442e881906c600c440586e509d2072c26487a5124a206c3b783a706da0dac09d81b70fc6055c400476f8b0e162c2d183f1131a027c3f189ad0f2a1d22372c5c30062202c1268769017e200c40387c510ba20641b1847b0d2a206c1b786e514811a562d285210b821d6c3b785488b8709343b480bf1006201c3e2885d1032204426184bf0122202c40d84a98b4a1484254424d902620ec3e2869510161da405f8803100e217440c824d09d21b941b4836f103616944d2858b0b851b963b480bf1006201c42e881909d211ec26d86630f1e152c2d2850b1456206a126c8130d2a202c1b18769017e200c403885d096e09341d283a71bc602f40df87a50dca0a4c15c87e302ae29f440046e586c604ec40a424d8ed202fc401880710ba20641b1836906de0db41b5881b027616943f189a5049a014420687a48d2b16843b488070b8706dc3b145c18b4a1b92254c8c701321b1a22ec5c30b810de61b58c1485df17a45ee42c591ae085c1b58dcc857b3144619426f86be0af41628a6106da11720abc11506862b4a09dcdbb0d12330c63383788117200434a8801098a1e940868af5068221ec56981e71afe23443f185a31a8100ae3b4848f021e022c1a283410fc6200401584db0062126c1e681f10b4609fc340856a8057022c1a08801068a1f8c087802b0062126c40583cd07b60f7c0f8894f027605740348c0c8277049440580bf1006283c105819916c6117c0e0832f103100ae045834110020d143f1810f017e200c27d84f709fe2db4015815d024a12dc409813b0062202c6a183f1101616bc05f81570ebe0254179858082af14bc25340c9890e1a9a015c4fb18f613fc27b8b6d021e2f6c0648d81032e00ac3a440c98116055c27f84f716da13ec062805d09561d2413781b4818b05ac6b580b08117022c08780310936202c1ef83db11c63032045c08b021e057c09d812502ca02fc40184fb09ee13fc5b6876310ea283c414836904160ecc16982d701921f8c29982ef042612a458b875e8117043c0af812502ca02fc5b18763017e)) (q (ReplayFast.packedGroup 6 0x1efc0d581ff10c20c6c42580b9118107fe34a81c7838e07fc41941c781721f7c1b2800b10c200244258c6705ea0c1c6a980f7131221fc3cc81c703da330c16cc45b125d071e2c3800b10c20d144b9806d195106ae0d587bf05b2071c41942d983561efc0ffc343005607fc5b882d90626064408088c900350b661a181ff16e20c4c080801b04d22324433835b05b60bca0e3c00b10c20d1405c87df10fe1e640e388cb0706103c49d82d8838f06ac3df800b10c2002442582f501721f7c1b2865f10fe1e6403f41ab8cbe02e43ef887f0f3210e441980f106ca06ac03f89a10e360be42ed85d5038e12f20d5c4391066002c43080b90fbe0d9465b88cb0a7a06ac05c87df01e2276a360c5cf0d77219c01546b5932e00aa34dc1ff005510e6262869a80fb01f401540b988721efc05c8677898a22d205cc677073e113c35d802b073e113c35a8abf01711aee1cf8c9f00551ad60558c9f003519de21c87bf0cee218234dc65911691a563df8677898a22d40058659106510e621c8343068a19b6419800b10c110e621c810d1066002c430800910960bd4073830b03ce19b41b48a7d041621dc005893a8cdb10e4086883300162284430466786d21fc443e443982be049421c884b0012199a21cc4390016218449d87268ccf2184005843990660c16666802a84cf099c01542538202094a150c25504ae01b4027429f853e0a8453e40d9835e2d12049c4bf098e132406c81f50b1615541828cc301261a242b18afb1b2a225a049c58b00e212fc26384c901b20c1466181f503da079c015809705ea270c25b85d70bb610e436e807f012615ec39188c3042e0fbc33a869908d510e63f587ad0786219443f806d041624f206cc2f500e2162c4e1855511d2253c594827f004e10e433e83d90cae1c7c06c80fd8dc203f204bc2f500e2270c109809713fd103e2748365081e1c6a305c1f1129d0a1e143802a8be726341f8806d07ee1bf44d688308bbf30240154201840200aa2e5c83700be1fa22dfc67717b10bee17d8a188b73175c6618cf708a626dc3578689137e1e7441a8595086e19d40f6885509e106ce0d9802a8a53166428585230a521a4a2d9c85f0035028e05187a687870f0c1e385748b632bec2738bf08b5723fc01540df82c6037c0b242d185a200aa2d3c3410b07229c015458180ea20aa04bc1f10b56025a293c6cb0a75141e438817a89832af4135c26b005504261f881090b66082c2f48968834b082c0d24491834e1eaa1f6c3ed08d511e62ef802a88ef11e401543d38b4a14844c24205840a00aa1d1c99915e1069e01a839f034e344c0e8c6590f4d069e33881a7006a1d743d68a1d18fa1a1c4d087a109b600ac0e883a307a60e9a1d1c65d074614dc34941d189ce19741d283ad03a214dc41185bf1a21069e0d3839f1a2611da0d3c02b0ce200d43ae87ad0d0e136c1b884910f42069c1e9c3690c36329405583d31a3a10bc3d741a78cba069c34943718ce233ec1b8830e89231eb43ae89a1124e11de6f487a6885b0d8434242f382ee087c0584095890e10b41f885b30ebe0fdc04a82330b022324179447189e62dd2236c905005511ae32f8c6c88c711dc0154461825e20721f3c09f07ce1b1a22cc3610e0111162e58354885313d423044178032003c00b83ca87fb1ee426288ae87c319b455c43bb92de08b21d0c41f08521402170c5a714890b6629e83ba85af168441242cf879a136c63441bd89ce2f4a051c4cb104a12ec41684c902b2207c051883501eb14f40de40a382b2207c262882b097620b426588250992052c0518833099212ec41684c51056132c41282e102b200ac16782d7106617c4015881f05b208ec2eb86710cba1a3c58481af06d203d419c83b281eb1db407a881c85af19c432e85b8859f175c26484bb105a131441584cb104a0b84338865d02b2052c3b687e515a2136c16783f1094e142c28d869306d2050c53382d708e22dd20a1c1430a110b5e1f8858314ce2dd4448840709362bb40168547023d0b3e2f886eb0e29028e345859908f61b5416782d700560ea4051834b05db0df41dc40a381462bbc05842e18b160ff20acc15905c220d20acc4c5105612ec41684cb104a132429084a702b20bb43e381c5104a0bb43e383630a42208435783a710660da42d286a285db197c29084a707d613ec2c585550ae217a40f1847d0a950b8617687e507420f843e382e100550ff636a859b10650b8626282e110550f86338865d0996209425d84c910420d8c0e286af106611ec2da8685075a0e9c2e785d50bb60adc1b9863f18ce17a436987430d1d0e8633884c51056132426d84fb0f8e0d8c343437594ce00aa176c4c51056132417684db09f629041b187c685db131441588210eda061c01587c705c302ac6918d9283f70b8401541f78ce21a0c30e868f09b607ea0ecc1d903ed0b9669187c680ef01dc36786c8854f04941b489de850b1a0c33a8284853b11ec197845884fb094c015424d85b200aa10cc7eb1072017c3d640cd85423132062c29d043102fe2858548813700344a6408b88d6188a015c02b0f9d01e627d81190332356c0624031860a03a46db856509ce1fe2015c09b1022022c409803100f2201425d87a500560a9a04dcce50117026c1268811097e13143d2827d103602fc1f8898d094e146c1728a791022) (q (ReplayFast.packedGroup 6 0x12c42cc83690d2217a4239864089ab07ec2cc809f0c221cf432044b1802619c43f083830c2112a6009868318d219c41e887e10b6e1f42180c7df0f96004c24780910fc212fc300809f0b4a2614451851d08ee2da20f4c5a303d21f7a017c7e10b4a00ba0f4c23b10f213143d08177060e0c34651849303d105de0bb842683d31944180868683a7084c2cb8021048a23f461286ed13be13141d5899f034612fc0e941d582221b6a0dac1e905ee0c1a056c4b300bd004e00981b50f960d8425486850ca20c1c3b087cd01de1a24053c4eb012b2ba42f24013897e33cc25484b1036a1f2c26287a10f8e12a432f87cd0ec207fc3e484d50aee02543e18343045e297c05387270aaa2ca400987590846075405645778a16148460e87e0812b163c2f485970cbe0254283c36906de1a9c3f044d58cbe194433887e10a42297c26a87c30aee23f42f485e289ab0d0c393898b0eb2049455286768953130c3e884b30fb212fc0da87cb091e175c04887df09521f82118c3930f8e0cdc1ab8d050cee1c9c4ae8506836b29e43e38231068206d2136c5990f1d08c6118826d0ce2162c581858313a61f7a118c2310bae1f7a118c1b50b9e29e43e3827903f608c408086bb0eb108c653c87c704f209b413e831303ce07f43ac87fb0f9205843ec8b8111a204dc3e882310ad109b63f084bf14f21f1c29e84d5067e0ccc3e1826d0f91135629e83a8865b0ddc16341b5898a1e820cac30b18ca22b4341417b86720cb20bbc7ed06ae0d940bd817709aa05e43f68677036a1d6453c87d702261c1c24d80b1007a06523f6c365073e18640e3856d06d20e0c17d83518ce205840e187d8836b0d942e7839f0c32071c2b688d90f86168c4ff8a7918ca039c1a987d682f70d940bd81b5054e11e45b4417b86ca0e7c30c81c70ada07ec3f9817b070206c41dc86ab0fe106d61b2839f0c32071c2b681fb01c61fb414683510772166435581b50fe30bec0b084ab0fb11fb607180e106ca0e7c30c81c70ada1fb41b48569192602043e18b69150e18023f6c173082a02043b1c707016114564ca88f885330a6443145118a2222e441a451185f6144201cc03910c51446288814b166a132426288b7097622fc36a88830c3209cc47783090fc21454431830d19861d8a288c14b166a132426288b70fc603c428887e08fc7131445b84c90fc6039c07887e109f615123f1ccaf09921664431814b166a131445b84bb117e1b54441879d01ae23bc18487410ca224523eaca37188a1f120d2c5e903491f3e1cf82f50ad91f163ea8d510bc91ebe02f8844891b12342de47a589f6063a3cac7b1098a222a1ddc3bb04b91df60f382908edf02e43fe47698b1615542b186890d0a10dc2f240bd80e2162c2aa80bc8ec707c40f681f50aaa162c038804905f22a3435e87050e9e1bdc39580bd874a0e9c65580bd19351cae4d580c50ae5035e038858b06c2330c2aa80491652253c18683070bb60f042ca82f701ae21540db872b0db91d1e00c87468ebf1f4425c87d88933126401d8c4685b71b8c1ba819302d60b4416d47498bae31a23a3c017001e094e2ad87ae8057094c01543a3874600aa214c42900550926124802a870f0e1c015447f88fe00aa01cc03900551d0e467802a8e67266c01547319b7a00aa396c731005506560ca802a84a3094401541ef83de00aa08ec11d00551c9e5b8802a84f309e4015471f919200aa2e4c5c900551c5651a802a8e271df401545f78bee00aa300c60100551c0e381802a8db31b6401543a9875200aa383caef00551bc65a6802a8dcb2b3c01544a3894600aa371cd3b00551b864c0802a8daf1c1c015422f845e00aa367c909005502ae055802a883b107401546cb901200aa34acd49005519de576802a8c2727f401545dd9a1200aa222c72d005510e6436802a88671fb401544158e6600aa207cb4f00550ebe389802a86ff2d540154335966600aa18bcadf00550bce51c802a85c7261c01542df92be00aa03dc07b005509de13b802a85bb0b8c01542cd859a00aa041c083005509a6134802a851f0a3c015428b851600aa146c28d0055021e043802a810b02140154081810200aa144c28900550a46148802a85b7237401542a78bba00aa0fcc1f9005507f60fe802a84eb0b6c015411185ba00aa047c2df0055014e45a80b90ffa19dc3df84bf098612cc44988bd03fe212c3318111011e21841a0805301ea232c2d1867104ea0a9c1d984450c250a9e1f8834104ea0ecc15b8335048109d61a0836906fe15a41c08693096a11f42858d7f044a152a029c34101721ff42cb82130482090c15b805307660a9c0b1408f8cee1efc45a84bf0986224c25988bd03fe212c33180b90ffa368c465852104ea0da4611808e812b23f44ef812516de0c5a047c6770f7e22d425f84c3112612cc45e81ff1096368c46582750a420e5c363839508fa152c25a8225011e13f404a8bba84eb148437a80b90ffa2adc2c7422587e2023c13a841483ff0cdc1124111896622f4261889303ce07fc430834106260404088802b003609444648aed04d206441d7828883ff07fc3ef80b90ffa168c1b184ed0cc62c3c34386890c9e13b405c87fd10fe1e640f985611afa076a0ffc0b90ffa079c57a88611b46232c29084a707d62dec1f841c78de200aa0d5c4330173071c3df8677038e) (ReplayFast.packedGroup 6 0x366073884d01261ffc19e8d21019705940af806705e1024e06c80930f82144406588ca8127036404980de819700bc41a839f0195037e0a5802f106a0e7c441879d143207c465385a31946330c18683070aca165417b82f90bb6215436e40d981260a6205fc5a3041102f613585cc812700bc1398834805f00bc4358894805f024c4318887005e196445b80bd03fa12cc45f82690e0e1c7c0f2835b046e135c37a40bd8cb202f413c875706822e8438388e304c502f645488b6805f00bc50b4093910e1ffc2d188830f3a196445b84c50f82024c46580bd0026077c2eb80ab0a8a136c0e08c69050a079c1e680d10eae020c5f440bd8126232c32c88b7098a1f041ae884d11061e7442e40938cb222dc44384c50f820d744f4884d0ffe0fe42d188830f3a024c05e801306c613b44888c670d1203e432781db0bb612cc07685e5117e125439183cd07de2dec14e40bd83be151427e84f51a660a9c16d40938cb215ba017c4c5038e1f02012c39f068a24b43f2401380261f5c05f802510f21f0c01787df0b36004c3eb85d7178a070457f867f0caa0652042c2bb0439009601280850f4200243e4840f06d215a443a812501790216012808506d20e0c1be87e106a21f22042c357004a021419c824d076502160a589210f92132401787df004a004c3eb824d010a1f840b087d9095612b426b87f307d610540708c5509f2142424d83cd0552111c3be8bce810b05140124081853e187c149829514f900be01280130fae19643e38081096200bc0bb84c90f4100be01280130fae19643e380810962024c3f086710f9a1d8401783d70f8621e42d1827e805f024c3f086710d0a173c00987d70cb21f1c040835504d619dc1ab80250e0e07ec06c8291005e1d6403d808507ba02c206cc0130fae19643e380810cee0d5c30c802503ce080418387590f9e038c0bd408181261f8432e80250ad2020428580d90b32238206cc0250ad202cc1be87c901261f8432e808101b21d8433883690d220a7c29d86c510ea18643e780130f9a14343ed879b02ee1a043d085b10256083206bc8c30f8902fe32c87c6817b0d144a54093804a07ec01286ab14e902060128369070628ac3f0402580261f5c32c80250aaa162c32f87cb0f9a1f1c05f83610102330c06b87c518fa354437c86c90da61c2c3a680df1482265434483070bae07c40f680bd01261caa06fc7cb06c21d843e687c5004a162c00984db01be19ec1eb814d918609fa06fc0250aaa162c00987d706a6158a06bc7cb0f8e0d8466180bf004a15542c580130f9a037c06b85630d1210dc27840d78f8e02fc06f87cb06c2330c01280130f9a173c2eb85db0fbe13c43648a410a2a1c2c3f080d70f8602f42d28369118e07543af40df81021f2c1b080250aaa197c00987d70cea1a1c26d84d10cae0c0c2cf40bf81ce02063e580250aaa162c32f87cd0ec20d844778309061a330c3e4865105ee0be443c81f103ea26dc57486bd0fbe1c143d986f7017a096c1b483eb017e1e84174840d010102fe01287cb06c223bc3e6830d061219443b086850ac207c43a0408189721f42017c35506ae099c0bc8173016210542e480810521009605f87c700e2004c3e68025084e330c1838b5f178a19444ca87c90fbe1a1421d802f0b0e168c2d087c30fa21ed411486070fc206043ec85e90d1e306438b402f860e265426d830d01ce004c2a787d6804b1f2c05f87c7029a109c01281f50f92058c0174025817e1f1c3e588ef004a053403887cd0ec224c402587e106d20dac0f681630fbe18440c787c4805f1f343b087c30452079c3ef84430222095c19e87a1146e2ba43a781f503da330c3ea802f00e219c41b88db1148217ec06f845a831f1be4574821b0af5058e00987cd0bae26dc66184530d1219d421b84f1098e223a0a6c0bf0f8e08ec43c40df899e1a3a04ec6710cba0dc452083731046027426787530bf61a3a05fc01311d901a604783b2802729e405f86190026368c3e683010ce22f542eb8cf719c21a0c1b384df0e1e1ce43618bf90bda2e4c1e8861d018211ba009c4bf0fc20f9c3e580bf098a1e8453c87c700d20d0c3e182c10b5208c43e486630026175c30f85e901be0bf4245837908ba17fc3aa84730cc61d840f1850701660eac18e81a30d89037e05f82c10b52175c30f85e90c460c845d887cd0ec20a1435f84eb0e6e130c23784730166078a034ca7907ce1f2c26287a104621f1c009872700d21f0c34d85f7029901a626287a1017e175c26187d10b361f24009848f0582187c31185e908ca11cc35381e3072e01a40c7816301be08940a444738aee33ca1f3c4bf028b0e0c29e86a3028a29d2180c59b017d07a61fb806d0dfa263441841458a4a0eba05fc013091e1f7c05f87c3088605143e58091097e1f842d2811107ce18420a6ccef0eb1051600987df028a05343f041458ce205145818a790f8e02fc3e1833f0b9e1f7c173801308861a6c16f8291018622ea0a2c0bf0f86051419f8a790f8d05163ef80bf0f860b9c0098443028a197433885e90d220da430741458b32190c2408569028902fe18081e90f8e1f7c25f847309b612c42cc81fb06d21e0c3e4866314ea15a43f08481017e28aa258c1fb095316641dc44738fbe0c0425f859903f60ee400987df060212fc2d181fb0952173c26a87e10cba))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec26280e9001610946d887890f1a03d401740e981d20d8425d842d0ce200bc1e9861106d20e4c0a7884485ab1e2436a878c856b01c455741df881617ea074c36100e2162c2aa86850ca20c240748049188a1da208fc1f1098a12ec2658015058e0d8403885db0baa15742b08a37023e1fdc0ef87650daa311425e87410bca0bd415a411f86c201c42af8a370aba17542ed85cf0996005423d861903da07d40f884c509760b1c08885b503aa18fc2d285e9005e19c41b8811f0d22290434783730d52133c2b98de6858f0d8403883c110de21cc229887f0daa11ec2c5894f03e21fac08885b51a6e258c6ca42ad8a4200ba14fc5c90dc107960f285f6853b0b9c2cc88e4844b19c432e85990902226c29483690a921a4426d85e915a2173c11242379abe004a0b9c6c7016205cc1ab41e583ca1c7c12681910d7507961348707046e079214cc7330025067e0cf801282b71d9c15c86ee8187030c0ad41998332004a138c5990f050426084845f06d20ab2043c087002508c6029866c828b19c460c40d986c6004a064c4f7002502de41280150f6202dc41e80c90fde0d140a28365002622840558a7906d215a432580d8828b1dfc43280b7107a0bd403fc07100fd032605b883d0ce201c453c888b01920da443a8a2b0386127c44640c985ea07c4474830701ce0d9400980ab0e2a1cfc1ba8d5f085e251205bc015038e1ec200ac0b710a6051401784c91306005427d801309b6052c32c8aa1014502de2648983002a02dc279894502960324017829f04e503262648983002a01e626d84fb11ee004a00ac983029609cc05b8983099200540a58913166e0324017811f10a609c44a28231015601e2118c4c9130602dc0a58015166e0324017811f10a608c450a801280f301e41f2873f020e126a118c365002610a405586d90d9e1cfa08fc361108103260a58015166e02dc48989830992051429084490956214c026892109b22514064865906d2028c1b0814e802b260c0a5827305fe08c40068015029602dc4c183e5093602ac08f4231829602dc4c188650efe1964051823109360f9400e829d002603c41b28c6705310a7e0a58913099221943bf81450b82214c2128892853b260c118849b0552067a142c171002508c60a589830cb2028c48980b710ca1dfc073828519fe129c39f804d003a04640098231128a133414cc3650e3628bc0f68a37198613bc4134231829621944c1865901460d9435788930efe162411842858296260c32c80a300e2244c05b84c90a16148428d802f128a19c4349836906e902de1428853016e260c0a58913099221943bf8299085e19640518361084a224c3ad85a50fc6210441e8cff094e02ac1e54299930619640a5891309920a64224804d050a214c432877f014610941e9889285330a14429801306c6260c05b84c909f200bc33889b7112611d42a542859306052c2648145005e09cc27c828506ca004c04380ab0a8e067a142c671136e224c23a85990aa502de0a58983016e09ce32c80a2816f13240a589130a4200bc338865d0a46142c26288650efe0d84212884111260b4423c847504e607c43f780b703e20d8422186850ac21d02139c47906c219c432e868f0bd218fc2c3827e84630b2c3f741458992051207ac4c901ea052c32c80a30462136c27d8013084e324212dc3cd08a508c626480f50a42052c32c80a30462129c1f88591136e052c32c80a30cbe0fac26486510c9a0c242b880e701e217a424d80130d4e0ffc3d2423186c22eb4213422589020bac320421d898a22aa10dc51f122d08363cb89288413130c42941fd8a4626d20efc4c50fe9076e1e88ca2835f006400780170e8e2e7c1e5840c833b014c0ce41a38ad216aa0cec8491065063e6ef881e82f701c4334881c82f31724100828682ef01c45db416382aa1fa20b0c2010945046e08d8012828f13145b5412b88f615f2087c34d005d038e03685b50b5e0fc40f483e90d6d033606681af058d02be26d84e90936024e0878012807329840f0883f06da1ac2017c0390f8214444658093005e20d417a88830f3a0bec07185d708a61a145e2830900520f3c33a867303da03a44134039805e20d401c87ff05f629ac0494039807202bc0958894815f024c017883505f608ec03680af0ede16d417a8071060e23bc0f380e70222250a057c02f106a051c13980130c3202bc3594147805e20d417d80390476220c0a3876f04e6166c2298013082216e20a3c039028e01b42da847b1112016c2a984d3149e0b540dc849902b9051e44a8039025700bc41a809305f623bc07382730026151427d8850823b02ac00940ed8cce0eca06cc06710f902be1a28093005e20d4450836914fa21f410586b50a0500e6017883504e6004c25f88b7007200bc41a82730026043c049802f106a09cc00982fb0476220c3ce80af16be012c3b780ab03ce0da457887570106067408e40af805e20d417d809318fa051c5308c3918b602bc5f24093812600bc41a88830f3a0bec06c87c10a221dbc0768895146e316c5e28453136e2ba41e785ac81db024c06c87c10a221dbc1fc80e3805e20d4441879d084a09cc14c40d9805e20d404987ff109a0cf406c806d04e6004c5698cad0de2140a06cc0d9005e20d417d8895145e136c017883504e6130c00988b7021e151206fc4fb0025) (ReplayFast.packedGroup 6 0x5b60b68012853f1a2c29942998d1618d2145c68b0d6509be345852e84bf1a2c298402f8d4e00ba12ec69f005d0956351802e84931a8401742478d4a00ba11cc525005d08b629e802e844f121c0174221872a00ba10fc397005d08161c6802e83f30e2c01741e3873600ba0efc383005d07161c4802e836f182401741958c0600ba04fc09f005d062634e802e830f0e4c01741798d5600ba0b9c1f1032905c62d482bc82cf0d8c40b415b86460c9a0a7c66b08a10506152842681970cf4065412b8782223a063c1fb11f502461b08120802b132c00a4041818e0102006c0910019048e006885881b3136c27d80d90d11047e02b82be81ef1eec3b3409b998630e404d40f589f21d1a069c51d005d02ae0a085230955028627987468137354463e815a80ef03dc0758826808b01140238a0f0ee100d605085c900f608041484033806a00ba00ec4bf001b0e7c08f87b7001a1fd400e82310066004c123882b0b0204342a884010e5900d6133897680670e7c00e8231001a1fd408f87b7006a00bc4378789048e21744158843066e0e4c4e086770e4e1daa00ec00d0fea00d4017801d002600cc2c085a509d20d8c0e5886f1b7632141b4835702ce008e0c4818b0046319c6618d5100ed00ce43787890595007600687f5023e1edc01a802f10de1e241cf817d0e6602ac019876b03e2007455d804f861a296c18340338b021694415810d0e6602ac07a876b0d8e0e5c02e8083040a11b436b8d56801b047c3db839f01a6162c2aa814f009e08c4088800d068620ac01980ab0ed6192c030820101061b84693803e806721bc3c4812a801b0e7c118858b006a00bc0a7809b0aaa197c01981f908fe222c0558269024622bc10f800c82472e1c4fc400d806a00bc0fc8111001a17a42b9820b04aa095c033862d01621b1c591400d806a00bc006806702e1003608881f904be0034442812300ea18cc35d4171816214ac0f14033846204443b580610402095423f820b047208b444582b1055e27e44578b130e860a2c0198164813704442aa833d00be05c43b580610402095423f820b167e222a027c11f0f6e034c0a78035005e186404d884302e2013c30c8035044e00ba0b8c33d03f208846c58d170b91013e19e876b0c9601841008083070e00fc2c282750bba2404201804e8137053c2aa858b10de1e2404d8343105609bc00980ab0ed6192c0308201010635e401f8d27053d026e18a814f10de1e240b8882b04de004c055876b0c960184100808302c235e401f822d0b92026a0b8c86f0f1205e20a7c58b029e20ac1a18248829f00d4017886f0f121ccc095c1b70025034e08f87b7006a00bc1cf81711086053c1a1882b01a603440ef81730461034e08f87b7029e0d0c4158035005e05c4421839f025608c408884430f3e05cc3b58abb00c20804477825901a6255a095c11f0f6e053c1a1882b006a00bc0b88843025621bc3c4826f0bee004c3b5864b010601841008d79007e0a7c22383e2829f053c03081c5006a00bc0b88843073e03440c3823102e620ac124c69b19dd05ce01a802f10de1e241cf8abb00962d7c1b48ae90f8a18420a7c035005e05c4421839f029e088c0b9876b030e08c4088844304be0b7c0f3882b15762d7a0c3c035005e05c4421886f0f12077c0c34173829e082c01a802f02e2210c4378789073e1c9c4158173046209bc5078013024a2f7a0b9c111088609220a7c14f02e607162fb876a82e700d40178171108621bc3c4839f0402095408885c904621c9c415826f00260e5c485414f806a00bc0b88843038a053c166817283bf00d4017886f0f1209bc14c414f829e09520e2c0a104ea184c2ef82550ed6053e0f3869b10562d7c1af814f002505c619e82290732185405080670c261bc43b5412b806a00bc03683f70256210c19e8229073209d412e412b90de1e241cf812b046205c40c3c82b02f30c1442e801282e30e7c0958231006a00bc437878904de004c2fb864b0e661dac04182011af22b6c0bc819702e210e2095c035005e0e7c088822f025620ac07184b7115d0546100803e829f2bc40b688e6823f047c39d800b0b020e7c2a882311056053c1aa81871abe054421c4187873e08c4005882b006a00bc437878900260d8c42e8843030e24743fa418786ae1b943c980e1044d054627e88ea829f002c4158035005e21bc3c483690d8e0e4c1ca83970166210c331885d002623ac39880ab00fa136c27a84fd07461a0c21c876b0ca205e400e872f0fe9047e0058581006a00bc26485a481eb02ac4758af115020d5c3b5850102d61b5a01ac03500160e7c34585810d66186431a839f046216042d2802f0ce220ac07a85cf0d0a1a0c1b184db036503d6415839f046216042d2802f1bd20e7c118882b0296047c00985810b4a00bc6f1836f1086260c1cf82310b0216940178671105611ec01a814b023e004c1b1868501ea1a1a08fc8eb09ea13f416d874681eb00bc437878909b61a044758013038a061c6f183ad0fea0da415b85b50d3607bc1ba863f0c2e0a22074c5a5005d002e264800b098a132c25d82c70029002e2628071099212ec2658015073e0bfc00585d70cda03a408f85d50bb60d8451b8c45061a0c1c13f89950e9e17942de81510b16077c26783ad0d1e0adc095802e81d30b542c585550091002e26484cb002a)) (q (ReplayFast.packedGroup 6 0x120416e864482bb2ca40a4c09f01d200cc08e82fb0c020824119810f08ee0e5a09ac361060e0c3405f8493132903fe247800f046204d407f810d03a6079c1608325021a0c4c19b85d70b460abc1588b89021a0c4c19b8033023a0e4415586e3096a10ac0c9815d007e05241e682ad094e27941f842c1821a074c0f385d70582168c331861f0bd2049215fc2c10bae188c30f8d9518d2315c34183d50ca219d41bc86d30e6a1d3423785ff191e0afa092c10d06260cdc0198391096a02c40ae807d024a067c00984db16c61a0c1568651154a00ba0e9c5d70582168c0e084db033e188c03e84650a9608e416940ff801e123c11881350122018c08580ff023a1dea031c00f0122018c2e94171823a05b43bd4063801e024415782b116ea018c181881c80c70c541a38063023a0aac3bd41358bae0b042d1814b0b7604d4086830903ce0c4c19b84c30efe219441e80330722047430f8233016217a4059818104260b140e9817106da149a184c3e5038108260198391016104d60488d68801f1fa4007881f021a1964091830910c203a4104847b026a154c02d8837002e08e41c184628613207c32c8123021a175c261830908031a241f2c4db064b067c190c03307221002184c5a30bae207c0868135106e2ec41908663109e1dd416384df09d619fc18485550b1e108c2f588268613214c1848c62826b0cdc1928727062604d45de42c798d21a0c62b83d50cea09ea007c7e9058e2184074800f08f629e42a980df0245003e3f482c710c203a453c812301be024c0a0849b0a9a115c06c83e50472034c00783f505a20654153863c858f07c45e281c109b60502159c2b3043f087c058422184420b1a1c9c17907510d760bc835d07250ede00b85488743075400b878e86b308e43c8432788f6061c17d8255036e065411c80d31122366a18bc13d064d099e142816b0a0202c4133831685a700cc058426380fa067c009828502da140418b807b04c509de1d983af02d60d6413482770026066c08580ff0741098e13483a0840b0edc10283ae8313037c049818881db0d140cc816b05a603b2128c24d11c901a61a082510e0e0a7c13181df00d104860908552844b08942b4440b8a92005c32043838bd20e0a201c2a5010e067a084c32f021102ae05585388723087c2014227844e02f21c7c391030e0e3c058800d148201f404984db033d04c609883ee880705ac1ab440180fa02c21ffc36904910fb62f486710cba246c2cc805b0c6217a424084a906d207e432e8d6487d3197429643e792fa197c25c84b3104a20ac302847b0d26142c1f3881f00f2152a1f3c59900b50f8e11c825482631c843928c250dce04c21c9c1f907250f7611c8b2487a7043418943a387de11aa03dc07b089610fc50582908727027c0bc8248871305b41ab42d9833e0ecc03e85688553037c12fcdc3033d06ee005836103e2329c406804f809e34d413f418985520bc2090c01700b61904269825f0311036609087e8802f237c07481bb002e134c3c84017802e18ac31281bb08f603a4527401781d20e6c07482d90896005c1538a56802f0a9c0dd80e90896005c31b832f0b6a2e7c1c9844b0b9e2dcc59481f116ea03642598074802f006400b800f0792105c22a424f911613cc4a2424788e216020ddc0e9048e162c2d085a3013e06ec3f74247854e091c074844b049e251416cc4d304b9093e123877f10ca173c22585c70712027c4a288251652133415781f505b1091e12780e90972130c4578123055a016c314848103f2091a1cdc2ad04b9093e279844b054e105c0078019002e2514182824e87330cfc2c14397882e080a1cac9831b2d0e4e2e784db15a20e360ef83b88717131424843898cb218a431585c70c4e189422580750986016c2698a4f12890e0e2c7809e83f308140fc80b086e716d423d8599125506ee221825d0492150c0dd88c486e303a412e435f8e8e2dca0bac01702ea240a0bdc17b0d2109be284826f0de90d761978b4686a70dfc4e743518cb2048a1a6c09f12b50c9e15684aa864701f40cd430987e20c1615684a685270b6c140c07d033d06d6197863a824304843d585a303e206d414089bd02450a063ba848f04fd06d60f885a302421eac4278775060e016453581b50caa0be44bd82351a6a0a4c1404121909e1dd409082cb02a90486090830910c203a4338814b109e1dd418285a303e20c3465186870926243a184c305061229e4091430982420554430809305e2037c3c782a98552067a182c84f0eea0b2a181c18706e90c0608381190f010bee0c3824885e3024c06f849a85d704ac2b142e9895a09be0dc826e85cf05b43c042df82da107a155c16d0dc5086e142819880c7018c085816480d701ac23e816180fa033a032c06506ae0d6c15581610866021c158819a82c30abc26c821b073a034a032c16b02da0a142e4871f0f0201940418161016211f406742db822e04143c042d986ca330c38d898903da0b6216acb5102450b362a182a708c50b1e0db8248857b17a41f6809e832f36542ac417d82fa1412044c17d0111004e0cb80128337066c00942b189fa004a157c4f5002501f603e80128107020c009410b8216004a08cc1190025045e08b801281ff03fc0094107820e004a082c105002504360868012854b13fc00941938326004a0b5c16b0025) (ReplayFast.packedGroup 6 0x297c09180a501d202e42eb80ad0bae166c0e98095023a1dec085808300c2080401f82cf033d029615680a5017223840c740b188f60edc36d40a58246130c2eb849d00be0294056c363131d02960e980950149019e091806701d202e405684b307f902b605680b0814f0d8405340b18242074c058406780ce0ff4259812280d7082413a806a80cf048c0568066814f166c2eb80a680cf019c26180ef024202e411781d481df019c1b184ed098632ec05c80ef0b16051c0eac4b3111903be65d80b90222130c0778689104a173c36d406783a602c405c8209022201f4033824a81df0d8402280ef19862c3c05385db0966211443984bd1b65029e0778d9518d61a24053868483a71a6c1a183d2816302545df40a5904a00ce1c880330b9202c403e847d149102562eb859b1b2a0d8402280ef18d626dc0528094831f0ab41cd82b304a90266105857a806f026432c803681331dd4427881f013202461b2809082830d942eb859b178a07b40fa892e813300dc40f800f01321eac0a084cb00ca214a0a0c11d01be0b8c0c3839106ae02c40b6807d0f0204640cf40d387121e0204cc03701be003c0a4814100b70bc412d80b8806f048c6638123001e026407480b90986214c2cd85d7006e207c34d805b09da08ec49684b310b6172c393868303fa07a4328864d0b920a8410583e0806f048c02d800f006e2184261885301d20754153847916e6034c3c8403786ca213c01b40ff813e1c0a07ac3210521016e091800f0986214c0c7805b0dca019202dc11d05b500b60058c40801f00b43f4800f00b6048c3b287eb188203ae1b18091836e1c6c0f681f518ce330c41380771995018e1b188ef036e36cc0758ae918ce330c2de405b80c603a402d876e80c7016c3b784b309861fdc3f782ad0f21016e1b187eb006f018c357402d805a00dc048800f0cb2016a050c47b01ea1d6c050854881eb034c07a878e80b7168c1a781d300b619b407480ff19aa06d40c382fb065617a45cc809e83a70d8c0ad81b71b7629ac6338cc30f4e20843b686ef06d6378a048c0370cb202420dbc4ef0cb502460168037001e016c33680e9012206d418b82fb013e01441938195091e088427c84f3049e0af452b41b5903a1dc441c82ca81230d8c6618dbb070629ac3b68091057204d42c78b7f02b706fc1b68c76826b043c3008b7501f713e422b409187fe0e9202dc3631986319c6dd809108a633244348c4903c220845d385c2806f048c01b8ae5005a048c2628037001e04843df84c30f2a11ec07482ad00b500de07d8123005a003c01b80e90242014a01bc0fb024600b4007836309da168c0908231026a11ec1ac81470cbe155434485cf05a2118c2f481b70ae212d405883eb080e00dc5964147813e34e40da4135898612cc44682ad14be04d441e8337178204f43c2877310ad04d61c1825c82430d8c2fe40fb805a003c07d836301d2048c09a82310986208435740fb805a003c07d82ad02460d8c09a8821098620943578791046103ee0168123001e2efc09181f101f503fe156875b01c20d7c279854c81c306541cd40d9832a08e4166402d801e03643d584c50246196401640d9801e00b432c800f005a048c04c80e910c2175c261885309660364232847d0bae13b42d1884f0eea00cc634868318ae188c05883d50cea068442340d990a6216c06c8837066e27146f281e302b5036642d885309da168c427803318d21a0c1e683d50bca1c8c1f78b7b07e20f746cd40998246318c15681230986214c04c8033043e0952016c81f06ca036440f836503e231840708123103e213c3ba822b10c200b40f8859e81c3207c1b2884f0eea08ac430802d01d212cc07f885b10a60ab4346402d81d2063c27984f916e606541cd8371049208e42a182d10241003e01687e9001e1e8c00581470fc900b600781d3005a048c32c802d009e1e9c09180df0ba6041c08c811d0ab5013e2d1836103e2002c65387ad0eba013a067c033072202c403e8323033e04640b8402d898a08cc3df8293023a0e4410482d100fa120419180cf033e03840168252826b07c409a4293898a08cc3df80e9055e0ac43a3819507362b92119c4c501221e9c104807d04660474191819f01c2045c1294233891e175c2d184db055e0ac43a3823307f21a0c3238303057e358a119c48f0729074e0e9800f0f56131409180df044303a42a9854d090208e411080b083a7003c3d5886103a6207c1a8881f0bae213c2d181db09b60474149820883b70b1c34441d38bae168c0f88bc3038219fc26285650246058632a817281ff07c42d181da80c70f44229400f801e03fc09182f10cb20f340a4866d08a6018c242414981be03a43c7818880c703fc09186590126018c0c4412599aa0c5c0bb40ff801e123c07f814902ba08c4440812482bb03a423d805b0aa608e406982b1002e06bc0ca8462824b166c0ae810d02c2079c18983370fce198c0198209072212d403e847d024a0bbc0674161821a166c104856500fa1934483819e82bb1d943f584850fca2f140f681f50d121a14275867310a9052607f84c30fdd03fe07f80e9029211ec2a9805b002e08e41688463036e12d40b080b0829326a4086815d03ce0c4c19b81d3046620f42c6814884670e0c074814904120fd424082dd0c8505760ae81d38b9e03a40a4820907ea))) (q (q (ReplayFast.packedGroup 6 0x1fac3b2809080c3004c007806700c202e40bc809b0f460934067c1df0765026e3b785d70ede038406781df01360ecc3f782b705c1038605a87f4819f103c049804b03f2100c241807d101d0186009806700c2033c3db861b03be036620180d586ae0d5414284c0819f004c1a287f50126100c02d888103be047406783b1064a136c0648c53173e1054135875101061a52067c1df077202f6047820880c3004c2c585a100c202643d883450fdd02e610283bc816b077c207409f94fa283443a409787f6025a04cc09f03f60d72046c1df0025016e0fd805a80131fd4004884280e326ec0b5838480b705e41c6404b81262b4a011c0d910a5007625985ca8027003c26480230026003c025801d011a016c32c87a700b602e42c5809f0b0e01c43d48229030101c617f80b902220c541a483610eba1eb43e2836100e223bc6d981e715d2026412b405b8b42162c02d80cf01c208ec06b81670baa176c25b80bd06c631f436486e906c631f40e584e9190a30e41d686d1016a06340c580d502d1035e32c876c819f0d8c2748167132a157c183405b8b1602e40e9805b01760a94064860116e9016e1b080cf0abe0c1c02d8994819f0d840498400817b21942f98872811b007405c8111098e033c04687ad0eba02f404881d0817b123c0e8875d0b9e0d84075827e811b02e426380cf0bb6175411d80bd011a035c070c65908c1035e1b181cb075a321414a84e9187231f431080c1016a15040c6818b096e03540b4874b0a3102361b181cb075a321414a84e9017208ec63e8995060e079c06b808d10ca03bc41c408d8d920244385808d0591035e1b184e900e2265418381e7017204444e1809110ca01b42da8259096e082c43983c301c502f606785cf091e04440e980bd06c203a433d80d70002219441c833d01c1000603887c50dbe00040f3855d118601143bf80490f790006183827f061a0be400040d786c201c417a8db313862c1c06b40e9819e173c0e980e9017903be19e847e819f123c07781d1091e03bc0b380ce81df0d845e186890d0a07d427384dd0c9a19cc17540eb83ce03d205ec0bb054a03245ba8195017903a61b08995060e079c08880f480b7136c05d404b8046003c009805b0c32154400e848f03a21d743d6859b0bae0d845e184530d0a32ec02581f50cea19cc27387a902560a0c17d405b80b6007426380cf09d20982067c1d30126209403680bb023a0a940648b75092e0aac371842b0326054202dc36100b60072056c6810cf60f5a018cc6b00622be2011c00f0026008c11d87ab097e048c056869b125a045418940ad903e02b44278775012102b605687ab097e033c09140e180da16d44b68cbd015e00f64b7803c81b3038c42d40cf817202ec15280c916e610cc15381950b9902ee0498324815b207c25f81230fa61eac04985d70b360824192840304ea01f426d80c90866314c34a40a781062fa2035c187046d004e00980238992003a009c06b0cb2029c00780130f461d943f5806b0fca03ac0568187046e008a056c3470c92026e04988e30411012e4db8cbb009619d433984e706da03da011c093030e0dd42018b9e802701ac32c80a700d6123c0078013004601743d34023801e123c02e88210eda026c27481cb06c632146338c57075a31cc6a882b90dde06a4011409b8126061c181835708060a145ba405d8b460d840f88bc30baa176c47c830d194631f417c8995004e0f0436484e901f9004e247834700ba004c02787a68027004c02ec17709d20d8c0da8c8518ae06dc6398c67132a23e40ad836b0c5d004e049811d041202cc03e801302da059402e8719077e1dec3c583610135029e035800f0142058a052c84f0eea024440f40a1909e1dd40488b50812b02ec12240858aaa084c5bd8423026101ae0918067897e003a031c323172a067a030c59b0355016612683b8807f210c6438580806707c41b28bc4801f00cc00740398706092201bc05916ee02141214033845a077c1dc83e3075d003e01b8033007e003c0a5801507f200e41b180610172044407480b1014203643c7406188a60f0435740398016037c32c80ce806700fc01981d10eba1eb404880df0c360c92019c037001e00e40198461024a00dc1b0803f001e08ec02d80b901d205241d08061093a0c5c10c877101d5018607481110f5e0fcc03180ff00c20d3422082a70452043c5c440638b161554024806b01d5016e22989b714d232ea01cc659007d00ce01b803f001e00cc1b1805b01d202e4229806707821db401c405b806e00cc1b1803f001e016c410876d10ba02e41d08825026a06dc2aa804d060a20b459f8cc318ce053c10b8698806700fc00780330311016e01b803f001e0d8402d806701720e8403182ad060a03843ad804d021e105a031c063062a0114048806b89722192031c8730f1a018a033c453197627ec44e405b807e003c0a4805a805f17a40174061813e110c321403f806e048c0078067055a00fc03080b9022203a4058839480c300fc01b8123098a003c033806100d604842ec406b898a1d7405387a680c3048c262875d0f5a0ab43d4866300c202e4074818f0736095405985e9013e0da42c585550ae6085c0358363074e06fc33c406b847605741ca404b86c2012a030c4c50f521d743d6885d00d60e5201fc00f006e019c24e805f055a) (ReplayFast.packedGroup 6 0x2b4426d805f00f3067c0cc807d02d61d8a02fc00f0ce226dc1b280150c35016608381190f150146007865d0b36175c33885550be233e40668b96807b2094007867113ee36fc416402d8cb21dbc0288059007a1f9402f858b0c0201fc242802d00f2024c178821b112101fe27984f9035d01e63b287eb012e003a02fc059007a12143f2802d00a20fe400787650fd6123c04889a100fe1c0413f82f10baa176c17c87e7097a0f6c1c784cd06ea2e7a02cc03d0fd21dbc028803d0eca1fac62080910061014601e8c41007a00b43b287eb00bd00b601e87a300a200b43f44051807a1dbc2cc80510cb20d2c1d440518ede16640fd82ec807b1dbc007811100b21974028803d00f211ec2da806d081a22241f583cd07b60f7c04d87130792040c300841709e615fc0ba839d1266152a04dc5550b16253c0f389cd04b101e601e80510ede01e432c809f001e197404d83f30162110c05380ab06de32040d28d648163003c32e86710aaa162c02480b101561284439845881631184416836f07cd026e007809f0ce2026c05380ab06de070a055c8390ee2017a053c00f08c22084498409f86c6062204dc00f0cba15542c5804d0092129c2858a2b06de20e402f881c80f3014402c865900d31dd4427881f00bf02440c4403d80a21dbc088833d00be16d4036847f197a00f4444405f80a2017c24e876f07e614fc02f84b906510146007805900d2014403c865901331244005815880f32d443ba884f01220192028c00f00b2124402886590016028a028c76f00b201a403c83150b6a11ec088884f0eea216c02881ef0452207c2fb809101be026420e836901a5025e0e6871a80a3003c32e86710aaa162c0288405079a253c2b185cf0baa176c31f85e91aca15cc34781d70a260994062407980f21a6c05540798daa162c2aa849d0b6a11ec1fc800f09221974088809b0016208403c8097001e0d8c4d08c67198606dc2e785bd0c7e1c8c2f483a281371b542c585550b6a11ec007865d0222213c3ba881f0122037c04bc09906d20dd404b83eb0aea082c198841d027e04741e54099801e197433886930a16152a04bc4a7080a146c448406980b2003c00a849080b31dbc14e876f0b32044400786710cba01641b98a53016101663b78059073200543d340598ede1664034875d0f5a024406f80590c360a042b44069873e01a420d807b90721dc4048856c80d3003c32e85991aaa037c296805880571dbc25f812303f61fd4007814b00d220ac13c802b003e1dac27486c115a101a60078123068a07ec56e806904ed01ae52a82e9094d01a62b4807d04c60bcc09c406184461ad202dc8371782216a02bc2fd0879012e1a2804a807724d430681e900762b4a01cc6690e1228aa018c59901be1e3a017c10d02361eda013c3150211006e2648490802709bc37a80c909ae0662007c00f0992004c00d800f004e0d0413c8393097e19640ef867700d21daa013c4bf11e1007e00f87a30f6e046c13e401f83a62daa00dc01f0296028c00f801b196e003a00dc0130072003c00f80130036166c2eb84bf15f6009c0f88c65176607042e8803101e6139c09580470469009e0078013097e00bc19c87f5023a26ec035830302da2e7c0138750805f003c00f8013003600bc01881e70c32052c1a5824d023a082403e8291050e09ac2f0844b0882066c48082de8063175c57d859b15f203cc018401b8296015c11d834b098a02f40e283b902f222d408e89bb00d60c0c0b68bbb004e006a02bc05b0edd00be3b283390089009e08c8402803f004c0078061003e015c3d383931066009c0ef86770b4613a40e081f30bae2bec62b802f0e91009e03d84db09c6009c415807d012607e40cc83b3075e06c40af407b872620cc2d1839f0382079c0f981eb012d015e0f88cb5007302f4067401f80c208ec009801f0f4e1eb43ae834b0122071408e89bb041203540b6808f00fa107c53c807b0f6e186c0cf401f80c2168c00780130676007c27481b518ae077c33b8057007220cc2eb81c10e922bec0f9802f897e20ac0468c2b079a0fe4095849b0862119c0be861d09a600ba046c10302261dea01cc1df02f200e202bc1f11961007e03085a3001e004c1cf801f00ae20cc2eb8bb1011a079c0f9809709b6138c013882b0106024c0b88198812f175c57d88210eda315c0ed8cbb0e9220ac1e6836701260474386870f0d7e1b0c06883cf0ef6029c412408d8b46175c57d88211b6e17444df84e704f5015e02d8012804f136c271819f012620aa00fc0610b46003c0f8801f097e175c5e781c10b2617446d6856515f6139c32a86d30b7a0c2c3a6871d004e0f641708469057617fc30e401f80c2004c19d81f1073e1f3c2b6830b01ce019c00f817914f222d4201844f044e02ec0648bba803f018400785a300260cec0bb839f0ada019c0f887cf060e0c2c0228097003e36542b58db7004e136c271809f018e29da00fc06103e2168c185830700260e7c33e8b07011a0ee415b83af03f609044bd81a1112629e4107801f00ae0dec04f40978132077c12a83b907120ebc2d981b912820672033c1f10b46025a030c013001e0184274806701361e9c3d18365049a32ec3b7817903be0ed204dc013001e026c05a87e4813713a41b28cbb07261dba033c0610026019c3d387ad0eba0242033c345004a)) (q (ReplayFast.packedGroup 6 0xe2c018c017006200cc53c8053106500ce007865d006500c600786710052168c272801d002e00342eb89b715a236545d884df008200c460840418b4631942498bb28063003c37f8beb0d8500a6018800f002e00340148a79103d00a6007865d0082175c2cd800f15a213ac26f8671136e007400b800d14f200a2018c00f0062007400b800d0fd2074c1c54031801e197401880418ede00ce0fd859907720da46b28a2b0bd2142c2058481034500c60078017001a0bfc33889b7003a166c2eb8ad109be13ac014c3671b2a003c386870f0de61b0c2ab85d117f217b42e2802903b1007600b80310f1221bc019801d059620aa00ec00f0062005c00e80750b321cec45a80330b4621bc3c4865d15a213bc2708bb1008209e41a081c710861ab402b803903ce0c4c08080550ed5015e007803d00ae0da41bb83b314b22f7202bc00f145616fc56a81ad063a195402b40418062005c00e80750b3222d40078671136e1cec01985a317622b440c184e109de061443787890f6e0874020884306660df42224041801e197426585a3007207cc020812713c208fc0a9404f8d360792019c031002e21bc3c48033012220aa019c00f0062005c00e87f5049a21bc3c4865d001a01d419f8599116a1cec0288ad109de13843c3884311760ecc05983691aca28ac2df85f514b21b4c0d683188063007400b800f009e00c403084ed0066014c0fd859904e22b442e784c50f520e5423d86410c8a17a42c7832e80cb2a6c0074061809e13b4018801d001e2b442eb876f0b3235b4126833f0779013e00e80170062169c0198052806313b4007801d0cba00cc56885cf15ee20cc2cc85ab03460da41c084811aca17a4231402d868a093420783690ad204cc53e401d805a003c00b800d024600c4027881f14da0072027c7e9029622cc34d84c310a611fc019876e8063003c00b800d0eea213c01882cb103d00c600b8123006600c2020c00f104e1af42df8b9305861c22019c711001d00c62d1823b005a052c0078017001a1dd442781230cba014c33884ed01f2130c259885310b607fc41b8085004d00b600780170716048a00bc03101be0184018802d002e123c027865901be047417280a2802f00c400b80df023a026a018c02d002e003c2d180310cb202944d081b70baa2f9c6dd8c67008200cc0218047042a1db2020c3c1017e2082019c00f0dde20bc0df8c7680630d8c0504017802e019401840178cb200b4007803300d201040da8073106607ec2cc826d08f6005c1f6864080d3071c0184041806600b432c848f036a01cc419882503f6166407d8041002e091c13586010512079c1fd40418b32003c1f485aa80670104018802d038e175c0078d590066175c1fc86190b46123c00789470cb220843b6881d15a213bc270803903ce07cc02a808d0ef6126c06883cd1161015603780688073168c00786ad0bae19745e785d10aca1b4c095865500aa19843848d61007101be210871e80d309a4034828f00de0a22020c5d7001e356401881c700ee175c007802d0b46197432c88210eda209440e89a115a205fc27784e1030a1ab45d8803d00f6010424d83cd179e16745fc81f30caa194c3778827025a0372020c0310cb2186404682690e3e19dc1ad819109ae0cd4020854a80f715340fb850b0bda1b4c01c4077806600b2037c08f011101a60c8871e80b3168c00785f1165208f46714031806209ca01ec2c3011500c601685a3091e07c401e805901be01a401883f90f3209fc42f809f0232041c2d94069805a016406f803d018e01a403787bf0b320bb2037c0df018e0df41dc85990996224a034c02d00b200f41cf807b13fe039c154405983e20d9405f81b7061a0c1c6338cc3078203c417b875d00ed00f601685a3001e19c40f885d702c22bfa016c00f005a00f402c87e90bae268432c848480b300f4620803d00b21d94016814100cb037c030c09300bf047404f4059807a310401e8765005a050406f8059023a26ec04f816d02321d4202cc03d0f4600b43b2839f00a2016424787e700be0da40a184bb0fed016601e80150f4500f6016803d00b2018403285d7001e19c432c881f10421db42308ad110ba30ec26d80930bee027a032c00f00c2175c6d8806d00ca0cf41a9837f197a032c3c08201070d0196030800f0bae36c43ba814100c901861a28ad300da055c025800f00d202340308dd30d6901a6007867100dd016602c8069001e196404c881e80d300b42eb800f00b200f417f8db1109e1dd4048805101be01fc032405984e61e1c01685d7001e0e7c01e848f13422b441b284db008a01441fb85f7013e186c03485e900b2003c2eb859b01020cb402f409f833e126c0cc808302da0f22034c10702320f2c054405f85ea175c2cd800f0cba36544d0836515a20c7451585bf190e049c09484cf0a2e13c43a28ae90d2d00f6016805f014e1964034800f103e04bc410881d007a027c49840698bae003c17f8db100d1029e016805f031219642eb800f13420d94207803d0ad217dc046863880bf003c02f8015034d028e0cc819f02da020c129405f8cb200b400785d70ce226dc56884db01460d9402f877500a217dc04dc301012f067c0cc808305cd01fe114800f0c320a2c2cd865d0bae07dc2f4857904061534252850b1b0a083202fc00f0ce200b44db83650bae) (q (ReplayFast.packedGroup 6 0x24005805d06c2176c2ea85d7001e0c3c1b4809d148202cc3378018802700142e7800d0006175c17f866d002a001c0b18155001e0a6418a80170026124425c85ca802b000c0038163001e0a6438185e9095e000c0038163001e19740a2885b0bee35941b48797175e04fc01a8780801b000c0028007001e19740048123002a15542c580130922196425b882d027a278c00683eb06d228442ba40158006003c00280070012048c00984910cb200544168777185500360078671000e25f4188882d0a162972002c005001a162c2aa800f0006001c0048123002612445688c4f015d0016006858b0aaa000c003800f0cba002409185d50bb600140aa8049037635dc0078211000e0dbc5bd8d4716f2047c2f340058006175c006858b001e001c14c876f000a011400e8a4106c2058c26380178bb617542e7800f0cba001c429813b0bd211ac2f38d10800b003c00180130922175c3b785cf000e0a6432e8005002e074c088881d06de35942f4863d0b6a30aa00bc00300120b52006c00f0006001c0048123001a055400b8ad11b62196440e836f0a6a0c4200bc007000600340aa80090246005c02e8d770bb617542eb800f0cba001c2d1836f179235942868bfb0e5216f41bc820f05360bf401081dc802f000c2ed85d50bae0034007865d000e055433880090246052c0058659103a0dbc0e7817b0a1a2fea006c003000e003c0048123001a004c24880170046007c25b885b0be60a8a011cdb10fd1007e6d8800e802f003c0018671000e19740048123000a074c40f881d06de12dc41685f305ae2b4426e84e7015e306c1e685371aca065c14b83aa801b000c00780070012048c2e785d70ede004c2488093001a005c022801d14820d840b185f70812025a00bc5d70ede173c2d0855f1b6a003c00382990e0617a40a280231b6620f40718844801b000c007800705321974002870303a617a440f89611039001600480031882048a001c009001a21bc1e086591042000c002860b0fd5001600b801e80070034004886f003e1964410841908260f0400280030ef20c6c3f585a303e2159a00fc00f0ce2003441c800f0cba002443783c7078a195c17a865910410036009800c803b001c27384dd001e19c400485d5015a1a040a685bc8033001c27384dd001e19c432e85d70baa02b422687ef000e003c285850f0dea1fda00bc33906fa01c2009c4c9000d00360068009002600a43db4013838e0036009839f002e00343ae80190f4601443df861b003a0934153826b051a01f421a4019801a004c00b802f03a1003600980170012001c006801f003212dc0168093000e003c3f2882d00960134035825e80330e7c0038019001d00b60078671012619942aa839f05ea195c02280510ede01e40fd8007001e12dc04984030012136c0648ad118ae173c2ed802d081e0da418e850d01b61232016c02d173d003600980170026001c017800d096e2dec1f586590126001c007882d00d6017a017c39f03e22ca403385d70ad900b6135871f05121b2c0418206802f0024003800f0f6e210c01686eb00ce22d441581fb005e0d0413b82630ad1004e0098017038e00a630d837d01b1005e0098009038e1eda009c009002e1edc30d8007096e1ee400487b700262cba00ec01d080600a40cc4013800e004c0074017802e00c200cc56d00321f9a018c007096e00b401887f700962352018c0930806001c007801304be136c064806b082e0194300876e805b0024003800f0fea00ac00cc2510c320a7a00bc0090b46005c02180470f12085406b40178012005c3db81d10f5200243db85a304760bfc00c861b06961efc0fd8601003a0b62014c2851579007615280c91579005e00a839f0012001c0078017108615b442280930bae004c56884db04bd005e003800f002e024c00e84c70cb22094009882c803b005c0498403000e003c2d182ff0032131c05b8013117a180402f80c914ad006617a800f0ce2175c0b94017800e003c0048019105616040178017053d0066003800f0ce200240f888e901ce005c45a873b037a2bec2638038802f002400381fb0c02098c2b48017033e06640278087050a006200bc00704c6099c1ab4015896e001a008c7e5105a00ec412400d903a0d040b74009897e001e00485a3003a005c014812310de003c00381c7108600cc45a873b15a2136c00681f111d2174434b80e709e2013c266871e800f00242d1801d002e00a4091886f0f12003c32e87b7006622d439d8ad100b22ec426d800d03e2331463285d115fe1a5c2788655099e004451580070d7a1ae437d803d0e1200da006c1b31055002600b80290fea0074091800f001a00240e9829d105622d42eb8ad109b603b4549802c801b00a400b87f50f6e00fc09187870062003c00e8789001a2b4426d8041116a01442fb804f002a1f7410e404f833e0664041816d0ed5010612685990346120403e890100c500fe00b802902461e1c00e839904fa041408b804f0ed500c60078029002e048c39d8599063e106c1b4803f044a22ba014c00f003a014c0188029002e003402b8ad109b6010440f810d03320154142871e80af29e400b80310bae08c4007865d005219c4029814b001a1dd442785a30476007440f810d098612cc429885b00b6015c2aa89530109015e013800e80ab0b6c04b4053801e) (ReplayFast.packedGroup 4 0x100060024437800f000e196400288208003001c00789250001000e0058003001a002400587890006000400384e906ca0b2c65d802a801b0024091882b04f20d042c0800f000e12dc4578001053e13a40fd8ad10b9e1aec3b5810111a204dc072856901860cd2005c00d0cb2002c40f400d801a071c001400d80162d440018007001e00042748065098e12dc32c8825105a1db440e8833002208ec2d18ad10baa176c0068b7b0b1e084c2f383ef0bf2351c39283770d8a07242a080c101290046000800709d2019432c883303f6209401280110fca01b42da870707750036007865d004d000e001800b800e003c002cadd0001000e00382730bdd00060048007001e000c00083c5078e213c009814b000a208402e82b50fd60bd42448838800b002400183508003003c000800d1b62000400780030ce2001418a800702aa058c00a8b2903ce002c2e5833d0a1e12e45cb885308fe218200ac003000e058c0aa800f0ce2001418a82290026172c24e850f0d9a17a42bc40138006002e003801b001d00060018005001e0034009800b092200042c580148003001c004800b00ba003c001849106c219c4520801d098e00043b24015800e0024005805d06c2003c187801506d223343b24015800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h22 h28 h44 h50 h58 h60 h62 h64 h80 h93 h94 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3999 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,Z902,Z1847,Z2833⟩,⟨⟨Z289,Z4096,Z289,Z289⟩,Z1114,Z2057,(R u62 Z3178 62)⟩,⟨Z469,Z1294,(R Z2376 u126 126),Z3524⟩,⟨Z665,(R u93 Z1582 93),(R Z2643 u113 113),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u101 Z1891 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),Z2183,(R (R Z3259 u123 123) u125 125)⟩,⟨Z490,(R (R Z1366 u28 28) u155 155),Z2414,Z3644⟩,⟨Z705,Z1608,(R u60 (R u50 Z2661 50) 60),Z3939⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1934 101),Z2909⟩,⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,(R u44 Z2236 44),Z3322⟩,⟨Z538,Z1432,(R (R Z2459 u64 64) u176 176),Z3746⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3959⟩⟩,⟨⟨⟨Z181,Z4075,Z181,Z181⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z418 65),Z1223,(R u62 Z2339 62),Z3420⟩,⟨(R Z596 u108 108),(R u62 Z1513 62),(R u50 Z2560 50),Z3897⟩,⟨(R u65 Z843 65),Z1756,(R (R Z2800 u114 114) u126 126),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z915 u114 114),Z1867,Z2841⟩,⟨⟨(R Z295 u69 69),Z4104,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1124 u94 94),Z2061,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z476,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2381 u126 126),Z3550⟩,⟨(R Z675 u142 142),Z1586,(R u50 Z2648 50),Z3921⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u101 Z1898 101),Z2888⟩,⟨⟨(R u71 Z328 71),Z4125,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R (R Z2218 u105 105) u108 108),Z3298⟩,⟨Z499,(R Z1388 u89 89),Z2424,Z3663⟩,⟨(R u7 Z719 7),(R (R Z1630 u64 64) u160 160),(R u60 Z2665 60),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R u101 Z1938 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z366 71),Z4161,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u22 22),(R u60 (R u44 Z2242 44) 60),Z3328⟩,⟨Z545,(R Z1443 u124 124),(R Z2482 u108 108),Z3756⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3963⟩⟩,⟨⟨⟨Z185,Z4082,Z185,Z185⟩,(R u93 Z1054 93),Z2028,(R u57 Z3012 57)⟩,⟨Z443,Z1227,(R u62 Z2345 62),Z3449⟩,⟨(R (R Z625 u5 5) u29 29),Z1553,(R (R (R u50 Z2566 50) u58 58) u178 178),(R Z3901 u22 22)⟩,⟨Z866,(R Z1763 u114 114),Z2806,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u37 Z1873 37),Z2855⟩,⟨⟨(R u7 Z305 7),Z4109,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1128 u94 94),(R u44 Z2128 44),(R (R Z3233 u64 64) u191 191)⟩,⟨Z480,(R u122 Z1329 122),Z2392,Z3603⟩,⟨Z685,(R u93 Z1591 93),(R u60 Z2652 60),Z3925⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,Z961,Z1905,Z2895⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R u44 Z2224 44),(R (R Z3311 u124 124) u126 126)⟩,⟨Z515,(R (R Z1393 u89 89) u123 123),Z2434,Z3670⟩,⟨(R u71 Z742 71),Z1650,Z2680,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,Z1957,(R u57 Z2925 57)⟩,⟨Z387,Z1212,(R u37 Z2281 37),Z3382⟩,⟨(R u44 Z559 44),(R u93 Z1487 93),(R (R Z2486 u80 80) u108 108),Z3823⟩,⟨Z778,(R u50 Z1726 50),(R u50 Z2754 50),Z3968⟩⟩,⟨⟨⟨Z189,Z4086,Z189,Z189⟩,(R u93 Z1067 93),Z2048,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z452,Z1233,Z2351,Z3488⟩,⟨(R u93 Z635 93),Z1562,(R Z2615 u179 179),Z3905⟩,⟨(R u50 Z879 50),Z1799,Z2811,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4013 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z938,(R u37 Z1882 37),Z2859⟩,⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1143 7),Z2161,Z3245⟩,⟨Z484,(R (R Z1362 u28 28) u155 155),Z2408,Z3613⟩,⟨(R (R Z701 u80 80) u94 94),Z1597,Z2657,Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u37 Z1911 37),Z2903⟩,⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,(R u60 (R u44 Z2231 44) 60),Z3317⟩,⟨Z525,Z1425,(R u44 Z2442 44),Z3692⟩,⟨(R u71 Z749 71),(R (R Z1656 u80 80) u94 94),(R (R Z2697 u114 114) u124 124),Z3952⟩⟩,⟨⟨⟨Z161,Z4070,Z161,Z161⟩,Z1019,(R u37 (R u7 Z1973 7) 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u1 Z396 1),Z1219,(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨Z586,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 (R u50 Z2497 50) 57),Z3866⟩,⟨(R u1 Z817 1),Z1734,(R u62 Z2767 62),Z3972⟩⟩,⟨⟨⟨Z284,Z4090,Z284,Z284⟩,Z1106,Z2053,(R u57 Z3117 57)⟩,⟨Z458,(R u57 Z1245 57),Z2366,Z3501⟩,⟨(R u93 Z644 93),(R Z1574 u29 29),Z2626,Z3911⟩,⟨Z891,Z1818,Z2824,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4000 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,Z904,Z1856,Z2834⟩,⟨⟨Z290,Z4101,Z290,Z290⟩,Z1115,Z2058,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z470,Z1296,(R Z2378 u126 126),Z3545⟩,⟨Z668,(R u93 Z1583 93),(R (R Z2644 u113 113) u123 123),Z3918⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,Z947,(R u101 Z1892 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),Z2188,(R (R Z3260 u123 123) u125 125)⟩,⟨Z491,Z1372,Z2415,Z3645⟩,⟨(R u7 Z710 7),Z1614,(R u60 (R u50 Z2662 50) 60),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4041,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1935 101),Z2910⟩,⟨⟨(R u71 Z361 71),Z4149,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1201,(R u60 (R u44 Z2237 44) 60),Z3324⟩,⟨Z540,Z1434,Z2463,Z3752⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R u37 Z2714 37),Z3960⟩⟩,⟨⟨⟨Z182,Z4078,Z182,Z182⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z424 65),Z1224,(R u62 Z2341 62),Z3424⟩,⟨(R (R Z597 u80 80) u108 108),(R u62 Z1516 62),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3898⟩,⟨(R u65 Z849 65),(R Z1759 u114 114),(R (R Z2801 u114 114) u126 126),(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4005 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R Z1868 u108 108),Z2843⟩,⟨⟨(R Z296 u69 69),Z4105,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1125,(R u57 Z2074 57),Z3211⟩,⟨Z477,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3551⟩,⟨(R Z676 u142 142),Z1588,(R u60 (R u50 Z2649 50) 60),Z3922⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,Z954,(R u101 Z1899 101),Z2889⟩,⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3299⟩,⟨Z503,(R (R Z1389 u89 89) u123 123),Z2427,Z3665⟩,⟨(R u7 Z722 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2666,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z367 71),Z4164,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1206 u22 22),(R u60 (R u44 Z2243 44) 60),Z3353⟩,⟨Z546,(R Z1444 u124 124),(R (R Z2483 u80 80) u108 108),Z3757⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101),Z3965⟩⟩,⟨⟨⟨Z186,Z4083,Z186,Z186⟩,(R u93 Z1058 93),Z2030,(R u57 Z3013 57)⟩,⟨Z446,Z1228,(R u62 Z2346 62),Z3469⟩,⟨(R u93 Z628 93),Z1558,(R (R (R u50 Z2567 50) u58 58) u178 178),(R Z3902 u22 22)⟩,⟨(R u50 Z868 50),Z1765,Z2807,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4009 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u37 Z1874 37),Z2856⟩,⟨⟨(R u7 Z306 7),Z4110,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2135,(R (R Z3234 u64 64) u191 191)⟩,⟨Z481,(R (R Z1335 u89 89) u94 94),Z2394,Z3604⟩,⟨Z687,(R u93 Z1592 93),Z2654,Z3926⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,Z964,(R u37 Z1906 37),Z2896⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,(R u71 Z1175 71),(R u60 (R u44 Z2226 44) 60),(R (R Z3312 u124 124) u126 126)⟩,⟨Z520,Z1421,Z2435,Z3689⟩,⟨(R u71 Z745 71),(R (R Z1653 u80 80) u94 94),Z2683,Z3949⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,Z1005,Z1958,(R u57 Z2926 57)⟩,⟨(R u1 Z389 1),Z1213,(R u101 Z2304 101),Z3384⟩,⟨(R (R Z567 u28 28) u140 140),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R Z2487 u80 80) u108 108),Z3824⟩,⟨Z780,(R u50 Z1728 50),(R u62 Z2755 62),Z3969⟩⟩,⟨⟨⟨Z190,Z4087,Z190,Z190⟩,(R Z1072 u69 69),Z2049,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z454,Z1234,Z2356,Z3491⟩,⟨(R u93 Z637 93),Z1563,(R Z2616 u179 179),Z3906⟩,⟨(R u50 Z880 50),Z1813,Z2813,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4016 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z940,(R u37 (R Z1888 u5 5) 37),Z2863⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),(R (R Z2165 u105 105) u108 108),Z3247⟩,⟨Z485,(R (R Z1363 u28 28) u155 155),Z2409,Z3632⟩,⟨(R (R Z702 u80 80) u94 94),Z1598,(R u60 (R u50 Z2658 50) 60),Z3932⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R u37 Z1913 37),Z2906⟩,⟨⟨(R u7 Z341 7),Z4142,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1189,(R u60 (R u44 Z2233 44) 60),Z3318⟩,⟨Z526,Z1426,Z2444,Z3701⟩,⟨(R u71 Z751 71),(R Z1657 u80 80),(R (R Z2699 u114 114) u124 124),Z3953⟩⟩,⟨⟨⟨Z163,Z4071,Z163,Z163⟩,Z1020,(R u37 (R u7 Z1974 7) 37),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126)⟩,⟨(R u1 Z402 1),Z1220,Z2329,Z3390⟩,⟨(R Z593 u80 80),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u50 Z2547 50),Z3868⟩,⟨(R u1 Z828 1),Z1749,(R u62 (R u50 Z2770 50) 62),Z3973⟩⟩,⟨⟨⟨Z285,Z4093,Z285,Z285⟩,Z1108,Z2054,(R u62 Z3166 62)⟩,⟨Z459,(R u57 Z1250 57),Z2368,Z3505⟩,⟨(R Z647 u69 69),(R Z1577 u29 29),Z2639,Z3912⟩,⟨Z892,Z1822,Z2829,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4002 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,Z907,(R Z1865 u108 108),Z2837⟩,⟨⟨Z292,Z4102,Z292,Z292⟩,Z1121,Z2059,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z472,Z1305,(R Z2379 u126 126),Z3547⟩,⟨Z671,Z1584,(R (R Z2646 u113 113) u123 123),Z3919⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,(R u101 Z1895 101),Z2886⟩,⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),Z2214,(R Z3262 u123 123)⟩,⟨Z493,Z1373,Z2418,Z3651⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u50 Z2663 50),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1936 101),Z2911⟩,⟨⟨(R u71 Z363 71),Z4152,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1202,(R u60 (R u44 Z2239 44) 60),Z3325⟩,⟨Z541,Z1437,Z2464,Z3753⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R Z2722 u181 181),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z183,Z4079,Z183,Z183⟩,Z1050,Z2011,(R u57 Z3010 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1225,Z2342,Z3427⟩,⟨(R (R Z598 u80 80) u108 108),(R u62 Z1519 62),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3899⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1761 u114 114),(R (R Z2804 u114 114) u126 126),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,(R Z1869 u108 108),Z2850⟩,⟨⟨(R u7 Z303 7),Z4106,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1126 u94 94),Z2086,Z3225⟩,⟨Z478,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3601⟩,⟨(R Z678 u142 142),Z1589,(R u50 Z2650 50),Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,(R u101 Z1901 101),Z2890⟩,⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3300⟩,⟨Z505,(R (R Z1390 u89 89) u123 123),Z2430,Z3666⟩,⟨(R u7 Z723 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2667 60),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨(R u71 Z370 71),Z1209,Z2276,Z3357⟩,⟨Z551,(R Z1445 u124 124),(R (R Z2484 u80 80) u108 108),Z3820⟩,⟨Z775,Z1712,(R (R Z2748 u113 113) u125 125),Z3966⟩⟩,⟨⟨⟨Z187,Z4084,Z187,Z187⟩,(R u93 Z1060 93),Z2031,(R u57 Z3014 57)⟩,⟨Z447,Z1230,(R u62 Z2348 62),Z3470⟩,⟨(R u93 Z631 93),Z1559,Z2594,Z3903⟩,⟨(R u50 Z873 50),Z1773,Z2808,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4010 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1879 37),Z2857⟩,⟨⟨(R u7 Z312 7),Z4113,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1137 7),(R (R Z2142 u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z482,Z1341,Z2401,Z3610⟩,⟨Z696,(R u93 Z1594 93),(R u60 Z2655 60),Z3929⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,Z966,(R u37 Z1907 37),Z2897⟩,⟨⟨(R u7 Z337 7),Z4136,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1177,(R u44 Z2227 44),(R (R Z3313 u124 124) u126 126)⟩,⟨Z522,Z1422,(R u44 Z2436 44),Z3690⟩,⟨(R u71 Z746 71),(R Z1654 u94 94),Z2692,Z3950⟩⟩,⟨⟨⟨Z153,Z4068,Z153,Z153⟩,Z1017,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨(R u1 Z392 1),Z1215,(R u101 Z2311 101),Z3385⟩,⟨Z575,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u57 (R u50 Z2490 50) 57),Z3825⟩,⟨Z811,(R u50 Z1729 50),(R u62 (R u50 Z2758 50) 62),Z3970⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,Z1103,Z2051,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z456,(R u57 Z1239 57),Z2359,Z3495⟩,⟨Z638,Z1571,(R Z2618 u179 179),Z3909⟩,⟨(R u50 Z884 50),Z1814,Z2815,Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,Z943,(R u101 Z1889 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4117,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),Z2170,Z3257⟩,⟨Z486,(R (R Z1364 u28 28) u155 155),Z2411,Z3635⟩,⟨(R Z703 u94 94),Z1604,(R u50 Z2659 50),Z3937⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R u101 Z1932 101),Z2907⟩,⟨⟨(R u7 Z342 7),Z4143,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1191,(R u44 Z2234 44),Z3319⟩,⟨Z529,Z1428,(R u44 Z2448 44),Z3703⟩,⟨(R Z754 u80 80),(R (R Z1658 u80 80) u94 94),Z2700,Z3955⟩⟩,⟨⟨⟨Z178,Z4072,Z178,Z178⟩,Z1021,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z410 u137 137),Z1221,(R u62 Z2332 62),Z3412⟩,⟨(R (R Z594 u80 80) u108 108),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R u50 Z2548 50),Z3895⟩,⟨(R Z833 u145 145),Z1751,Z2783,Z3975⟩⟩,⟨⟨⟨Z287,Z4094,Z287,Z287⟩,Z1109,Z2055,(R u62 Z3167 62)⟩,⟨Z462,(R u57 Z1251 57),Z2370,Z3506⟩,⟨Z652,(R u93 Z1580 93),(R (R Z2641 u113 113) u123 123),Z3913⟩,⟨Z895,Z1831,Z2830,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4003 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z914 u114 114),(R Z1866 u108 108),Z2839⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,(R Z1123 u94 94),Z2060,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z473,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2380 u126 126),Z3548⟩,⟨(R Z673 u142 142),Z1585,Z2647,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,(R u101 Z1896 101),Z2887⟩,⟨⟨(R u71 Z327 71),Z4124,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z496,Z1384,Z2420,Z3661⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2664 60),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4043,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z364 71),Z4158,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1203 u22 22),(R u60 (R u44 Z2240 44) 60),Z3327⟩,⟨Z544,(R Z1442 u124 124),Z2469,Z3754⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3962⟩⟩,⟨⟨⟨Z184,Z4080,Z184,Z184⟩,(R u93 Z1051 93),Z2025,(R u57 Z3011 57)⟩,⟨Z440,Z1226,(R u62 Z2343 62),Z3430⟩,⟨Z599,(R (R Z1521 u22 22) u29 29),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3900⟩,⟨Z864,(R Z1762 u114 114),(R (R Z2805 u114 114) u126 126),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4007 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R Z1870 u108 108),Z2853⟩,⟨⟨(R u7 Z304 7),Z4107,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1127 u94 94),Z2117,(R (R Z3232 u64 64) u191 191)⟩,⟨Z479,Z1328,Z2388,Z3602⟩,⟨Z683,(R u93 Z1590 93),(R u50 Z2651 50),Z3924⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,Z958,(R u101 (R Z1904 u69 69) 101),Z2894⟩,⟨⟨(R u71 Z332 71),Z4132,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),Z3310⟩,⟨Z512,(R (R Z1391 u89 89) u123 123),Z2432,Z3668⟩,⟨(R u7 Z725 7),Z1641,Z2679,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨(R Z386 u80 80),Z1210,(R u37 Z2278 37),Z3380⟩,⟨(R u44 Z553 44),(R Z1446 u124 124),(R Z2485 u80 80),Z3821⟩,⟨Z777,(R u50 Z1724 50),Z2753,Z3967⟩⟩,⟨⟨⟨Z188,Z4085,Z188,Z188⟩,(R u93 Z1064 93),Z2033,(R u57 Z3015 57)⟩,⟨Z450,Z1231,(R u62 Z2349 62),Z3472⟩,⟨Z632,Z1560,Z2607,Z3904⟩,⟨Z878,Z1787,Z2810,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u37 Z1880 37),Z2858⟩,⟨⟨(R u7 Z314 7),Z4114,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),(R u122 Z2160 122),(R (R Z3236 u64 64) u191 191)⟩,⟨Z483,Z1355,Z2404,Z3611⟩,⟨(R (R Z699 u80 80) u94 94),(R u93 Z1595 93),(R u60 Z2656 60),Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,(R u37 Z1910 37),Z2898⟩,⟨⟨(R u7 Z339 7),Z4139,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R u60 (R u44 Z2229 44) 60),(R (R Z3316 u124 124) u126 126)⟩,⟨Z523,Z1423,Z2439,Z3691⟩,⟨(R u71 Z748 71),(R (R Z1655 u80 80) u94 94),(R (R Z2694 u114 114) u124 124),Z3951⟩⟩,⟨⟨⟨Z160,Z4069,Z160,Z160⟩,Z1018,(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z395 1),Z1217,(R u101 Z2317 101),Z3386⟩,⟨Z580,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u57 (R u50 Z2493 50) 57),Z3854⟩,⟨(R u1 Z814 1),(R u50 Z1732 50),(R u62 (R u50 Z2764 50) 62),Z3971⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4089,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1105,Z2052,(R u57 Z3116 57)⟩,⟨Z457,(R u57 Z1244 57),Z2362,Z3500⟩,⟨(R u93 Z641 93),Z1572,(R Z2619 u179 179),Z3910⟩,⟨(R Z885 u22 22),Z1817,Z2817,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u101 Z1890 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z319 71),Z4118,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R u44 Z2177 44),(R (R Z3258 u123 123) u125 125)⟩,⟨Z487,(R (R Z1365 u28 28) u155 155),Z2412,Z3641⟩,⟨(R (R Z704 u80 80) u94 94),Z1606,(R u50 Z2660 50),Z3938⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,Z973,(R u101 Z1933 101),Z2908⟩,⟨⟨(R u7 Z343 7),Z4146,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,(R u60 (R u44 Z2235 44) 60),Z3321⟩,⟨Z535,Z1431,Z2450,Z3706⟩,⟨Z761,Z1659,(R u37 Z2703 37),Z3956⟩⟩,⟨⟨⟨Z179,Z4074,Z179,Z179⟩,Z1022,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z415 65),Z1222,(R u62 Z2335 62),Z3415⟩,⟨(R (R Z595 u80 80) u108 108),Z1512,(R u50 Z2554 50),Z3896⟩,⟨(R u65 Z840 65),Z1753,Z2795,Z3976⟩⟩,⟨⟨⟨Z288,Z4095,Z288,Z288⟩,Z1112,Z2056,(R u62 Z3168 62)⟩,⟨Z467,Z1288,Z2373,Z3522⟩,⟨Z662,(R u93 Z1581 93),(R (R Z2642 u113 113) u123 123),Z3915⟩,⟨Z901,Z1845,Z2832,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
