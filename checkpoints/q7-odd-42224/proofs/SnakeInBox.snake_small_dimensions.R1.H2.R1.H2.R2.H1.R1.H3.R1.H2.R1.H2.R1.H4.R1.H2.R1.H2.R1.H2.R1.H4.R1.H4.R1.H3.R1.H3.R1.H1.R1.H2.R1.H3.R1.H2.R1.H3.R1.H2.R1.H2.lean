import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2468966 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107233392) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 1679437) (lf 13429788193594314408012)) (node (node (lf 1695889) (lf 12482895930) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 52232641470535) (lf 974947)) (node (node (lf 13745439023113) (lf 126459138850916) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 123710025195679) (lf 16980484317)) (node (lf 4362346513) (lf 1581121) (lf 1071984270166999238) (lf 3178789))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 15906611405) (lf 130307497500845)) (node (node (lf 14026940557) (lf 126456722931776) (lf 14026940557) (lf 14026940557)) (lf 132503030849709) (lf 14430052505) (lf 1859795)) (node (lf 12416393353) (lf 549473243359494170) (lf 17248821471) (lf 1153061708313116862)) (node (lf 2885984291) (lf 1859779) (lf 7584161893) (lf 3227973))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497287824) (lf 14967070875) (lf 7986667575)) (node (lf 1302559) (lf 69823350956091) (lf 15772442787) (lf 1157563658807279808)) (node (lf 95119098552483) (lf 1468220762757857351) (lf 132506789388457) (lf 3244383))) (node (node (node (lf 92919001325701) (lf 102266795671606) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 6107619411) (lf 508967238281003088)) (node (node (lf 47832447000599) (lf 16107823216) (lf 47832447000599) (lf 47832447000599)) (lf 409636) (lf 16980386013) (lf 17114816731)) (node (lf 12819095707) (lf 106115691405495) (lf 130307497435301) (lf 3195149)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 15906726059) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 11543969816) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 5436448781) (lf 132507057873069)) (node (node (lf 1695919) (lf 125356808634426) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 531476438915366934) (lf 1007667)) (node (node (lf 17593863946248) (lf 131956831289446) (lf 17593863946248) (lf 17593863946248)) (lf 828762948696850582) (lf 140202699612319) (lf 69826438225983)) (node (lf 53328528744465) (lf 35738289045536) (lf 1071983720075411622) (lf 3227943))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 663631) (lf 1957999)) (node (node (lf 14027202705) (lf 13423370312) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 15101141145) (lf 16980549861)) (node (lf 102815008776339) (lf 9224227823600260169882) (lf 1859683) (lf 141304359002305)) (node (lf 15235063971) (lf 1459208065542299652) (lf 7047258153) (lf 3260743))) (node (node (node (lf 1122313) (lf 12886310976) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 140203907735727)) (node (node (lf 1677893637) (lf 131954818023496) (lf 1677893637) (lf 1677893637)) (lf 417827) (lf 1810525) (lf 8389615707)) (node (lf 6375612447) (lf 69823350956079) (lf 59930162520133) (lf 3227907)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 1080992019110232232) (lf 3228003))) (node (node (node (lf 110512261243017) (lf 12214460470) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 1761491) (lf 132507192107241)) (node (node (lf 10256777031044749778962) (lf 17047347326) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 294932) (lf 1826911) (lf 9372081034554964132026)) (node (lf 14966841503) (lf 140200686117047) (lf 9003056068993060733092) (lf 3244303)) (node (lf 10847144907794660253730) (lf 876635) (lf 15772442795) (lf 1409159)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 468396903785332744) (lf 7315496973) (lf 139104396091621)) (node (node (lf 2214731785) (lf 139650460008506) (lf 2214731785) (lf 2214731785)) (lf 62126769446953) (lf 14967038103) (lf 549504032302579762)) (node (node (lf 10268893333) (lf 139654083887216) (lf 10268893333) (lf 10268893333)) (lf 106115288719513) (lf 1843297) (lf 572024230268092478)) (node (lf 123705863954585) (lf 17248559295) (lf 57731273498697) (lf 3178801))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 1712335) (lf 69826572574823)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 6241869907) (lf 974951)) (node (lf 2214813717) (lf 16980123821) (lf 7181492323) (lf 141304224686305)) (node (lf 8338730055520019054755) (lf 15369576645) (lf 7047028777) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 1695916) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 10268876947) (lf 14362992726) (lf 10268876947) (lf 10268876947)) (lf 3691405331) (lf 68725987057741) (lf 8523833403)) (node (lf 4228112407) (lf 69823216705591) (lf 486445941139456068) (lf 3293443)) (node (lf 1026915284316102818) (lf 44535120453701) (lf 8255283307) (lf 3244397))) (node (node (node (lf 112159850864772) (lf 125356540198966) (lf 112159850864772) (lf 112159850864772)) (lf 7449600047) (lf 14698569875) (lf 141303419314385)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 279253416822489110) (lf 53332690001951) (lf 8389607516)) (node (lf 4362346527) (lf 105015911309471) (lf 61029808365639) (lf 3162391)) (node (lf 127004935774371) (lf 1794253) (lf 62129722712165) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 117657945423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 14027432077) (lf 139104396091565)) (node (node (lf 5436088337) (lf 13893107776) (lf 5436088337) (lf 5436088337)) (lf 11216124826914795094032) (lf 1843415) (lf 2007219)) (node (lf 12416393367) (lf 105565532782744) (lf 53332622835744) (lf 140203773386943)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 62129454243881) (lf 3244351))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 1712209) (lf 69826438291503)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 14967087323) (lf 8523800663)) (node (lf 17593931038732) (lf 1564735) (lf 15772459235) (lf 1157564759124345056)) (node (lf 2751766533) (lf 15369543813) (lf 132506789404873) (lf 3178833))) (node (node (node (lf 9740061028098951421956) (lf 15436447846) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 15906218125) (lf 132506252353681) (lf 1974385)) (node (node (lf 30238247673875) (lf 15302516836) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 15101305051) (lf 16980599019)) (node (lf 10805829783) (lf 69823216672799) (lf 130307497681093) (lf 3211529)) (node (lf 30239321546787) (lf 468414498119122952) (lf 7449960491) (lf 3285391))) (node (node (node (lf 1216014783430770704) (lf 139650191573046) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040468655) (lf 2007261) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 531458844581478422) (lf 105784551419033653416149022) (lf 16980599021)) (node (lf 53330676293663) (lf 140200551833775) (lf 4353900032388126785574) (lf 3326231)) (node (lf 127005875298467) (lf 1794243) (lf 62129722662989) (lf 14362402902))))) (node (node (node (node (node (lf 286725) (lf 16912539772) (lf 286725) (lf 286725)) (lf 1384489) (lf 5436448837) (lf 13429788191944845590604)) (node (node (lf 1302663) (lf 13893058618) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 47834326425623) (lf 974899)) (node (node (lf 144128933447761928) (lf 131956697071716) (lf 144128933447761928) (lf 144128933447761928)) (lf 7010591510958326464662) (lf 140202833862871) (lf 9445872513900345131228)) (node (lf 6509830161) (lf 35738356162593) (lf 1071984270166999206) (lf 3195173))) (node (node (node (lf 1409392645) (lf 138548666662936) (lf 1409392645) (lf 1409392645)) (lf 128105521160357) (lf 15906480269) (lf 139104127393965)) (node (node (lf 11879456905) (lf 131954281152576) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 1843401) (lf 1859763)) (node (lf 6789122479188201341064) (lf 549473243359428634) (lf 123710025113761) (lf 1148555359906676926)) (node (lf 3422855203) (lf 1613893) (lf 62129454227529) (lf 3342661))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 53331750363153) (lf 140203907735787)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 14698569883) (lf 2056315)) (node (lf 2214846491) (lf 35738356211759) (lf 8634112179769926238370) (lf 3162371)) (node (lf 125905424130211) (lf 1468229558850879559) (lf 128108474212521) (lf 3277151))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 5839151123) (lf 508967238281003056)) (node (node (lf 47832446984211) (lf 16912449615) (lf 47832446984211) (lf 47832446984211)) (lf 409620) (lf 139103322218701) (lf 17114816699)) (node (lf 14966579355) (lf 140200686117051) (lf 9003074085041039229124) (lf 3244301)) (node (lf 56628540137507) (lf 647245) (lf 16040943843) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 6241755205) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 531472590289027094) (lf 811091)) (node (node (lf 17593863929864) (lf 138553901154406) (lf 17593863929864) (lf 17593863929864)) (lf 855785096552431766) (lf 140202699579551) (lf 572024230805094494)) (node (lf 53330676293657) (lf 4362469408) (lf 1908841) (lf 3309863))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 647239) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 123159665246360) (lf 2072821)) (node (lf 120409073868947) (lf 12953542829) (lf 6913040483) (lf 141304358904033)) (node (lf 11476983971) (lf 1459221259950268420) (lf 7584161865) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 1597612) (lf 22541666164741) (lf 22541666164741)) (lf 11879686315) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 204821) (lf 138551887888456) (lf 204821) (lf 204821)) (lf 417811) (lf 68725987057755) (lf 8389615675)) (node (lf 2080595991) (lf 69823350956063) (lf 59930162520101) (lf 3252619)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 1925227) (lf 3309923))) (node (node (node (lf 7379382255801213173892) (lf 13893025846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 1794259) (lf 132507192074417)) (node (node (lf 10256777044239291965458) (lf 123159664394326) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1499191) (lf 53332690034775) (lf 2072701)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 9003074083391570215076) (lf 3260687)) (node (lf 10847144912193109418018) (lf 1486246157188972620) (lf 16846250155) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 468400752277372936) (lf 14027432133) (lf 132507057823949)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 62125695639569) (lf 122609976631495) (lf 2056437)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (lf 101717107875993) (lf 53332622934096) (lf 572022031244836926)) (node (lf 123708011454623) (lf 141300197744817) (lf 57731273498665) (lf 3244337))) (node (node (node (lf 13221568645) (lf 11274936360) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 1695943) (lf 62129856897071)) (node (node (lf 5570207763) (lf 15302418532) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 6241869851) (lf 974935)) (node (lf 6241394715) (lf 12886425772) (lf 6913024035) (lf 141304224686273)) (node (lf 1351717) (lf 125907571875973) (lf 132506789404901) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 14362706006) (lf 40133852274697) (lf 40133852274697)) (lf 130304007577741) (lf 132505178579089) (lf 8855513644349823500462)) (node (node (lf 10268876933) (lf 15033172047) (lf 10268876933) (lf 10268876933)) (lf 12550856883) (lf 6510321741) (lf 8255266875)) (node (lf 6375596055) (lf 69823216705583) (lf 486445941139456036) (lf 3326211)) (node (lf 1026915284114751620) (lf 40136939708425) (lf 7315742763) (lf 3309933))) (node (node (node (lf 112161729937549) (lf 126456051843126) (lf 112161729937549) (lf 112161729937549)) (lf 11879702699) (lf 1728709) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 531458844581576742) (lf 69825498701855) (lf 68727664902236)) (node (lf 6509830175) (lf 140200551866551) (lf 61029808136231) (lf 3211543)) (node (lf 100617059377319) (lf 1925325) (lf 68727060930667) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 14832738501) (lf 132507057627309)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 11216124835161333678096) (lf 1761481) (lf 2056419)) (node (lf 10268876937) (lf 1531963) (lf 53332488618016) (lf 1153061709118554334)) (node (lf 123708011454609) (lf 1614019) (lf 7047274569) (lf 3277119))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 129204227498147) (lf 53331750395977) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 17047249022) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 16846135515) (lf 8523800631)) (node (lf 50579682574356) (lf 35738356244535) (lf 15369789603) (lf 1157564759124345024)) (node (lf 6778331173) (lf 8412634141899923931268) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 9740205143287027277828) (lf 16107536496) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8707655931444491223180) (lf 8855446076609906966728) (lf 62129856946225)) (node (node (lf 47830433718291) (lf 15435874383) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 139103322218715) (lf 16980599003)) (node (lf 12819112095) (lf 96111964126363120197550110) (lf 125909316706469) (lf 3227913)) (node (lf 56627600613411) (lf 468418346611163144) (lf 7181459499) (lf 3309935))) (node (node (node (lf 1187975) (lf 105565599039546) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 1613973) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 105785658228184424664121374) (lf 16980599005)) (node (lf 2214797329) (lf 140200551833759) (lf 4353927054535982366758) (lf 3195163)) (node (lf 127005875364007) (lf 1925315) (lf 68727060930637) (lf 15033491552))))) (node (node (node (node (node (lf 141839281831940) (lf 17046757502) (lf 141839281831940) (lf 141839281831940)) (lf 26940786663461) (lf 6241787981) (lf 132507057873125)) (node (node (lf 1433735) (lf 117660227125306) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 52232641372183) (lf 1007715)) (node (node (lf 17593863946260) (lf 138553766936676) (lf 17593863946260) (lf 17593863946260)) (lf 855785096552530086) (lf 140202833862815) (lf 2089087)) (node (lf 6510092321) (lf 4362584112) (lf 1044962122311188646) (lf 3227941))) (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (lf 128104447385737) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 14026940553) (lf 138551351017536) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 1843353) (lf 1728691)) (node (lf 1269787) (lf 549471593488007194) (lf 17248821457) (lf 141304359002353)) (node (lf 6644080675) (lf 55530505183301) (lf 62129454227497) (lf 3211591))) (node (node (node (lf 1368199) (lf 12215222326) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 62127843385361) (lf 140203907735783)) (node (node (lf 1677893651) (lf 125357748158536) (lf 1677893651) (lf 1677893651)) (lf 450611) (lf 16846119067) (lf 8523849851)) (node (lf 2214846487) (lf 35738356211743) (lf 1876069) (lf 3187075)) (node (lf 125905692565667) (lf 1468229559387799623) (lf 132506789159081) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 6107586579) (lf 508967238012370992)) (node (node (lf 47832447049751) (lf 16913129596) (lf 47832447049751) (lf 47832447049751)) (lf 3355738132) (lf 16980353229) (lf 16846250171)) (node (lf 12819095703) (lf 106115691372719) (lf 9003074085041039229092) (lf 3162383)) (node (lf 56628540203047) (lf 745549) (lf 16846282987) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 102264782405656) (lf 1597573) (lf 1597573)) (lf 216195324652584968) (lf 7315497029) (lf 130307900350637)) (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 531476438915268630) (lf 811059)) (node (node (lf 84122774184073) (lf 139653412798566) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 8265145767599913156766) (lf 572024230805094462)) (node (lf 53330676293649) (lf 12953575609) (lf 62129454243941) (lf 3195179))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 778319) (lf 69826572574827)) (node (node (lf 1204243) (lf 1695939) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 1794139) (lf 2007269)) (node (lf 102265185853586) (lf 16980123835) (lf 7181475939) (lf 141304358904001)) (node (lf 12013887651) (lf 13758963909) (lf 7584161833) (lf 3162443))) (node (node (node (lf 40133852209157) (lf 13423181896) (lf 40133852209157) (lf 40133852209157)) (lf 11611234469) (lf 101553901350691461298487312) (lf 131407411994799)) (node (node (lf 1677893637) (lf 139651399532616) (lf 1677893637) (lf 1677893637)) (lf 3959873587) (lf 6510321755) (lf 8523833451)) (node (lf 4228112411) (lf 34638576148527) (lf 55531981545509) (lf 3260675)) (node (lf 125905692565637) (lf 8486466157489704943750) (lf 7449976939) (lf 3342691))) (node (node (node (lf 1207006482650996740) (lf 117659958689846) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228243495) (lf 1728659) (lf 141303419347177)) (node (node (lf 87421443301523) (lf 125358687682646) (lf 87421443301523) (lf 87421443301523)) (lf 34638307680279) (lf 69825498701915) (lf 68727664902236)) (node (lf 1318945) (lf 140200686117023) (lf 9003074085041038983332) (lf 3293455)) (node (lf 96218610196643) (lf 1695949) (lf 9224444023324234498218) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 468400752277356552) (lf 14832771277) (lf 132507057823917)) (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 122609976533143) (lf 2007267)) (node (lf 10805780631) (lf 106115288604825) (lf 53332622934048) (lf 141304358887615)) (node (lf 106113677861009) (lf 12953526433) (lf 7584161895) (lf 3309873))) (node (node (node (lf 11074117765) (lf 13892911144) (lf 11074117765) (lf 11074117765)) (lf 1400875) (lf 1827023) (lf 69826572574767)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 8255168603) (lf 974903)) (node (lf 6241345557) (lf 16912957612) (lf 13060772241828668530722) (lf 141304224555201)) (node (lf 2751766563) (lf 15369609413) (lf 128108608659657) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 15033794656) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 83572884127876) (lf 15034081376) (lf 83572884127876) (lf 83572884127876)) (lf 12282388643) (lf 8389402717) (lf 8255135803)) (node (lf 6375858207) (lf 69823216705567) (lf 468429893160960036) (lf 3350935)) (node (lf 1026915284316102788) (lf 44535120453641) (lf 7449960547) (lf 3211631))) (node (node (node (lf 253969) (lf 131953610063926) (lf 253969) (lf 253969)) (lf 11879702695) (lf 14832787653) (lf 9445818464107210014896)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 531458844581576726) (lf 69825364451415) (lf 8389492828)) (node (lf 35736342749209) (lf 140200551866543) (lf 4353927054535982596166) (lf 3227927)) (node (lf 127005338443943) (lf 1794255) (lf 68726792478821) (lf 1105999)))) (node (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 15906480325) (lf 139104127590605)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (lf 97318524526761) (lf 1761433) (lf 2056403)) (node (lf 12416393365) (lf 279255615845777434) (lf 141302345490653) (lf 1153061709118554302)) (node (lf 1335331) (lf 1630403) (lf 7047274537) (lf 3350935))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 62128917192781) (lf 110621361578709332567638062)) (node (node (lf 12013723795) (lf 13422420040) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 14967070931) (lf 7986798679)) (node (lf 50579682574348) (lf 35738356244527) (lf 15772475619) (lf 1157564759124213952)) (node (lf 6778298373) (lf 1630279) (lf 128108608430249) (lf 3342675))) (node (node (node (lf 9740205152083120300036) (lf 16912842876) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1433647) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 15436734566) (lf 30238650343447) (lf 30238650343447)) (lf 837769598262853778) (lf 16980353243) (lf 16980598971)) (node (lf 14966595743) (lf 96114251527134608856825886) (lf 134706081112293) (lf 3326217)) (node (lf 30239724216359) (lf 468418346611146760) (lf 4501501009324950700074) (lf 3342703))) (node (node (node (lf 1302673) (lf 13087752250) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 1098999269451923604) (lf 9445818463007429755056)) (node (node (lf 7895918115861830975622) (lf 138553498501216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642841239) (lf 105785658223678075989245982) (lf 17249050861)) (node (lf 4362346521) (lf 7084410014100092207262) (lf 4353927053985891008550) (lf 3244315)) (node (lf 6715398561535624495238) (lf 1925339) (lf 68726792429645) (lf 15301927012))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 7315529805) (lf 139104396091627)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 531476438915366982) (lf 1007699)) (node (node (lf 13745371906056) (lf 139653278580836) (lf 13745371906056) (lf 13745371906056)) (lf 855785096552530070) (lf 140202699612375) (lf 69827243663423)) (node (lf 35736342700049) (lf 4362584096) (lf 1071984270166769830) (lf 3211559))) (node (node (node (lf 2483200005) (lf 11544100904) (lf 2483200005) (lf 2483200005)) (lf 128105521160329) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 1646745) (lf 1126034062429536434)) (node (lf 10404369013426501148690) (lf 12819325099) (lf 9445746397716005126304) (lf 141304359002337)) (node (lf 11208532131) (lf 55530236715013) (lf 7047258185) (lf 3227975))) (node (node (node (lf 1630343) (lf 12483657786) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 62128917192721) (lf 132507192058031)) (node (node (lf 172051) (lf 126457259802696) (lf 172051) (lf 172051)) (lf 483379) (lf 9224371956933029675162) (lf 8389615723)) (node (lf 4228128799) (lf 69823350956087) (lf 59930430972003) (lf 3195139)) (node (lf 95119098552453) (lf 127008023060679) (lf 1080992019110461640) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 3154468903) (lf 1522266157846519826) (lf 508966138500743216)) (node (node (lf 10256632915856673923090) (lf 17046683727) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3355738132) (lf 1135030266232520908) (lf 16846119099)) (node (lf 14966579351) (lf 106115691372703) (lf 8707908163813707907236) (lf 3211535)) (node (lf 10846928735012546469922) (lf 876621) (lf 16040943787) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 7315628109) (lf 139104127639725)) (node (node (lf 3288473613) (lf 138550948364346) (lf 3288473613) (lf 3288473613)) (lf 35737416572945) (lf 14967038151) (lf 679987)) (node (node (lf 101715094462613) (lf 138554572243056) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 9371954918371161129118) (lf 572024230804963390)) (node (lf 106113677910169) (lf 12953575601) (lf 7047274597) (lf 3309867))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 909391) (lf 62129856929839)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 6376104027) (lf 1040503)) (node (lf 119857371898002) (lf 16980074669) (lf 6778806307) (lf 141304358772929)) (node (lf 15235113123) (lf 125907840344261) (lf 62129453998121) (lf 3195211))) (node (node (node (lf 40134925950981) (lf 1409103) (lf 40134925950981) (lf 40134925950981)) (lf 15906218155) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 172037) (lf 14362001487) (lf 172037) (lf 172037)) (lf 3691405347) (lf 8389369947) (lf 8523833435)) (node (lf 6375596059) (lf 34638576148511) (lf 59930162274341) (lf 3285391)) (node (lf 774711505958748292) (lf 1646665) (lf 7315742819) (lf 3195245))) (node (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 14430134419) (lf 132507057856721)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 69825498701911) (lf 8389607532)) (node (lf 2214846489) (lf 105015911309487) (lf 1892455) (lf 3326223)) (node (lf 100616656707747) (lf 1679555) (lf 1941613) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 15906513101) (lf 139104396091597)) (node (node (lf 3288604689) (lf 12885549120) (lf 3288604689) (lf 3288604689)) (lf 11215908654132681310224) (lf 999917328870719638) (lf 2007251)) (node (lf 10268893321) (lf 105565532897432) (lf 436900847076114464) (lf 140204578824383)) (node (lf 123705863905425) (lf 17248559281) (lf 62129454243913) (lf 3326257))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 1342130966160039970) (lf 1958095) (lf 69826438324327)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 6376087579) (lf 8523800679)) (node (lf 6241394709) (lf 16913006764) (lf 15504023779) (lf 141303419248833)) (node (lf 6778298403) (lf 13758931077) (lf 128108608659625) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 15302230116) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 132505178546321) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 8389369933) (lf 17114833147)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 130307766132963) (lf 3178761)) (node (lf 1368103) (lf 468418346611163204) (lf 8255299691) (lf 3244399))) (node (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 12819243183) (lf 1810629) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 125359358771296) (lf 100615985488019) (lf 100615985488019)) (lf 531454995955236886) (lf 69825364418591) (lf 139105067180253)) (node (lf 53328528793625) (lf 140200551866527) (lf 4353927054535982596134) (lf 3277079)) (node (lf 127005875314855) (lf 1925327) (lf 68727060930661) (lf 1695879)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 101716168335497) (lf 13758931085) (lf 139104127590573)) (node (node (lf 11879456909) (lf 125357211287616) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 15101255833) (lf 2056371)) (node (lf 10805780617) (lf 549473243359494186) (lf 15101321425) (lf 1153061709118423230)) (node (lf 2617548835) (lf 1728707) (lf 57731273269289) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 53331750395921) (lf 110621361574202983892762670)) (node (node (lf 12013756563) (lf 13893173320) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497320592) (lf 16846151899) (lf 7986798647)) (node (lf 50579682525196) (lf 35738356244511) (lf 15504007331) (lf 1157564758318907584)) (node (lf 10773348921001831055364) (lf 56630687899719) (lf 132506789388489) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 17047060606) (lf 92918464454789) (lf 92918464454789)) (lf 3288719403) (lf 1728595) (lf 62129722499121)) (node (node (lf 47830836387863) (lf 16107044943) (lf 47830836387863) (lf 47830836387863)) (lf 3422855189) (lf 15101305037) (lf 17114816747)) (node (lf 10671579287) (lf 96114251522628260181950494) (lf 130307766132933) (lf 3178765)) (node (lf 56628003282983) (lf 14027399365) (lf 16040960235) (lf 3252619))) (node (node (node (lf 1433745) (lf 109963645616186) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 1761367) (lf 1007735)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 140202833862875) (lf 17249050845)) (node (lf 6509830169) (lf 9371810785588751483038) (lf 131407277777063) (lf 3277083)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 13429734148749317144652) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p2468966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c3904aa58a260f442434aa38c2a07242b34aa18c961c7254fca7111d11e0e3f18782953b1d143cf4a9b86ba1e6e3cd80788ed71f643b54a99888e0a4c33249d38c8a274c52c4a978376215a54ac2c512912a4e35986b510d92a46443889109de2212547c2c505e52a3630d8678951716e4322867a95130b144a14a8783662a1616282e0950717bc2b34a81899229c24cfc307060a03cc4cf4a7f81de048a53ec1f3060929ee2ca85ab118d29e61b38365011529de34e871a92b7256c2d8859b1079256e4ad883092eb0ad44ba4a7586f20dec045456d80ca02aa2b3c56d0d2a159a539c4410ccd29c636286f094df14dc52c4a6d8fda022a535c5e7048529a635481cb0ac9299e11c81b094cb019c1184a6393820b8a530c46109d6121a52fc6c50e1d29763f0874300091e863ef87a094b707dc03482308eb71f7c3ad4a598c8a160252bc53f0d4d25ee187897a94ab0cec529c891065e217a528c47d08d212aa527c6cb149b135437847b78f6e0faa525c2c5146129260eb830c948f0b1417b421f860e087c1864a4588860f6a521c33906192906065810a947f06cc1144a3d8a6214cc4974a3b81ba03643a54a3988820f724d3c0e10d820bd2157c3bf0af10a7e157829f0115249614b892500f124ce36b88e90db222ec49989a70dba224434e8693076a28de23e8a29858e28b23b3c76700f109ce36b8273146e2092139c6d704e62822501c3bf13db14ac2ba42738dae0e044f68273120d27b636b88e90db222ec49989a7100a1b7434e869b0d2618741da847d0ad603444f6833284e71b5c13988430dba28ac44842738dae1b6436e8891117623a44d38a2912660b1c516880511761a7c34e869308fa0edc1c38339067621e41898305060e09cc5014a298dae28e441284a5145223fa51cc6d7146f1b7451ac89114670b1c518c0cb05c528be23e8a2d81860b8a515c1bb126d28a60c28a08823b1a74349811d08f9289e0f08a2681e303c40604a27859a0cec35a82f284e7075c0f881ef121a21e435f82cd06760bca122c273048928960fb8304944706141c54a21883e15aa50fc5b30ac92876220851a943703e418447b18f620faa50cc17d070d285e07a8306942b0ce41824a1382fe284602b810a941f1a6c34985c30ac928361898306941716dc2b24a09914e281e198885e8227044c1144a058b8a19f2501c0ef003128060f783048f670ed42b5474f87d61d3c3d949ff83ba0d3417949fd84f606ac12449fb80ae041a4fcc3b30ad127de07a830892931afc4a449f58b6e08aa4f9c6b90d8a26b24f5c1e10b3e08420eac4dd13d507460e8800b03a927c60ca82b5062a0e621afc07906be1e6e3b587d90f3527be2fb86ee93db07340e2801893d711ac23e49e98a6e0ec42da856893cf1ab40e583b90ad1279635486d70a6e192c30585830e3a17b42b281f103ea0d8c0e4824093c7181c320867293c303cc04549df82da0e1a4eec3470709276e26486f0854b0a9404549d98c0a275e29c856293ab19140fb858293a71a6c38e498b8dae262a153c2bb054e022a3d6c45701151d163a287ad07d527462958552939f1f8c3a349cd879a16f41e449cb8d8a1bba4e4c5cd0baa1542389c3d9012a0f5a016c22b045a0c4c016809d00d51c46389867f0e21271e368831e938b1a0c344870e93871aec1a882f493831a2437849bf905a0cb441549bd899211f24ddc80d065620224dcc3b10ac526de16182e6936b1ebc1f5437586ea0ddc04549b3913e184445149b18a061c7a4d7c351114d26b6277870e93570dcc18349a983e60dbc18149a78db21b6c1ff49a586d60db404549a38462069c11949a186c20c1a4cfc1f30115267615681c90465266e0e1822e933320b41988826932f14dc2b149958c3e15924c9c0930715264615686190cf9106e20e841b0e05263e0fb822e931b1b5c381498b8c8a1c723d4c7d90f5126263718328930f1b2c37849858d5a0ec42b4498383de0b54184498183de08a24bfc3690e3925f6295858f0aa925ee0f98365061525e60f782d50605056e13b815b011525de15181f3046125d6151808a8ef71f8c3bd497392e60aa415688a292e7212415b885a92e307242e1822c8f1b1f8c3c6496f88da030243ec87d0fda00624b6c727113925ae41888c50b8223224b4c2b70cf51dc63f0877082c7058c09749678c6618ac4b2c07907d61d9c3f187ae92c71a84239856892c305f41c5495f83c215da4aec5ef0ddd04ce19086f102660e1a4adc59d118d256615b818f0731255e03c805d0eca1f843ab49558d7e15dc34682f692a717bc26486f492a30294116476f8f561d5603c87550edd253e26a8514929b06ac100494b855a21324a4c1e105e5251e0d982e092431afc49049458c2a15924a1c1bb05c1250616382e2927f062c1c3493d867624ee0c2838688e311c435349398b820ae411980a50cf91d2e00280790e8e1f8c3b34749800a1d2c3a44937858e0b8249ac2c505c524ce26e84e507fd24c603e807f06f924be00283eb0e921f7c3d8492d89c21c0a495c459057219ea494c6cb0ddd249e03c8299124b1d943f08790924716ec0fb823087f70fec00c492183c215dc34682f2923f07943198576923b039427883451237122434782f4923310f4269851a922f13342758514922b24544808595120524562d0858f1211) (q (ReplayFast.packedGroup 6 0x14fc0fc8582973309c44b24b978ece2e560da874697270d4438647d38bfe0fac3e94187830e0e2a5c8c1a50d212e3e1b48306971b015c1ed4b8b885210bc3304b89909e25925c3c339070d2e161a0838697070a541c54b818f220a6a5bfc1870ea12df629d856a96f705d41c34b79842a067c1094b7783d6084a5bac40d0ccd2dce1a782f496e31f5431f4b6f91ca005c006801510952db655782e096d71aa4308870296d31b6436d8af296cf2bcc30b88a296cb01440bd810a95eb2bd45b1c6190c462d864708017001a005400c4b3396c218645994b6190b6184442b4b5f83160e2a5aec29110912d6e1ac83570ecd2d6643d8331108d2d5e0bb8b5582a204125a9c1bb05d12d460be8104969f203c5a6c33110112d2e0c1851a95ff199c57f84470ecd2d261a08b4785220e125a2c82116870a445114b41841e007c1094b3f80ae084259ec5330af12cee394873511fd25b64b688a696732cdc488873111fd2cde393872511f52cd6214842f0cc92cce30f890296630e7c1d086a6965f10a42168518965b239c394889696570a6c1074b2983162c9e148838a964b0a2419e838496472c8c453872511452c8e394873312212c864e780ea963f10bc216870a96231b442798b1095ff199c331843d15fd2c7636883530c6a1c3258bc835162d2c6e2fc87b096330d043874b17801a005c00a87cc96070d045814b158c621adc3854b138be214b42a94b1186aa1c3a1d7c3af0b6a158a579c89915e52c3e1a4834b0ea12c3629585930aa51d1622587450f712c2e06b81069613177c3294b0790d6005c0068015105d2c1636889ac96071b44563427984f2194a580c34107092bde221843b15ed2bfe31687bc935b1ae44d64ac78d6e2b1a57ec7510f4e0f0a57dc6bf03c2164c57cc52b0af12ba60068ae895ef13b4279896495eb214442d861715db00345764af3802e005400687e295e310f44b24aef8bb21e3e002878f046d2bb600a80170f952bae2f7866695d3005c00a887c95cf14a43484ae589d21c7a3b7c42b0ede0f12571c6bb05e52b86325858095bf23dc0db8add91a61d2a56dc28d0be625924f2c4590e5619f24e6c64b0a7a17b2181c2ab053a0c0a4dac2d3038207bc184830501e60dbc0458065055608a24c4c0d101de03b409189a900ca022a4a6c6ad117714e4353444f85a60dcc4c4442585b60b641fc40f181a203c21d6c3ad089e137c212442185920b2c3a4441d8842107423e48b980be02aa45bc6ad0ad503b616d846d01da04a406048b58dea1bbc26784d70d8e1ec2459c6990d4a11f2458c2c505e904ae09583f8915f1a6435282d9115b0e6c23e48ab806e01c2454ca5d0e921e043d885fd037d224e2db89e48033200400c48658ff62192425c803109520463f28810905f1fac41747e38fde1f8a3f0c7f90fc11f7e3ff87de8fb31ff43ec47cf900a1f3a3e6c7e70f991f2e3f487ca8f931fcc3e447f7886627321ffc7f707fd1e763fa879c873b011c1ce47f1808a25321e6c43307990f2621983c8879710cc1e547c58fee1f121e2c42b07890f0e21583c2878310ac1e043ff8fe20ffa00bc01707fd003600683fe802b00541ff4019916e0062432c8b10031212e45c80189023204400c482f90ca00623f1c89300311f8645780188fbf22d400c47d9916600623e7c8bb00311f3641780188f97212c00c47c9915200623e2c8ad00311e76455801887f30fe400c439d873a00621cfc39f00310fbe1f7801887370e6c00c43a1874200623a9c79d0ea51e5e3ce87968ef31e743bc475d8f3a1d721f5c7c507d501e63e28078800b1f14002474d8fb21d323b6c7df0ed91e263ef87888f0b1f7c3c247758fbe1dd23d3c7df0f4d1ef63f189b48e8f1f8c3a347b58fc61f3a3b0c7e30ec11d963f087648a6b1f2c29a476d8f9214d23b4c7cd0a69119e3de846687d71ed41f540798eda01e23b2c76500f11d463b48078800b1d44002474d8e9a00123a9c7530009267e189899e923b1b0448e47af885e1eba48fc6bf123d256618a895893a3163c4e849cd873a27324d4c2d31351270e16689c2933b17044ce4977861e25da31ec42f0c79112e214844a8c7710bc31d463f885e18fa27ec42d09f913e621684f889f710b427d444988521122226c42908992b361b98acc93d31ab44f441d58d560752035c04100d51176218845c88b710c422d40fd808603f24a6c27b129907fe02281fe8ca710dc32941fd808a07f2100c0450401143e21a850e87770e6c1dd4655886e19522a1c3a10a85143621a850c879b0e741e643c9873a0f2232bc4370cad0f2e1ce83ca94d709fc5354ad986d21cb41cc4ad78c622b56295857695a7222c2cd887e95a319fc3784acf878e16023b5c76b00f1273e00289cf0ee52b36371872295970b2c16481b90e911e6e386866305161c2c331815505260d6e3cd835a8e8f1d1c0024ac980be08a2563c6310e192b160f08210958716a42d6890282b713a439140a7814e056a560c53b03612afe3468552957b03e41834abb80d222523a1c005037e1d0c3f0878095730acc150808a847708ec0d847af87d618ec3d787e30fa903ee07d8306956f1a7c38f4ab58d3e0c12181ca6d01160b4c0218045060529b64418a6c9567190c38e4ab18d8a1bb2557c80703762072556c415084219e2555c08d12c92aa630a8566954f) (ReplayFast.packedGroup 6 0x4fc25987b080eb01d40c0808f027204fc2598126925b154432d8c670136024c1ee454d8d5624b21f4c6b1070e05c40c083ad0ea21d242108c6e875b0994130857685bf06ec41581bd036e06cc440888b0a8e0a1c1f480c701960b7c002874d0e921d1c406878b0eee15341c38171030a06044438767075a0a34130888d151e16ec43081f7062608aa2a6c88b1056098c0f482630672203443f85a7050e06cc3f688810a9a218435a8347068a0bdc448875101d20a5404d809308fe22341ee83c90b76153c4e988b50e4a223a2a6c1f706260c2c182822901de0b54030887c87d30b8c16182c5084221840fb83e9101a05f4082838701ae290a1f4c2c510c207dc161888107d20c4c19c830904520e1c079806502e20604536825d0ea1151e5118887071605f4297c4a510190fa616182c510c207dc1898304875b1acc24f888484a31a3429783e904a221fc2d3899105c60b8406380cb019e15343a3875907ba01640c0899284a314ac44582510b7a264441542518a8e223c295888b0d1a0eb44468251110e06144c8882b070e0e2c17182e106720a1c06581b3101a01a4119831310c20d1c448898b8e4a262a4c8c68d128509461d6888d08aa09421d6c3e90a56222c296868d0a5222042d08c6d05c60b843eb80cb036606ec2a5880d1056198433380690c5209941438295159e1d4431f822d110a13dc5f742518a8e223c295888b11061cc44c8825113c62ba2128c547111e1cc41c086170cfa0ccc12883ac9323151c44787310db6136c42386190d561c0a1f4c68d05c6032c40683e9094e21fa1f4c68d05c6032c40683e90882152625288868a8f1a1437785470a9226421f4c88d07d214bc3468c73030a0b8c1c580c7019e026c3a4838705c21e4c1318c6698e721fc638c4a3110d0fa621c83e893231a34170854b183d0fa6295888b0d0a1a3417081bb0a9a152c415884707d216ec44389910dde223a4c8c731132112de0db81bd084212da637c0c705c531b6346852f05c6031c067874898d70b84346855498d306dc3a444b785c6031c3a343e98b4e22040c28a23070e098c6348a1d0a36145421d844302aa1d9c63583e9096d31a62d38a23030a0e1c13183811102132426a84cd09a6223c3558c690882110c4468c6b0696224436b87250e0618641994c6984c614641ee8155012625943b28ba70a5a1e442f88c6898d725943b2852d0f2231a62aa8c6783760a62632c5b318c714dc630c6a90ac5317e320853d0b051eb65458c570f59317604980950ccd316e29488b698b300841d54a6f8b6629ba60fcc1f0ddd26e635689b898af191438d81690e39315604a80910a31314e5d2848698a30efc2434c4f855a19d2626c19f05c12b6e1a183450eca1e4456d84cb09a2304414c4adb8eca1e4437886f50d922b6c14c4c4b858a269a624c63712c9311e0db82e0988b0a5456dc5fb15b5310e1df848c8f7f1efc27d4c41899613443de4c3f8312042261ec1dd03b21d2a61dc6bf01c20efc61d42cf859e1d9a61dc2f718731a3c2454c37868e1aec5474c2b858a30ac1c24c358b9a24ba619c5370a760802618c4cb185f1b243784c2d8de21bbc20784cb0f6130ae179820505c130a61c2838b17960d0c613c18d12c93096147818d0715308e0b68122984313c42758964983f1a142a84c1d81960ba260dc2e905c203342104c198ece1d443a38421018a0b8a55fcabf05c12ade0ac815d156d305e2fa87b08b4b16940dd820e982b06cc1744c138366030c1744c0789ea1ae4318870a8b3316646034c0f8be6303a608c28d15b62594607c6c70ddd18d631a862d12c92b2e1748acb05c500be0178039045d30360bf894e9817075c2bd4bfb97f6211a604c597180f18cc3324c05815e039a601c597077e0f6a600c58d0d6e18c44f64ad78b1a2b5a501c6b90c62280a5ffc4ef09e20d7a5fec3a30aa12ade55b830697f707140e6887c97f30b540fc830c97ef110428c4bf5958e1a142ba4bf387121c444d68179031a18d431686cf12ca2bfc578840f0a252fc6274851897d71b345f54bef83ae07dc43086bb068e27141794b1b8be22c6a5f6c3a708412fae367896497d301241ed4be7850e08a25f2c68b0ae92f8e29e86a697c31b3c3854af1888e2bc25efc0e1134e1a3c2444a138196284a586c1bb16192f761de848c97b70efc2ba4bd9888216bc3324bd78d0e2ee25eac3b90072159a5e9c91f14752f3644184dd17992f460e281cd07f52f3e29b8584979b139457444b78ec21ef4011c4b7027a04ec011806c825f04bc1944bcb868a2f260bc8386978f0bdc179874d02a21ddc0744bc584f62f12172c1bd05c92f160d58242854b0ae415249a185a626825cbc1b9172d032602580c902152f0e344870c93c30c4453c8305060e07ec4f04bc188c2118c4974bbf847e06c2546c2d505ae0e6a06dc0df01b61d2a167c2cf05a21d1a229c2b308a62a32559c6e50e560dcc559464f8c9e1c725dec1e104252eee1a386bb0e1d2ee635c84ef0e152ede14081fc976b175434849678cce198c223843d12cd2ece1a7834d0ea12ec634b8562975f0ce43904bad828a054c28a4143867e0e1c0a18320975718fc3324ba984ca1eba5d3c52d0aa127fe16689fe974b1a2c2bc4ba38c861b7c38d4ba18f6214bc3a44b9f85120d241c2478d8f1a1d9a5cec5b91737))) (q (q (ReplayFast.packedGroup 6 0xbc267cc2870709043e0fc8bf9021e0c1267bc68d0d020bca4e7c9cf180930ae35a8c2a94cf07c45334cf586720e123d9c1c50c421eca679c839052223ea678c60d0c42005a522c05514892b8e1a88ae299df0e2c1c382e905c20a3c5878ced819e1082675c093021533a63a3878703d5339e34f8b62882f19ec20b867499cb1c3c138870a99c701440844ce180f21f6a66fc6050ac933760dd88a899b71a241704cd989a21bd266bc165060a06c413e837e99ab06e40da874899a71d743d54cd186220c1a667c4e9159933364e2894894cf0b6429f81c114cd332e16286bf03c20bda664c6490ce9331e30d860916dd2ec63508bb0998b09cc661c6ab09ba1c0a660c31500ca048a650c051187d26260078988936b00444da446f8a8211ba647c6e30dbe1b844554c85808a011c2c34c11886610dc2c34bf389de2fca3cdcb1f0f352cd614a8c108bbb10a42ee4967966a259a275c46109d50fa659783e895ef10b457b4c7f8d7232825ffc42d17fd18d6217863495e310a45784c21885a308248dc6c112352f7e3608bde93130c4c4c44be58d7a2f92636c00f18fd301e3678c0698cb239c4b249b5862626d2501c5b718d9166614585988b1b16345014ab786f62ada457c2db115d224e394889295930aac56449d78d5a275a031c5c300c52efe2e18c8e96c71cb46424a1f8a6e287a237c2d9177d0ebe29b83ae81e311bc0784b3b8c223192576c60f16c525b659d896c939b1b7c4e64ae18a7a2b82574c85115d922ae4418ae881db0344076441f883e22aa3fbc0470fed0f3602383cc8797011c1e54cbf870a0e2c19e818d0ea132de474800d196d0b3e0d581fe8097014402582ce8dab1b543484cbd8872146a65dc4410b2e0f5a208c41102792e5617182e1019e2e5265cc0cf018e06d4147874a9877078461d43a7874e06f42aa4cb791d2005c00a87ce8bbb197c2ee4cb58b2e0efc5f2cbe5091532ce0fb8bce99630ad463d4caf86c232b616983049593071c5644cab8b86158a4ebc3b10b86275a5e7c5b7179d0f2602383c881f729e407d808a995331cc035822e86df0b4c0f9836f06092be62cb863114ed16462c88af8994f110c0c6851a994b110c28c42af8b2214ac1574ca3874a0e9c4974ca189de26b4343848682cb0c240b28304993f1b8c1b9871c806700cc1144c9d8e3a1c6c0b4850c97cf06cc5f34c9b8086011418442bf845631cc15f4c9983e60de41824c97845600c4118405f8556017c64ac1c70465280616a8a0099271a8423e4ba588da02dc23e415f974a122a031c06307660f8205dc0bb02bd324635b83490c721c32647c063191b072c1194c8b8f72112a644c2d505ae1f8a643c7970f6d32161b586490e39320e279870e95af1adc56b4c7f85ae29e463f808a990310dc21a871a98ff03dc1834c7d80d208ca63dc06704651776578865d0bb9097e0c68383063e068412f874a82bf057c07e4c79819a01340854c7785aa07e41844c7585aa0e72639c22b014608ba638c6c51499286e16b8a1a98db14dc0e581c3073a16122d1c5a30cc929de1df86b909de15d4342870a878f16f41e38586944310cc21a843714ee125a211c423144130be00b8c2e98cf005400680d4985f005400683ff05ba2cc260bc6c70bea1bba5f7c4cd09da14525d0c4410a252d662968ba0954b0c5415a82a314f2022c521c0f30615278e53181b7037a031c45449d389aa24b60658a6280eb220403a888f131e06dc0de892d05c6031c3a488b50bfa17d43d88993899e30ba496c68913821084496498f85d20b8406380cf0d120b244e08749125b1bbc26784d7182d1fb626684ed0a2513ae2758aa48f2b190c4bf477d94ba1e7c1d447638bee272a2a3c9c105c10b7e4c88552827f19441b5871c80eb2d6403a813f094e2032128c313131d04fe06582e305be06ec415813f111605f41c3838b050e0ce406580750b7a06cc16182c510c207dc186822d01ae0124081413f80ea31c42c782df108e06ec41581bd036e06cc03a8251110206141c3838b0a8e04fc406454981a621f209fc069030a0e2c143838704c61ac444085490ec604fc43083130452075c2bb85c5111a18c432e835f02aa146209fc18507160e1c131813e8ec72204119831310c204fe5e582c5027e1d422a4c069050e061435882950136223428d85c509aa08cc116888f0626075c30c88610aee0d1c31488910e4a19d22a3c263030a032c5ab810b01263062297c31312450b7e03a83cf04a2220c3f682e105d20b0c16282c90596032c067886114ba20343cf82df0b1616a42c785a11056222c446831303ee01a4184823101e60a9216fc5550aa610341d4407585be01d443f85a704a20b8417485550aa60b2416580c30196033c1d183a50e9220342f78689110212944438185070e0fa426484d5099a223c3d8849d0d561734589888508fa22345dc869d11221c9438143e984c6146c28a809b02aa1d4216fc0751446221c17480cb0a5d01d643f82df00ea151a09fc2e3011f031c3a440758d6206f40db85a704a2220403a80c7019600143a3880d0f2a023c04d809307b60efc24e8884811f09442d386b1075a06f40db88810ece319c0b883e902aa2fdc2a44075875a06f40db81bb05c60b141658421000a1d1c3b1877d0f261e2c0f38577125a0e9403a876718ce01b40b8862b0272) (ReplayFast.packedGroup 6 0x50c4a082e10de2009c1fb8339067a1c8c34d8693141e15ac45f83a308620e2c21387410e41109e21386e912ca026404883dc8dd312bc258849918a22342218c66d0102109c14a8c450ece12c43c186910a6606fa1fbc08f11060b1c365866d0286109c1908385096631121fac08f11061b2c4f7866c8583023c441866d160623a2047c08f11d20fd41a3834b069221ac47483f711ba272c474866d0bf617cc16086c50cda109c58a838b0de212bc62242c191d20e04213816d058223540c68965099629c21fac08f11d21b143368081106a2b1c46e83f710d61aec4e58a8f0bee075c1fa88d887ef19b40408835086607dc5e7876311b10fd62db8c10858323a4375866d0cb210c421a873b1502149a047c66d086e10d4566886b011e0a3414a82c1150a24d46818027084e0e1c4588a8f015e05141f6c19f0e950b0621b8435159a1ad443542698bf63362047c38507160d0c1a28935030219b460784270eaa264c09b87b70bf61bd2040c66d010221ac047889905222d1c4ee8d0311d1023e68f866d010221ac1628c0f126a0b840dc81b510a20cac441808f09ae261a040c0811a0a2262044c32b10a102061fa8b491a3e1bac1fb83ed06361ba404082030cda1964044838105820a4434d8d2f1a1e09a421a84370dde17bc2fb88d910a20e1468e85650ad60ce439087410946172468681f90f8a092401b825a87db19b414883811692347c68786eb0cb2109c218843507da323c474873b0dde17ec2f9838507162e7c378834b02da132429388d50996309a5a4c66d1a0a22641488d1f1a1e1bac32c83f507ee10c421a83ed086e2d244558acd0e760e2c378816d0992149c67f4b499a0a22643368435086e2d1c5a483390e4623a2682cd1f1a1e3412047cd1f084e264c0474d0590a219b468f84270656220c1638d310bf617cc4a08d0505c134c63778d1e9a5f347c3368d0f0dde17dc35688d8953f27bc46c4269815a19b468f83f507ee0fb4607826911562144195889913260a445a3838b028e060454f8d2d8bf634ae26b86f4953f19b42d684270f62259466a826d041d09a63368d1f181e02b421386cb058e09a44c386ef05c212cc2fd8a9e84d3347c365866d058e25041928321181e0b8401381a104d21e3a68fcd1f113234a6472833110a1349e0c185189a3f239468f83391a46349c4744ced99da0ba2693c3f707ea0fb41a088ab1a4b0cbc4284d23886a10dc36b87229a430b341794d1f968e19b2689c687162934164c980c7153f33543d849d1835607f2470c0d7091919b654f8437086219b447089d10cee341442888d5102e0a1c1588b5f1131341633688e1086210dc4e886770ce61cdc44c8a9f102e0a1c4b04a9f894a214447089d10cda10c421b867711aa0ac454f4d03886a0fb421b8d04960303bc1844ad18d0a15da54fcd13113127464e88a9f11ca2b44218866d086e23843988679050e0fd41fb83ed1a0623a458088ab0dba1532568ca9f13a22b444284d11868e24ea568c8e111ca344446a83f507ee0fb468188e915a20cbc4554d1d839a07143e24d1b81362592568c427058e2c4449b894106821b441908027070a0e1c058825e953f27444708a9f15a2347c68d8d1d019e0ba268ec1bd037223642e088349a37346c47489cb081e23842888d2105c610844c987c10d8a109c68e4d219a3623a44e585111326103c36288e1084e348417084210f8234763d885cd1a3a1c34385834b09f1348620788e1084e032c40b849d11a234743e980c71a2f06dc4974ad193a233fc54fcad1153e23544708435086e298c37a86f114e2270436186c90d8e343c47482e110d6345c19c87229a2f009c2138a8f1162345c0cf80af11512a7e68d8a9e9a3f1abc640872b11d134762c585cf0b9a17d446c85bf0b6622fc5ed88dc9a3719b44708431086a10dc39586790e4233d61438cf49a3306343aa4d17979610cc2138387070a25240c6828911ba259453785fd11b134560f082f09a270a1c5114d0d886610dc34d85889a03120c2bc49d1913219b44708431086e340439b89d09a0319b44708431086e274446a872d0e6623a463888e493a3340433c466d90a223844e8866d0bde0fd45768d0d198d32062198435086e1abc35886b50d6623a446e886b11a21c846408a210d360c042c44d118d5e340c4744d0b886a10dc6854d01856221424e8c9d11a02236410185ef11c210cc1fa808910a22bb46638d1311d22c3446e8a59182214fc68881fc9a2723841fa885115da331c683c5ef13953406470861510a1274647088510c2a23641fa8aed198e20d42f78d071a022374689886b0b1e14ac21389d10dde06dc0de86c90d8e24d42a886f50816023e04787b09a2717bc688c6ef1a1f0fd41fb843507da10dc36586c511562b344744d0791c221441fa8aed198e17bc6838d0d8dde1b0c3628c8111d1342e1b487209a0f20d468586b10d6a341a685c1d711c2214430a88d907ea2bb466385ef1a16272c4744d0b884e0fd41fb843507da10dc39588d50dde1bd460b86890d961b2426882e105c622ac3db81b7037a2b343a9886b1a1302bc17b4d0791ba07dc4354d0586720cec64787229a071b5c3928c809a0316ec6084aa7886a10dc5534cff89aa2352571c2cd15c533f61a38c4a99f705941b7808a95872b0c41f42f983762402178c2f90d06)) (q (ReplayFast.packedGroup 6 0xe1c17083a704bf02c412f4b6d9a52366c2858807131620840fb881b0d66206436b86b10d021a0c23486ab093635644098d51103a0b8c22080c3086a0e9c5b68cd3074611f40ea8d0f89ca2d12669c3d707ba0f14669805896db192c6b3848f0e45142e69486b30a16129424c881894831274549450b94821274359850b11e619fc52688ea9483142c1018d290d06208c5208b6d190334a46cd86e3101a1b8436f8d5c948334a46cd8a410d6a202c28588230cfe34dc41089ef103a2b3e29b8d290d6a202c35988190cfe1a0c23486ad0d4e0b5c16a82e31022030c1dc8aaf93b611f2516c6a9159d142e5578c810a16290435a8aa48a17366c52087290dae04fc341836901ea0c446178d910a1628b40914c81948234a45a64b45801a005c6c64aaf94821acc19888529483320424c8a41190234a424e880e948332045578c810d6a34a46878c81093a2d14694881b104634a440a85371902366c33f868308d21ab4682880d148216cc0a18b250dde1bc441085f30bf6132c21a8964968b2d146408aaf893a080c6948aae9a1f12744054b45990212743548d290d06206c17081b31012187c50f8b4499031acc6948819094a1acc3418c811b361acc44d88eb1a52206435884a71686343a69ac43907ad2b3e3088ace955f2abc69a4d9d838e217a6cdc6af1a522094359849d11e900be18981f7005e2f3c63a83089b330c4c0fb830a8edf1dbc1ed4a8b88ae2a2a6cbc1f713492a8636f8aa08a170e6438f80a30a16022a6cac1f7134a08c26c9c3b9039a22da6c8c195031e022a6c7c0f51341313e2dd8c4e959f14dc2d98b3b159e19cc33a841b015211724cac6a9039226526c6c0151021362e1a1828d070936260068015002e1f626c3c2a5124536160fb83131aee022c3518d838ca21fda6c0c6731aff02a433a4d7d8c3e15aa6bdc6e11a7135e60fc85849aef326c4688898933707bc4cd4d75929a34e26b9c3390c5235c6274872084bf05e412f40a785222f62017c061062607dc1858309192e00bc05381229adf16dc4f34ba98b9a2ea23fbc5890fee160a6b6c5ab07ad35ae4f788f11ad316ec32285869acf192c29e85889acb251c1144d63866221626b0c60b0ad5357e35886b311dd290633f868305c229043774c978d4607dc2c28c9718e9357669c8d3c9ab71b7c4a64d598b6e14dc4f38d4f0d4d1eb62dd8645190a1acc54988f303ee1b5c392898b0b0e315c1bc83c9054a1eb26abc4e51a8535466a889030b4e23226aac4c91439354e1b982d3061935462d585a11189353e0fb8c75179d174e2e983249a9b07cc0454d4b8dc2352669c85689a8f139426e8cb698eb0b5c63a4d2f8dbe34ba585cb0b092d04b605f812c9a8b003400a80170fc1281e50389129a870054006801710c93506519888e9a7f10e433c4d3d8d3a1a4c4a08987137b030c4de4d3b801a073a69cc3b9076a0ffc00a8017073534de396864512fd34d634182e09a67005400b800d0fbd33660bf8cd89a631ab4272861d131934be325897e9a531a0c5184d25893623c2691c9d31225347e29d86a69a3b0ed4310856693570b4c4d54d0f879223bc53788f09a1b250c47b4d058dc63412685c0170f91341616986a69a0725744dc4cff899228ba5b3c8a30c0e2d9a39dc0570e7533ee519887a99e316c42d688c899b3032c0824c81928623b2636c8d10e3e1c742858c678c92022a617c043008a0c2a613c1c910b130460a88108970714dc0e485689697098c60c4a41836629025a4c1d715730ce41854aa7817e131a0fec1a703f92a961988844953f13945794a97952e209a540c6a108ea15aa53cc2db10c929d628d84af09f929062f7856494430fa41c34945839214dc4a249e18cfe2932040c08119f525d60408974936b020467849a581022a924cfc08118cd26260408c2e91d3020463640fb810203ea3d6c0810f59239604089e0854b0204152400d8102003200ac081002923760408988853f020414f430381020c0a46cc0811369005e040801691ab020453c40a78102029a468c08114e90dd60408374917f02044d248998102267a441c08115710a9e04082a681170204045486b8a6e18544dc48518dc60b6452b4835836e22a240bc5b70a6e280c4f38ca88f8b029405482308f0712fc353474b81ae268239dc17d14811ba6599885d0c2a243a21bc515080a1462219c0d7011f0b4c1844081811e220c0408d2511c9023e21b8339011e226404088e5068210ca336c3bf197510de0478899070e05f40c28817094a23520c3c295030d10d60c68b828867348c474443183420c721fac4471695023e0408d288113031406687528103020446a808f1132293c044888281030204474808f11321cbc1fa84a5102d0fd604088e9011e226455388831a1621ac1668435086e1c8419c8c81134e0bd446880d71441020604088d1093231c446a40818d8a19b404088dd07ea2a7a040c081117e19b431886c51772128c46a40818cda18c42ca86af0d8a023c44c8081077e32d42bd8ac701ae075c177833910d6109e187830a8103020441a43f78dde17ec160c321070a050c37884b31669023e336808f11061b2c54f82c111ba0fd60408835086610dc2db85370b010b061fa88d90582023c44182c70d9619b41c086eb010220d432c8435086e1ac42ca86ef0bde17ec2f988510392) (ReplayFast.packedGroup 6 0xe2c520838719022fdc1a489268c6f29dc244848d0d0e1184215870f0e1632440c2834b0c6e0e2c28c84371a3529de4608185190231fa1e8c3d1152210b412f43d196320f44387834110fe310c44243d18d0e1b4424488848533129c076c78d078e03b427784ed085a0c4c24e88ef1182166c0c28acf070e0ce41a487090616075c2bb868d0a620b8c57b80cf0a36134c51e425f858e0b8c1708027058e0d043688321170a097c1c240ed8f1a0c4c1e380ed16320b4c1e840ed8f1a0f1c24e80ed127629040c28bef06820d245978519086e21fc4428ad30886312453b40ed862626a407682990186034c642833912f20c2c3e487e103ae0efc2cd8c52990b271417140ed801e2374076816d0116023463fc38706960d2421b8b2f17d61d545f7870b0c6e1eda14cc2d306260a6419c830685330c4c101870f0e221b34367842f0c6218e463f812302da0e2428c843701360a6263fc31313520104030806501160dc44bc87c90fc20efc63f4c6f877e0f62456c39f1159308e0618c22980b30bc6a6830a8533321c14c49df93be048a58cc88b0da22c625fccc7111e50b3e13d82ce97e7061426a8a2194462b3c57e8a20979f315410a478d878e0bac07f878d112e229c416889d1142167424e889b09de129c44a83bf14ee320424684870c721a1c23189ad02a21dac5ccc77701cd2856278848c8f1b31bc1e3878d11ce210c4868185159e2bf41c58387051e0a2424e84a70ea223d446684f102a2310a3c6c49d078e1e3441e8833106e061427784a712b620c46408a7714820e1c48b84370c6e2e623c6c49d05d62f3c277878d069603fc0c28a23165e0a3c602478d89de26b463f87110d9a1b3c215878d030a28525e7c8cf030a2b3c511838715fa2fe250ac42b071210dc50a8289077e1eba50ac389086e146414787448f1b0a442d68bf28d0718442df85648b4731c44524433927623fa1e8c5a3060d0f1e1e88313078e229c44e849d113613bc0fb8a150d0e1b44244843310f5142e44a83c90b4e2f3c44f43c787a207dc28588ff11a61fec341849d07920f1c47d878d110e2c461638a3f8da20d045c2894102620c823c6c31305a6023c182811706720e1c1c28287051a08a45b681b313c1142e1e8831303ee142c34183c9179e1e3440288f5119a241c1e381850b4e24441c5838712322fdc21a828d050e0ce46108d991626045c51f478d83ee142c34183c9179e0c4c0c28b85070e0ce418282d30a5b01d444442378d220c84192852d067a1e3411b450b81ea142c6cc8179170d285627781f7135a1c2c19c8629060a1a8c3fb4683862607dc03485bd04a208c40d9828705c20e141618a148a170c4c0fb856f08fe03d42508a1b1b320c2463b833905860e141c382e3050e05b40c680c3192e048c2dd804900c2006428587c887a30bac07f8683112e229c416889d18e22b3c4528afd093a129c355889b112a13bc2d88c81180a05cc5888bef086e146443d87b105a61b743668bb9135a0544244848d08be0f4435389c90a6e227a602cacf15fa301467287509903060c6524c05959e1a2434382e3172a12243b98c048d071a0c637c8ff18bf234c41c8b9f973e2b3c57e8b6d07160e1c5fcc28f161d2db60b881810ea12bf666a89e0959f0b2c6374aa5865e2152341c4a70d0529061a58bc88f5b10ac57e468385d61a0c3d688e7108623344898185129e1354511838702aa329c1448a4f06bd1eb63d68c7110811eb6638818511c62c9c677890f036606ec48286ad0dd2287a341c6831482239c3d6884294831aac0c28b2f170a0e2c4158075052233bc4448b33111a06cc50f4683865e217c341882693c333b417046838d561a0a3d6c8910edf24ec49b8b251282288c19f8cb88d07213c0c28cef164e06cc0dd8a9710b62ccc50f450f8a1e125a33fc94110f9142e2d58441051a1dba1e3c31303ee16ec2c286a30612059408b8d86857b1b4416383410641028e29f8d78805b00b43588d29103e12746af402d805a126405142498eb60162051c02d0d6634a42528818805b1ad401680a310de278443b402d857a127428581f7057a028c6cd8d290cfe1a0c41187ad103a27bc41086450b76317c1e38587190a2e6c2c1869b0d462904468880906e60de415c82e10dde09240d985ef005a096a520c723092a0c323d6c0a31a52208c6408ace8a17142c15e45a3867224ea2bfc3d90e260162285c50b1a520afe24e8806857b1acc285883703ee028c4798d291032366c33f82bd06e622146c683c9179e35ac47642bd9a521acc6ae8818827f2a9443140a3814634a435a8a411015028e6cd86d70a161acc5b682bf0e520da469b897f062204fc3148c2f066236441cc82871b2e0af40518837107220fc07a8cd117f20c2c09186a30d320b5c3e6857f094200ec01c88310ad211042d1883a8d031a8c6b78d4e857f2db424e8b6d0dd6142c6cd86b30d0219fc341889b119e23ac41b87ad11e2357419c837306f2221415f88ed0b42363466988c09b1b01a42de82511b0b06cc49b42bf83ee0c4c29b85b7179e265415f8047140603bc0174d5d8d66142c41b81f70626366c6cc8c2f140203bc07987e11b0a2b244294b6d9a522d3c6948d9b16da0dcc40683390a16201c40d86b31032205436b86810cfe1a0c23486ab09363564409881d0b4e334e1718321070a)))) (q (q (ReplayFast.packedGroup 6 0x269e07089a69b83306c6dfccd5018a2b2a56bc1d715ad30e654e8926934f30e44d34dbd895e36ee230848699bf14e466f4db9851e36926dbc6310b2e15d2051c5370b66287c2b180a31b6b00f41cd4b998e9a2e6252ac04f14a936ce34782e09b63135c3784daf8bfa15426cdc8f301ea208a6cac1f7061917a62f481af0a852cc60068017166135666ac88469b1f053c0a589c505e935de2db8dae9ab3162c2ca85a1111636bc4444cd78386335a35fc6ad1ab1020616980808b271afc2c947b38d5a1eca09dc263027531265978c4899df1acc6cd443f885e10fa66bc2d519ad314e35e8c52999b0c3c6ca4c9b8d6e33ba3bfc6b70efd00be2db802e8103326c0404cb58d7a32d22c9c59319992a460088a90998f0c4c6bb4a47805a291a341c6a90d050abe35e82ae92c71ab44b14a818622363a34bc697150125162d98944970716dc5c1410f85aa043a435c5b310d533060ca8cc08f6714ec3d948b1805a22c2547c02d151d0e2627083888ebf1aa43af46e98a8a1ba24e8c619198d09ee13d89d094b71a2417149158626162c48a8a5b1aa136be29b89949b5b01941144dab85960b8a6d4c5ad042511263318665080e11226d3c2951b4b06041c54da3853a022a534c385070e0a541468a689b431e240f34d0b8c3a2ba25bfc015001a342a0bac17516fd2dde5bc8b769b3f015c1094d9d8b8a0a9463d81f3045531ee2e282a518f6022a6cdc589077a122a6c6c09b1af3024c1ed40b981720ca26b7c6150cf935ae02b85b104293596203851a997b32f433c4d6184fe195a6abc26d0aed344e31486769a2331540844bf583ae012411643a98f420ea2541c5390ac912de049801f183110ce0d98a8281db12dc45380ed10f223fc219891309aa23fc16288e705c62f2c54289870de20fb4364834317e930de34e86e70dca344a5fac185159e04ec1c543ed804e22c405783ec94ab015461e4433896e229c076887914aa10ca1f6c385070e2a3c04b826107d9273e1c58afd139d29a60b884088eff18c45fa44b7896e03b4437889d058a0d1c54288b1186e0e141c382e3015e067c1308171012e033c56e475f8a7235822d1c5390c1629a225bc4b70b4612dc07688631aae12dc24e889b01da218c27781dd151e26b438881d70d0e18a424383bd0ae622842c385bd112a12dc0768863093a226c162889705c60b846ab802709de2a3c4588711033e038c072826f0e8e32043b344b781da12dc6888d28896f34446b244098ece1d4425b89e08277146c04d876b0eca1dfc3af8127027604f4067840900d93596076886904be2184197884493db163c4f64d5f833e07a2669c0d119a5314e2cf83bf18a535762778ba09aaf0d446a7ccb910f51ebe0618934887f2bc431d87af0fba10fc3aa4d4d89ba34e2694cc7110ed33be3188cee88e30b6c2384ccd83c22b525e1c26104ca2f0c1794c5f84262eee5a0805a83bb077462f438989ba355a0eec49d094e03b41c4889710c620b444d889509de32040ee835906ae31fa0eec4ef1902246c4d689c50e22077407282f304de134c5f54389894e12740768ccd106620a441b883109de0d1c0c28bbb0d120bcc48e8389190210dc1308bea999b03b46888869173d07763878ccd138a1c442898ba10d9a1b3c179843b03b934660bc8d189a2734e423e4bb78b0a16040d38bb6953b025c54e41dd83ba1eba383c6910e0e15da620cc410ecd2e5e5928b9699df15dc3428b1499af07bc500853b19ae0c9c0d84ced9a261222669c0d30fc509460fb85b714060942520ca4111090a662cd83bf05312be657c87c88533238414c4a9f89ba2a7a65cc32f109132960a88488990f31541094c8591022e7a63fcafd0ea115564c8855498bf317c44e4afd959e2bf2624c437122e25925fcc1bb0fa52fbe4a0888497cf13bc2444b85881a1df25a4c4d514c52b4e36e86ab0d4d2a7604d8518939f0a3c3a8478d8d1a0b821e3c7d50c7903b607688a711fe0f1c3c6849d11ea243425388cd139e243425388cd077e29842cd88050626035c07780f3022e12342458be509e21a2c2bc81d7153a36745694a9d921a23341df859b100a239c114822f050e0a9448885c70882259c65d862b0a8a300c2068a9d18b1273e1df859b06260bac07f8185159e0e1c19c830b03ae15e4346868b0a660b8c243848b019e13c44e74b1988c602bc2454af7833e15e2569c7cf10be2a460e08229053a0aac0454a7795f2006208dc1f3045103b6076889d078e23e43c683130236035c07a80f3022e129c47587fb1186166c1df848b17ca1a3c34586310af223ec0eb82a51ac9046e47c849d094e2b4c08d88eb0626080c17588c30b360efc06980d1053221945488a7703de2f9c1c24ad3894e23ac469831304060bac461859b077e2b3c14c84f509ee29dc5488387070a05b40c0812300920f6c1ec8403005628f42bc83ad033e2b72548c3390e12302c1854a77959e0ba417080cf0d121a341648c910af20f463a3878703cd03b607683d109de18de24e889a87a303b41e388a107a2035c07a889b094e310c44a43d181da0f1c450878d0626127444d84a7112a166c1df8299890e1a1c345870f169215e2076c78d04060f1c14c84a701da035c07a863709de2fe214cc78d078e0a6406b80f5094e080c1e8863709de290619788528c6f18dc46d88c7030a) (q (ReplayFast.packedGroup 6 0x53c1a981c9055215ac12d83b900e2264c55544458eda2434240890908ce0b1c17c883d005a1b0c34e86930d3e1a6c46d87ff095a12ec0a7835312820b844c386ef181e030c0d9840f12ca11f42b28a0f13860c8404683a30b16231c4398339088a22641ee8053103d1db637086df1a65120616382f9107a1704349869b08ce251c2b244678d86257217cc6eb0d861a6c10182f908ce162c681895a88cf1bac17c86c30de2132423382e105d20b1c0618c371115119e37582f90d861bbc2f786930d3606cc2b584671b8e222a233c69b0d261bac17c802d0d861bbc2f781b30ad60e8c2b281b50de2103c264854504061a7434f88db058e250406183b117c6231c2e4890d0cb2053c1a984670d22173c3b687d10bfd119e0da81b9081e00b405984b119aa1d4c3e9875108ce173438984810e150be648589010b520be4361869d0d26155417486f1074626f2719c961114126d64da8b7c9c632bf43d843f7858e1b2c1fb44b782fa032c50c82e307160d2c1a482c905d212dc0854dd991b6032c0be8a1906960d24538838b09ae133c5cf8d73966a3762675c0cb02fa33ac2044c1b98d2306a629c6b10b360efc6b9404f8b621acc0f083bf18a62dec530857b09e21a34299853119ee0bdc13880e3009d38be2e786909c5b06d416482e0986f1ab461b4e2b818a36aa714c0690b7a08ba713c4b10d21282e29b8a0a93c71bd437886c71326278a6d7c02d058e1b4434849c78b76325c512404f948a25943b3843b0e8e013c1ed45d988c611845e08ca31b5d03a617b82f302a203a2190c353004e271c190870d0bb20684058878e93870d4c013835113862b8c4e3870d015e067c57743279b1634b46d28345064d369660789931a5a259459a8da49c4b37bc170464f8dbe193a711c1d7151d07460e881a70fed30561d88c150ad538864048e1f9466211a70ec68d05c5357e1038d5e9c37009c60c4ced8d7233b270cc0551c2f0a4c1094b938da22e4a70ac6210c1a2bca709c645193d30fe0298c3e9c2306cc4b982329c1f24dc43d4d9f8b3e367a6b9c0e1134e2f946b9848c9b8f1b946e34dc588ae19ea5d4c3410cb5297e6e2880c8cb71b143578a5f0e1a0e144e5865b17513836277848c8e1f206c40a825f0e1d371619788088e1f20346388809065e208a1aac6ef0de2103c6e287d2829f0d54190814f0e1d343e26e8d0e9b8713443d84c938c56370a193c993070a0e1c0b88b3484fb324c45b4241864e09f41204df38bee336a1a9c353063e09ac3864de18c42183400a4cdb99b61bba313c3f107fa189a6c1c489090e03943d64d6f8e161c441318bea952307bc5484d1b8b8235ba470c71d0d3e238418649d58b762752606c18b0a2a0554597851b0dea1bc420386c712c92d7e0c584d516be098c4c986f50de2303428d8b2f080e1b1c0aa8d1a9af716ec52c4d2b87721f2a608c1f51b052f8e23e8d5b1af61a9a2a1c6df17c512fe28684bf07fa150a160c6cb058122c60a988b09713065c6c880ec96f71acc1df859b0af129ae0dd82149363051c608448f908a26c424786b510a60384427870516f62b94288872b10b6061c6c58c0f0ed61f0c53586ef0de217ec7068b88891f11a44d88381109e34ac3a088550cb2062c1c5893f1c1e0ce419d8adb01ae211c54e86e309d2125c24d848e9a571cac42d8ae51b16303c0c3884f02fa264c1c58d2b1711123e2478de1079533862178ce10c7926c642e89b110892dee5bd884f10aa37cc49f4b7b909e214c42a80e10316383a572c34516f526c64d88855109e24fc5af833906762b6c4238a9d0dc62b92549c0b30d2106be00981af02c7058c19449b190ba26c454985110e0a3844422885b10a603840c3817d1b16213c1c58387068a1dac3e18a6b0dde264c6224e118cb2213c422885301c205f4707c10907160e1c0498343068a249a706c461095e1222535c6870d9213ec24449b1908a286419c833b13621b8c423444f8dc629ac2274e0b8c2619f2559c9ab01762acc121844e9c1307dc51286a30b09381e07088f2950718345414d2b988a34aa702c69f0e45380e26a8a1c81730b6c05c4abd85ae2af2700c1a10e91378e0e38de29bff17140e483b1155137f60e486150b82267449c8567077201aa6d1cc731b4608aa6fdc0d709d212326e5cd391b9535a60fb8d689bf3070c1154d4b8d5a1a6c6a54df78f621b246164df5833e1d0a6f9cb5f086a2b6a634c1bd18d12bd60f9837906190a9615282ad001e001c00887ca95db2bb457a860710b5281622b8a049be3186442a465181162344328871c98cf23446334def858a0b1c43049a78d82269a033c06707c137b6284871e9b831d446e089269bd70dcc1824c63883618746314de98b2a15da6f3c887067621ba2a1c5430d4d379619d88769663179c13f865287ff0ffc00a8b309bc701bc12d4dd99bb2042a6f0c6450e45377e0aa8ca496ab051c5aa4c678e561c7c38e850518cd058e260816294d729ac38e4ddd8bfa1bd2675cceb0715376e60b885683db2c7c36288e2836307b40d84dd98126249a6ebc85b1bab0cbc4464dd3900e374640a8b9e9917003c00388108aab06ec2aa4bdf89de2f7a21bc437191614625d4c9cb14e2103c2578ba89b9f1b944a64dcd8eca1ee42264dcb8c26158a6e4c6e70d4d371e3738d389b8b17346e1c5310ae9) (ReplayFast.packedGroup 6 0x12fe0088007001e1f3c25f876f0ff61c9c36b88590a9a1fbc51587fd0c3e1f2a3f7c01110b21fbc3f5476f802221643f5876f0fdf1f9c18987ee8edf0044003800f0fc621643fa876e8fdf28cc64547e986621fa225fc859100612fc3f788a10fd6011402188f906160ce41b488050ff224044f984a50ff50106020804305c6030c09189ad03321fea480c2c711b7004446d48f990b20b1c3f5801111df0c4446dca31191512fe25f8011191628cc42c48c78082010c1c38c23128112fe40180450fd6010c42c86cb00820044003800f094a219449b86ef0de206cc20784cb097e1f9c189822919ea0c2a25fc2c702860b8c01687f5184a12fc5928965016638ba450c8030022001c007849d0932322c4e9886490b31fac042808300f629b402180451aa62014008800f000e0b4c18683610fc6023c3fa88a106262162450c043008a0044007800705a60c341b087e306720044445ca19191521665cf87e6907b29b419787e8903f0b5466842f9982e264c49a8a85019e031c4f181b709ae24ba099c2f90266129447c42a185423322190c6d1058e00b44a08321126d0be642c88db103e29ec45082f912021f7c4778133093223e23efc0cb005a25841718a1904c61a3c6ef8cea85f3207c065883d121229ec45087df062e0c6452d82f8907b207c0658a7b11420b8c344881f0dde236c50c89931c662d5462247df8fbe20f453d88a1103e032c0be82e90716082c085485990b2242a439cc0f132634b471847df918e1f7c4458a7b11422164485813311f2207c46d8dd9121a1264477818714fe21cc4d580d701962d4253fc02d058a2b9454280e11b1624d417b819f1c35231e3ef888b026623e442c890b14f62284101881f1212231c4808dd9121a1cac24c84a31bfa123c16983731932280455948c7903e231c3448a30918f2164485881f11b6231c4f2c0cb0bea17f471582e305d20b240de892f099e298a463c8590dde242a17cc81f026623e43ff82f90b8237644868c67057225744f24341858e25041a0893690b3216446387df9466207a1a0c3410fbd29ee40f80cb05c621641638b4a84931b5c1b487290e3d04ce0998909049220f45af8b431141270e36889c2918f0cbc44547df8da20c82124c7df12022d7c450818502662424589881f0492132446d8a69086a288c131849d081223bc27885148fbf04cc4848b571216092426e84e51a66182c4eb88c7088214e43548b13103e132453d8a1d02da061445083150fbe01241ee83a31a061d7a3efc4dd09ca34cc23b875f0366070c0e582e9150a1f7c0618a7f10e52d5e12484c919c62164589881f049213240998909065622840c284a7143a231a589cb131142032c17182c716ad2c4e4e9890b01960b8c1638c8c94531d445898964849309244808a2912162e5c40f80cb1466222c5ab832d11412e5e24e88ef094e2e5c46347ed88821fb46ae84ef09a6146464081730c6a35bc3324b9791b604cc48482491202380c4508a29172d380e0c28a23086a2fdc14684f1081128a609989090bee0ed626a86f48493092448583b5149e222a1dac3b5145137e601682c7130e1b2c49b84d10996303c34883eb034a14d25b8c3ab005200ac17346ed8dda303c4e586f509a21ef45b84a298492242c0998909114228a41d888c7030a380a620c33f067a31044c34d7d851a0e0c50e8bf7099605544b24a299142092448582f9026614443a086ad121228a4016847d0d4211ac2348d7d118e29ec5288859088203b464e8629014e198441e85ef039215aa6bec1331212129c40f818b10b22c9c41e85c303922612124c6ad145237e441e824908fa1a8442c8d63839235f2124cd63114237e4099890911b60e8c1d888c714f611041ee8859065e222c4a0893b14660cfc19e8435019e09243a849818386260208acd91022a25ea6fcc13312122d0c6b188a09a0708942b14ce780d20c541194b1398d22c4a5a4cc690f612aae1458bd894532aac514888a955721640618b4915552d5e0bf81331212236c1c58a19096e0b8c0c3828d16ae0b141af4ce3930e222a646c32d1115095612a803503a530e618782b70e5a2b644f88d9119ce331a61bc0611919309e0f78df897530b1c1924b979ac6242a099c13311422d7e42c83311216293c5a5c32b111512fe6128b96826704cc28883810e0a00b4076881f11b612da099c8db121a04cc40f83e98196283a099c65911b6288c0c2893b0672098c099888b149e0cfc48589cf0dae1c9438f84e9187104ce511893b04c6061409984bf107a2bf41f4885909aa2aae197890a897f1b8c43982d306360ce4288802d198e1274189808d00fa23bc4d58a0117fe035c28a894f09121324485845f0d561c945b584bf0e3d283e17182c905d2062c082810b070e0e2c0a88093003e2d2a099c13312760cec445832f10b104ce5e58a231276236c4858133030a13545678993027526f6392898c8edb16fc4dc46ed8d92132c376417b82f6338a2f5c4430a3512ee5af893a89030c4c16a81ef1b5a331a233c02d06762f2c1f641338d960cec1668132888b0b340a18a8507da0b8a1dac32b10b10be617c883d0d861a4c34d83b51116371c37785ef184e15aa1dac445076a34f2222c2c705f220f401686c30d261a6c46d876d121a119c2408909088a34cc2e585eb0dde2ea42fd88a110b2))) (q (q (ReplayFast.packedGroup 6 0x250449b8a33004e031c40d849d11d62b64218833d15ba129c0cf81a516f6230a218cad9004e369c1c28387051a04c42188adc95b30cfc0b88386958b0cf456f43758fe21fac1ba88c7854a231a55cc4b91a850df61e685b904ef1c7438d86751b0205a41ba827711060df2559c9c700ca2262550c899073129661b48a58951b0c4456c4a8b926e221a3ddca8510dd11263dd844887270c541c98a4311a929fe3188595077e302c50f4a798c6200b45c942d985b229e253dc90910a92756189890c87db0c4c0fb89d4802300441f64a6f865e21bc6f38a9494db273c57e8b6c93eb08ac0fa808a847b27d44cb8de283630b6411e81b094cf0ad42b64a5b88d21a9a08ac2d905b60062003c007022929660038c3894af001c5c44a3f800e36d2516c0071b4519460038650944b001c63d40a3800e028a505c0071b3922b600388ac91df001c47749a5800e3642445c007111525d60038c6c9003001c400402f800e00ba46ac00712e9234600389a481f7001c07d48bf800e2a32457c00717a11f9e00387e68257001c0954425800e109214fc007053d22ae00388ae8737001c1cd43a1800e0e821fcc00707f10fee00383fa873f001c1cf43ef800e0fba44cc00711a9220e00388d086eb001c1ba4835800e22fa417c00711311f7e0038882854f001c153408b800e022a3e6c9d3104119fe446832b10b514de1e08b3c8a3f0b9440883810e0a1abc25280ec85cb0b94512884a85cb147c3ce853714c6030c17289870fb21ab433f451f800e00b426485370f9e1f3445686930d5a1f643e587df0d92132c37789ef10ca17bc00c849909461cac3f087c91b7a0efc1e687eb0e36220c28f86788fbf001c71584c90f9a22b435687d91836305c3ce8dc3000e13243e688ad0d5a1f643ce886509321f7c3f047cd81fe0352172cc171c56270437886f505c20b9436481b719b919fe00383fb07de0fe44558a2510961f3c1cf83a10f3a0e6c4568d05099220bc5318a851c561bc437a80cd03661b1c36485ef116e1f6454488348a6f0e0433f879d109614dc35687d913ca272a29bc00710961e7429b87e114e2132424c88ad10ca030c5074537800e1b141d0879d07360e744e58cfd0bde29c441784c9115a030c50782e910ca06cc25188b70f921f644f78b5300321f345058536944b0e0433fc6ab019619fc00387e301960e7c1d0879d096e1f3c6828935105d143e07a849f0a1d019e2e2845700cd287e1df859b0c6232d406b8ab90efd14de2dc81f70a6d282e2d3802d077e0abc29583a70aea18e450c802d0e12121c3478463188e0f42470cd7111c115be324836b0e4104be043812e84f315bc13c4a038ade35822f4c56f0bd127d62b78b308267384c09949f39af604ca4f4cc11026507460e8813293c7282c09945438a8604ca4eace290265271e4e38132939b275409949978ade2c22328c6510265262e704813292b735a4099494598c604ca297c52f0265248e6ca81328147028c099491d99de04ca486ca250265242e6598132921335dc099450b8a1604ca128c251026524065db813291f331dc09948ef9b2e04ca340c68102652396516813291b7325c09948c7951604ca450cc4f0265224e4a281329117361c099486b9b3204ca42ccaa1026521466978132907b265c09948179ace04ca35fc6bf0265201669b813290072e0c0994801999a04ca017c02f02651fde3fb8132821f043c09942cf8ade0b3a3ffc85102651ff643581328ff7205c09947f994ce04ca3faca0302651fce50f81328fe3262c09947ef967604ca3f5cc5702651fa653781328fcf239409943af875e04ca3f2cb9d02651dbe5cd81328caf2734099465395c204ca326c56f12b5192e52b81328c8f2964099464593d204ca320c893026507ee0fd813283eb07d409941f183e204ca0fcc1f90265172632381328b8f192c09945bd8c8204ca2ddc64d026514fe29f813283ef07dc09945b98b7604ca2dbc5b7026516d62de81328b6716d409945898b7204ca2c3c56f0fe107fe2b781fe8b0b15bc32942018ade08022c1c589026516062c381328a7b160c09945378b0a04ca233c58102650f363228132879714f4099413b8a6e04ca042c56f0799020e2b7865680f715bc2e340478ade0f2a022c923026501062d98132801f15bc2e4400780820b1400382e30196003a008c145070d003e25287e4800f001c40187e900f5001e02082c505c206cc03d876f093a1fe425387f30022001c0078865008a135437886850f96011c0da819f036e1f9c5bd87fd062a0aa44fa87fe808f010416282e105c6009c4c98acf09aa1bd437886c70022001c0078c710f9e011c3fa88a9125e013c5448d2d0ffe1ff4537880080f71dbc24e87f90022001c00788650fc601ec40187f500820b1417186b505c2119c48e83ed030a288c48b84d5027501ee041807b010a1fd402082c505c60b84233883c82772b3c09d476f80820b1446d454d80ae2b120c4c1891a2112fe527887c85cb0334172404381ba05dc082404190b21fac0088007001e12fc16380410f9e0da44778c2e8083216436884bf058e1fac00888ef00860114185833914621f9424e80410ff112fe42c831b0fd6021404180450022001c021800f0fc612fc382837f061a0b0c51f44bf8022003c00387e310b21fac0228043097e0c2c19c88c71115) (ReplayFast.packedGroup 6 0xefc42a82a111f6185445b85290d361a8c2ba86291b6600dc41c81e110de075c32786bd088a164446183bf18a2122c27480d70e360c3418488ff071a07721ecc0371072078443781df03ae193c22286bd0b3a164446183bf10aa0a8447d86150712234c21c83e50c5219cc1ec867887cb1af41df857517ca1a2c62881531b9a1d541f28407080a1f1c55884fa87b30a8447d885505621f7c33580ed06f623821bbc2b3006e20e410383d88567193c35e8445006e20e42ce859111860efc42a82a111f618545bd857b0a521a2c31488b718a20e8c27483d7087219e415882b30fbe2274076872106ee220c5c143d98d7a111401b88390b3a164446183bf10aa0a8447d86150a8a0f6c1ec8403074600ac45b83ab0a521e7c5bd81db14ba0b2c58c82e28c9f111423f84ab0b23215415088fb0b7e0ec455481b3094e307440d43d393d60f4c57d456f8026002c06a444591ee00dc41c8389083f234c20cc1bb131d0c7e2fb81bb19b50c0e1d8800e85430e2401b883911a621ca127c32b10a908f653888fe846b0aac14e808a822726940f9811312f50116559804482870cac44340a18a56165c64985910aea1ec41378da0806f0e2401b88fb0286221c365820311a61bbc2fb85fb0be61bc44c987b10f0a1b2c49b8941019e04d45a881be806f050c4438d85006e22740a18887054208d40508037113a050c443885514f60aa40ca806504b208cc33780aa846b08d442a80a10c12186c6a186e1047a23dc01b889d0e5a050c44382a9106a2c2453d831516ae256412788c3011615bc324850716a60a12150c31514f502860508037113a215415482350e5a050c4438a3310360c5452c89f100ca21bc19c8e230451028605085c5046a00dc44e872d0286221c42a82a9106a28cc40d89590116192432786790542106422e42a1846a00dc44e88350e5a050c44388550552096c4fe8a3310360c541cc811f0451028611a8037113a1cb40a1888710aa0aa415086750cfa190c05088350116256453d423d846a00dc44e872d0286215415481c90c2a17045548d1b054219d420986431a8608e4050c0a1014a096c4fe822c84731b8447242358286221c01b889d10aa08d411c82c711ee072430a82e30196206c18a8b5e8473050c443838911a60b1c36586ef05c617f42fa80cf018e24dc4c98d16846b23fc47d83890286221c42a8929132634b43b185ef11ee072435689e3128200b446980cb019e031c40d8a3d094e127446188eb077e36da0a1c855006e0cac44e4121859a0bcc18f81d7046a0a1201bc02d07022d2c40d80ed071200dc47d81430636215437588d30e820c9c43782d306260dcc4d588d91bd60dbc1fb81f701e6331c64f8865060608f201bc12110aa111430a85c103922aa401683811696206c07682ad028600dc00982391712161c100825b00fe107a5c4c31307ed08e63568892806f215422281c90b822aa430a8b4b10360ab40a188d317122674189886f00220d0c1a28935006e08e41dc8864806f215412d8037083e219406380cf011a067456e4b8990aa018403288650472107c12d412190aa11140e485c11696206c156822b024208b23ddc8c30b3631bc4754011858a00b454282e300220bd2222cb4b103623dc22283130f7621ba222c02d07022d2c40d80ed10aa0ab40a1844516ae230c3dd886f05a60dcc6f58a1713aa2d4e0eb82af11d51eee1c4820311a60be2222c02d07022d2c40d80ed028621540d981c1038e21943dd83f781de26aa0a1c389110e1b2c5a5881b11a600b40a1831310de379c222414396a623ec1c488870d96234c16383f702860cf46d24b83910e21bc6f38d2096af171463e4b538712221c3658b4b10361bbc2f78b5310aa2d7c47b82c716ad2d7e15686ad133a170466f8065155208ac20f89fd04b52d5e443838913261b2c37886ef081e234c60b87b105c60b840638c6896a736144434b0185ae2c025a8c1a117512d2e1c4817d0196234c082820314c60e2c1c3899309ae098c0a88d72967b032c171868913ca1bba59dc13b0ed92ce62df89848753168437786850aa2154c69688b500560ea24fcc5c313f127ce2a885290a5627ca13ac27503f92cde0328232900316d4034880096631a7c66846058d5a170430285391b9e337c2b1846d038628fa589c2710c79258e35683b112c611f2584c3cd0e392a9609d86a694df1a842b54a6d8c221fca4bac3cd0e3523f62dc858087130e2442a48e5906a37b4045473b917e1a9a22bc6d9079616f42f644318dfe0e621b2c899105d027618a81ef140223441b288991346269404e80a50ad90e261c4889d066223f21c4c8fd086220e41c488fb19e621545a3838b028e234c1978887164a29b21c4cdf110aa20e41c48659065e221c163845711fe2ce436b83cd198a32744728d0c88af1c14552438991a62e7c42a86590d5623fc59c86d7137a33141c4864314de32744ba82b30cf2115c461849d0e76206a56fc0cb142129be5378854886323f42188adf10a92b9632185c504ed2b86321827695bf0cbc30c86590d56221c5528705166e1b5c4de8cc50712190c64e849d14f52b16295802d15b2102419e83ad07092a961c0802d01da29ee519881a886323f42188aa5110e29ec16388fb11a623dc4a08a69018e033c6d38ad9158a0b82218c8fb10aa369c1978887058e)) (q (ReplayFast.packedGroup 6 0xda201c4e3006d0fa6395803687cb148401b43e38e6e00da1e9c4e1006d0e36398803687131c9c01b435b8e5e00da16fc735006d0a862518036849f16a40dd824e81db1c9439880ec849f1c0c2f782de83db093c01b81ed117a129c1ad8814849f07b425188bc83db07b42d582a11066093c2158429171617bc42782d911ae17dc471832f110224dc2a783d685b31ab40e489e283db07b401b82a110660f3c12788df0b720b6447383cd0e5624ac24c83c90c8e160434d81f50fd6022a16cc1ed006e10b4215802d163e1a1c243838883db00b4288838d0e0a03b416c81ec871b10ac21483d307460e346b688de87a70a84419824f07a6235c3568803109d0f4e473842d085e10a42d3838d11be2fdc2898661099217bc2fb88e30d5626340c28b2c871b239c1508833071a093c1e6842d085600b434782c7058a121c4408869119e07dc4ad8acd092a354a150c42b08520a841e9881485b32c7c36882d887a70f4c1ecc4a5006d0f4e016842d0856127446784870d1e0e3621684290a2604dc59742a18b622e3209bc13705c5093e1f1842b0852093c2958533054222f42cd83d707b600841d5879f159e2972150c2a111ce093c29588d70a5210bc2158429005a1ab41d8838d11be16542bd86610bde32ac2b58833036607844278869039a07143ce893708da3414440438d909e18543b643898932233a1bbc93505c2009c0df42a1849e1a140168b1e849f00b415088d70b1e093a150c02d0542237c2ca824e85b30cb444042a1854220cc217842b005a093c2be859b03ae22f425182d9102a00dc1adc42d085205fc28c42d985b20ab442742d980d225c442742a1805a1674127c42b085e15d202ec435099613440c58b2f071624fc5078df71afa2cd4066875b00ba26c211ec51b0a2a026c61041458876134428d40ed805a03b401b8145101e229c44b82099c5600b466c8a33019605fc171810b05d224d434482c9003e082459084ef135a3154672835a84132d546414145806e05140eec18b165e0fa20a2c02d01da1c3c412414396921f4a08cc9d318e2209201bc389023223dc01b841f107104660a188550d5a0a8447d81190c2a1fcc0e681b305b22a2a0a1c8550d5a0a8447d81190c2a1fcc020883d0366050c6e38a8a8287215435682a111f6046430a87f3038a010441e8a3f08da2a9208cc14511d60a8401b88390b3a1ac447d88d30286227408c8afd16da0a240ef820f070a06cc0dd827111ee15ec2bb83bf0a522ce4461414383ba0e241508037107223ec469872d11fe1b140a1824f110e25044c38929081e0b1c4c981350ba62fe20a1c855126e050a08cc14511d607741c482a1006e20e435888fb10aa1bac469889d0e7a0e2c1c3823d1036082408c81b3040a06ec47b8615094e230c3dd8b7b0746316a159c59d0d621a2434689c108421bbc2bb87d1081e17342ff4119806e20e42ce8211126e0b8454281d7110e0b0c4378d53023237aa104c59d0d62082c10482e105d21a2434682c90596270400e86ef0aee135c2678c34847b0a241478dc101be26c40aa8489041636ca0a2c8d3006e20e424d88c3093a206c02b814503be0aca0a2c0371072126c461823d093a206c02b859d04220bac23f81b9036a032c4fd810b028a38ac5904175812e1e4c0ba829a847b126c4618389006e20e42ce86b110de078411e8a8f058a0bdc0a8849d1036015c2a68d9f01b206e40da826314ba2b743cf809b07ba0eac206840b0de908f601b883910de126c46181bb07a625f20eec1dd11d608f401b8839093612744618057103508f601b883903ba08f40ef88eb006e20e4469849d10360ace0658afd16ca042c08381450ea108f601b883903ba23ac24d88c3093a206c02b84450b3a1ac410881b31b3e0a1c15983bd08d2234c11e849706ee0f642bb83ad0c520e34061810b012e051463f43d9806e20e40ee88eb0936230c24e881b00ae11142ce8389042206cc6cf8855054223ec30a85290d1a1a1429988b707460f7404d82e3015e009c52e87b9089a101c20286f286ef07744758469006e20e4222859d05660ef411e849709d2126c461849d1036015c35882110366367c14386ad10aa0a8447d8615020e030c1c686290aee2554294868510de22dc1dc8477117e2f8c1bb438d918600dc41c881b00ae1ab442a82a111f6185433c843907ba0e8c45b8a510a722ab455c423d806e20e40ee88eb0936230c24e881b00ae11142ce86b1071208440d98d9f050e1ab442a82a111f6185406b8491020e030c1c685770c5219e421c83dd074622dc528869b09921c6c11e438d83ba23ac24d88c3006e20e424e881b00ae11142ce86b101ae041c06182110366367c14384690d5a215415088fb0c2a14a434688b705ee0e8c1dc847710de0f7445f80f908722f8c35388650cf21794501808305022b021bbc70b11fd0ace22286b110aa0a8447d86150566230c3b685290af10ace01b88390566206c02b8855054223ec22286150af6367c1ed8629050e34fa159c1dd093a23aa0eec4450a8a215435e859111860efc32781dd036607340e28865126e221c159878d16f50ace01b88390b3a0e2415088d303ae078443780ef1aa623fc362899306a907762228037107216742c888c3077e0acc0ee83a307ae1c4c1ec41dd86ee00dc41c82b30d7a11142ce85911186) (ReplayFast.packedGroup 6 0xbe642f82031bfe0be448342f18b86261208cc2f10232244a507c6c70dde263e2e785cd1361168e37886c7047904660c284d51276288c08c86f50de2098c24e86c711ea359411e42f18d5a02dc4c780ed0b822dac6a385a313b214e417884750d4d263e4888a53058e250442f8909126e009c5198ad91b4e031c412898f093a129c19e88f5119a1bec3a381a5033e2dea07dc89914fa03ea501c26f19c10f1e39783c686cb0bc41b2402b805600a417449eb8d5627961e98702939f2f2c61286f305120d0c1c242f185aa0b5c3e7404b85e20bdc1a2804a9373132c39b425195fa1bca017c02f01de09424d8c59b17b5267e19d80109187163c461498f804e0e141c3828d02621ef4700831c8827158c209867292eb10bc4ba497d966e022a4b8c4030e052596277829892b709cc38e4957867e2f223efc7df0cf124ce0c9819b011524be05b8b6a9257020c493c07f08b9249614d821491ff0efc15788fb83ae2fa4114457d8b8a15f247bc42d0e3d23ae33e87150ced14d60168c690a960b2c34880b305c50fae01686f7159610841f588690a6a2a4a473c40f0b9a1cd22a6c3e30336064c2a648e58d5a337c6a448e39466294a3d4c7a90f8522ee36f88ba91c31e8437b48df87d20a1c3ef8385089a2eba46bc7490de5234e314846683db07b46fb414383da050a20cc1ed083105d60f6817490e707b443940a183da0282008c1ed00210be60f682f8919f07b459e43a983da0ea2461c1ed158922f60f689e4896f07b425b47ed83da1fb2193c1ed064d1bb60f686ec916b07b46fc48a983da28a244ec1ed1c05225e0f68c40910f07b4507404f83da013a2ecc1ed0bb122060f68b1a86ab07b41aa474583da1d12437c1ed1b490b060f682c090d307b4497486583da29a242ac1ed14a910260f68408909f07b4493483983da2fe241ac1ed139d20ce0f68bea903707b45cf481583da2d623e9c1ed1a3108de0f6823684bf07b412f47bd83da2db2025c1ed00951eee0f689248f6f07b465f47b183da328a3cec1ed131d1e360f68c2c8f0707b461e476b83da30623b3c1ed18511d960f68ada8eab07b45e0475183da2a6a06dc1ed01b51d3e0f68bd28e8307b457f473f83da2eca39ec1ed161d1ce60f68b5a8e6f07b44b2473583da1f4a1f5c1ed07d51cc60f6874e8e5f07b43de472b83da1eda393c1ed0ea91c3e0f6876a8df707b43b3407983da01e237cc1ed0ec91bde0f687b08de707b43a846b983da22a2337c1ed188919ae0f688b48c9f07b451e464783da28ea1afc1ed06bd17960f689568ba7069c0ff456f8012004c0e74223921607dc50d83c8829716ac418411d8d3e0d9206ac14b173102de36d86d90d361aa469c82230d521b6436d8d390d3a02dc27280d4816f1aa436c86db1a7215bc05b8933002a005c08e456f8db61b6434e8039001a147e272847c823b147c08e87e2898b2bcc00a8017001a147a05bc6a90db21b6c69c869b1ac602dc26285c31099131636c86db1a721a6c26240b78db21b6c69c869b016e131637c8c60816f1b6436d8d390d361aa405b82238df215aa05bc5c10b6e1b6436d89330396070c10d82230ade03fc26284e5002a02dc28f8a9e8adf1b6436e856f179a28cc687456f8db21b6c69c869d0d520356609847c816f04742e085b70db21b6c69c89330dba1a7434f86a90df611f4262882101aa203405b8a790612202a262c6d90db634e4499869d0d5211f41ec849d01a229dc3f0411d8bca1b6436d8d39098a047402085d30dba15bc323864f1119191e36c86db1a7213142c586468adf0f642b746478c8e07b449986dd005a193c24e87ed1109193e16386d90db634e434e869b0d52250417080c3036611f437b856a8c8f1b6436d8d390dba1a743548d0f146e20322f2c933070203fc2b7820983da08222b7c6d90db634e434e869b0d520f4c23e899f0ade187445b80390662073a2e9c69b0db21b6c69c85e5116e06cc36e869d0d52174c23e89371799174e061869b0db21b6c69c85e5116e06cc36e85d3126e21fa2e9c5d30bcb1b6436d8d390d3a1aa430e86f7002a005c006847d0f92129c06a45d38d361aa460a411d8db21b6c69c869b0ba6184445b8b4d03661b6436d8d390dba1a7434f86a906621bec23e811d022200e40e781a7061238922e9cb4d0db21b6c69c84c5094e003a262c6db0db21a6c3548c610ad2187430f80171a7512f625e87828987130c26286a68b5f16cc09d89b88b2310b45d1457d88a219f22a7c6af0e15153604582a70b9219ea293c6bb13850ea62fb83a885331adc14c45258d6e29fa291c6c11b050d4e3688352829f1b440a7448f8406123a290c6cb13dd14761f88dca8a231aec6c74113862a044a022c3150089143635e8c508a0b16bc70c45038d723832227c373089d14060ca8a6689ff01fc52b44fb8b822a8a076c73301d9139e288873889c7144439e44e18a22139a255c5110955137e288873e89b714443a0445d8a22117222dc51108b51366288850c806f149c01b4197832e00da0cdc19b006d06460c880368327064c01b44a989b600da252c4d9006d06660cc80368933126401b449f893e00da251c4a9006d116622c8036892b148c01b44558a4a00da228c455006d11362828036888b140401b442f89fe00da216c503006d10ae28e80368853114401b441f89be))))) (q (q (q (ReplayFast.packedGroup 6 0x3752106c93b0672288c143825f004a243c225885b041a265443a86a30626121e59b882e8897097c0e4885a8347112c46481dd0345112e243847f04be0f3c2d8859b079220fc485844a890f0094487825f016e23c42348d25119233c42cd883f0d7e112a12fc025121e216c6ea89031276288c1318287041a21d4519825f15b228ac49b88211222213c41f81b306262454240808d0136331c16b8019093a129c03088f1119208a447f81f683db1bc42d384d10dde17d40f685350f1900961c086eb004a136c1068875090e1b0c36286cb122222341b9871f09d206144a74487949a0092159c6891499068e25388208273170c4b141038d5a072c1dc827c804b0f6441080cb02fa0acc41f80251432292c71582e905c60ce443a81a305861a2449186ef01ae22f4081801f0e8500961ec8821056600942cd82a11191009606582e30d1a1a2417481a3146638ac52588cf02fa00b41c586ef14c61d0c1d68a191326239c00f80250aee040c09c81e702a21e1c3bd812685670f64410817d0196080c24385450aa60b8c1c582e903720814159455387b22084065817d041a080c2438a3305d206cc32288c913f60e2c1c38151096e0a3c144835e8a47103420383d6832f065c281c19101150d461a8879c890f20fc20c8902873f11b41cf444b90ea08361628a8505c608344cf888c841b009c063844b041a20fa225cafd00220d0c1a287bd1069083642d820d087f0cbc487420d841a15141018743149620841e184a71192216c2f782d9034a067c5bd849d11e10f0e37a82ed89aa0f62106c2c512060834176890f05c20d460db81bd143628da176c99f1bad083610688f11aa2129c150882101c23362151c261109d083624d8d5083b311b43fa4189868e196a001cc7100f2000c1a88347114a223c195885c81330a8c4d2407980060d441a38079137e000c1a383511a9e000c19c834706a210fc0c4809903b20cb444685b9150e0bb20ecc20d101d026635a8099087e000c1ab835909de0762106c32d1019026603c8189087e000c1a883470672162c04c81b3041a20ac406887b05da356444642ed862a1ccc15b895913e227d2106c003031201e41a380990366162c21f820d0d9a112c19682ed0786169c55d8e1088970c5465c43c39146227c4d986a90fe50bb62d0889f12122122106c32d101d04de0e589f88133000c35a84ef05da0b8203cc43f00060d5c1ac84ef0d6a0bb404c85ad0b62083437c80790a461ee43ed8687177218ec1f3844b0a2604dc28c420d81321ad421f8003068e13bc53b8c55090e2ee4343848905de0f0c1064487813213bc62a8a770d6a000c21f858b0c52121c10683470785121e0eb82ef17ba16021e1c1b30b5a16a42c58b33078604ec3548564878716a444f833110ad0a6e09d856481331ad421f800306ae0d64277809903b307642238d2683b313bc3f687ad0a4629845eb862d0c6a2bc426985128133154c27786b5031210fc001835906a20a6c53e82ef03b21224246846308c202643d28c81078502663bd8747024e009c0128d27013204e214dc4ef05da0d5c1ac83470e721be43c885030ae2122424380e305de0a6c5a082130e8e0f540d285130d22134c41945718de6118c66a450386b20d5c37c87910eae0d1c3d6850305de0a6c62f455380060d5c1ac83470ae21be43c88b2b00060d5c1ac84ef0d6a15c421f82ef0912123423185530f5915c62778a77179d154e001835706b20d1c42a821514ee0ef637c8b80831310fc001835706b20d1c27786b501c20bb4244848d03120bdc343846308c20ef43d686f903ae2ee43c886290b02162c2a980570f0627ec53f80271249154e27780e10d6a12341de800305da0bdc0eb843f09121a1c5dc86290b02162c1ab8359031201e43ed878b0f5a1184345834703d2067c2a98d5d0c6a103c3dd87408aa7162c31d85cd0aa615c441d85b9120515c62db8041107d10fe00184ef0d6a10fc07082ed0912123417b86870ae62ee221fc00309de1ad421f81e10b3a15c436782ed8d1e0bb424446cf8d9e0bda2b8c4ef0d1615c424346cf9a021c1a2b8c6850ae22ee221fc00306a20d1c19c84ef087e33b42ca82ef193510fe277843f1056203443d888d062a0adc399839902da01d428a8889099224ba366c32d105910fe1968cb880072f7c27786b5123626b438889c501ca038c34386cf0d9a18a4179848703ae09bc1de85730b0210fc2c5851315161be403c852310661d5c3c5840b07ba215402c800303d12a2e27786b5135a1b3c38886cd123603944e282f304de1a1c2438573087e349a53fc441174218d420583dc94fb13bc53b8c8694f70f8c0cc839894ef13bc54e4a69868e0042533c4c9194e0f4a3e1c28f17791cc639887c283db336c2fa82e118d62fb40f64a57851a302252ac30f03ee32ba528c85f06562242323c615114114de07080dd0de6191c3d3853680a3014470b4a3d81da137a51dca33065a224217cc6eb05f128de37786890d0a1b1c36482e30aa21bd4063840b0f621df217cc91305f228a63ce8a1b8bfa17d42fb8993159e050a17cc91319b606dc50d88cd07520be44884a1b8b4e1bbc34486850d8e1b241718551018e1ec217cc1bb1086244c42f82f9104a032c1718dff0d12241c45e86ee85f3217c15685c500d20be443c8313046626740d9879d120d) (q (ReplayFast.packedGroup 6 0x1ac41898705093a230402287c900c2034c581887f013213fc04081d703e6044c28140998246035c08b83d8808b001c44a8b0310fe23644264035807200d43e48007112a1ac442682ad11b2120443f8341119900d601c8007112a1964101803512d6170400c86b1008a233404c835111950266426832f068221fa022c007112a0c4c030884d055a08a40f986b1003212740eb852b0aee18a4382820301a601144d5812310fe0f640b68a4f070e232c19c80ed12b5011606988c10c52213400d852b01ae03cc17f8301011601bc01f83a3076e31ac2a889c9036e17bc12d85e9008a13a424484630132118435c800d09b2232c36f83e913d5026625684bd0d561ae446540458e462b3436f89fc80730bec12f87c8806b0c4c4a5884d00621f240f781c1045500c60308c9480330c4c2c585950b36163c46488c500322674426401980320724426401980c200643e480ef05ae03444b7821f00ca0c4c0188161045607cc045403185ae0c4c152821d02c9006618982d503de309c0b282a4800f00640038031044a0272018c00700320884189811100ca226407a80ef01ae086401d808b006201a401a87e107f61f242cd83bf17ca18a4142824d195e091a00cc21b008a001c01a8313093a129c00c8039038e095406b80f311aa08c40eb8853031e2132022c0070626069c04c89a280770d9c521401987b2129c1738035093a001c1fd87e1008a0adc15a821704f2006408e839312fe00ea022c035094e0f644bb800703660c4c11881d705fa01f40798255018601144db8cc685fb0b9c01a849d0fc20fe41fd87c9062613640c780d704aa011452c8369171e1614702421b894e00d400382e705fa086c1c887cf14b201ec0e487ca872300d400381c1038601ec52c885e84370bf4173849d0436001c1c887e10382214a1c8c3d9006a0c4c4b242fd84360f6401a8007039601ec52c81c705fa217a1c7c15f14062f9217ec035000e071c24e831312ca214a173c0ef01a2095210dc00704360c4c58082e70f920bee0e0884c85cf001c12fc1c710990956189897b134a048a088c0070626086403288990615001e00383d8813323541c78a4280772be43e74007813200ec00380350626095412f839903de226418081111981095604c803b006a0c4c46a838f01e625e4185821d024604462538110822713bc64d40998132044a01dc0070076331c1b489f0831f0efc2cd86b102bd045e2778cec8223034c022c49d05f5001e253803b06260e4450b8397006a001c07f804505ce03bc0798117045208cc0eb81f303de095403d808b151a1ccc338856d022201bc0c782fd109a0d961578965120d0bf663888f485f7034408842e7872200ec50641118fc21f244b287ce808b0e441cb803b0626121c01d831307220c1c02285c100760c4c1c88a17072e001c01a80ef01e6045c0888229130207cc1ec86ad03a211dc2b581d308621a6c29c84e70b0a1c8a0e9c4b909b1074635681031159063e06b86b11b36232c1df8b7b0d16122a022c5c100760c4c1c88a17072e00d42f786fd0aba155c02280f3022e044411481f3132e0f64273818f0d3a1b0c36f86e1083a1bbc5b7418f8d4e1c8c23584d8808b2e3c27383d880770c4c351869905ae0b4c16a8045031e08a4119811305fe0bec1cc8123007607442b585ef0dfa0b9c37786cb0a91074601a831304aa00d416982d505ae074c173873303a10b9e069884a84ab29ec106c4a300f5074e06984be83a3129c03d418f808a0b5416b831311aa063c07981d1024500ee01d88be83a30aa406987ca808b011410e88d0808b0b5c16a806100ca226403487c9006a0c4c0898045151a29ec1b28965093a1f82022c31300ca2264089839905ae0b5403082d310fa006402287cf06b61ca4527884a808b0b5c03482d500c21f2401a859700ca226402386a5062614943f080f50616125c0eb84e9193500d618981f711de00d411480651132045c435403591de0c4c01a8065044a236c3f34035805e07dc189820d13aa27dc19c8369006a070429f81d10c52295417e403583ee0c4c10689f713aa0da418480ef0672074c0ca807f11de011452a8a3f04aa00e401a81c711720b9c31482fd805a217c38686d1108d0b9e477804503ee20043fb82e708b60f62173c6a10d2a105423e425587f60e8432a87f6841b074c0ca807d06261a9416b82d5041a03d4435812306d200e463a83f90a1d083616a82d70d46074c0ca807f11de01140fb83130fee08341b482fd0caa048c01c83fa841b0b5c16a8a3f03a6065401788ef008a200443589f104aa15b4088845508b6105445941d3805e23bc52a81f706261f9c44c86a305ae0b5443580f301ea022c3fb89e90b76001c1068a3f05860b9c0e981c7066a10c445941d38fb20fe41f781d30f9e1d8c1988b6e85cf06cc06182e6841b23bc022820c84bf0c4c114811300ca2a82106ca55111a1274478820d13aa0ce41b48911160a0f62106c8ef03ee0c4c16b82d50032018411481c710b5068e5aa835e804b068c410802514662232012c85b004a10fa0d1c3d9004a243c016825f03460774410820d10b60614511893b04c6154c41f844b1069154e10185c30b6e232424e88f10aa60efc6c6884e8aa705e41c3849d02a2055462188f0841b00944878185144624ec131820d107e20d442d844b92ae) (ReplayFast.packedGroup 6 0x265a009c6ad002614ec0e181ef08de341417881b11aa611a41e480fd1216059c2c28acc810b0ccc16988270c0a0cdc037c85f01da18446988cc515d1018e25d880880730ccc1698827062601bc42b815d03de058401c806310be0fdc66387cb057230da031c08f02c2209c0ae81f303de075c199806f10ae04dc00c831312ca065c5bd852911ba279c3e5403982ba075c4138019066601bc42b8137005a216c2ca806310be18c464d857b090a129c01c4063904e05740f781d7003211fc199806f10ae04dc042831305a60fdc66389ab0f96035c031803882c305740eb8827066601bc42b813700320c4c2e185c1109a00e442d80d71356149442f415d904e0ccc0378857026e006418982d31bd6217c0ae85c30b82213450f885a82bb01bc42b882706660c4c580808100ca31cc4cd81cb0f9504de18985b703ee2c0404087f518e504a61708c6b157e0b24165802b170901be037808f894e2132037c02d104e00642d3831306660b4c17581370d1a1a3c16482cb074e1d2403781f70252023c04081651bd606cc06b80651116217c55f848910b613d4440406f855e01bc4d84137805a209c00c82eb05c60b8401381b3036e04a429582af077e26c458c806e8253209c189833305a621240fb89d501020ce40328cf9045104960d98a0a82470cf4204411d89ca2ba208dc53b05e104661f488f682270c4400389a503fe2a3401d82a682231aa455241038c16342a07ac3bf1b7a122c286872f01be1efa077c85f0c6212745dc8852815b1c0436c88590b8e195c38d8169048206b432581ab102e124c0e983d2813f0d6c04f40a987c6027e4998398806700f4019409d861e0d9c44c88d514c9026626184c680cf0ab45ab4023899a008c28a40618792160a02fc5fd0e6d00fe1d18d34807300640c78034805f0c7434483228033127400c802f11e216e42e28098805f214c01c8313005e07dc580803f0d460b544f487e11592220c04580f310d500fe01c8313160200fc663816515922a443f0402f80be00bc32c820d0031017e32c8019005e01ec003889b005e23b421a83cf11860ea4442832f11e5006601c8705000e226c18984a70032331c03e806500c2214c548805f0159018601c8cc700ca0c4c033401986260b5c16a87e100c2129c1e48039000e226c18988830032262a033c1f7015208c2017c03906260274442809f00d2170c017899b010a03d447880ef00ce331c351869905ae04dc3f040ef807201a418985c313360ecc45f83df0fc2331c64c80ef00fa0ae41838a250ac223aa07ac039062601a401780850b8616546c28233050e03d41d988bf0152331a07ac3e10ace10e457540ad808a1f82054c2ab10a5027e1e480991215027601c800711360c4c16983731712331c4ea8a01010a1f8400c8063977e02a403140998072001c00c889a80c3017c4294039800e226c47a83d918e22c4452088f2803312743828045006a00641898039058e027c4428099135500e63828045007e00d400c86b106260b840d983d91446061449d8039050e0ce436186850452075c2bb86290e461c742748bf7129e018201cc705008a00d404e8cc705aa1f8434f86a311060b8c06182e1036600fc1898a23149a0a1c4798853045208cc01c82ff0116048c0ae8ab70e4603b44cb8d9300f5027617180c305c206cc04e8885007e0c4c101808d00fa0f6456c88c31446061449d8a4d10a623b413188f31522187c42787e11aaa040a04ec03f0e0a0c4c175831b05a60dcc3718cc7011a0f64511818512762934143826311e608cc1af86ab02aa2fdc28a809d004a132438e86691379027e358831305861a2434682c7084222146f581d70aee1b8c1b986290e46327c04f81850f7a0fa43198024813f13a41f2809d949a2fdc030c8f301da009201fc06100ca00fc3f0409984060bac06b809d01320c4c00d80cf0fc20b540f78deb17dd027635883bf09161a3c23182e3019e027a04cc6b105d6080c24e88f5077e2b3c04c87cf013a035c245809f0d1e033c171409d8626260a04ccacf077e1ac418982eb0406006c030809d013e035c09180c305c61a341648098813f1ac40af8be5091609bc04f409d959e0efc35882eb040605b41c583870672098c04e80d702be122c04fc3d10d1e313204ec6b109fe0c4c1858c0503ae064408c8364813326c45bd806f84de0f42022c03506260b5c0778045198e03440378891128224dc07782d7015a001c18982eb0406033c24e896f11ea01cc0eb819f06160f440b0825d06fd01ce5bd82af0a661d0a037c2d71352022c1b88306808b019406880ef05ae0c4c0378306806b1ac401a8007112a03bc16b831301a201144668cc7060e0194037c33913bd011616b80d101de25bc0928007112a0c4c38282bd10fe237427f81291352022a01cc29d023500d602288cd00de00e401a406f80c201943e4803f85aa331a01ac045119a001c44a803511920c4c03981f303de1f24069803f198e022c35182d305fe21fc09183d9156e10d446184db118a213430f8d92807f034c04c83b9007e01bc426409980f6017c4264073808a233401a8313045208bc03d86ad00e61f2416a8ac1198e37ac15582450bc2356c2398b7c80e700d4189822f00f61ab41148045119a034c1dc803f013e331c351856b0846094c0394045800e225401a88c90032))) (q (q (ReplayFast.packedGroup 6 0x20241718007018e209c5ca81b50f0e0d4c0a780ef0df619140f585051099051e196884714660f6440440b98122217c05c8a970273004c49b832d108d02e6009800710120c3c42b80db05a6387a04fc0130d3e027c05b885701722a5c18780db921a2b5c18240b98d361a7434f8ad3126e211a04fc6c30d261a6c32c802d10ba027c41380b9163a148469e8937130e24a46078857076206cc0dc81b50bde17ec2b2800f07d6132c25983d917522024715878e8173027c413885d108e1b9c3728ae90802047204fc69f002600b4003830f1012243418285950c62075c0658e1d0aed024600983690122216c04f80b901b61a7c36b8139191d036e00980071012036c70f413990ba1b2c1638013061e28040038809040600b448683050b2a1bbc0eb82e30bde17dc06180cd018a215c49b898703661d0c26481a503a204e42bc8abd109a04961df885281b7004c1b4830f1402001c40489ab065a21744e9835b11ee02ec22740b9813e024442d8013104e02e4423832d10e6217205cc85b104e004c05c83fd0dbe036c42e86cb0a421bbc42b85ef0a721ab40a3893707620ee40d988bf0aca35d4007845f10a222d41ad40db8dbe0b1c00983690d561ca44bf88590bc6177c17081b3152e1d7c181856481730b1c42d870500262ba423586e101721aac39484dd198a1894517855907721cea05cc46b095a0b1c016885d0d960c7c17186ef10ae030c2fd85f30d5a051c37b89370772335423b88bf01662b9c5f1409f87e20fcc04f86d70dc6217442380db013e1b8c05c8846813f0244009809f02ba211c196885d024a059e0038166824b004c0ae8847065a2174048885b080204920aec3f307e2004c05c882701b62174355872909ca34c4127885681b724dc54b8d39028d02e605c8012813f10041f983f110b6004c1ad841f01b6215c6988d3910ba027c42381478d961ab437785ef02c5027e009836906b61c7c226885b013e0496413811d93262bf460786f6813f0da4187836f11aa027a089c6ef0d120b8c06583c31011036e06d885d0bee1e743358acf18d1036e009835b0d56093c1968827108e02e60038a331011024605c8013028e2ba40ae809110ba036c42b8d390c2604940898163108d044e00983690e5a1c7c2748b090c26044c3b68d05109a117c234850d10a5044e00982d30e5a25fc3148b6306d22c2438f809110ba00b429481af023a044c0b3c9d31011058e49b8941130e06cc06184c904f904963718d3d108d036e200809110ba004c3968659024a2014099869b108e2734413899101b5051e39686df0f290496295809110ba196420081470dc604920a3c013005a14ac048885d0e5a0da44bf8629028d0576048885d00261cb41b4802d0d261ab4584897f10ae18a42958147823a274c4048419000e209a08ec72d161223dc08e412581b6211a08ec2a110a626c442640db8d960b1c01682e30dde17d434880b3126e261c25881428173004c3968369005a1b8438f8b0916c625fc2838509047218a442982a70172036c35688570b1e14ac4d8884d140a2a5c09440db80260da439686e10e3e10bc048885d098211ac06d8105949e211a06dc3690e5a1c7c1698d05035e113a05cc01306d21cb4370871f01222174260846b0bde189c49486ad108e341429d844e8123004c396865906d21c1401686d704921fc44bf86290c8601bc42b858f0a56023c66285070a1217bc4298b0d1362209c55f884d061e0492047c6ab15da2ba427287028027023c42d80b910ae004c424809110ba1ba405b80ed125e27ac2648185144102463758336811f004c4248b5d0b5a023c10a81b9168e084c1368b79164e2b3c3a487bc811f2124009881b002621245938091168e051c5ae85ad05d6036c1af826d04e2083c5a081b5011e38ac59480570e8e1122047c809011e004c424802d16ba16b45a38b270122051c17580db06be09b410781b504e219945a088470172217c42b83d50af62b3c3a3877301ce04ec37182d30d5a341452d845f0916214a06dc84900262c9c0488b47028e2c9449b89410de6031c66a40b98026212417581bb0b5228ac05c8b5d14d616942aa8b2705c22d1c015814701221084136873d06bd02e600985a9037604a4009885b109216a40dd8555157e0b8417483a300560e942f7842101861f4420c881b10ba180442f86ab137a07542e5811c8073075c56a81f68027004c42b80391012212417580b9019605f45678a1905c60ba4082810b16aa0e2c16481bd1642024c06d40b992c2098c50c40858aea15e413781e6802700e40098849096e2022009c0390d5a202419982d3104e212442f83730dc60214009815d03960b942368d051176156c05c8bc5048609fc6a98087159a327c07c8ba503a610aa0aec827066600e442f808500261b8c1b986ad10120b4c0ae88bb02c602e45e282431aa6035c07c885302ce09fc6674167805a12243478a30817300243568329017204ac6ba8ae90a3e0cda0b1c08510b6209c199885f0dc600e435f85950d5a341429482d31176004c1b9880905d61f2c00d8167159a063c1218162831f021c57a849101f9059e01686290b0a15dc12e81619c560f441648c4c82bb209c199803910be021400986ad05a600b4350845f08da11a417887cb10a621341e483b9121615ac1df850d09d2122c56680d715ea) (ReplayFast.packedGroup 6 0x69e0098845032e211c35582c510b61b742f78b3315da1c04127815d08d6209c42683750b1e14ac5fe8a2e832f0c6c1c08332832304c4017405f9b721bd460b899300bd063e1b1884682eb292c4044169858a28ba0aec07902a72024089c01314962112082c4410cc209941ed8c5d041601643ab86f901ca285203cc11310b6002442e807910ae17dc1e1407980122174089885b002621142d5815d093a214c356807907460ee40a98d3908d60f64001844110be0f5c1df813b17c622ac082415380f2044c42d800910ba0f3c24e83c910a6004c422815302d20f64001885f0ca6195c40b85b704f505a624e88530226216c03c83a3077e32ec1ec41538746004c42286b50b56303c2f7855f13961bd4377885f0d0a1a1c3648653123e0efc28683d70e26122c0a984050e6d01e6356800910ba044c42d85ab181e057424e885308fa0f64350845f088201e42b585ef0dea29cc33084d104ca1bb42868c0318ba308203cc013150e2112004c013108a1aac004885700f205740ea847d020604463508a87116d01e624e8853002621140ba815d00f2002442b83b907461aac089885b0b5612744298013108a11b423587cb020634e44c683890e52110442483d7133e0efc423823f0cad01e6004885707720e8c05b86ab0226216c2d583cf093a0f244298013108a0f6422083d7077e01e4088898d11561ca4423899f109101e62f7855f0ab2234c33040098d56044c42d85ab079e127400988450a8a01e442f86d7031e2124394832d131a17bc49a80c302d20e8c20d855107761894295800900160b74239854282d316ac0ea83d9088205a20c7c11310b61274429889d07b105a636b85ef0dfa1984314871b0e3a05a426c416d8aa22e9c295863e80f31274429801300f22112089c113079e12741e48853002621140b180ed10ae169c5448827126a030c0b6817590be01e603c83d882db1aac32c898d0bde2bb40ea83a313e5044e009884510ba044c42b82c5151224d417081b707b207b460b86c9004e0ed406386b88227217424e83cf0792196408987e910be059e63883d88227004c4228545093a214c35a859b077e044c4c98a0f0a461cd20b1c0ed125d057600987af108905660d98013108a1ad40db819f034a06d442b8a8f0aee209c35685c1067218a466f8d4b0e39051e62988528273149c49b412f8d8e1b2437b4117803a009c10840ef85a2342205cc6630172198205dc7730526081437d80e901ca0bda04fc6b50b3a257a04ec5b1167d024605b81108037056404540138122006c0098361108e0ce4190885e811307dc2da809c8037024442f80130702006c044885d013e02ec003880904120a8205dc01b10b6022442e80ed0122217c04f80bb019b1aac49785bf0762139426e89d915d102ee413809110be006c044885d013e0f3c42b8a970b5204a204fc013109a027c41380bb0622202450981468177213404f885b00260e0405d8287054e03344048209028d033642688270b621aac009803b03ae0f6424e820f10a606cc54b896514d902ee41380ed002600b41968399108e05b41638adf101206644d2825d159e0b8454b8cd5029e24bc37984c90bd5027e0098007065a3882044c01b10b6004c1c0808912e6004c18786eb013e02a41b78334813f059c00940898112024442f801b104e027c20c8856813f216c2f788270d8a1bac356809f01de02ec2df83b10eda2ec42b381a9039e2f5455740bb8d5a151442d85ef01761b14016884d025e214c234849d1012015c066815d0e6a17fc25687d10272211c08b8dcf036606e466a8d3908421194573856a82bb103420383dc819b1b1401685cf0b9a15dc386870b03ae076c0ef8155061a035c24c89fb187e033406288d6827336fc49b412f877e263c291873509ea36ea08bc0131502202402b8d6b0422075c0ed81df061a035c4fd8109019a03143a4817481df1ab409d8b3b00821fcc2b181b30ade24dc05188470792371c52d40bb8b6216a42ce884d1676215a044c0911396217a00dc09110be006c42e80890ec6215a044c0910036217404f80888173026c3dd409f8d5a217416186a505ae0b5416987cb108e0ee467f8986811302e4356802d10be027c32c80890c6202ec0eb8d070af615dc29486a708da11ac2348853077e21341d88cab02c622dc1678847025e174a05dc6310172004c1c082eb060a0c3c41380bb0bf6047205dc6c5005a24a43cd40898d5a151442f801302761a9c52d845f08da214c077830f0622209c4048117061a035c05d80fd123a021c32a85e70b960ca44238daf126e25040d280890ed1045e236813b03ae07e468387cb077222dc5d881b30b66084402b884c81df1ab409d8a5b10a61a9c236845f005a0c14183890d03ae07e406b88270f960ee45f38d07116e2ec40d985b304220f644268057101102e600985ad0b2a209c0fb830f0d020c1200dc6ab0122217c009802d017204e40d9814700361a8423584690206214c2b288b70b160ec43f6884c8037004c42f809f028e04e4355801b05a603bc423401b82ba00b400981170f96006c35381110a521654318857703ae067c182830d061e0c4406b88271012081c0ef8109194205dc3b5411785ae1a9c08885290b2a18c42bb81d7061a035c07c811710a5057616a8d1e81df217c36882c70366004c01682eb1466)) (q (ReplayFast.packedGroup 6 0x6ae197800883530cc400441a7855200220cbca330a59063e1958331111d05de47083aa82d3118434884b50a1905764f586d90db613141394159857e20da0abc499103105260a4851a82a713b45f04149895e14620a3c179031a1bea092c2711aad04663f583cd0cea0a9c13b41098fd60f342dc837d11aa19d2062c0ad018a2a1c54f85390d5a11dc2b540c58212031444a80ad016e0bac356870300120cbc43d80ed114616ac0b489350746032c407849d07b2389444d844103660f5c1ee83bf13c620b457e820700aa044639f8a8e8213031444a80ad016e1ab42a286a10d4a11b423581090e0600241978d9310f61f8c16380ed159e0b8c0ce87b3038a228c0678af30e9208ec54281d7151e1d0c282873e821311b40568a9f0d2e03364578008818b02b41d881110d5a0ec40b48a9f150e1d7a056c61f001101e66bf845c80c314fc0fc87e500c101be0e1811a80db1004579406382ee0d64036405f82fe2872011c65912e6171433a4009819a0022009c0e1199500260098845058a2134004807914622022004c05f10be002442e806300de216c4ed802310921cb436186cb031e2c22037c05f10be018c004885d0026211416282e10366069c26489870de21bd442386c30bde17dc42b86ad02761a5c35388b70ffe0b6c695406380122174426805f10be004c42282c500462124170893500c6303c056835b023201e440480c500de0e8c25584690211046642680630046212402f885f015a0d6c220800910ba004c422859b181e132437886f5143a144c34286c90bf6052448f872f03061bea056c00910ba004c422884d0b36018c60782c505c224d4013805f10be008c42481a709921bc44c386f50d861b2442385f70bf61cac37b83630eba1e841d5815301fe02b408e88f7024a15fa084ca2f0d5a215c0f68101836e1b243d8406f8d6a166c49a80c5058a0b84013804b1472040402b8df505ed018e0098845109a24d408480231092017c42f885b0e5a004c42282c5109a0b8449a802700122174031841f094a2ba406385cb0b22190c42986df004621243968013108a166c0ac871b0e3a297427483390f02143454a81bf0d161762031c4c900262114162884d0b360b8449a80270012217437886c70196031c08c88088013213402f885f00262114162802310921ca436b806305c224d406580cf018e202400484c909ba0f4c2728ae90b9601bc05681198232127442941198366008c4248013108a1ad40278073077e209c0cf8a6112e60c543a18869087623fa056c013108a008c2208a1d0a26060c0b984e90e3e1c6c19c8629151e2a5433281e50f7501be26e84e515d21aac01188490e5202b2031c85f004621242d385b10b56166c42b882710b61904037405f8026211416282e1126a017c42e82c50a4e211c011832d1091017e0098845058a017c42b89cb126a17bc1708a710366132403183b1109a042603c80cb1011018e3568a6f145d017e0098845058a1ad436289cb0bea17f41708a710a6a152c71386f6809717dc2d08c1e8047012c011885d002621144c98ddb00be217c1a386c513ba29c432d83871922135c04b81710e6d017e009884500462174031804b10ae0c9c42d8197108e1b8c084884d00be24ec24c405f864e0ce41a28343023213545118ca700bd042624d806380c62134084802310ba1354150410990a6018c426802310ba004c422804b10ae0c9c0848147070a0e1c04b817100be0984547405f80be213a0a3c013108a012c42b802310ba0d1c1a2834310be017c413848f09462022084c185076a24ec1c585fd0686168a031c02310ba012c42b85a706a1012e011885d032e211c00988450096018c4048109109a0c9c50c885b06720d1c42f86e307d223dc0a38b088213012c150406387b2012e011885d00962134084807900c504260098845004621742648bcb0dea1bc408485d10d92216c33785fb0ecd042632c84c9004621740ab85450dea1bc42e886c90e6a1004270404b80462174009884500960c9c42d404b80262114011885d0936214c001885f07621ad435681570b7e129c4ec880915d2123c0c580e10c260ebc4138d15021207841a1804a82af008c42e81a902ae17bc1da41578352055c2568545004621740d5884d02ba132437886f50d8e06140a287348357055c42d8013108a16fc1d88a870acd06a6252815d054221320d3c15d1099055e011885d00260c9c422413d8bae2ed2093c91f03ca0d0c67b4113868a0bd206ecbbb1b51023e1c180108047023c01180ed10b501b606e851109e6055a011c013108a004404781131012004c42282c5032e0d1c1a2834310be0e240c282e307162b3c06782950df624643b0877b00da008c09384a7027a2134264815c82070e8c459408f8026211404781a7032e211c36e810313d6023c0c286ab0e06132450e884d09ba139457489d7164e209a081c08f00262114066884d149605d440488570012137408141a790ae05d64328da71b160d1420440cd802621142538174811f004c422808f10be0d1c0668aed09ba05744268a19094e2022066c013108a023c42f8347032e211c36e893b13d5023e42d8197108e1aac36e8013108a1c140d389bd13d633142648185011e03344268a230022098c1a28835194e213a066c197108e1b741c08013108a03345428ae5152d) (ReplayFast.packedGroup 6 0x2042004c09f0011037606e800883bf077c004403180620022033c06700110ac63238008855b364c0044235846a0022155c2d900110aa64018008854b1fe4004429f9142002214eca9100110a4e6f080088427084c004428f9a360022142ca2d001109fe541800884fb13ec00442779bfe0022137cd1d0011099e449800884bf2744004425d9592002212dc7b30011096614f800884af2674004424b8496002212ac2590011094e3068008849b096c00442498c420022123c6090011091612b80088383070400441cd839a0022121c24d001108ee1568008804b002411d80250656228a11dc245111a090c11d4245848a21d44468211000e28cc4104245848a032c1ec8820848b223416682e2848706a4108423b949e243a109c5410475084601288a283b309bc1388a8e838f055445840c9838e0022028c863003220b2027c6b503b2293c02880ff03c2289c49b81bb0176013c06480ef894e232a064c1a9042501460ec82cd12920d3c19c86b503c20bdc57189ff144e023c314859d149e084440780ef114a05fc36b80c90e3a0144591421183b2293c1088a33104508465198b4c80a305fc0f0862b00a2246429b8737088205220ecc2cd12920ce40f08ae3144e023c31481d907b20844519882484231ad416682f715c60844390842d048628cc0ab42439c0e208a109c0c5113d08464b6835b1149076635a808f03c22b8c4ff88730d96264c37786f10b9a135c1e340ef867626ba071c6b501770b1405d81b505c102ee16282e1126a06e4108408f83b2023c1ec409f8c1a18845b04095936a0022047c1e10b3a1ad44aa809f0af624840a8853301760d0c047804f01c6121404a8291051e0e0c37c8436812b2d04109874918aa1bca047c59d124202ec04f85330d1a07844aa86b50af6076407f8343068e05440f0859d0d6a023c04a870f0eee03a40578934811f1ad40478b41139e0b8c0778748812b1f0c04a8055022e1ea41e0411794ea146205dc243013e14c429986850d1a14a40f0859d1242164c35a81d901fe24d417080ef022e33543a3877301d2013c3c686b5126a03bc17081b3001202ec3748245121e0cc44514245848a1db4465424586621a0c44a40dd92260cc445340bb8d6a037413180ba8487027c34285930486293448242438b3a24842c981a9113e0cec11cc1ab111103765ec82130cc6199404a840701ba180c3da8758831f063c00441d99496076411c882310e608e42a28823013e2bf44c986850a6219ac6d887348473297c5138b4e842303bc5e341d98b2620720a9c52b0c621aec600891f02a60f043d587a70f2e22043308663088e0a5a0b8c171101d07461cf82d70d4d067e27786d1162904265a7810914bd05063db828d0de504261638171104a1b5c0ab802d030a0744084838b070e0b8c19c8263067e033c06389370012050441087250c321c7466282110c862d120a0c0090406055c0c28171104a1b5c14a84090e4e20743a189090a66067c2bb86290cba18ac39184e90a2e1334269872a821305c441286d7021220842ca85ab0b4207dc409881d0c8a076435f41098b1605c441286d70e4a050440e81090b1e204c3f887eb118e220a0a0c171104a1c9436b83810c22050449741d182ae0614403838b070e0a2419f883482af07441c482df104a055c40741d18d5608e2044c08903a108e60d483d30472203c0b882730e06183c0044239901e05c41398243104208e438180090c3e0cbc40e880d1b4e2194091cad90245090e11f88250483055c5a7423f842e0e3436b89ea843f0e2c143821e847312a411f414195c2343a084c10906e608e440641098282208c08480090c321b5c38f871d0c52190c10c83bf1032141c1088b448473050441181090352203c441808d11850506084859b06a104ce1df821882130f34099880d0472208c084869b0d261b7c37089cd168a046440e81410363186c00441418dbe1b845a28141101e00241588679149e10a20a0c401100e1b2c37785f500122c943788141085230944ab89b8828319e43ef88df028206c208cc0410c26104a084c133101a08e441186cb100a1fac328895d101e2c2419c87eb0d960f340848119100e01043778387103a17f42fa80090fbe2c943788459028e132c39742398266203410b8238847f100c5a242398dae042408c8807008228ac40e422188a600220b8c1710442208a0c0c6070c2e13120b8c6c5149a055e110882302ae1b1464883490cb5055e11088230d8a1abc37884cf139605c41c3834b10de37444038a291042272c20785ef0012207439a823902ad05c611088230d8a1abc37884cf1396103c2f7800902e2060443787270e6e20843e385f50b9a207438584f91ba608e66ff82d9141e204a112c6230011088e4848008823711a4236839f07921fd408d42219622297a10fc4c90dfe32f210ec3bf148900be1a68a8f04ce00ba10dc6150011086635889ec842f186400442158fbe0022108c6ab09ca26f2107c3db18b20f5a106c7fd0011081e3f78d4d125d08161f1854d0cfa00dc22282a6838b071400441ed802e003400a839c8393072400440a58cf6105c22e87c500fe02940f5c9a3040107961df889a83bf11ac70a869683b71ac456841d18d0224320e7c4f11949070e5548008837f088c0fb87fa836330944dc41af856200220d6c32b0011)))) (q (q (q (ReplayFast.packedGroup 6 0x137a1c6c70509c5020e3828082808b1c8c02243898e3601121c1c71f00890dfe38e804486fb1c84022437b889a01121adc35b00890de62e3804486ef1424022436d86da01121b5c36b00890dd61bc804486e70dec02243718a0e01121b1c36300890da61b4804486cf192402243658c8601121afc3cd00890d6638a804486af1c6402243518e2e01121a7c37300890d36396804486971c9402243498dc201121a0c6df00890cee3718044843f087c0af40f58d7a03d219bc2c506ed0cd64ab87b681830b5c060433386ae2f0a0b4c6bd02d108260be8208859f1b4c16740dd8d7a03720dfc2fd037d0cc6359898e865f1af44d842d18d7a0b42196c5ab1471044e3608112823304ec08c40d58d8a1c3205ac0b501a90cae354894486531b9c2384089861e0222147c23b051d03de29c80f68013086c004403b862200ea191c60708ad0c7e0128ac285fb0064485847f07910b6e17086f503660b6a16cc26b15dd056e0ad804483471a8423988b6830f10bc022417d82fa032c1c58a19030e098c174810b05b22d54105801f012617920c3ca4b02fa032c1c58187096e2864171828d058e068a0eec2fd03ba02b408042fd8212202c0d5899f101907760ee82fd096e011217fc38900890be657e89ce85eb033c063886885db1ab41f9851c85cf14cc6f442dd84d2303c6188bcb05fd0b6e2f7829a857f08ec2dc803084f70fa402242758e6a17fc36487d10de21d242588b90849710b40224205835a222203cc0790ce503e626e816281ef094c15640c181f211a4261847b0181028e356883d07720a6c09d85c90b7a34e423584a5040a1164045849908f60f2448088bf014603dc26180c0848309d416e81fc847f09ec2f6423d91e6000c43b41fb85a6372209cc2c50272250207dc30f01f5072e519887e830314cc57b415f8352057c1c683f1042e057200dc305060e07ec00d415f871a08fc02281a9030227ac36e815f07b2065c120418b849619d20afc38d07a624ba0a6ca33105503761df815e817725d4022404b83921912022c0450096032c4124045926a011204fc7d70de618fc54c404b8096244c02281ab013e0372025c04b094e2332025c04b1086011454489070d5a0b1417081b301fe053448882fb159e02ea0a6c04b10e6210a08dc2810459012e02583d8813f267c448404b8096244c022809f114e06ac49e8890813f281c025c2f90dd6080c02282c5120e0b840d9804b059a129c04f84e30d5a0af42e082670476086c137828f125619d204fc907008a012c35682c505c206cc10182cd0b820bac18a82b7186e08cc115806504ce086c137805d8b0e027a025c04b114e135417a404b808a30c421a8d8b1796303c1348c64808b0114489804b0236229c0a6884310f201744128019031623345268185144624ec26a86c7028a098c11e418b80ba129c412405d8236229c02289130096053416d818b127e0b340c3838b1862098c6068c0f00b9046e02289130096053443c8843000e274c41241018356065a022c045104a0b9c0254045894e06a4080814d114e046c02282cc8237012c0a6884310f20b6c4128313144624ec1438339138d01160228907119a012c453814d108621e40d58197113a0afa080c045120e012c0a6811b114e28f435581cb02020b3215fc0191049072e0d5843511862242080c90704e6233410b81ab0e06224453388c2808b046c45386a9016e0404025814d108621e451e81dd104a0c4c0228cd70f9e072c06983b90ebe07546a38cb70c3a1c0a08dc14d10f20e041968a35057d04060a6884310f2013648585b703ee04ec35f89e70235012e1ec882511c6053448983d9104a0b6c16682ed119a38ac607804d120e37cc025810113dd01360a683d9104a0b6c1668913005a0bb46078e2b119a210c06589931a5a0b8c53186f70d121a3c3ba84210dde31e402685ef055605bc08380f501d50bb60a683d9104a244c42182f9120e170c06582e30d120ec4377843305d1090e1d1866c829b090c483814d063a244a121c14d12260bb4488816307a6053448982ed1222184457e816309920c7c16d8825005a351c2e585390eda23345678e2d0486127447a83bf14c2291437b843b0a260f6c1eb84f100422e641c742438c221aa4536824308ad0c7e2ce85a90b62241c466861116750c760d5830285db05344898a09029a244c57e8b270f7a2c94529414d90e6244416d882505da053445382f5930e29420a6c911029a0a24511831e829b36e44888afd0cd6264c3de86f3070e053418e82f509aa0c7e16d83d910490c7626b8410860728ac03a430183b2198c1308263151d0b7e16f89ea85ff10d439b42fd871227aa17dc21b0fe502ee3588cd5011e078454a87d701762c4c2ea8b7a834b069440a874285ef110c04e8d6b04c20ef2087c361021d0bd637889c10dea1b1c41c82e085e306b443f42dd924e19da16dc2db05ba229a16dc17d05b502560e2809485b70b6c69182db05cf032c51d8887114d0b962148e0a85b70a84466865905ba229c1c582db070d0b76065894114a10b6e06582d984c628440858b5500a6213a16ac1ad032d044e072811285a3167c5ed41eb83d608c2167c2c7005a1a442ed8ba8859b009441f42bf914e20940038842802b005c00a42bd8b82337a15cc2cd175a2dca04fc0710499005600a800d05ca) (ReplayFast.packedGroup 6 0x16e41ad817e812f025c48141358352227c0be881d04c2061413580ed12062d0c41d81ab11120b1c4cf8871003224dc567838b05c60a5414680cf12ae245c48c8743034a1cdc0d086d31752177409a851a84d71bac0d4889f010209ac48182611666074413986ab0e0613946c48365030a044a135c1ab11120b1c0d4889f04c20614375808104e605f440e8b431076267c4388019126e2b3c171838b019e0a54146893b12ae245c48c87430672069439b81a107061b4c2ee8bf084c306a411cc14f113d086640e8a330409074636d8cc2832b061c0dd4191806e097c33c417f86be19ec20b845900bd05861a7830682a70dd418240978cb22f2c0b08385070e025c0a9416185f205840c6838b0136135428d41618eca288a0a9cc2b151e0a8c1c2414f82fa04c61ec881c824f0da41bf4113970e0dfa087c475077222fc6ba41038a72071415681d10199017e1af81ef0346017a06cc6b30d6a006443b4045808a05f441140458b1e1ac429581250a8a0204420833901f60abc1df81d7043218a40228877068a0bbc2458463150a31a43798a23088635e2022c313156a0c2c6fd804481a70e2c5fb8a9d109d0346125838281873794447408d82fa226a021c2bb069a0e6200dc0ff094e0f6400d8043121d017e1af834d06fd006e0d6888f062206bc02f835f069a0da41bf83990d3e065400d405f800e210418d8303120a0b1c016814f06a624dc57e86f30366023417d86990fcd014e1b4835b0731010e41188cb0882012c021817303060614452800710822bf4379828b0cca09c413581ad111e06444a040439046232c22085190292246402f84f10086014c42080c301a6034459383b71282212c087888e80a7232c50e84c9123211040a485190096010c4208afd164e0edc37b80530de6023402a87e702060f7202fc0fb1045014e3178aaa80872b3c02582fd000e006448288a509e210d4511828d115100be4658441005e044c452817d086a0614511893b10461464146815500a500be465804b10ee00bc452817d086a06140938bcb00a6208a017c8771196080c0258381008606b44478937058a0b8c00e8acf005a03640b98183026200bc20486f30e861dd429981e300bd03661628441009600b40a4891901b206dc634886911020e5a06cc44102922464327882302a61d0c3cf81e30ee2017e5bd80e880a7102439387a302a5010e016805f02fe032c66c804309a6133463c810b01b2193c029891f0e9e1eec39b81e305ce17344b341538882012c48c820f093a0efc4794113800e0c3c4118a3319b21d2c447404b8b56232c2ca85ad10821684025890481f7127447940db920a020406d8129114a03ec163818e81f722940d381b305c603ec065882281f7232c10188a519ce001c18a8b570b6a21dc1ec890f0006054a06dc081114a036c07d82c7058a223c52a887681f703ec518882281f700b404088a5000e03ea06dc02d0102229406d80fb90ee0b1449a82e11386063a06dc9050a560e9c1018081114a0bac0038823022623cc0cb800710460c3c1b082d301f626841b780db056a035c4878cd90151044e29582af065e18e40b04081847224140be88231622223c53488771036210400c83130102098429580ef05321c24197408182fa208c0898a6910ee206c420831300321abc588888f070e0e1404b80810a560eb4077858d053213dc4274081870a0a1c1c0831303ee0204032852f10ca0842089cb11111e05f441185a90b1e2104089826186720d1c43b82d313a9044e2d488410b1e0e042d0821102fa208c2d388cb094223cc03486af070e0e1414380970a5e21dc162811304c108e611c81ab053908e65888238853b2c4403a42618666213a014c0291059097e252895304bd093e420808f10ed07ae141808303d601940f7420783de116412a850083df0db41b5808a83db171422883e312d1005600a8af283770da41c141a38d360d241a081ed08cd01e60af80b7040e1844020832b0b7a01e20c5c5891b8900f618980d319a632240f7803d06110436451815f114900f6079810d053900a601e889f0b5206ec094803d113e06ec2d48029101e0b8402b8a891c5a1a341658a6b013a0e9c1308ce8807b00f410180290632203c2d7889500ae33ec09d82ad01961ab409d810705d224d417180d70366218c16188f9116e1f8c1cf8dc7065235d201ec5ef0346227c10d80ad076e228a014c2030052228c0c588a507760f641c6835f049e0c8c1d9804102761ab459d84670a7a0bb43f985630792090401e8c8914b50eee014818b114a093c20c889f07b204ec451804105da0244638835e8767106444f43238d86062c52688a4849f17bc01488a30346086c44f41a38b5206ec55f418b914603b4355818b125e227c0dd824f0dba383a0c5c6ab114603b40af802d0992139426e8a9f16d22d9c2e583230b7a0f2c048889f0b5206ec0c58589112a38b417082c30596296c635889b09d61ec2048c0410eda01e2014c3b7076606cc0dd889f015a04ec0d182ad012232240628862803b00a400e832c876f21cc45243b38356383a1d7c5ef039215921d5c34f06fd077e23680cd03bd0ea61308664872f18ac33043938c520dfa142c1b3050a08d40fa897c83830704064c0c90fc5091e1238214826718a4099835e872318a4197889a820b1b04082438f8e0a)) (q (ReplayFast.packedGroup 6 0x640898037012e00cc0128b23042e09e4016858f00ce203c0308863032e3364169834f026a035c31480390619018601b8113003200cc0304067804a085c591827304060184431805108fe1aac0bf40619646009410b897304e60bac35581ab0e06139454f8365004619e422e893106fd00ce00c81010032044c01b8097101e01840198067035621ec163807b0143129c44a407b90c60c4c04b852b04060a2c32c83cf088205a433683bf16f6300c1d2807b03ae0124050822f1602067406440678a56080c14585a1058a247c0d5887b126e2b3c0de81b718d21e4c057855100ce1df421e84d30cce0fd414b40678a5605a4197862b0f6100ce23f880f04060a2c35585a104e606ac43d800510c600f418981f7008a2c0444a844100ce1fdc31483790cca198454f82870bde1c0c1ac89d5191200cc459406783ee1a8c29f83a102a6059412e808a800b0b1c2d08a85159e06f40db8c69000a1f5c3c580af0602019c0f48a4705e6039439f80b9030605b448c877c815f17c42fc854b11021d5436a406788820c04333866103d2041431f8a47090604f2030c637101d011618981f7160207041f6401981fa05f407e8113040600dc04b826b104602bc01280c310ee0c4c00c80610b1e011446581290366019a022c52b008a0cbc1c3838504ca06340bc884e80c3006423f831306be01840fb82bf1602212a061c0250476208c061858f0a56009441180d904060b145428935002206cc0de81b7018e0d0c02287490e9a232c3eb877700d2171411681d7148e03a42bc8577090604f431e40c386be080c077818505d6288c00882630672030c1a2833b02b6034a057c8230cb2136c0ba8877003202bc0ab80ee815f006421a831301b207dc0b0888f058e25044ab8937036606dc09080b3016202bc11b84890d8613a41c4838305060dcc11a829c82af110452b83bf030a21940ab843517fe14620abc2c7005a10d417182e1163204820a0c155109d04864ab8c690281044e0ab882d006e04841398191059a085c1a581d10d561c0c2728185162e0d94089419182ae20b40908037030a025c1c3838b052a048c13a417f8e062a7c1b2837f07120dcc0e94157824204ce18e8096824304cc090817d114904ce09089d3006d0486090826b1081048607e8121104600dc04b802d12861a3c0c28a2312760a2441a81cf01f5048601b80970566250a07ec09702ae2292079c3b7105900de01b81a9051902ae48f873680a7025c2d0831e806f0a341ad80f3006e0da418780fd00a60adc46a837b06fa06840dd4037824202ac14680f3006e0d6c0d381ad073206640994121851a00dc1b183390242127c099c1971045048643b88f318960f640a740ab851a03cc01b831501530b54411403781e60a340c9819101e60a341ad819b004a0adc01b80a914f60e64043836706fa12541ad82b70cf20df40c38247015500de079819b004a06441468395006d02ae0d88b4514962c1a01bc28d012e06b403a86cb09320a3415b835b062a02ac1be81330afa114412f803681570a340bf86b1012e0adc18a807509d202ac1b381ed032e2064405881302420efc15782ef091902ae1bd828d062a0adc1ad808b08b202ac1508133812e065c40c8133102502ae10a867b04aa089c055419b851a025c0d682b4832307fc14681ef033603cc1b688d506d20d8c1ad820708b2064401b835106ca129423c841f1311081e146836301e6009415a809683ff0a340f7835b01e60d5c0c3824b06da0da41b18339012e081c15a802508b207fc110824718963512103c28d06c6025c1038025056b148403a420786da23540f7835b08b219e41108247040e2d120f6c36703d9096649b888e840b28cc0c740f381e60a3415a814d835a05320ffc459030e0d5c1108247160d03ce102828d056a096201dc0f30076207c0ff425986b620a440383690622066412c42c386820de41bf4205840a0f6440342b5851a0a8e04b829f835a0c0a12cc05304b20dec0798b3103750a36146829f04e60f640ee429f851a05f41ec826b10450a766d6808a851b09ac45281ab07b2065c407415383e6054a145c6b30d6a014213cc35f053d09d60d5882a84d7025c0abc1570f3a06dc0de8993182e21a417a8daa84c3264c17a42059512025a0abc4d71bb9053e0ab8822826b0cec1d5413186720e4a04bc205029e080c09a890502621354016889f02fa061440e809700320ed4378851b071624ec343809b0cbe098c0e7884e812f227c0988135120a21c404b8135064e241211cc18509aa00b450e8acf0de2298c28d86890d8e033c21d82e104ea1bd20a7c14f040b04d44828131149e081210cc17309f9053e09a8905026220ec44f8b43029e0f3c0d2c18509aa0ed46128c310de2146c36384070e89053e09a89050262061426a88c5149a30c47168a630a361b1c21d82f4826308e40d68131029e08e400381971039053e0a7883b1036227c10c8135120a053c41d881b113e04c418881ad111221cc48181af14f60ce41904193861e03f40d3805281fb0da41ad830f000e064c49981f312f60c1455a82d70376092c07e4161869e32b20a7c13102c2053c44f80070431058609a8905107621cc481823902620da40d78219062229ea098c871149604c206ec2d3069e058418280d703ae03720d0c69f068209e4486417f856e) (ReplayFast.packedGroup 6 0x218a05dc0b703ba02a609f81a90189017e375805e804b02a4012405f80be06cc0c48023039202ec542814b10e902ee09d8041041a0d7c13d818b034602ea02fc1890046017c0198863010206fc43a812d0295017e0c48023010206fc0e683170422017c193802880bf065c09d819d023e32a408281f1069211ac02f84a5030e2a9c1fc41cd810206fc10b812d126a032c4398806825b0d6c09d819d023e04141a4846b00be12940c384250706131c1b6812c831306244e9880a8343362c16e4189858a251c0c4418b839a07140e4813b010224041ce818b01ca05841a08379047e019a08ac88d022a0cec3534189810206fc162821713a613544398207033a201a011c023031221dc53488a48313008c0c488631396206c2f781e9105106260c482c50102251c68381a0831306740c480288273274c4524023804621dc09c818e829721cc414402382ce008a08eccf102960b32082c081020a05d40b040458102070c02240238046018e43b8a4b1045008e03180230239052e678814a823b29c426b8217023a201c5258828842f21d45258820810f0704122819680c70e0409d80810cb201040ca80af037e070c07281b3008a0e8c10b88771046232c42085b100ae018c04342178102070c6388044842b058400a80fd0241000e6198002821f043c00141df83be000a107c3af000501e603c80028207040c0014005800a08e2048c09100050836176800281ef03dc00140f981f2000a104c2fd0005081e16d800283ff0af4001404d809a000a0fec2e5000507360e680028393072400140cd819a000a056c0ad000507ee111800283db001410741e98556000a0edc2ad0005046608c800283a709bc00140098012000a0e2c1c50005073e15480028387099c001416382c6000a09bc137000501be0378002838316bc0014177800a05da062c0c5000506fe17d8002816f02dc00141bd8562000a0dbc00511cd06c6002874283430a6c001419f800a0cda0cec5b70005066e4858002827704ec0014199800a2dc20cbc645000506561068002808301040014095812a000a0c8cdc70005062e1498002830700141aa417f851e000a0bccb7d000505d613f800282db09f4001416984ee000a0b2c75f0005058669c800282b71ba4001415784b6000a0a9c985000504f65df8002826b2fec0014133925e000a094c0050e69049e0e18002824725340014121916e000a08fc9e70005044e12b8002821b094c00141058ad2000a080c5bf000503f6124800281df0ee400140e58ac6000a06dc565000503662b5800281a7159c00140c98a76000a061c539000502be10d80028153170400140a38d52000a04cc3b10005025e2e18002811324e400140818d5a000a03fc35b0692065203dc0030d5a11ac0fd40758006022418781be80d3000c09d86ad0082086c1af82fb05da090429e405f80061ab41a48187094a11ac04c404580060a841f18041043606bc05186748077000c09d804105da0d7c1a6805f034614f4233838900fe0aec0c581fd07920dc44724023800604ec35685b7075e272a002c5450007000c01d800518e20202001c0a90076001404b800305d601a402280750dd606ac181887b105a01441898965033e228c4b98022808b01a4054800305d600ec00286af012e01d40d5830310f620b402886d103ee011423f84ef112a0f24285854f0c5223f43f688a280eb001401d8c7100f501a60548003000e025c0d6830304d601a2001c00310c609ac45281ab00ea21ea001c0a90352000a03ac1390009000e01d80051a52001401d8003012e06b403a849d0076293c47940a98076001401b81a9000a00ec01ccc710071021e17b83dc80f7001404088a480e7001c034c1a9108101864528a331a9d00ee135803b00c20014040813311490186151803b800a025c01d806100d201cc416406980c200ec00281a900d22102030c3d90076001404b806100e71d8c040406180c201cc4528101029d01ce04b803b0b4200140d480da80d31b144f7809680c300ec04b87630009010e0d6882a807709ac1668005010204341ec815f0151008e0118007035221da011c005012e229444a886300a2085c07680690b8a0c4c27780230a5e08c4314858f03ae076c2a740398412208a01bc20902e1006601c803b010e049c021837c800b001400c8037012e06b4527807480a70d9c33a40058032025c14f801905aa00640308841034e025c0168381006e208c0038877058a01ec0d981bd036e01cc1a6890f00a6030c05788cb08822b3c3a387730f0e03240748005031d03260f481d90751030e0308037121e01f6253802e80e706dc0de81b31082208c0038877058a0c540d3802d070206b44478073015e232c2d38935018e1d1c3d2877300fa243c002844101d20f1447d407d862a0d7c2dc8417050a01f402f40af8b6a339a039c841104606dc0de81b3000e21dc162802d094e232c49a80c70e8e1dcc05781d700e603a2057c315034e08a403281ef023e0e6203dc061003206b412c406787960de429e406183520062021c69f0692285c26c403b86ce00e61888369134a010c01d808a806705f440540198226080c01b8097003209cc0198039004a085c1a581850d5606ac381807509920e1c1c58ad904c6213c04d851a807300cc00c8037012e06141c58387052a06ac09180748067))) (q (q (ReplayFast.packedGroup 6 0x232c02fc8731061013600d804d009f003435884410b2a00bc26a8269181e30c452683f50a361a140b98737075a3022026c01b1196006c52782f08083284c02d401983c2013c6658a950a0a0102001c1a90072000c0268019121e293c33f4019801a0da41888007069a0062026c039009a00341c082cd10ea24d40478ccb152a013c7168acf019e054413887490f320d72026c00d0072000c07f801b009a193402f88cb10ee210416281e1035a223c4a48afd01c6087439f405f807213545278a630de2270406386c705c206b4430882b00b3003466a808f0fae076431e404d801a0d3400d8315004a0adc02680a506ce2692026c00d069a006c18a8025056e0e64052836503d5000e00187cd121d000e00d8039000601541a6805f015e006c1878025039205fc04481d308b9000e00d803900b201341a681af0006017e02d8a131046293c4dd405b9082274c4034003815e020401281c902fe074c33a80db08ba0d9c001895080b3006c02ac8cb13a6204a025c00d0a1a1a2c16840398352012c01c800d00360c4424e8c711196259447940538192071406d404d859a208450988c8809706a401c8c71093a08f200dc1a90035011640c8a331109006e15084a7003500b60e281788037006c016809909aa274c40388730a8e20840d98101024d00b604b802d013213544e9880b058a0b8437a81b30bde034a021c2a700a6022a020c1510ea100ee040847d11661a8434e846b073e076c07b80fd07fd00b6187806f012e069c0e4813d0456054c65883a103e623a2014c83117420b3200dc01b1045008e0a7801b835a350200bc69905ae033406c4011816e028c1128970801b00440118017009a07ec05681c1005a010c07f8211023a369c00d83d9001a06145a1893b105620c419e833f058e250422086f3019e24643d0875b033201641ee401b8046004400b804d03f6006c5888c851055008e00880ad0382010c00b802300c6006c1ec81fb042200ec5a18028807720a4416899f1055008e00b801b0022008c588812c805b03b403c402390c229a443d401d905a2c44415401b8356004200bc1a9002300441ec80428023004402f80430036008c0068029002e0bac07f8211003a2104025888f052225041c5818d164a0cd449b87d30eb61e2466a80270fba2ddc05880b300b60b3c31f80a6803b006c0118011002e084402f800d0052021c21a8c0f04d230c400e82c701250076415887f168e2c9c39780a704e2051a00bc08102760d7c020820d015e06fc3b784670346076c08180c107390036040813b05a601ec19d86a7002e03dc0ed80fd0019006e02183d90022010c00d8011004601140d6807704d2017c08684d5149a2b3c2a38cd5025d004602183d90076008c008888f00d2243c0258877133e22940328087119621040168935003a38b416282e113fe2bf45678b950ea61e1c3d18055065a06641f3840b0572027a02ac02d13fe01546af8110802300ec0118069121e21dc19d80751082021c46581ad114a136c0088131014d00ee02183d9004600ec0348211010e019c6f7809101e610d46188c0f04d2024c415886105221d9a049c89705810246040813b033a083c494887b03422182033c03b00d2084403a80f3023a2d0c4148067106101d6040813b033a047c0e481cf054a0414194839a80d302040e1819500d100ee02183d900ea00ec0d6887300ef293c446407580ca00ec043811d105220c416680678882010c07f8a85126a30c46078269004e1cbc0bb87590faa0cb402c807701262eaa032c043010204ec18a819d023e07240d38105046608ac235834900ca07d40f886a703de022c4d283f9017e02f41bb816a80bf010c25382088047019c011804300be2294588888f026e206c42040678046010c00d805f82ce010e02f8043021205f40d4804d816e01340144045810204ec1a6835f015e04640484043808a208c03a804300cd01d602f807500cf017c09d814b100e017c040813b03b602ec09f80e4808b05f402280290087010c02f813b03ee067402681c900ce0d2410a40458086017c1b48075026a01fc022835b0586025407e8009162e21cc5b740958102058404a813b0382076c06c81b3022a21044658b6f1096027420f82d7174a292208ac161010203640d9809503b60e7c49b80bb022a1a9c19d813990e620aa086c0810276210408681db0176005c353834106920cec0b08d3d1055005e235839f02ae07e40e28213002d04362f780fd021a24a458b807b1055010e02f8043021202dc02680ad02fa04e416f8028827305f405b804d027602b40e08081133204e40b181a9071e1c0a09cc0ad016e020426e84e5021e284c06c810316fd010e02f81390086208c0b88075100e0114072c87310410306040813b0382039406083c88087010c0c3c17d040a2292021c17d0272017c15080430052066c24c83c88087341c03a8187146621cc02141878102011409d82cd125a032c57e8a3313260ba426b86f7111a06cc2e5807b02c2036209cc13918e2208a0a5c5ef01fa04344948b4500f6203209fc13b03b6020402081bf01ca06cc0e28937073e20340c886a6827305f409c813580be01d404389d31082284c46540c18182058205dc2d7117e0b4c06c8d850269017e05d805e80c70d2c03c405f80be018a01dc34d06be06f401d412d818a) (ReplayFast.packedGroup 6 0x129c5f98001001a167444a84d518e2293457e86f5186204bc3e0843b0a46051428983bf0431004600080a10005001e00384d5030a24ec1c5851b0136098c0a0894e801300341df859b015e009411d816d03920e8c06d83d70a5210e4689832e800f0004166882d0006000400684a7112a166c0128081015e05b40e481d302ea014c07780db15e61f8c35184ad09aa293c52686f510f61b1c095812901e20794291400581fe000e0008003000a001c00482ff002202b40ae4007801a00143588007002a004c2ca832710e6264c6078d2d0dee1e244f082a11026126440c83bf0302098470e8084802700040068015000a1ac40018211054209ec40984990b3620641df80131326201c0c18afd025e148c335401582fa001a002c007000a002405b81dc800b001c37584d5097600144098099002a2d0c37a805b0bde072404b80d2802b000400384bb000a204c1088169034a201a009c16d007e05fa004c1871045001e0008009000e000c00a88a510e6004a00ac081016e25b405689e480270004006880f019600240038595126a0b8c16482cb05d2303c4c98d2d03621cac150801f00561de444a810b020e31bc0b780ea8017000405780b7015204cc0e88a9f021e030c0ef80170245001e000800700120a8424c889511360034000880f105a30ec431859d00060c6451980dd10f50026000880f00c200044e9880e800f000400688a30476072401280af101e000c040816903a605d406d8895002a14a400388a513a609ec24c83910ce9001e00080f91145000e000817102fa00040b88a3310f6000c0d58186800700040068171000e228c065863113a600bc17182a10d1a0cbc0014007800205c40038187006e057a003c001000e05c4004800b0632000400682a10d6e000c2cd86c5093202341df829909ea003432c8182801700040b880090002003432c80250542000c2cd8081015e05b40e4823b0746036c2948499011a31bc5fa8b7a801300044e98170800f00040b88007030e057c0008171000e061c0548033068e24fa003c001001a05c463882a10006001c24c808d077e00240198347134d0026000800d10c6004c4164007801a00040b88c710542000c2cd8317000e0234006816d02260e8c0248c6e800f31c424c4003800205f444a400180060f6400380030002002c0c980090036000c0008c0f1a5a126402f8873001a201c41b80cb0031002e00680090b2a006c00180010d6234b460784990016008c4058819126a2a141df818104c1008e0068a4b019621b400cc2e314c61a3c07a400b9026292c4334009801a006c001800106b6011c005801906d200244648821035a008a004c00d003638b4358807f06d20bac1ad8047001206b402a8023101a126416386cb126e250402281b30372031c1df802909d2012c24682d9016a0c92014c36906fa06ec1b2869b02c20482011c00d019638ac02b82e905c6008c344899314c61bbc02284d70662050a011c24b01a2032c34e8b0a8033000c000800b001a006c0d68def1c4a0b8c06580c71026202c02c849903c214c45bd804480170b34001800100160534403400b815e0d6c012817f039211640f7804306f60e0c34d869301b50006000800307b100060008007800606a40114001800221cc006801b003200042ce86c50d62272c3788993081e04a40c181b70662173c06a870b1026049457e84f7090a05ec37940018006002c014800d035200c401c800d0b2a18c4358801b0d8a000441883bf158e32d42bd82ef10520c442924001801a001c36285950c6203fc00d8b1509ea13dc0d68c0f1a5a37bc37b87a10eb61dd43c281990082219c1df8cb50afe0004073403183520b340188841001a006c166803110620efc32686b10d8a06b441589871b7a060a018c00d035e02bc1f1802502fe001c18a81c9006207f422c805d045500a6006801b00161ac41c081a9005218c42ca804d108220c440380d5077e301c65a832f192615ec07080df0a6609b40f380b90f0e17ec397404d801a006c00580290d62000c0d485950c6201340a788cb077e32d43bf857b01ae038419c81d7084e21da026c00d001600a400d86310d8a2c5427a8c0f1a5a1bdc3c28041009a003400d830f035a149402ac1cb10250136006880b10ce032c70e832e80830034358819f03c60b9a014c00d0006006c00582cd005201044188a7113960cc426784d7025101060d780af00060f8c00d802502da05fc0e4867508b2003404080ef03fe01ac08d80828017000c0058019001a06a4017803980e621dc53c818e805f003436286310a9e2b1c5388155099e135c27c8c0f0e61006600c81ad0089002e00682cd0006006c00c88c1001620da014c00d059a057c00d88cb1082002e2cd800a8033000c24c400b801a06bc05783e3004a05b40bf81c90cea07f41d1843908b20f740248113045a0c3c2c38281040209340058070800706a400180190052018c0d6800d0b2a11040178841111e24dc4a08acf004e06d452e849d0f3e23cc1df866d180607b41058b74805f293c09c40298032000c00d805b00aa010443988228033003400c80030036001c01781ad149e274c40640198352000c01c801b070201340318019001a165432c84d510e609a46078c31149a00a41fa88290d0a071c0554019801a21dc12788410c66006400640638036)) (q (ReplayFast.packedGroup 4 0x2254029844119a6166400484c9143a0fd40b982508013000c000800d093a002c121889a800f0004001800d0012084400286b1094e06141c583870512001c0b184c90a2a055441a4007800600340c28007119620d40aa8151093a310c479400b810200b401d40098002002c10840058022002400980151062001400681850b2a1ac41c58295070e098c48c815917ee0efc6498c20802b129c001401380120044009800300020034253818507160a541c38263015a02dc32c80811232006400a8441143a2fdc0a484c902aa1cdc38187270a6218ac1c787c7065e045a00cc005001a2b3c0c285950d620e2c14a838704c60b145428bcb126a009c0d8870f03c606043bb82e7148e03a431584851891004e001800d0012001c03e8840802300240068001105a001c45285950d6207240628003001a00040088441000e2294416886300a200f41df8c030cda298464983a3004205dc0ea816500d900260008211000e056c00981850012058c0d580ed01f21324272851b043e10e40bf801d06ca2c5a004c00300020844253800701022104465800901f5004e000800b800e2294076800a800f001c00986eb1686005e00083b68027001c00984d5030a0ed4511865f0a350056001800d006a219a009c00100061bac4168011094e013a003c0070006) (ReplayFast.packedGroup 1 0x60f6400380051686000c0068001000e196400282030102005c0568015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468966 : (runProg 6 (evenMask 217) (s2468966,get4 s2468966 0) p2468966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h33 h58 h60 h64 h94 h106 h108 h123 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468966 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3932,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,Z1905,(R Z2777 u22 22)⟩,⟨⟨(R u71 Z322 71),Z4054,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2181,(R u57 Z2920 57)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,Z1384,Z2412,(R u94 Z3204 94)⟩,⟨(R u14 Z772 14),Z1606,(R Z2641 u123 123),Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1008,(R u101 Z1939 101),Z2798⟩,⟨⟨(R u71 Z364 71),Z4074,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1212,(R u108 Z2258 108),(R u121 Z2942 121)⟩,⟨(R u108 Z592 108),(R (R Z1470 u30 30) u157 157),(R u108 Z2467 108),(R Z3262 u123 123)⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1704 65) 101),(R u60 Z2658 60),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1070 u69 69),Z2028,Z2833⟩,⟨⟨Z436,Z4106,Z436,Z436⟩,Z1233,(R u101 Z2317 101),(R u57 Z3015 57)⟩,⟨Z705,Z1557,(R u121 Z2532 121),(R Z3316 u124 124)⟩,⟨Z891,(R (R Z1787 u3 3) u33 33),Z2686,Z3753⟩⟩,⟨⟨⟨Z181,Z4034,Z181,Z181⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z503,Z4125,Z503,Z503⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u106 Z2367 106),(R u121 Z3143 121)⟩,⟨(R u71 Z745 71),Z1580,Z2586,Z3373⟩,⟨Z926,Z1867,(R u101 Z2736 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3941 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z976,(R u37 Z1909 37),Z2783⟩,⟨⟨(R u71 Z332 71),Z4059,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,(R (R Z2193 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4158,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R Z1391 u123 123),Z2424,Z3231⟩,⟨Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2646 u123 123),Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R u108 Z2267 108),(R u121 Z2977 121)⟩,⟨Z637,Z1499,Z2488,Z3294⟩,⟨(R u65 Z847 65),(R (R Z1734 u33 33) u42 42),(R u60 Z2662 60),Z3647⟩⟩,⟨⟨⟨Z141,(R Z4002 u22 22),Z141,Z141⟩,(R Z1075 u69 69),Z2033,Z2841⟩,⟨⟨(R u14 Z451 14),Z4110,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 (R u26 Z1244 26) 57),Z2329,(R u57 Z3111 57)⟩,⟨(R u7 Z714 7),Z1562,Z2547,Z3321⟩,⟨Z903,Z1813,(R Z2698 u124 124),Z3769⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R u7 Z1143 7),(R u121 (R u106 Z2093 106) 121),Z2886⟩,⟨⟨(R Z515 u3 3),Z4131,(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2382,Z3155⟩,⟨(R u71 Z751 71),Z1586,Z2591,Z3385⟩,⟨(R Z940 u3 3),(R u37 Z1885 37),(R u101 Z2745 101),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1915 37),Z2790⟩,⟨⟨(R u7 Z339 7),Z4064,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1200,(R u108 Z2203 108),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u108 Z576 108),Z4164,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1426,Z2435,(R (R Z3235 u64 64) u191 191)⟩,⟨Z791,(R u94 Z1636 94),Z2650,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1021,(R u101 (R u71 Z1988 71) 101),Z2811⟩,⟨⟨(R u1 Z392 1),Z4090,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,(R u37 Z2281 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u14 Z653 14),(R u94 Z1541 94),(R u57 Z2499 57),Z3304⟩,⟨Z859,(R u106 Z1752 106),(R u60 Z2667 60),Z3665⟩⟩,⟨⟨⟨Z158,(R Z4007 u22 22),Z158,Z158⟩,(R u94 Z1116 94),Z2051,Z2850⟩,⟨⟨(R u106 Z470 106),Z4117,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u57 Z1251 57),Z2343,(R u57 Z3118 57)⟩,⟨(R u7 Z722 7),Z1566,(R (R Z2562 u58 58) u178 178),Z3325⟩,⟨(R Z912 u90 90),Z1819,(R u37 Z2708 37),Z3813⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4044,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z2902⟩,⟨⟨Z523,Z4143,Z523,Z523⟩,(R (R Z1362 u28 28) u155 155),Z2389,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z761 14),Z1591,Z2606,Z3422⟩,⟨Z947,(R u101 Z1891 101),Z2754,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,(R u101 Z1935 101),Z2794⟩,⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1205 u22 22),(R u108 (R u106 Z2250 106) 108),(R u121 Z2934 121)⟩,⟨(R u108 Z582 108),(R (R Z1446 u90 90) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3257⟩,⟨Z803,Z1657,Z2654,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,Z2011,Z2824⟩,⟨⟨(R u65 Z418 65),Z4100,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1227,(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1553,(R u121 Z2519 121),(R Z3311 u124 124)⟩,⟨(R u26 Z878 26),(R u106 Z1758 106),Z2679,Z3689⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4012 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u94 Z1122 94),Z2057,Z2859⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,(R u121 Z1279 121),(R u106 Z2356 106),(R u121 Z3136 121)⟩,⟨(R u71 Z736 71),Z1572,Z2573,Z3352⟩,⟨Z919,(R (R Z1842 u44 44) u164 164),(R u37 Z2716 37),Z3823⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4049,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1165 71),(R u108 (R u106 Z2155 106) 108),Z2909⟩,⟨⟨Z535,Z4148,Z535,Z535⟩,(R (R Z1366 u28 28) u155 155),Z2404,(R u94 Z3193 94)⟩,⟨Z768,Z1597,(R Z2618 u179 179),Z3430⟩,⟨Z958,(R u101 Z1898 101),Z2765,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3936,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u37 Z1906 37),(R Z2778 u22 22)⟩,⟨⟨(R u71 Z327 71),Z4055,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2185,(R u57 Z2922 57)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4154,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1388,Z2414,Z3205⟩,⟨(R u14 Z773 14),Z1614,(R Z2642 u123 123),Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3958,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1011,(R u101 Z1941 101),Z2799⟩,⟨⟨(R u71 Z366 71),Z4075,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,(R u108 (R u106 Z2260 106) 108),(R u121 Z2943 121)⟩,⟨Z593,(R (R Z1471 u30 30) u157 157),Z2470,(R Z3263 u123 123)⟩,⟨(R u1 Z819 1),Z1712,Z2659,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),Z2029,Z2834⟩,⟨⟨Z440,Z4107,Z440,Z440⟩,Z1235,(R u101 Z2320 101),Z3105⟩,⟨(R u7 Z707 7),Z1558,Z2537,Z3317⟩,⟨Z894,(R (R Z1788 u3 3) u33 33),Z2689,Z3754⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z509,Z4128,Z509,Z509⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2369,(R u121 Z3144 121)⟩,⟨(R u71 Z746 71),Z1583,Z2588,Z3375⟩,⟨Z932,(R u37 Z1873 37),(R u101 Z2738 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R u37 Z1910 37),Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4060,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,(R (R Z2194 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4160,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1392 u123 123),Z2427,(R (R Z3232 u64 64) u191 191)⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2647,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u37 (R u7 Z1971 7) 37),Z2807⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1220,(R (R u108 Z2274 108) u124 124),(R u121 (R u106 Z2978 106) 121)⟩,⟨Z644,(R u94 Z1528 94),(R u57 Z2490 57),Z3298⟩,⟨(R u65 Z849 65),(R (R Z1737 u33 33) u42 42),(R u60 Z2664 60),Z3651⟩⟩,⟨⟨⟨Z155,(R Z4004 u22 22),Z155,Z155⟩,(R u94 Z1104 94),Z2034,Z2843⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4112,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R u57 (R u26 Z1245 26) 57),Z2332,(R u57 Z3112 57)⟩,⟨(R u7 Z716 7),Z1563,Z2548,Z3322⟩,⟨Z906,Z1814,Z2700,Z3773⟩⟩,⟨⟨⟨Z189,Z4040,Z189,Z189⟩,(R u7 Z1145 7),(R u121 (R u106 Z2096 106) 121),Z2892⟩,⟨⟨(R Z519 u3 3),Z4140,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1341,Z2383,Z3158⟩,⟨Z754,Z1588,Z2592,Z3386⟩,⟨(R Z943 u3 3),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2746 101),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),Z2791⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1201,Z2207,(R u121 Z2931 121)⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,Z1428,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩,⟨Z794,Z1641,Z2651,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1022,(R u101 (R u71 Z1997 71) 101),Z2813⟩,⟨⟨(R u1 Z396 1),Z4092,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1224,(R u37 Z2285 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u14 Z656 14),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u57 Z2503 57),Z3305⟩,⟨Z864,Z1754,Z2674,Z3666⟩⟩,⟨⟨⟨Z159,(R Z4009 u22 22),Z159,Z159⟩,Z1118,Z2053,Z2855⟩,⟨⟨(R u106 Z481 106),Z4118,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u121 Z1274 121),(R u14 Z2344 14),(R u57 Z3123 57)⟩,⟨(R u7 Z723 7),Z1568,(R (R Z2563 u58 58) u178 178),Z3327⟩,⟨(R Z915 u90 90),Z1822,(R u37 Z2710 37),Z3816⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4045,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u71 Z1158 71),(R u108 (R u106 Z2145 106) 108),Z2906⟩,⟨⟨Z525,Z4145,Z525,Z525⟩,(R (R Z1363 u28 28) u155 155),Z2392,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u14 Z762 14),Z1592,Z2613,Z3424⟩,⟨Z948,(R u101 Z1892 101),Z2755,Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z1000,(R u101 Z1936 101),Z2795⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1206 u22 22),(R u108 (R u106 Z2251 106) 108),(R u121 Z2939 121)⟩,⟨(R u108 Z587 108),Z1447,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3258 u123 123)⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1056,Z2022,Z2829⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1228,(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1554,(R u121 Z2523 121),(R Z3312 u124 124)⟩,⟨(R u26 Z879 26),Z1761,Z2680,Z3690⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4013 u22 22),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1125,Z2058,Z2863⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,(R u121 Z1280 121),Z2358,(R u121 Z3137 121)⟩,⟨(R u71 Z739 71),Z1574,Z2577,Z3353⟩,⟨Z921,(R (R Z1843 u44 44) u164 164),(R u37 Z2719 37),Z3824⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4050,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R u108 (R u106 Z2158 106) 108),Z2910⟩,⟨⟨Z538,Z4149,Z538,Z538⟩,Z1378,Z2406,(R u94 Z3194 94)⟩,⟨(R u14 Z769 14),Z1598,(R Z2619 u179 179),Z3443⟩,⟨Z961,(R u101 Z1899 101),Z2767,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3938,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z971,(R u37 Z1907 37),Z2780⟩,⟨⟨(R u71 Z328 71),Z4057,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2188,(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4156,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1389 u123 123),Z2418,Z3211⟩,⟨(R u14 Z774 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2644 u123 123),Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3959,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1012,Z1957,Z2802⟩,⟨⟨(R u71 Z367 71),Z4077,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,(R u108 (R u106 Z2262 106) 108),(R u121 Z2944 121)⟩,⟨Z599,(R (R Z1472 u30 30) u157 157),(R u108 Z2478 108),Z3292⟩,⟨(R u1 Z821 1),Z1724,Z2660,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4000 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),Z2030,Z2837⟩,⟨⟨(R u26 Z443 26),Z4108,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨(R u7 Z710 7),Z1559,Z2541,Z3318⟩,⟨Z897,(R (R Z1791 u3 3) u33 33),Z2692,Z3756⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,(R u7 Z1139 7),(R u57 Z2083 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u106 Z2372 106),(R u121 Z3149 121)⟩,⟨(R u71 Z748 71),Z1584,Z2589,Z3382⟩,⟨Z935,(R u37 Z1875 37),(R u101 Z2740 101),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1911 37),Z2786⟩,⟨⟨Z334,Z4061,Z334,Z334⟩,Z1191,(R (R Z2195 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨⟨Z574,Z4161,Z574,Z574⟩,(R Z1393 u123 123),Z2430,(R (R Z3233 u64 64) u191 191)⟩,⟨Z778,(R u94 Z1633 94),Z2648,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u37 (R u7 Z1973 7) 37),Z2808⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,Z1221,Z2276,(R u121 (R u106 Z2980 106) 121)⟩,⟨(R (R Z646 u69 69) u78 78),(R u94 Z1530 94),(R u57 Z2493 57),Z3299⟩,⟨(R u65 Z854 65),(R u106 Z1749 106),(R u60 Z2665 60),Z3661⟩⟩,⟨⟨⟨Z156,(R Z4005 u22 22),Z156,Z156⟩,(R u94 Z1107 94),Z2035,Z2845⟩,⟨⟨(R u26 Z454 26),Z4113,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 Z1248 57),(R u14 Z2333 14),(R u57 Z3116 57)⟩,⟨(R u7 Z719 7),Z1564,Z2551,Z3323⟩,⟨Z909,Z1817,(R u37 Z2703 37),Z3774⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4042,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1146 7),(R u121 (R u106 Z2100 106) 121),Z2896⟩,⟨⟨Z520,Z4141,Z520,Z520⟩,Z1353,Z2385,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z758,Z1589,Z2593,Z3388⟩,⟨Z944,(R u101 Z1889 101),Z2748,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1933 101),Z2792⟩,⟨⟨(R u7 Z341 7),Z4067,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,Z2214,(R u121 Z2932 121)⟩,⟨(R u108 Z579 108),Z1437,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3246⟩,⟨Z801,(R u94 Z1644 94),(R u60 Z2652 60),Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3989,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,(R u101 (R u71 Z1999 71) 101),Z2815⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,(R u37 Z2290 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z659 14),(R u94 (R (R Z1551 u78 78) u90 90) 94),(R Z2511 u33 33),Z3306⟩,⟨(R u26 Z866 26),(R u106 Z1755 106),Z2676,Z3668⟩⟩,⟨⟨⟨Z160,(R Z4010 u22 22),Z160,Z160⟩,(R u94 Z1119 94),Z2054,Z2856⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4119,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u121 Z1276 121),(R u14 Z2345 14),(R u57 Z3124 57)⟩,⟨(R u7 Z725 7),Z1569,(R (R Z2565 u58 58) u178 178),Z3328⟩,⟨(R Z916 u90 90),Z1825,(R u37 Z2712 37),Z3820⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4046,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),(R u106 Z2148 106),Z2907⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,(R (R Z1364 u28 28) u155 155),Z2394,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z764,Z1594,(R Z2615 u179 179),Z3425⟩,⟨Z950,(R u101 Z1895 101),Z2758,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,(R u101 Z1937 101),Z2796⟩,⟨⟨(R u71 Z361 71),Z4072,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1209,(R u108 (R u106 Z2253 106) 108),(R u121 Z2940 121)⟩,⟨(R u108 Z588 108),(R (R Z1468 u30 30) u157 157),Z2464,(R Z3259 u123 123)⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,Z2025,Z2830⟩,⟨⟨(R u65 Z427 65),Z4103,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1231,(R u101 Z2313 101),(R u57 Z3013 57)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1555,(R u121 Z2525 121),(R Z3313 u124 124)⟩,⟨(R u26 Z884 26),Z1765,Z2683,Z3706⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4015 u22 22),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1129,Z2059,Z2869⟩,⟨⟨Z499,Z4123,Z499,Z499⟩,(R Z1282 u90 90),(R u106 Z2361 106),(R u121 Z3138 121)⟩,⟨(R u71 Z740 71),Z1577,Z2578,Z3359⟩,⟨Z922,(R (R Z1844 u44 44) u164 164),(R Z2722 u181 181),Z3825⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4052,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R u106 Z2168 106),Z2911⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,Z1379,Z2408,(R u94 Z3199 94)⟩,⟨(R u14 Z770 14),Z1600,(R Z2620 u179 179),Z3445⟩,⟨Z964,(R u101 Z1901 101),Z2770,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z973,(R u37 Z1908 37),Z2781⟩,⟨⟨(R u71 Z330 71),Z4058,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R (R Z2191 u44 44) u171 171),(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4157,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R Z1390 u123 123),Z2420,Z3226⟩,⟨Z775,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,Z1958,Z2804⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,(R u108 (R u106 Z2264 106) 108),(R (R u121 Z2945 121) u123 123)⟩,⟨(R Z625 u5 5),(R u94 Z1475 94),Z2485,Z3293⟩,⟨(R u65 Z840 65),Z1728,(R u60 Z2661 60),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4001 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1074 u69 69),Z2031,Z2839⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4109,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,(R u57 (R u26 Z1242 26) 57),Z2325,(R u57 Z3110 57)⟩,⟨(R u7 Z713 7),Z1560,Z2542,Z3319⟩,⟨Z902,Z1799,(R Z2694 u124 124),Z3757⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R u7 Z1141 7),(R (R Z2086 u33 33) u42 42),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z514 u3 3),Z4130,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R Z2379 u78 78),(R u121 Z3150 121)⟩,⟨(R u71 Z749 71),Z1585,Z2590,Z3384⟩,⟨(R Z938 u3 3),(R u37 Z1876 37),(R u101 Z2742 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1913 37),Z2788⟩,⟨⟨(R u7 Z337 7),Z4063,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1199,(R u108 Z2201 108),(R u57 Z2928 57)⟩,⟨⟨Z575,Z4163,Z575,Z575⟩,Z1425,Z2432,(R (R Z3234 u64 64) u191 191)⟩,⟨Z790,(R u94 Z1634 94),(R u60 Z2649 60),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1020,(R u37 (R u7 Z1974 7) 37),Z2810⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R u37 Z2278 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z647 u69 69) u78 78),(R u94 Z1535 94),(R u57 Z2497 57),Z3300⟩,⟨(R u65 Z856 65),Z1750,Z2666,Z3663⟩⟩,⟨⟨⟨Z157,(R Z4006 u22 22),Z157,Z157⟩,(R u94 Z1111 94),Z2048,Z2847⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4116,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,(R u57 Z1250 57),(R u14 Z2339 14),(R u57 Z3117 57)⟩,⟨(R u7 Z720 7),Z1565,Z2560,Z3324⟩,⟨(R Z911 u90 90),Z1818,(R u37 Z2706 37),Z3811⟩⟩,⟨⟨⟨Z285,Z4043,Z285,Z285⟩,(R u7 Z1148 7),(R u121 Z2106 121),Z2897⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,Z1358,Z2388,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z759 14),Z1590,Z2594,Z3390⟩,⟨Z945,(R u101 Z1890 101),Z2753,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,(R u101 Z1934 101),Z2793⟩,⟨⟨(R u7 Z342 7),Z4068,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1203 u22 22),(R Z2222 u123 123),(R u121 Z2933 121)⟩,⟨(R u108 Z581 108),(R (R Z1443 u90 90) u124 124),(R (R Z2459 u64 64) u176 176),Z3252⟩,⟨Z802,(R u94 Z1647 94),Z2653,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1046 u5 5) u22 22),(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1226,(R u37 Z2291 37),(R u57 Z3010 57)⟩,⟨(R u14 Z665 14),(R u94 (R (R Z1552 u78 78) u90 90) 94),(R u121 Z2516 121),Z3310⟩,⟨(R u26 Z873 26),(R u106 Z1756 106),Z2677,Z3670⟩⟩,⟨⟨⟨Z161,(R Z4011 u22 22),Z161,Z161⟩,(R u94 Z1120 94),Z2056,Z2858⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R u121 Z1277 121),(R u14 Z2349 14),(R u121 Z3132 121)⟩,⟨(R Z728 u143 143),Z1571,Z2568,Z3351⟩,⟨Z917,(R (R Z1839 u44 44) u164 164),(R u37 Z2714 37),Z3821⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4048,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),(R u108 (R u106 Z2154 106) 108),Z2908⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,(R (R Z1365 u28 28) u155 155),Z2401,Z3192⟩,⟨Z765,Z1595,(R Z2616 u179 179),Z3427⟩,⟨Z952,(R u101 Z1896 101),Z2764,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1004,(R u101 Z1938 101),Z2797⟩,⟨⟨(R u71 Z363 71),Z4073,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,(R u108 Z2256 108),(R u121 Z2941 121)⟩,⟨(R u108 Z590 108),(R (R Z1469 u30 30) u157 157),(R u108 Z2466 108),(R Z3260 u123 123)⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),Z2657,Z3632⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,Z1067,Z2026,Z2832⟩,⟨⟨(R u65 Z430 65),Z4104,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1232,(R u101 Z2316 101),(R u57 Z3014 57)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1556,(R u121 Z2529 121),(R Z3315 u124 124)⟩,⟨(R Z887 u22 22),Z1773,Z2685,Z3752⟩⟩,⟨⟨⟨Z179,(R Z4016 u22 22),Z179,Z179⟩,(R u7 Z1132 7),Z2064,Z2875⟩,⟨⟨Z500,Z4124,Z500,Z500⟩,(R u26 Z1296 26),(R u106 Z2366 106),(R u121 Z3142 121)⟩,⟨(R u71 Z742 71),Z1579,Z2579,Z3372⟩,⟨Z924,(R u108 Z1855 108),(R u101 Z2729 101),Z3854⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4053,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2170,(R u57 Z2919 57)⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,Z1381,Z2411,(R u94 Z3200 94)⟩,⟨(R u14 Z771 14),Z1603,Z2627,Z3446⟩,⟨Z966,(R u101 (R Z1904 u69 69) 101),(R Z2776 u22 22),Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468966 ok2468966)
