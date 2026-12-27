import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2077240 : Store4 := (node (node (node (node (node (lf 548869) (lf 417811) (lf 1144045712696787118) (lf 10469629980)) (node (lf 2214731785) (lf 565315) (lf 3252619) (lf 786496)) (node (lf 10805829783) (lf 1531274456545656852) (lf 3522881) (lf 10805829783)) (node (lf 26940786663461) (lf 1062977070778040516) (lf 3506547) (lf 26940786663461))) (node (node (lf 2483101701) (lf 855785096552530086) (lf 1007715) (lf 125355600674856)) (node (lf 14161240211) (lf 1035941177349128326) (lf 3293455) (lf 688207)) (node (lf 53330676293649) (lf 53332555767885) (lf 3424597) (lf 53330676293649)) (node (lf 102815948431523) (lf 57731273498665) (lf 196615) (lf 102815948431523))) (node (node (lf 1368199) (lf 483373) (lf 2105577) (lf 138550008840236)) (node (lf 30238650343447) (lf 100344827939109294114897932) (lf 3375401) (lf 786518)) (node (lf 3020234789) (lf 105785658223678075989245982) (lf 3375457) (lf 3020234789)) (node (lf 1062946280693858444) (lf 15906726059) (lf 1106004) (lf 1062946280693858444))) (node (node (lf 112711552868493) (lf 69823216705583) (lf 14093884496544902529118) (lf 13087752250)) (node (lf 981871590655615122) (lf 6510223437) (lf 3522869) (lf 981871590655615122)) (node (lf 30239321546787) (lf 15772459235) (lf 3457383) (lf 30239321546787)) (node (lf 3288719405) (lf 139104127590605) (lf 548888) (lf 3288719405)))) (node (node (node (lf 1106053) (lf 12282388627) (lf 7449747505) (lf 125354795368476)) (node (lf 10805715085) (lf 1728707) (lf 3416479) (lf 17046683712)) (node (lf 12819095707) (lf 12618104422856248573974) (lf 3342661) (lf 12819095707)) (node (lf 10920940892388331929636) (lf 1062977070777794724) (lf 3219847) (lf 10920940892388331929636))) (node (node (lf 10000375941) (lf 855784546461073558) (lf 811059) (lf 100067101294636)) (node (lf 46730922074131) (lf 12175328519692063703106) (lf 3227927) (lf 1695840)) (node (lf 2886000675) (lf 68725718556701) (lf 3359063) (lf 2886000675)) (node (lf 1053937981860438178) (lf 15638257893) (lf 11543085063) (lf 1053937981860438178))) (node (node (lf 22541666164741) (lf 532509) (lf 8523833451) (lf 12214362166)) (node (lf 100615985488019) (lf 15906611405) (lf 3522857) (lf 17046683734)) (node (lf 6778298373) (lf 53332690051105) (lf 3490145) (lf 6778298373)) (node (lf 4228243495) (lf 1941613) (lf 1106016) (lf 4228243495))) (node (node (lf 253969) (lf 96111964126363120197550110) (lf 14093884494345342271550) (lf 12482953274)) (node (lf 121506572230805) (lf 1728595) (lf 3506487) (lf 121506572230805)) (node (lf 56628540153895) (lf 15772442787) (lf 3391851) (lf 56628540153895)) (node (lf 4362477613) (lf 1135037413930598604) (lf 688152) (lf 4362477613)))) (node (node (node (lf 1204359) (lf 417829) (lf 1657385143260479536) (lf 94569274638376)) (node (lf 11879587985) (lf 55531042021381) (lf 3547567) (lf 1597526)) (node (lf 53328528793625) (lf 14967087323) (lf 3162443) (lf 53328528793625)) (node (lf 8560118009301034123428) (lf 128108608643239) (lf 3539325) (lf 8560118009301034123428))) (node (node (lf 13221798021) (lf 4228341803) (lf 1728691) (lf 13087637548)) (node (lf 5704458261) (lf 1794243) (lf 3424537) (lf 16913129596)) (node (lf 11476983971) (lf 139103053652125) (lf 3539287) (lf 11476983971)) (node (lf 130304007577771) (lf 15638257833) (lf 12482723847) (lf 130304007577771))) (node (node (lf 92918464454789) (lf 1024029) (lf 1711436586065690716) (lf 12214501430)) (node (lf 1261025489527685128) (lf 663631) (lf 3391789) (lf 17046683744)) (node (lf 125905692565667) (lf 1585320401457250336) (lf 3391845) (lf 125905692565667)) (node (lf 16040468655) (lf 7315693645) (lf 17046683655) (lf 16040468655))) (node (node (lf 1187975) (lf 140200551866543) (lf 140754602934462) (lf 138550948364346)) (node (lf 990879889489084556) (lf 6107619411) (lf 3326269) (lf 990879889489084556)) (node (lf 100616656707747) (lf 59930162520101) (lf 3375473) (lf 100616656707747)) (node (lf 91880723694654925561987088) (lf 8523735147) (lf 15435874328) (lf 91880723694654925561987088)))) (node (node (node (lf 1597603) (lf 11437512784544503578662) (lf 1007735) (lf 13892911144)) (node (lf 82814444134824463330082835) (lf 15369543813) (lf 3162383) (lf 16912449603)) (node (lf 53328528777241) (lf 999920078253867162) (lf 3342667) (lf 53328528777241)) (node (lf 8560118009301034107016) (lf 1044962122311188646) (lf 3441023) (lf 8560118009301034107016))) (node (node (lf 319495) (lf 104466155389082) (lf 8523800631) (lf 11543429164)) (node (lf 1237015) (lf 1679437) (lf 3195163) (lf 786516)) (node (lf 1351717) (lf 69825498701915) (lf 3277149) (lf 1351717)) (node (lf 130303739076749) (lf 1925227) (lf 1597575) (lf 130303739076749))) (node (node (lf 1155085) (lf 69823350956087) (lf 2089087) (lf 138550679928886)) (node (lf 102815008792731) (lf 1712335) (lf 3391797) (lf 138553901154406)) (node (lf 125905692565637) (lf 7181475939) (lf 3539301) (lf 125905692565637)) (node (lf 12819226791) (lf 110016824868412175078228012) (lf 11543085080) (lf 12819226791))) (node (node (lf 1695903) (lf 4362592305) (lf 3162371) (lf 647232)) (node (lf 4228128799) (lf 1531274456545771588) (lf 3408193) (lf 4228128799)) (node (lf 127005875298467) (lf 13134568226422340206628) (lf 3482023) (lf 127005875298467)) (node (lf 1466419) (lf 69826438324327) (lf 100066027552796) (lf 1466419))))) (node (node (node (node (lf 286739) (lf 3959840787) (lf 1144045712428351662) (lf 10469670940)) (node (lf 3288473609) (lf 581699) (lf 3285391) (lf 15301640256)) (node (lf 12819112095) (lf 12618104422856248672326) (lf 3547567) (lf 12819112095)) (node (lf 22542605918217) (lf 1062977070778040484) (lf 3252619) (lf 22542605918217))) (node (node (lf 4630585349) (lf 855785096552530070) (lf 1007699) (lf 126455112319016)) (node (lf 7748434236364146507923) (lf 1630405) (lf 3326223) (lf 1695828)) (node (lf 10805821584) (lf 68725987057749) (lf 3473749) (lf 10805821584)) (node (lf 129205167038635) (lf 7047274537) (lf 1105944) (lf 129205167038635))) (node (node (lf 1630343) (lf 483357) (lf 2105529) (lf 139649520484396)) (node (lf 47830836387863) (lf 15906513101) (lf 3408169) (lf 15301640278)) (node (lf 2751766533) (lf 122610177917086) (lf 3408225) (lf 2751766533)) (node (lf 3288719399) (lf 16040943787) (lf 704519) (lf 3288719399))) (node (node (lf 95118293049477) (lf 69823216705567) (lf 14093884496544902529086) (lf 12482895930)) (node (lf 1286173) (lf 6510223377) (lf 3359031) (lf 1286173)) (node (lf 56627600613411) (lf 15369789603) (lf 3506535) (lf 56627600613411)) (node (lf 3288719401) (lf 139104127590573) (lf 1597464) (lf 3288719401)))) (node (node (node (lf 1204357) (lf 12550824099) (lf 7315529777) (lf 126454307012636)) (node (lf 14026940557) (lf 1859779) (lf 3449251) (lf 1695811)) (node (lf 12819095703) (lf 1794139) (lf 3211591) (lf 12819095703)) (node (lf 10920940892388331929608) (lf 1892455) (lf 3416479) (lf 10920940892388331929608))) (node (node (lf 13221601413) (lf 12416639145) (lf 679987) (lf 102266124582956)) (node (lf 5704425491) (lf 1695949) (lf 3277079) (lf 15302516836)) (node (lf 11208532131) (lf 105181121531399715726917660) (lf 3408215) (lf 11208532131)) (node (lf 1417261) (lf 15638257893) (lf 11543830572) (lf 1417261))) (node (node (lf 22541666230281) (lf 1024065) (lf 8523833435) (lf 13087719478)) (node (lf 86871553228934) (lf 15906480269) (lf 3195179) (lf 15301640288)) (node (lf 88255274378863047984037892) (lf 53332689952801) (lf 3514795) (lf 88255274378863047984037892)) (node (lf 7449600047) (lf 7315742821) (lf 15301927012) (lf 7449600047))) (node (node (lf 385041) (lf 105015911309487) (lf 141304358887615) (lf 12483035194)) (node (lf 88521223348365) (lf 5839167571) (lf 3522871) (lf 88521223348365)) (node (lf 88858040197222780681601030) (lf 8634112179769926238370) (lf 3457387) (lf 88858040197222780681601030)) (node (lf 4362477609) (lf 1067481769849749676) (lf 704536) (lf 4362477609)))) (node (node (node (lf 1335431) (lf 303125) (lf 1657385143260282928) (lf 102265856147496)) (node (lf 14027071633) (lf 11953940561512599404548) (lf 3178761) (lf 786499)) (node (lf 53330676293663) (lf 14832853203) (lf 3195211) (lf 53330676293663)) (node (lf 8560081976655523119240) (lf 127008828350631) (lf 3359103) (lf 8560081976655523119240))) (node (node (lf 7231862348606289805445) (lf 4228341787) (lf 15168323762) (lf 11543371820)) (node (lf 5704491029) (lf 1925315) (lf 3473689) (lf 17046683727)) (node (lf 15235080355) (lf 121510666272924) (lf 3359067) (lf 15235080355)) (node (lf 130303739125925) (lf 1908965) (lf 12483354682) (lf 130303739125925))) (node (node (lf 9731907717) (lf 11658900736126495326236) (lf 17181941996) (lf 12214517814)) (node (lf 1261025489527668744) (lf 647239) (lf 3457327) (lf 126459138850916)) (node (lf 95119098552453) (lf 1585320401323032608) (lf 3424613) (lf 95119098552453)) (node (lf 11745452199) (lf 7315693613) (lf 17046757502) (lf 11745452199))) (node (node (lf 1302673) (lf 140200551866527) (lf 140203706269886) (lf 139650460008506)) (node (lf 990878240020267148) (lf 14698569875) (lf 3277119) (lf 990878240020267148)) (node (lf 127004935774371) (lf 55531981545509) (lf 3408241) (lf 127004935774371)) (node (lf 97318524526761) (lf 7449960495) (lf 16912449560) (lf 97318524526761)))) (node (node (node (lf 873787397950718084) (lf 11437512784544503578646) (lf 974947) (lf 11274977320)) (node (lf 10403094675) (lf 1630279) (lf 3211535) (lf 16913031292)) (node (lf 35736342700049) (lf 1810525) (lf 3457357) (lf 35736342700049)) (node (lf 1400875) (lf 1071984270166769830) (lf 3473791) (lf 1400875))) (node (node (lf 581639) (lf 102816283967642) (lf 7986798679) (lf 11543511084)) (node (lf 17044108140563) (lf 5436448837) (lf 3178789) (lf 15435874388)) (node (lf 2751766563) (lf 69825498701911) (lf 3244383) (lf 2751766563)) (node (lf 792728653582860428) (lf 7315742763) (lf 1695751) (lf 792728653582860428))) (node (node (lf 9887652997286160605188) (lf 69823350956079) (lf 69826975227967) (lf 139650191573046)) (node (lf 102814874558611) (lf 1695943) (lf 3424565) (lf 139653412798566)) (node (lf 1026915284114751620) (lf 6778806307) (lf 3359079) (lf 1026915284114751620)) (node (lf 16040452263) (lf 139104127639781) (lf 12214255640) (lf 16040452263))) (node (node (lf 1695919) (lf 4362592289) (lf 3187075) (lf 1695808)) (node (lf 4228112407) (lf 1531274456545771540) (lf 3440961) (lf 4228112407)) (node (lf 6715398561535624495238) (lf 13134550210374361710628) (lf 3359091) (lf 6715398561535624495238)) (node (lf 450611) (lf 69826438324271) (lf 102265050841116) (lf 450611))))) (node (node (node (node (lf 548883) (lf 12550856883) (lf 7449976913) (lf 10469687324)) (node (lf 5435957257) (lf 680003) (lf 3326211) (lf 15435874368)) (node (lf 14966595743) (lf 12618104422856248672278) (lf 3178821) (lf 14966595743)) (node (lf 26940786647049) (lf 1044961022799544484) (lf 3449251) (lf 26940786647049))) (node (node (lf 4630814725) (lf 828762948696850582) (lf 1007667) (lf 138549740404776)) (node (lf 1220629) (lf 1630345) (lf 3391763) (lf 1695830)) (node (lf 2617548835) (lf 53332555767837) (lf 3490133) (lf 2617548835)) (node (lf 129205167055019) (lf 7047258153) (lf 10469212167) (lf 129205167055019))) (node (node (lf 1122313) (lf 1024059) (lf 17181769912) (lf 102266795671606)) (node (lf 47832447000599) (lf 14832738501) (lf 3424553) (lf 15435874390)) (node (lf 6778331173) (lf 139652943691934) (lf 3440993) (lf 6778331173)) (node (lf 7449485359) (lf 15772442795) (lf 1106006) (lf 7449485359))) (node (node (lf 112711552966797) (lf 69823216672815) (lf 14093884496544902398014) (lf 13893058618)) (node (lf 88521223397525) (lf 14027432081) (lf 3408183) (lf 88521223397525)) (node (lf 30239724216359) (lf 15772475619) (lf 3228009) (lf 30239724216359)) (node (lf 4362477615) (lf 130307497500845) (lf 647192) (lf 4362477615)))) (node (node (node (lf 1335429) (lf 12550824083) (lf 7047094321) (lf 138548935098396)) (node (lf 10805715081) (lf 1613893) (lf 3482023) (lf 688195)) (node (lf 1318945) (lf 6376104027) (lf 3227975) (lf 1318945)) (node (lf 10920940892388331913224) (lf 108203214782563847118798918) (lf 3441021) (lf 10920940892388331913224))) (node (node (lf 11074183301) (lf 12416630952) (lf 13651140118577370775602) (lf 11543248940)) (node (lf 46731190542357) (lf 1794253) (lf 3375385) (lf 15436734566)) (node (lf 11476967587) (lf 105181121517887267174711324) (lf 3424599) (lf 11476967587)) (node (lf 90673421184014633310388236) (lf 1908967) (lf 12214255623) (lf 90673421184014633310388236))) (node (node (lf 9739988966106397196292) (lf 368669) (lf 8523833403) (lf 12214460470)) (node (lf 1261025489527685140) (lf 8707854109071898083468) (lf 3244331) (lf 15435874400)) (node (lf 95119098552483) (lf 1585320401457348688) (lf 3539297) (lf 95119098552483)) (node (lf 91277957943850287122169894) (lf 8389501035) (lf 16912449543) (lf 91277957943850287122169894))) (node (node (lf 647185) (lf 105015911309471) (lf 140754603065566) (lf 125356808634426)) (node (lf 720662262378037388) (lf 6107603027) (lf 3244349) (lf 720662262378037388)) (node (lf 88859811084653856798556166) (lf 1876069) (lf 3178861) (lf 88859811084653856798556166)) (node (lf 3288670225) (lf 1957999) (lf 786456) (lf 3288670225)))) (node (node (node (lf 1335443) (lf 169328146415636) (lf 1657385142991847472) (lf 11274813480)) (node (lf 14027202705) (lf 15369609413) (lf 3211529) (lf 1597536)) (node (lf 18143888220177) (lf 14832853147) (lf 3244363) (lf 18143888220177)) (node (lf 8560118005452542083208) (lf 1071984270166999238) (lf 3383707) (lf 8560118005452542083208))) (node (node (lf 73735) (lf 104466155454634) (lf 8523800679) (lf 13892943916)) (node (lf 5704425477) (lf 1925339) (lf 3490073) (lf 17047347326)) (node (lf 15235113123) (lf 1826911) (lf 3490139) (lf 15235113123)) (node (lf 130303739125901) (lf 15638241449) (lf 524295) (lf 130303739125901))) (node (node (lf 11342520453) (lf 1564735) (lf 17181941980) (lf 12214599734)) (node (lf 1269787) (lf 778319) (lf 3178801) (lf 138553766936676)) (node (lf 125905692598437) (lf 1859683) (lf 3457381) (lf 125905692598437)) (node (lf 12819226795) (lf 8389501005) (lf 10469212184) (lf 12819226795))) (node (node (lf 1302663) (lf 1144019321196232862) (lf 17249067261) (lf 548928)) (node (lf 990879889489035404) (lf 119860928987282) (lf 3350935) (lf 990879889489035404)) (node (lf 100617059377319) (lf 57731139018789) (lf 3441009) (lf 100617059377319)) (node (lf 97318390276241) (lf 8523735143) (lf 17046683672) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 11437512780695877238806) (lf 974931) (lf 11274993704)) (node (lf 10403111059) (lf 12027664488512300269574) (lf 3244303) (lf 17046683715)) (node (lf 53328528744465) (lf 53332555817045) (lf 3375445) (lf 53328528744465)) (node (lf 10994520702001000833058) (lf 1071983720075411622) (lf 3506559) (lf 10994520702001000833058))) (node (node (lf 1122439) (lf 855786745484361882) (lf 7986798647) (lf 125355869110316)) (node (lf 30238247673875) (lf 6241787981) (lf 3211559) (lf 16912449620)) (node (lf 55528088969251) (lf 53332690001951) (lf 3277151) (lf 55528088969251)) (node (lf 1062946280693907596) (lf 109412288176133265261609002) (lf 1695879) (lf 1062946280693907596))) (node (node (lf 95117487743109) (lf 69823350956063) (lf 69826975096895) (lf 12482773050)) (node (lf 120409073885339) (lf 1827023) (lf 3473717) (lf 139654889193596)) (node (lf 1368103) (lf 7181492323) (lf 3408231) (lf 1368103)) (node (lf 16040583343) (lf 130307900350637) (lf 12482723864) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 4362477601) (lf 3195139) (lf 688192)) (node (lf 6375596055) (lf 1531270608053633044) (lf 3473729) (lf 6375596055)) (node (lf 8486285992611741450374) (lf 13134568224772871192612) (lf 3391859) (lf 8486285992611741450374)) (node (lf 483379) (lf 140203773485287) (lf 10469507100) (lf 483379))))) (node (node (node (node (lf 9518817198302440767492) (lf 12282388643) (lf 7449944113) (lf 10469769244)) (node (lf 5436219409) (lf 1630403) (lf 3350935) (lf 16912449600)) (node (lf 10671579287) (lf 12618104419007622332438) (lf 3227973) (lf 10671579287)) (node (lf 57727112224777) (lf 1062975421309026468) (lf 3187075) (lf 57727112224777))) (node (node (lf 11074084997) (lf 855785096552431766) (lf 811091) (lf 139649252048936)) (node (lf 1677893651) (lf 1044949476048404616) (lf 3211543) (lf 786511)) (node (lf 2885984291) (lf 53332555702301) (lf 3539285) (lf 2885984291)) (node (lf 129205167022243) (lf 1621353597059760168) (lf 11275395112) (lf 129205167022243))) (node (node (lf 13745036271621) (lf 532525) (lf 8523849851) (lf 12214337590)) (node (lf 84023517546408279781031942) (lf 15906480325) (lf 3457321) (lf 16912449622)) (node (lf 6778363941) (lf 53332690051153) (lf 3473761) (lf 6778363941)) (node (lf 4228243499) (lf 1071986469458690218) (lf 786439) (lf 4228243499))) (node (node (lf 918828891648401540) (lf 69823216672799) (lf 14093884496544365527102) (lf 12482936890)) (node (lf 121506840682651) (lf 114912791199888) (lf 3424567) (lf 121506840682651)) (node (lf 56628003282983) (lf 15504007331) (lf 3359083) (lf 56628003282983)) (node (lf 3288703017) (lf 139104127393965) (lf 1695768) (lf 3288703017)))) (node (node (node (lf 1597573) (lf 837769598262853778) (lf 1657385143260479568) (lf 139648446742556)) (node (lf 11879456905) (lf 55531042086981) (lf 3514795) (lf 1597524)) (node (lf 35736342749209) (lf 104576584825608357357961242) (lf 3342663) (lf 35736342749209)) (node (lf 6789194545579406164104) (lf 108203214782563847118798886) (lf 3506557) (lf 6789194545579406164104))) (node (node (lf 13221666949) (lf 1531963) (lf 1859763) (lf 11543273516)) (node (lf 1677893637) (lf 1925327) (lf 3408153) (lf 16912449615)) (node (lf 15235063971) (lf 139103053766813) (lf 3490135) (lf 15235063971)) (node (lf 97318390292645) (lf 15638257833) (lf 12214919222) (lf 97318390292645))) (node (node (lf 9740061023700435124228) (lf 1024045) (lf 2072701) (lf 13893025846)) (node (lf 1261021641035644936) (lf 1695823) (lf 3309867) (lf 16912449632)) (node (lf 125905424130211) (lf 1585320401457348640) (lf 3375461) (lf 125905424130211)) (node (lf 12819243183) (lf 8389501029) (lf 16912539772) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 140200551866551) (lf 140754603065534) (lf 126456320278586)) (node (lf 990879889489084564) (lf 5704933395) (lf 3277117) (lf 990879889489084564)) (node (lf 88859811120685952352403462) (lf 57731139264549) (lf 3285391) (lf 88859811120685952352403462)) (node (lf 4362477585) (lf 7449960551) (lf 15301640216) (lf 4362477585)))) (node (node (node (lf 1597587) (lf 1499191) (lf 1657384043480219696) (lf 13087604776)) (node (lf 7674638256168252833928) (lf 13758931077) (lf 3260685) (lf 15302418532)) (node (lf 35736342732825) (lf 14698569883) (lf 3260747) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 1071984270166999206) (lf 3408255) (lf 8560118009301034123400))) (node (node (lf 188423) (lf 104466155454618) (lf 8523800663) (lf 11543412780)) (node (lf 10000416900) (lf 1053962173398220994) (lf 3522841) (lf 704596)) (node (lf 8338730055520019054755) (lf 53332690034775) (lf 3244381) (lf 8338730055520019054755)) (node (lf 130304007577765) (lf 1908905) (lf 1105984) (lf 130304007577765))) (node (node (lf 11342585993) (lf 69823350956091) (lf 16980476124) (lf 125356540198966)) (node (lf 10404369013426501156891) (lf 909391) (lf 3375413) (lf 139653278580836)) (node (lf 125905424130181) (lf 6913040483) (lf 3506533) (lf 125905424130181)) (node (lf 16040452267) (lf 8389500973) (lf 11274616856) (lf 16040452267))) (node (node (lf 1433735) (lf 1144019320927797406) (lf 17249059068) (lf 1597504)) (node (lf 1302559) (lf 51132995625029) (lf 3375425) (lf 1302559)) (node (lf 127005875314855) (lf 59930162274341) (lf 3457393) (lf 127005875314855)) (node (lf 97318457409680) (lf 8523735087) (lf 92369446043676) (lf 97318457409680)))) (node (node (node (lf 1409359877) (lf 7010591510958326464662) (lf 974899) (lf 11275075624)) (node (lf 14161207443) (lf 12027736546106338197510) (lf 3260687) (lf 17047249022)) (node (lf 53330676293657) (lf 53332555816989) (lf 3391829) (lf 53330676293657)) (node (lf 102816082665643) (lf 7047274597) (lf 3539327) (lf 102816082665643))) (node (node (lf 1237127) (lf 532539) (lf 7986667575) (lf 126455380754476)) (node (lf 47830433718291) (lf 6241755205) (lf 3227943) (lf 17046683732)) (node (lf 6778298403) (lf 69825498701855) (lf 3318163) (lf 6778298403)) (node (lf 1062944631225090188) (lf 16040960235) (lf 688135) (lf 1062944631225090188))) (node (node (lf 95118293082253) (lf 69823216705591) (lf 69826438225983) (lf 12482797626)) (node (lf 120409073868947) (lf 1958095) (lf 3506485) (lf 120409073868947)) (node (lf 25841275035683) (lf 15504023779) (lf 3424615) (lf 25841275035683)) (node (lf 1450033) (lf 139104127639725) (lf 524312) (lf 1450033))) (node (node (lf 1187857) (lf 1441187619047604256) (lf 3227907) (lf 704576)) (node (lf 6375858207) (lf 12544200348022960848916) (lf 3506497) (lf 6375858207)) (node (lf 1384489) (lf 13134568226422339960868) (lf 3424627) (lf 1384489)) (node (lf 417827) (lf 131407411994799) (lf 10469531676) (lf 417827))))))
set_option maxRecDepth 524288 in
private def p2077240 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x83410582b08b4707fc100847e8af315e411b459581b209b411c458b840a09bc11a458980a2025a2c3c07d01b208e218ac3150aff15fc2c2c20b0475160e0fd821a8b0307ec10c457f856215e42bec20d047515e606f82b08aef1a8c0d081a3001e159600b8564893f10fc24f401b8b92006a2b7c5cf0add15ae2d1856a8ad316bc2b445678b6e159a2b2c5c10d1d15862e285648a97172c2b0453f8ba6152a27ac5a70a7d0ec62d584f485a70b6c1d842b78b7a0ada143c043050d0a8616d82a0853f0b4c14f429d85a60a7214fc283053d0a76141829c856f16e415b401980320ada007c00f056d005e00b82b680371a5400d456f8d36006a2b5c5e3003515a6325801a8acf19dc00d45658d22006a2b0c6970035152e34f801a8a7f185c00d44f58c62006a158c2b100350a1e143801a85130a2400d428b8516006a003c4f5000d13c627a84f080df14fc03744978ade125a289c5830ac912fe2c184be8953160c254450d8b061432281c5890a2511f62c4847c8933161c24c44c98a06132228dc5850a35134e2c584d28943162c25040998b16026224ec54b093914be2a5852e894b15e425242c18af20b020e6c579039914d62bc85768a6715e42b043bd8b2a0ef2187c595061d10b62c0842c8a3715fc21644d38afa10b21dec567077912962b583bc894315a41de430f8a660c3a24ec535061d0b0628d82c0839b134c0e64099894a0262037c4a100dd126624c806e890b12740374007890a001a398c0370ead1ca610287288e5f0b7c39746eb806a1baa386c205044513ce1ef873887630a1c1d84047840a011a0b7c03902dd05ae01c816a82db00e40b6429385020a4a1a0c2d50681013e01a804e809b00d4026429f80760a7a14ec03b0539031e01b80c685cf09bc23942d985b20b9a065c03f019505f6020817c82f701040bd42f585120bd2200c2df0801100e16f840286d70a2c1b5434385ba0d0a1a2c2dd06890a8614382a083af075c3b6449f85d603141824269893e01ba0f6c0070e62129a07fc4630822078c230841101fe07b42798268805b026c01680b688fb11f4003409181221c323c7c379085208523c6c1f500f915ee2ca857a8f17068411a4311862211c22d9c03f008208a210fc5b300fa081401f8041043d16ce33285b28f1308143c3c1a304691e162eb81450bdd14461df846e8553144415444f389e601ba24fc56f093d1e0e0a2863c8f0307ec0b4477f862a08da3bec66b0ce60cec334477b80be03b2263c215098e06223bcc06302a606fa3bbc2eb05f51dd616f82db07351dce0a381410c411dc6020804307350c1e17583068edf0d7c1ca45b38b6601f23b6c3c303511dae0ab83828ed305340d081ba8ecf068409b44798b0e11e400345078b06141a3b2c1c304311cd6144845508a60c4c39a47638d9210fc32d476184961a2228cc51905511d7e0a283a503191d7605880d28eb70c8c17d475988460bea3abc0c1017a12023aac1450ea707ec10a475182ba0892385c21508560bea263c70b098d13560b886fa896f031421f821a83e307c426a806e896316142584491892212da24dc49b00dd123624684c6898b161426245158a2a0aa2377c0d3098e15e4259451f8dde147a3a7c34901991d163a286728e9b08ac111474b81621d2608f80cc8e8f0dec21382fc8e8b08fc3444743827208523a0c0b105f91cfe14a838080530a5c01482cc8a2f05c411044838552120c28b473d80ca070225ac54b09691cee14c83848e73068c0df4169887a05a410c4737874205a40c445298b2a14a239ac2c907820ada279c49f0ade13ca288c2930a22161c282447b88f61444154473387ea0cec23347318b1211f21d8c3b105411cbe1df840103ba075c11a472d85d60c12234c357086a0e3a233c4690832119a395c41f084a11920e8c1db03a2065a290c5850a411ca6023807d0e2f03641368236808f067c38b401f808e007c2ef448987ea103a00fc047010a020400f80230911144e28982a88e2f09ac11a4489849617cc2f487170bda147c2f584890a860d441a9833b063617d4139c47508a909c6138827300f91c9e323826f0d111c960d0823a8e47081413682228e430cec232471f83e601f238ec247047e18aa38dc6ed05f91c6612585f28e2f0bf417585ea8e2b091c12586408e270d7c1c0471187c60e0a387c39f06f51c360e7810300f91c2e24684dc8e1315cc2a8c58b0aa11c1e1ab86848973162425c44d18b161342382c3e308a5132e2c484ca8d1f1a3c00d47038b821a8c03e45538b0a154a330c6610b66006a380c5930a811bfe37284c089c70334271859509591bf603782a90936162428946fb8442089408580ca8a93152c2a445718b2615c22afc5850abd13ae24884ea8df30ed41c145938b2a164a37bc3f50821139e2c284e68deb0c14379c5990a5b161429646f18792114a270c49109c11bbe2c584ae8ddb123c26f457b8af610b2375c06f009e12642c384928dc3017c0e044a38a1e121e03784870945149637082fa891f123c29246e985e610ca2adc5950ab51b9e27b86e58b2a138a240c00700de11f42c4849a88ff001c240847e8dc70de426e85558af21552280c4910a011b8627c84db8b16147a245c48b09b51b7e06e823a89b3162c26c44d58932161c26a412d825a06a4159c2b300350c9e170832706a5) (ReplayFast.packedGroup 6 0x165c2ce850109a614bc2a481f90e5a127c1a880b90c8a10343d2822287b30fd408f85b10cbe198c23d85030ada14341a8854d0a8e140429a8803093607bc209824707b114362d8865f0cc618ac2f184f71005128e333866905d6177408f85b10cbe198c25185150a1a0a7c40385310a5214042a088030bc60d42251c43708920fc43f3876d0b3e167414f85010a921434401835105c61212234c27f0fe6104a14dc5cb0882197423a86730cd6201414d811f0bb90a6e2d8865f0cc60a6c17182e10bba19a433382eb0c5613dc2a08803069e0c7428d84a30a5a1664234825d0f6609fa234c43708d21bf414f844907e21db2251c669086e199c2ee85b10cc6201c396829f0186128a28dc2eb086e16c432f866307ea19b42ce859b0b3214bc299849f0e5a191405c80c30dfa11241ae851b071e07e43a8466d87ea1ccc3f3825d08921bf2315c669086e199c2ee82e105c616c432f86630a52164c403872d018611a414f83f50e661f9c12d861388921ffa234c50f0a1a121c3d083f708cd0a6e1a885410a9a151c37285290b26132429a846907da0fd4337829b02ba18ac30981eb0312105c09c83c90f220514336429b87360a6c403c6690cce10dc3aec2eb060518ae0ae81770c8a10e412c872b043111a61a8854d0a8e14d424885410b26156c233841504b2077c0f581e90c8a184c3158469008a17743ae866688d3065c0cc815d02ee055433784690cd920162e584750ef9200e12d81e504fd20061fa869f08ce112434b47ff88961bf20c7c04503be063a2f1c2e30bc50df6213837c874305141d047fd860a108c390471d875e11122e5c65d04921c742fd845307be172a284c293000e14222e5c66508aa0f9c2e547fb823e09fa3fcc4230fcd1d56058869b0ea9172e19785ca853b02c414e47f787660e023cbc3050f2e03323fac47508dd1fce29a84fc8e37091432e437b83a61c6a057c0af06f6034c25784d909b6085401287408fe3052410a437b8042008c1bd456f8fd215bc3c5c20b0f151fa610680db046d1f9625b87e5093d1c6e09881a8871b1fa41a8421b83f6096410d429d828a0a74214842706f71c6c10a429d828a0dea0b3c38f071a059c14e47ef84921a1a14ec4a305391fb606180bf09011fae0a283788fd312c42a247e7886e0cec2304691886e14a42c983030d2211823f2c52f09d11f8e175832308a2163429087e181620bea1f9c2ef05f9080e10182ef09a5078e0f183f286b714541ad847e827b0d6c09e44c7898e1f2437e45c58c6616a431786fc851708642e2821a831b0d8c145418b831a04940c543f387e610423dfc7b10f7e0f4428143cb87a20f2c1bb8519000e0bbc05482fc8fbf1ac400c800f002e15ba3eec33508c9159635185648fb702e43a841158096045406947d984ce099424d413d827a0de23ebc04b0236034a39cc4170e720b8c24d47cb8f8a0bec15f87ca8fab11f423f849b07e61452068c31d069d00d601b803501a11f4e16882d708291f46144828b0865072e0f181c9039606241bb84108f9f0b4416a83508f9b0b84190834c857f0bec15f82fc8f97120c29c832a8f930a1414082fc8f8f190c3cf86d681fb043c07e80cc8f8b0bb418682fa8f870cec063430f85da0c7419c830e83db0bac17781ed018d126624c849b0a0a11f417782fb05fa0afc14947c185ae0b542304739882e104417087388f7f1ec41bf828f0a051eee0b187ba8f7b18643de47bb8f76184a3dec00f0032005c27a47bb847e18520b1c1630ce21ee611f86868f6f0fd421a84608f6b0d443d9c40908cd1ec61e5835906f11ebe176831d05f51eb620a834b08cd1eae1f883cb08211ea614a83ab07011e9e1bc818906aa05741cb45718ae210423d2c25504fd1e8e1ed845682c7058c3a7c74f0ccd159600785648e9f08fc33e437b86f615642ab84e1091e0854215874082c7058c3a74783817208a2330c67b0cc11d1e0a08782898f00dc01a80ce82c711540b1865d03fa19dc22686810cf219d42da80b1098e1a0c0a283a5042a135c26f84dd0b2612d424785550d2a1d1c147867f05d610dc3c9857b05f609841318359063a1bf2348c29b07da0e52263c79f0d21058e23a80b1047e16c432f86630cd619cc38e877d0cd210dc3cc82eb017e030c3d18437023e07ac0a283a50dde012402581630f42121413f83f709ee164c23341638a1a168c23f8215098e135c0b18529053e0c0a3d1c79f0cd91e8612d825d09091bbe377875e8f3f0f8c22b43a186ae0e841bc479d87a2105a08bc11f022e181a3cdc64f0032003c00b85688f330bac3a483050f2f14a425647958e121042056c0ad064a0bea3c9c44d0e411e461af83a90705076e1ca839903b610023a7c74f0bb91e1e1d984448edb118437983028eaf0c7419085188e9f08fc2ef473987e2140a390c4370e411a7e21a83f508c51a6e06282eb09ae137c29484b5091e127c3a782fa8b97003c2e5469786720cfc37e46958096047406943b1801e0ec2348c2410c591a3e17782fa8cef11d434446618032005c00785668c970cec33f463186420d4a30bc3ad072d178e17086fc8763005c00c83b08b97006400b86608acb00642b245c582ca058439845c1887208622dec05f037516e6365813f0b5f1a4c35385c70901087e0fa81f3043d16ae1068787002d169e26c84e48563)) (q (ReplayFast.packedGroup 6 0x4c3b481f50e3d0e663b084470d3e15c42cb81eb0aa20e64341472d82d21a12392c6250e47092c30a419584961a120b4c6830c8e05a40ca471b84961892387c6210c4e0594311470982a209c40df46fb83d6187a0dcc1b904fd09c61ee86fa83b307ec25b41b9823e1c62084c1a100260034202820b00ca017c00c827106d21614084872904ee07640ee81b9078d1c061f383df00311bee1f280188deb092c341431986320e941d186d2863318841cf862282d307ec18c81688d2f01cc065466f88ea178e22982c908a9019e07780f30112019a202c0dd05621c921bbc0b10fe20ddc10a40a981521a3a1a6c40507ee0d4c1a6811d032d161e225833908c210141a6457987ea1e52298c0dd01e1070603181c089c7136c38544ab81ba08da24cc3c10469102e13484ab018d101e36b82590cad0ec60a1813b08fd0cf61058367029a1d9a19bc08d03250c662758558843710e410d430f81ba03ca16cc0dd06310b461688406859b1f24166415b850a056a06fc01101bd03fe3e080fe85a71f2424c402d85a200b2166c2d50f950a8616b87d483970e940e54207883a19ba0f9c2d70a6107b616885e282c30b5419b4039807205820d7c0370fd9065e16a8696832b0e8c271415b806e07b2073c22b02b50386125871a8193112c187409586be1ea2049c6350761010e02182d2811f010c15040558d6a003c02a408b8496091c3e386dc80bb0e8c19e4057834608ea02ac6b50032005c29f402d88160652013c0270cb607ec2e986b501620edc344811f0496092411f82470dba183c14d86430d9210fc062869b09461d2410a8255095a12bc09c86e509b608743bb815d06360644047845703e606c42c340278e8a1a24364811f076e02c4102822b004e05dc36d81750ba61ad417582a1005a149c29185010922155406680d30172030c111825504da01f403f8045023e1acc0bf827f048e077c0f2864303321bac0aa8139015e008c36b84290e1d00b611581750ba6081c35a82eb01620edc05687410a5a0bec307828d0dba0c6c22b802d00aa015c29f807d01921c8a016c2a705860b640458095012603c40cc802d01e9009e0ba85d30d6a042c112822100fa02e4344825500ae047c3a481970962077c27d827e801701740058031004e06bc0d98237012e0b3407380e087870cec3f240df81be083400a800b056a15e41e1823a8dbf0f8c0e04377827e0dda244c3d30ce21c2424446918a2e1bea0bac20502ea09ac1104671828e0f4c1b24207802a081a31ec0db01e5042e112810b0441158e17a84328abf00fc02082268a2f00fc020822483ef064404781f689ab05543164207840e1352286c1f500a2054c0cc446b840e145a083c1a90dbd027604e810682d704a40b544018792104a0b2c447079e05921cdc3230676111c2c685450b3211441a684050fcd0bc63848378813f0bac04f42a58c8211d4321409f88760cec04f83f502ba0bc20f4c67d03d218da104c68303d218f204fc3f5086e0744104855f0172166411182550e6500f61db8177032e0a941cd809f00790f0e0ea81a8877b11d42224399879e0d961ab839f06f10a261f18388850f0b7c16e846c84130cec1fa81d10ac6157c29785990ff20c120e8c357073e0e3a0cac5e308120ef2083c1070195023e0c8808f0329056e0bb83af02b608241448221044e10bc1038399050e0a940ca819703a20d940654289875e082438e817703ba0a241cc8043054a06540cb83c30df50a2638e8177051108260bb83af072e1dc421786fa82b70ebc0bb87750016004400a8209044a088408584010a360e5c152835f032a065c0ad81cf0f1910060bb809f0e39094612887ee813f082411081dd044a027c14484328787081c10282870a1a0d960a9807303ed0a262178365044211ac200403d807a05dc1d787750a360e642178367044a08843e8810b03ba014403e41db840a0d7c1d4839903b60e540bc83bf078610cc3c88381047a028401882888cdf0ba421187dd063107660ea81d9026d083e00c820e81370bcc04d8318841f005c00782b7041e1f42331c6630439029e0a28201014e08521bbc37707960bb417e431f863e0ce41a7435b86b20d6a336c13f08fd19a6042808106a1199e24880ce82cb0e7c2b8416182ca058424046638306033a32fc4650e020d3a2b8c69f07ea15c2322c3c90f210cf60f58188866f0cf419b86fc8c5702e411245cb84560ed422245b184561c722b6c3a5028a0622298c3f707e21bf2296c2eb01621d6a28dc3af0735143623581dd04e9138e1e783570fd50a6e14d867104961972251c4e30b051106069833f0dd510561a58414880f10242f1844908c50a6e2e5844305350f6627484e70a5e16643fe42f18442089412a80b90dea119a14dc5cb08ea19cc32e866b05360bc422083d904ba0cfc089840706a2103431584f704fd101e2a0854d0b261404233840704fd11062e584750efa19ac22087cd0ccd1106333854309b619a417582bf01621772178c5cb0882197423a86730cd60ce4251850d0a820bc4334450d869a0c7433342f185e210dc19c844b0a52164c18287e70e4202e41fa825504b219bc3228691085e088a251c3390c5615042ee8667023e03421ecc29b0cba172c23a86730cd6113c2ee86690efa199c08f843705d6128c1fa839f07b211241ae87e70b3e) (q (ReplayFast.packedGroup 6 0x30c18e848503da12fc224835d094a05ac1c741a782f219ec35285e70322193c0b8822b05d6047c19d825504ae19941028223017202c43cb413582f219ec35285e7023e0cec09a86b10e6616742a4834f0636115a0c8c33b04b2127c379873282ff193c0bc80790cf505ee1e8819682f304d418a86b082e7001c287417180f618620b4c64f011f01ec30c8177075e1dd203dc17f011e05a432781350d6211d433d807b0d6905a604782dd05be05c4352808f08861aa419d84370bce05a418d817f0d1616ec35180b106460c74190867b03d61e643dd80b90186081411182550ff613dc27d85930962119c3eb81f282d31aa42f381690d6a0cec35182eb0fc214842a2834f023e19ea0b4c08f05ba0b7c0b441718d6a05a623a82e701c21ac20a7c56d027a05ba09ac24b0cf504ce1d88514811f19ec16e82df026a193c04786b505ce04ca047c08f07ea0e8c0f5824b0d62053c3788410829f023c12586b10ae615440e7845307920f8c1d086aa811f092c35686b1029e095412b825b04ba0a6c09a864f040a023c35583a503d61a2c2dd82cf046e114c06a83c90d461aa40b484c1098a03242ba873882d3023c35581eb0ada05741d68774829f1ab40a786a8811f0ea4047416587a214620a7c6b103d60b7c123863508a60f241f186ab074a05140a784c50aa60eb43d3414f83d613ec3fd85e6829b0eb4222413582fe085c09a807b829a1ab41d6807a829b09640f583a307ea1e0427385990e6e1aa209ac2870d6904ce11f8664825f054c0e0407b85b601ec16f83950eea0d9c0bd408f85b60b7c3b7407983f609642e040678456064200ac14d02d201e433d8015067a1a2200ac0130cea19e42da81090c5a1a14340820b07ea0054115817102ea06fc235817900fe0954341839f0ce20b24244854f03c2164c0b240158c8e1a14084820b002a023c33f812f00ce0ad418c412f876e0fd4316833108ae0f8416382c30d060a9c33882c90bbe01142ac81e901620314333407982d2053403c814e813f0cbc16c407988b2082c0978457066204d403c806706d2069c1e38133046901e622c820b00f201ec35686a90d461aac04f8276826b0d8c0b9409f8456027c352412f825e1ab4354807b00f2116409a827784ee1e2c0e7c2470c6904d615582af00f6082c115813507c61aac352809f0d4504d60b8822b02f20faa099c1dd080504be105812f00ce0da421982b5039d04be10582ad0662115c16581cf086604cc0978135046a08ec06c8013001a00541db80b701ea048c0488336839f005417a40678212003400a801901ba0cbc05b8066829f05a4105800d002a0c540848313067a1b5c1b1814f076a10cc1c183e107b6006405b81ce867b0c54105801508ea19bc22a832f00320c661b48562862b0b7c16e86b508ea11b2189c36d02d20c4c23a866f08a60fac1b48169041610cc00a8247054a115419782f48627091c32142c987a60b220b4c6870d6204240b442c98ce20e7c3ca4179829e0ed40fb4173829e1be20b2c2e1100105361b3833d02e60ebc3ba839702f208ac0a681650c8105361b3820b00260034219814d08ea19bc1fe84550e6a0c5400c414d841605320e7c2ad01ba0c4c033417986ce05cc1d783970eea082c00a817908661c7423a8691029b1cbc0a641bf821605d403e41798d0e0cf40b4c2470c8105961238686829b0d9c105845706260cc400c81a70b0a0f1c1ff823501b209da084c2c9021103ee07d80cc82131dc408481a1029a16542b8858b0256004c00684050e1205e40b483c9037a077c12586830d0a05943444179827206ec2bc835482d30c64227872504960e64342414d82d204ac00981a10212073c2c88617012218940a68571037e03640bc46258256073c39146178ed21c8a2c8c1cf0256113c0d08109047203642b8872486ab077c38741cf8026003420281a102121c24095878b04aa16420b4c12b0026003420281a102121c2400c878b06d209540b481bd078e073c1aa82c90806162c2c8c24b0e590d560d0858501b204242b8835482d304240d0858501b215c42c8861502120684009800d080a164431287090c2e05a2312c013001a10140d081090e120e943414617828a1a0a0b4c5910792004c00684050f16095409581a102121c2416486850732162c0b44591849604aa2bcc1450de90d56391812a85930d9c009800d080a1d9a0dbc7b1090506262cb8462826f02c419184510b22163427085210e1504ae009800d080a1db438081a1021204dc0dd81390ed2189438486d50792082c34381eb02561b6437f81890db904ae3b681a1021204dc0dd812f0256082c0db858b0e5e185a0dbc1a100260034202876d0e02042409b87690c4a1c2436a86bd0cb21b3c2f987550d8d06261d28579074104de0068013080a068408487090eda1c041e4820b036e04dc312857101b208ea0bcc2c901e104de0ef86d5074a068410581450ee205e40c4874502ba154c09b857506ce1b6437f86f70db905e60a284c109861b942a883a106f21b641aa841b026e05740bc85810cb11dc612a878a8dff162c11a865904aa1bfa3b3c20b0ecd1db60d08013021206fc105812f001a10143b3c0150ac51d4623c84928e6f13ec2ba87ad04fd1bfe39b86ff0f011d160c4837902ba0d5409b471f8496191a084c1090f150cf60b9833c8ae3) (ReplayFast.packedGroup 6 0x8d40e9817c826b118c233844706761b1a021c67f067605dc29485930086108c2268305026a1972021c33b02ee1c84230825507da08842178042856b0cec3ae42af806e00ec18385c28557044c1a742a587e21d5a138c00f003209c2085c2b702150a1e0ac838684ef05543884271802e15aa121c63b07be006a001c2430006176c21f85ea8487090c00185de8487090c13b800308ea09c213bc00304d909c61248247047e17542ec85dd00f6081422a85e308a60cbc1ef827084db1c642ef4243800617d421b85ea845b0f9c198845680870e7402183968307060c124823f0bf5087e00880090026173c125856683c719f40dfc24b0d7905fe19783310f35040613782050451022607780f3020202240914171846e0274114416f801e005c00c85608037005c0078019003505363cf862c804f08142194003829a05c4013817f000611141d98277043e0c8c1db816e82f30edc31341718006009c0bf84450f0e0edc0018455063605be20e841f04ee08b413680b105f605140b7414d804e090a017c45507be0cbc2b2402782fe0534001c17103c6009c227802f02fe107420c800302e21a0433e80b106461d6c122824f034e0384290862d040a09bc03d87e9046e163428b856701b211440e7815303ae0f24370400380061a240b8c24b004f05c40df800301160a1c017817f004d05c60018287005e05fc0b88475043e039c01741718006009c045402f855e0a94157802f083a106415580b104960c8c3ad86470c2a149c290843d02e213842c686850d061d4c0bc8450855f00bc15781bf88ea06fa157c0030ec600be001802f01160a96125868081171b4423a86ce805f05fc017844f04960914127829b040a145c23b826f034e18b40e787e90d2e1c32017c2a5005e11d40bf80e1040a09bc01ec223013a08da017c0b10006107c2e986270dba19dc12481eb048e183c11f86430536073c017805f04aa00f43fd808b09f2051426c8214854b0a94155c24b0cf90a9600182878d7e11d435e42778d7610ec35b4271802e0adc00787d084db188c21d861c84871b3421d86c0845b1b0c21d86d2843f1b1c21d86d8841f1dcc3a3861082130f241eb84d50f2101ee03d810883c301ec138412b80f604aa007c07b001d005e03d801683af01ec10f401980f60062048c07b0121073e03d872880fb01ec03e417f82fe08ac0e781d7048e078a0ebc629087e18e20e7c17f0456075c0e781e0832b065436c41e98e3e19620f0c1bf0496078a0e7c07b08ea19bc22a845307be073c19781e1041d073e0e7824903c7191c21f867e83c301ec22983df08aa0424197800f002e1e6c21f856083af000c0bf822b0ec505fe0bf822c839f17e421f8604837f196421f86c682ff05fc0df80e083831c54343824f0c59038614d80e10f7106fe0bf81a7000608140c8826f046e037406c8443068611c20d3c2510c1a092c2fe41918ec21b720bfc17f0459061603d877f002e003c15b87d082ff000c0bf86890cee19bc22a8453030a19841ef83c10c5a162c120829a830b0c44197826f030717f4121829a82ff113c0018247047e0a6c0bf82a50c8611542f1845304de162c18883c1012505fe03d8003047e0a6c1248047005e09bc13685d30c1e01f402f86bf02fe00f605880030c1e107420f831b007a0cbc3f080550a4e13cc270874282ff110c22a402f847e0a6c10285b30f16113c1238249047e0a6c11b8235005e1dfc01e810b054a075c2378642821701ec3c485ab001e1f4201ec66f0662183a017c44f08aa115c23a82a507be0f9c30780dd00a9000e0018439086e194a001c435000610dc362400380f610dc001822b075e05dc222867f007a08fc123829b0c7208140ba81f50a2e042c03e4003800610dc30e402b805e00ac0794179827219120b8c41b083e05141d283cf0dc60852001c003086e19fa0b7c6ed042905ae1d283788007000c21b86c0806b09243024003849610dc21a86c5006a000c0a284370d86050409c87910d8e0f8c31b403583d6047c05880030276050c0a2841d02de0c8418e816b09f213ec27e84ff09b612c429a85490f921d0401a80cd01a61a543e78293030e060c282850708f611e43d080bb05a60fec0e683bb03c505ae08f80b1000604ec0a1814504fe096c12e816b0a9a150c2a3849109b614d401a80d30d2a061c3e982d282d7047c13f845d04ba096c22d824b016205ac001813b0286051421b87cf06a205e42938523092214d40b84179816210dc17185c305a505c608f80d3030e10441e484570d8d05be08f841d0fc2149c29085010a8a05c20b5c003023e107418d816b01621f8429385210a0212442a280d3069e06140b74003800602c40b54171869e05be22e827e82d710dc35b4003823e07ac21b8439086a107c10a824b09be13742458247096a152424684fb006a033434a87cf04fe096c12e845d0f420d3c25484bf0636031c001816f0ada1b1c22b86c307c618e20b4c34f057a0d4209ac0b9011f0814112407b80f605e421a843902d21ab203dc6a90bce01ec356808f0c9e1a94062867b02f201ec356808f0c9e09640b882db05be146c0ae86a502fe021e19d83d880f71a8c33d81790d4a179c08f83f5067601ec34585bb059e0bac0c881a70e6604d42cf859d0b360f24280852f0a9214cc13f8803060a0d441a78087081a)))) (q (q (ReplayFast.packedGroup 6 0x3b426d80690272044c31f83f501de167c2cd8501092214cc13f80d3031e077c022815d033207441da820881df18cc2d4862f023e03bc18d832108ae0f24081411384560ebc0bb81f682070fd4400846701ef07941a3846881eb200c13f8313067e1ed2077c7770c7103b631985a90c5e13e42a1859701d7200c13f80d10f6a0cfc18982d10c6101a608f80b109b2136c17c8215014a0c842cf859d092215243a4806901a502d612386330b5218bc08f80b103d61fec27b84f909f613f427f86e50b26136426d84b10a6a15243a480d30d2a012405282110276061c05a828b0c5102d6319862f042e02ac18d8457079210441fb81af0c7102ae155815b05f502963d782150e161094395832108c601e619f81f2809b001c1524039889e0924123823f0baa176414d812b045a00e412a82590fd2176c2b582050f1212ac00740398492175412385d9047e0a6c11680a50bde00e4109878506ba115422b8103016a0f241ef80eb01ca09c4185810d029204fc09c85d90b4217842f2804d064202ac0ef81ef03ca06ec0cd80790b2e035407b8123011a0edc221819881ab184c37e81f306b2128203cc1e503de077c08685a10bc2179440085f1075e0c4c07b833f02461ed404685410332064c372822b02ba01e42ed40ab861604342f085e504fe13dc27c84fd0a52164c26d8535040e0bf41ba87ab0822140c1fa850b053e0ad42f5404d809a200c13f81ef0156165c2ce84db0a920bd4155848081570c2c10382fb0a421514187404d89ee13e42c984db040e0bea01cc04d0492175412385d9047e0a6c05285ef0072043405a831b06ba175c1d280aa816b113c095845707ce0f7c13880dd01e2018c0da857d0ad502ae13e8121022616842f082f90a8615cc2cb80f503a60c240f98414809b08fc14d804d00710296227812b0f3e0b74198832f05be15aa026c27d0242044c086844f0492175412385d9025616842f085e5014a02d4055810301de0c6c198835d04e20b7c2eb83b90ad60b7403185ef01da0e9406a815f0a82151c13a80c90a6a0d2c3ce804c82bf0e942d085e10bca03d4026844b0672074c176849d0b39013637e8519009a001c2cf815f099215b207ac2bb05c20f4420b833d0ae901361d281f30a06146439b8495000e1314026818a807308fc14d85a10bc2179407a85db03f600e43a984d709be122c3728593091e152427d82190f5e200c13f81ef0f6a070c19f823986420c4a01cc2470bb209242ea85a10bc21794052810306360d7401c85d68207115c1f383df04e2037407780f300be06d40918103047100e605580b503d60a4c01c82e30a9a0d4a07ac2470bb208fc14d82490baa081438b82c906361e7c22b80f50bde0f241f383df014a09c406e823b036606c40da80f1024602341be85d7072b08ac1c3c3b703310df60f583a504fe13e426c85510f1d0b262d085e105920be427c85430b2e200c13f80d1061f0aac168835285f3136427142c9889e09242ea82470bb204ac2d085e10bca029405a80f506620cbc1ae82df0bae15ac1498009059103d602382050e2e113c095845701ea0f9c1ef812304e2017c187429383d609fc27b84f909f613fc2c984db098a15240e982ab06a60b840f984630846112417c85030a2a1254283804d0ebe0a4a1bcc0210162051402582d382760b4a042c0210fc20d4c0ad808502761baa18cc0b10f5e047c3f082ab08460c620b6c4490dca164c10c846307f205b21b6c44904b20fec231859f0a0213ac3b2827e86cf07cc2314307895a12c42c984fb0a8a0c1a15ec1490162047c069836709ee164c10382bc86cf047c05880d30e92052409f88030dd6013c05d8750865b07fc100832b88fa125402743198632118a0c7c0d3031e09fa186c607047e19ac05885c90b8e1a4c3538753042a1954212842b039e0afc3a0807f0522168c29b87a106560c34232406980d20d9a142c285065a14e4241844908ca118c19f83fb04d10da6092873086cf10ac0ff82010e82008c28442bd8e82013c1b984950af611242814069885607fc1008741052211f424a84a7009e01a43e1866883870aac0e141bd86620cbc2b2857707be06f207ac2bd01ea018c2b5435d889e04ac198832f05be09c42b583df03461de2142c44b06721192140c28505021a343a085e086ab00dc2df874b0b41074e225833903a6119215dc28f057617a408f8352831b0ecc1c483830532063201cc50109d609fc2c08113024200e21a1c36107b61daa19ec5530a420df417c433786c20f6c1c141c384fe070c1a942ab867e0aaa18cc27f06a6071416841c383860b4218bc0b50fe10b5e05583f285ab0b5c16a8466862b092c3674185885e0612020c3f50081021e0438582862707cc30984628613119c232844b03e50c1e3da827e85eb02ac34742e7841a1ba216fc20d01b6015c00b42dd8f3e0cbc198806302b213cc007414f874a0f4c338814e84eb15042a685430b2614042a8846508ce09fc22583f702421efc089849a82e705cc14f40ef81ba03ba020c55b0b260e3c21087b6807f00fc020807500ee157c047827485b7123c2ce42cf8492180a165c31705e90b2603f81ce8263081409840d1867203420c4c4d30311074e13d834e826304c40e9403b806e00ec18442bd8022036c3bd807c826308a4098823481df0cbc07741d38452) (ReplayFast.packedGroup 6 0x9e4012806700d200fc2fc801f0bee08143a64007808a1452002c00104f2091c124825b04ba096412a8039023e08fc14d80b1000e14ac25784c30a8615cc1aa874901a603443e780b900d21e842548005004a019c2fc8205044608a4115815d0bee04c42b6860907c61e7c04a806b8efe0cca002c283000a0ad4063406784aa1fa408f80690f9e034412d825d04b2009403d80370ad2007416e8067080d01a6171866900d20d4a033c48700ce1ce43d5816480cf0e9437540258c5208141118229046a08ac1bd86110772012c2e281ed0c61001e0008279048e092412d825d04b2095401c811f047e0a6c05884db0502001c2fc8205004a0b8c03384b3096214d42a2835306a201a618d845f0802115a033c7490d2a02e43a685f6807f18042d284db09b202c417c8215009a0c6c215879f0e820a443044025847e0a6c10282370c02169426d80b1004a007c2fb822b013a088a003c00104b2095411f829b000e16b401b85a8800f00e411f829b000209543f484db05020964058800700da01fc171803f00f608b401b8569003a018c026813909e605fc3cd80dd046e03c42188123020a0b62026c4db0f5e136417c821506360c840fc84250852168c22b82350a2a0f240cd804587e2128201fc4db016218a41028237046a037401f80450636115c24c809306f60f84110822b041d011608f82fb06a60ba42a6843309220f143a4837b0f0500fe102823501620be418d845508ae12641bd84430441001e11f829b04aa1fa405884db0f5e096c12e8259000e01ec01280370ad2007416e8407027e193426d825b04ba1e8424d84cb0796067423f80d5064202a201bc22d00f608143c4823701ba042a012c4db0f5e136417c821506360c840fc84250852115c0f982350f820f240cd84a10df9001e11f829b0fd2136c05886330c52121c10282350e2e066c003801f0c2208ac0658222803f02c40a2814305a5001e26d87af09b20be410a831b06421d5c212842908ae07cc1e484a0800300e408f80b10492091c00085a50c0217fc003859f0b2e166c28084e1092213ac299880304fe1d2406981eb03de01a409c82110042007c05585f8803f09fc0f585f701a601140ef822b01ce063c0cc860b02ba0ed41fa81d10c11001e08f85ff0c02169400384f90a8609fc06881ef0175001e08f85ff0c02169405884d909b61ebc01f85f903f6128c05e8753000e01ac0f782e304fe13dc27d84ff0dca12c42a4821901a61a541a98125003e0c8423f847d0a2a12f40b640078162047c25180c1017a07ec3d78067004a13dc27d86e5096208640698125004211fc003873108f20db425d85150eae00dc0a5403f823e00fc0f782e304fe13fc2a483510676181201fc2170162136c26c85ff0b4a029402685f701ce182c3998604806f0a3c18040018072047c11f829b016a08b4058803f006e00042cf85970b3a166c28084e1092213ac26d8549100609fc3a480d305021f3c0f5808300d20844010808501570da410c4085823e02c406987cf0f5e1d2401b808480d302c43a98068800300e4058811f007e00dc11f829b016a08b416a800103de0b8c13f84f909f613f427f84d909b612c429a854905021ebc069869506a6007c18d832108ae0f24234841707ea0fc428a85130b460e9c10a813f06ea0b5c23f400185aa02c408f8037000202aa01bc037094616b2000c11f0162000432487c903f6128c060851d0a4e1b9428084e109220864401827f0ea6034c0c086ea81570b5408f80c3023e02c426c84db014a084403380ab094602f4060802509ee13ec37284b10432034c09280210655009605887af05aa047c4018239004902ae03380b10f5e0b5408f80ed09f613f427f84b10a921d240698085810a0c6c190879f08ae195c1ef80ef0f35021601080b101560214093812503ca0fdc0e640ed80ce02c43d782d5023e200c012831b06421e7c22b83130cae0f7c19f80ed0f35009608f880305aa02c418c82fb06021534211802509221104232406785aa07ac0a1804d0ff61b9c145403f8072047c11f829b016a08b4058821700ce03ac01f859f0b2e1674280849109b61524401827f0e92034c14087cf03be07ac022806902720844042831b06421e7c22b83df072a02c43d786210f7a03be06e82bc810b047c3e782ab010903ae102807b023e01fc0f781cf04fe0044004851709f608ac258869509e900fe16a8217023e02c401f8283000a1f2428e85270a4214a428084910a8a0ad4401827f0e921ed419f840a807f0b5408f803f018713e42a180ea817703d419082e106a500fe26c84db007d019e1aa84ad0a520aba01fc0b10f5e0b5408f823f0536081410b80b500f6029409c8211009a02ec115803f039e017c0fa86e109e60f241f1806706d610cc17487e1057e03bc081833f060e1d2406186c480cf0ebc0bb8066817702c43d782d5045a047c05d831b06421e7c22b862107920f7c07787bd067e03b606e8307057902ee17d830105d2108c219869f08c6119431183f707e20d7c0cb828f0c41013605887af05aa047c0f5814302761fec27d84fd09fe12c429a85490e92034c055818706360c8422b83c901de104405d804c816b091c05a80ed0c5207ec1e1863881df07cc18980f7061103b630885a90c5e047c11f829b0162085c102822b0e2e00fc0ba807d00fe)) (q (ReplayFast.packedGroup 6 0x4e4198832f00d2021434181470c5a13cc16f80630acd02161da833680f301242ef406d827202c42da8679028a0504341862d07c61e443428059009101a6198832f0cc101661fa83a30a3a149c2ad859309221ccc34f84670d2a108419f8166809302c4025400d800219f400686150bbe1a04058805909ae137c26e848f0aaa012c02483250bfa0c6c2c9844f0cea19e4115801f089a112422b865d0eae0f24102801502ea13c412981ab00ce1a0c021c36500861a1202cc6150bbe1a0422780b10b6e16d433a82150ea607e4212842b03fa191c32e822b02ea007c2cf85970922136c2a882f9015a1d0418d85fd08ae1c5c00a83c900fa01fc02c81ab00ce1a0c1488365065a1a1406781770c55019e3d183e1020e198202cc1fd089e16d433a862d04a61e7c27686830522168a00fc7210cfd003600085df0d0219f405885b50cea19e4024801f049a09042fe865d001a085426b84df09ba164c25a848f0aaa1a543d7804b06360c8422b83c900ba108c02c80af02220d24184405d88c601e423240598842108c224816b05521d02025c7770cfd0036000867d009208140f381ab0bbe1a040588429009613442a882f90636115c1e4816b0d061e8c1f0866101ba037c11b823b04d6066c0d481ad001a016405b80f28097165c325872a8093177c340864703f60f0c33f401f8bbe1a04058801f0cba07f410a84d70b261e4c33f401f816219e41178205003e085426b84df09ba164c25a848f0aaa1a543d7804105f60c0417484230866118c232869f07ee0fc419f8685098e0d7c1478682808318b422786750cf20c6c19283210f3e094c34184ef074a06da00fc2050c5a02c42db8041039e17f408c8325003e0be42578114808308bc316844f0b6e16d433a807f003e043408c85fd04a608b403d805f09da00942d182df003a1f4200fc22f0c5a113c2da8675003e0c6c192879f04a61a0c02084ec803f08040ff842501620be432f84af0a86165c19c833f01a60d4c231804905c20a82000c01f0002078a020c0b10856168c024829101a6147c3a0401f800203840008315003e0964000825504ba096c136824b0cb2081410f8477038209e402085cb045616c436a82230442065405c815d07ea1d2c0e885330965010612586af0d32047c058871b008204ec0a186c706761e640d782e3071a1a52020c24b0d5e173434c811f0162010436a83a50dde0124025849b090a168c10a84df09ba123c2aa87af0f7d010610283b30d8e0cec3cc80b90452057402086d906be076c1518713070a06cc11a40418746017402084c0803f000418a81a7000209b400f81e9049607ec1e186c6803f11dc136801f0e36070410f824b016208142e5822b0daa16c40ca83f5073e0d5c033859f0b36124429987490fb60e3a033c24b0daa1abc2e68699023e02c434f842301d6073c0fa8067027216f437081a307920fa415c88010206149440140678d3e10941cf83f5042a122c03481e50e6d007e12586af0b9a1a6408f80b103d606e427b84f909f6164c26c84db09621d2406986950092029409d86c7026a0fdc0d7400180020b3c000801f00ce095412c82570ca200dc14d406780021d3c00086b90bd2019c32886b7018a021a034c3f5073e1a7c40082e108921084233817b05e2103a033c01f045a000410280470e2e1c0c02f80670c3608ac0fa81bd08ae0f7c2b280dd004a08ec04681b3070d019e00f80010bd207ac35c87fb040a1c5c023870300fe038c08f86a10d1a16fc227806706761ada033c4ff0a9213dc2c98169050a0d3a00fc001000b091c31b40018002001412a825904ae195414d8249048e181c01b863a800b00042f68249048e08fc31d829b000a13e4272855d095e165c303822d0b92007c32a81fb043602f4060806d021a046c034832f01ba0094033845680d301ec2e486930d4e006c16f80690566187c00e828a80db07ec05885c70d261a9c401827f0df607bc034830b065e037410383130f3e0afc05785b90a4e13843a9406980f6172400d82df00d2054c159401f8c0e08b403d80b10b92171c349844f040a073c03f805f003e0434087802500360b7c03483b9056604e40ac801d02a61b2c30f83a5053a0a3c184806d09be123c16687c508460d9a036c215014e10940ff846307ee16ba034c07b0b92006c16f84f300c60aca01fc2dd0565001600082470c76092411f829b0bda001432a81fb007e167c27584b70d8101161ba8410807f02c426c875309b6181c11685c90b8e1a9c01f84a30436043408d810f09d212d406780450636115c1ef801b01ba0094033c063036a15fa022c02101620bec211846307ee0de4375403f818a1b02002c001048e18ec1248607047e0a6c11685ed0162172410281cf00be00142cf859b0a021244299801f021a009400d83df09e6115c09c803986360be2012c32f0a61007e13f80cd03be1bec05c822b044a05740bb86cd07ea074436581550dbd0016123863b0492181c2e4823f0536073c02f803709b6136411680b1089e001418d84570f3e0f7c365801b061a037409c814501e2187c048808d0729001626d82f905f604e4174842309e6119400d8335013d00060008039023e02c4002859f0b2e16742cd849109b6152429a83550e92034c14080b9023e1f3c05884db0f5e096c12e825904aa08fc14d8249048e) (q (ReplayFast.packedGroup 6 0x1b1a005c24b0b9e09540d380e1038212ac11a82370ade068c0cf80d900c61f7c03e805305ca0a5c005803301d203940268028801b0144072800c8047047c26f8549091e12d426b80b1009207ac011402d88de115418885e308a60efc15b80170081008e134853d0f5e034c3e4834106a21bac01182fd0846109c016405180c208ac0eb812f05861622006c05f00a208ac0eb8153001a1cf202cc0f901f501360d8809680970924303400180060002024c0030029010e05082ca8083003c00c87d080170ab4005401f8766007a005c073001500fe00184a28063081438b402b865e1e7a012c0030b01007e2e7801f07ca0f743ef401f8712063414a82de803b136426d8376802b1164000400d858e00ca003c0db011218f4051806505e60b7a000c0010bbe1a0433e8007001a005412a8687027203840d38447003e1a0c1e7801c803f19f42db86810bbe007c1e487e90319007e223801d8fc619fa00ac68702720c8c22380b1002a0f241e683d5003a0f3c30a8683076a04241c48685051a1a7c16d8300803b04e405885b50cea19e40a286830f221a1402c87af015204ca00ac323088e11442c68521009500362ef80b10d021a1c19182f90b2e150c22381370d0e111c34085b50cea177c1e683d5069a1f9c33f4007803a00340008681002a060c32e825f0c8e0984131801f0c2a08ac0fe844d04aa177c33e85b50cea19e4012868300560c6c190831d08ae0f240188231000d00c618e8321029204fc30a8647016216d433a8679095e165c01f80cd006202e40ad851d044e15ec0bb8706807f04741a481f308c100c62b984af029204fc05880cd01a6056c3a083750dd6020c39c4007829204fc22684db00f211fc1ad80068057051c0a4813f04c609840fe844d016216d433a86790096147429184db0a6a00fc08e849b03e211f4177857b06de0dc411980c90e71009612a8030803f060c0a286830272050431683e300ce01a41b083b30705005634082550bbe19f42da86750cf208bc00a85fd02320c9400f80250d0604fc0a48147007e1364108802a807f150c024402b8162136c3d782fb060202a41bb8423084e0a3c23f84cd0a2a0fc425081c70339009630a813904aa09340a68085076a0934316805d04ee1e2c1628184803f04e42db814502821a0c31683e30f3e0ecc0c68389041a0a540354015845e095422785df0cfa02c42da86750cf2038c3f4801f0c2a00ac00a8683010e159c09f8149028e115c31683df07ce00dc03186610c8e0c2c06e802503f6099c1328237021a10c416c8105024601fc24d8731097211f406680d705de0264257401f8b6e05140a080670d0618b4034807b007d0076000867d0d02007419285fd0636003412a85df0162010430a80310d06007c32e81fd04be085432384d709ba08ac2aa84570792010a00fc44f0bbe02c4340801508ae016c00f82050099016e10a875303f2191c026c235093200dc115817503510106000867d0d02007418e8321001a177c058867900b61a0c1d2829d05ee010432e844d03fa0984131821509ae137c2bd84b5091e0d6434a84c68083177c34083a5053a0a4418e83210636095405885b50cea19e41178457009a0f2425784c30ae6165c34a81cb00da13742aa80410f7e079c25e87d9029d01b610a8753084a168c07f83f10a29016e000867d0d02007419285fd0636003422781630f461a0412a85df0162115c1f0866101ba08dc0fc8205042a007e323869b0cfd0076000800d0d0219f42ef80b105f2150c00f861500b6177c12a80b1003a19740fe821509be123c025401d8bbe00c434180e30162113c2da8675045e1fa400a8567003a012c293852309c2155410a875303f2168c32384ed0456088412981770ce21a12018c02b0cba090431681550f3e0214034402b876a113c3f480150ace0d0c0ab80690056115a00fc67d0bbe02c434082f90a8600c4341801f00b717f408c80498c960d3a018c0b105f2165c2a185b50cea19e41d2829d05220a3c02485270a4613842aa82150f6210a42d1816b0b0e145200fc67d0bbe02c412a844f006219740fe8241042a18b426f83e3091e0c041468163003e01a2018c5df01621fa4025852709c208543a981f90c8e08d411b803701ba00c4034866107c2115a018c5b707b6016c0d2818d006204b202dc3db003f0d843fb400d80021a04006867d0422016c18d80670c2a01b432e844d048218b43cf8683003e165c26d844d0292007c2cb831d064216d433a867900f20d6c26982eb0cfd01e6101837305ad01b6340805b064a17f418e83210636084409c844f0b6a19d433c822f08ae00540158683027e05240a3825309da13bc23f848305de11241ac83f10311019e0a28141029a1a0a02dc6810bbe016c32e844d009214742c9801e80bb0ed4144405b8bbe1a040368615016216d433a867900f2147429385210b2612442a2805b0bfa046418f80d306a60c9c01082e300ba013c224847b0925016e247822f04221a0409c844f0b6a19d433c85df01c600540438457079200ac341813f0292051c3168253045a0f7c27684ef09e2198423f849700b60c2c177851908920d64216405b8a42151429182e1051e0d4c160811d00b500ae1da83db0f3e0f8433080dd01be159c033842f00560e12033c3db07c2198406e879f0476019c0ea8236810f) (ReplayFast.packedGroup 6 0x1001a004433f80070d0e000c341800500121484122865d07360d8c217800f0026177c12780290c8e011c005803102e1002600386870a5a177a002c00500a6001e00180350d0500160018683006a038400186830766003c0098615000a02cc003820d00121a1c19482e7003e005c1c0804f051a10cc1e382e901420bfc11e851d04aa077437280230f021c9a004c01b00a9001e00280030d0600541d9856700720e0c0218250800b000c3418015076600640038005001208ec02585668033000c34183b3041a009c02b82e7002f007c39f8660801f000c341802d006a014c0708251001e08341058016801f00b4019800f000e001411d804b002f159c00ac041002d001e00f80070032159a007c02d05ce009c00f80570049000e2ef8003079e1a1c1e480208007004c30a80b1028a0e9400186750b6a0054343801b003a0e840b5837f0f6204f40088429084e0a44147867f042a135c26f84dd0a5212d42478535001e1a543bb8161068e00fa00ec0b10ab2155c270848f08aa0c6c38540158026185400e86808027004401583b7003600542ef86470cfe02c4009877706361152015c68701c219fc2ef80290a5a191c290822b040a0e6c005803c800b0374002402781b60012011c459005d002e137800a801f00ec01140078072009a000c001000e0924002824700560134022800f065e09ca015c47508a5001e1258006804b00943304019853200da00ac22b0029002e0058688800b17f4024860f000a1752003c5f3000e1af2007c019001d005e1d9873a801f005c007802b0ad5009e0288382803f007c013405780ae009a02ac705004d014e0d581c080a307840134047808e009a027c1a3004d01361ef802680970684013404587ce009a021c3e3004d01060ac8026807f105c0e2840e807305440134037850e009a014c0130a59009e0148636803b0c8c0588145079e00740138136801b012435f81e308ea19f40f18247049218dc0068602806b00d401083e3049a18b201ac01b00420f6c2fe806908a9008600d84528027004c01040298bb2001c316401d879e00a200ac3bd0001004e3508679000e1792000c00b00010046340824b0006004400a808a80231b3c0018681002a1b44008804b0c7608b4139801d08a50046123868080130ac400980090022159c038807700ea1c0c00980090022001c2b54025812a0092019c3ab004900c61c5817c805f0e2c201402d86be0092015c049000a14fa012c0250be100a62c785570051009e2478758804b1a1400386ba80470c1418180bf02e5008606280b103f6000c28e85270dca138424881d9043a085406780cd00b20724331802101021baa00fc3e507ba198200dc47500030004344400b80921afc00385f4800b0014005800708ea0b3c006c22d005e114a005c007037d001600280078092003411f8673048e190c124860f032202c400586d1045a047c00d86d7000e05140f5837d04fe0f2427c803908ad001e024800d0322092430786d1048e190c08f823f0ce602c4005801f0cb6001c293850104fe00340248191048e190c00f865b0c4e08ac11f86730492183c36880b1000e149c248874b0172023c0bb86db0a3a156c0ae8003045a006c36b81d107de14842a285d3039e01fc08f869d0d6617440f2840906a60d443ab80fd090d001e2e981cf00620814313822b045a01ec36483450eee0c6c0bc84570a1a0f7c29f80550136001a00fc00d00920644124860f048e190c11f8673045a006c36b86d1023e02c434e85d1001607ec01f8027017a030400f827f09f213ec27f84d909b612c42a48753062e1ebc069813f08fe11e429d8493068219a4027401f801a01240c882490c1e1b44058811f001600fc060802703f6091c321823f0ce608b400d86d70d3a1acc2e881ef03ca008c03784cf033a04fc09480250429006e03d802b05ba0b7c29f400d801a002c337847508aa02c4124823f0536006c08b8333062209bc2fc80270069006e12380b108ea114c22a866f00160cbc00d8243023e00b41ef801f004e05ba016c6290c72009e062803e801b002c07087150492092c2e7860d01620034363802d040a09bc0e784ab046e1e242b7809d00861f7c02981010262009c172829707220e4c153402d8cb20314367811f007d003638a80e104921834058800b0d9e047c0068659007e0314363400d8b9e08bc102826f039e00c425587890ade08dc00687de8047047c058800b007e02f406081fb03ca008c2428753062e19b2014c451084205aa012c5a7004900761978242803709bc00d400b849209ec13c802905d60124125800b0dba1a7435985d104aa183c36880030162091c11f86430ce61e2c01b87e90a7e196c16e80c503f61a6c36b874b0f2e085425784b309b6007429a87e10e820d1c1ba84168053002c02486c8803f05fc22a401b840a00b2005c255001611d423883350fea0fb4058827904f6091c11f866f08aa00b4229829b06360c44106820b0792144400d8093001e0d3c382854b0a86151c26d82f90a6a0114180400b8092092c34c86af0b9a02c40018255001607e4218827904f6069c07081c1040a196401482eb018a03343cb84af09660cd426c84db0a6a11c423987530eee022c1f6813906360d1c20982d906ee007c36a40298496)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2077240 : (runProg 6 (evenMask 217) (s2077240,get4 s2077240 0) p2077240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h56 h58 h64 h90 h96 h100 h108 h122 h123 h124 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2077240 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 (R u26 Z1245 26) 57),(R Z2856 u120 120),Z3969⟩,⟨(R u7 Z339 7),(R u37 (R u1 Z1666 1) 37),Z3322,(R (R Z4072 u96 96) u112 112)⟩,⟨(R u71 Z736 71),(R (R Z2143 u44 44) u58 58),Z3619,(R u71 Z736 71)⟩,⟨Z971,(R Z2588 u122 122),Z3840,Z971⟩⟩,⟨⟨(R u1 Z38 1),(R Z1389 u123 123),(R u57 Z2923 57),Z3993⟩,⟨(R u65 Z431 65),(R Z1817 u107 107),Z3388,(R Z4114 u106 106)⟩,⟨Z778,Z2340,Z3710,Z778⟩,⟨Z1054,Z2651,(R Z3895 u76 76),Z1054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 (R u26 Z1505 26) 30),(R u124 (R u108 Z3095 108) 124),Z4015⟩,⟨Z499,Z1931,Z3508,(R (R Z4140 u107 107) u112 112)⟩,⟨(R u26 Z875 26),Z2408,Z3758,(R u26 Z875 26)⟩,⟨(R Z1128 u94 94),(R u101 Z2736 101),(R Z3922 u106 106),(R Z1128 u94 94)⟩⟩,⟨⟨Z289,Z1568,(R Z3232 u64 64),Z4052⟩,⟨(R Z647 u69 69),(R u56 Z2025 56),Z3570,(R Z647 u69 69)⟩,⟨Z919,(R u121 Z2519 121),Z3789,Z919⟩,⟨(R u56 Z1186 56),Z2796,(R Z3946 u76 76),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),(R u56 Z2869 56),Z3974⟩,⟨(R u71 Z362 71),(R u101 (R u65 Z1703 65) 101),Z3331,(R Z4078 u96 96)⟩,⟨(R u71 Z745 71),(R Z2195 u44 44),Z3641,(R u71 Z745 71)⟩,⟨(R Z992 u28 28),(R Z2593 u122 122),Z3868,(R Z992 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1393 u123 123),(R u57 Z2927 57),Z4000⟩,⟨Z444,(R u37 (R Z1888 u5 5) 37),Z3425,(R Z4119 u112 112)⟩,⟨(R u1 Z823 1),Z2348,Z3716,(R u1 Z823 1)⟩,⟨(R Z1072 u69 69),(R u124 Z2675 124),Z3901,(R Z1072 u69 69)⟩⟩,⟨⟨Z155,(R u30 (R u26 Z1512 26) 30),(R u57 Z3116 57),Z4036⟩,⟨Z531,(R u101 Z1939 101),Z3515,(R Z4146 u107 107)⟩,⟨(R u26 Z884 26),Z2439,Z3762,(R u26 Z884 26)⟩,⟨(R u7 Z1146 7),Z2753,(R Z3926 u112 112),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1574,(R Z3236 u64 64),(R Z4057 u107 107)⟩,⟨Z685,Z2064,Z3578,Z685⟩,⟨Z926,(R u121 Z2532 121),Z3803,Z926⟩,⟨(R u56 Z1197 56),(R Z2800 u120 120),(R (R Z3951 u76 76) u106 106),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u30 (R u26 Z1293 26) 30),(R (R u56 Z2881 56) u64 64),Z3980⟩,⟨(R u71 Z368 71),Z1732,Z3339,(R Z4088 u107 107)⟩,⟨Z765,(R u101 Z2304 101),Z3661,Z765⟩,⟨Z1018,Z2624,Z3879,Z1018⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1449 30),(R u121 Z2944 121),Z4004⟩,⟨(R u26 Z456 26),(R u101 Z1898 101),Z3434,Z4129⟩,⟨(R u65 Z849 65),Z2375,Z3724,(R u65 Z849 65)⟩,⟨Z1106,(R u100 Z2683 100),Z3907,Z1106⟩⟩,⟨⟨Z179,(R u30 (R u26 Z1519 26) 30),(R (R Z3179 u58 58) u64 64),(R Z4041 u106 106)⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),Z3528,(R Z4152 u112 112)⟩,⟨Z897,(R (R Z2460 u44 44) u64 64),Z3776,Z897⟩,⟨(R u71 Z1165 71),(R u56 Z2765 56),Z3937,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1594,(R (R Z3260 u123 123) u125 125),Z4063⟩,⟨(R Z702 u94 94),(R u57 Z2076 57),Z3604,(R Z702 u94 94)⟩,⟨Z945,Z2548,Z3826,Z945⟩,⟨Z1203,(R u56 Z2808 56),(R Z3955 u76 76),Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1363 u28 28),(R u57 Z2919 57),Z3989⟩,⟨Z410,(R u100 Z1754 100),Z3382,Z4099⟩,⟨Z771,(R Z2325 u125 125),Z3670,Z771⟩,⟨Z1022,(R Z2644 u123 123),Z3883,Z1022⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1497 u94 94) u125 125),(R u57 Z3012 57),(R Z4009 u107 107)⟩,⟨Z493,Z1905,Z3443,(R (R Z4133 u106 106) u112 112)⟩,⟨Z864,Z2385,Z3746,Z864⟩,⟨Z1121,Z2700,Z3914,Z1121⟩⟩,⟨⟨Z247,Z1560,Z3211,Z4048⟩,⟨Z628,(R u101 (R u71 Z1988 71) 101),Z3564,Z4160⟩,⟨Z909,(R u57 Z2493 57),Z3783,Z909⟩,⟨(R u71 Z1172 71),Z2778,(R Z3941 u76 76),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u30 Z1608 30),Z3317,(R Z4068 u96 96)⟩,⟨(R u7 Z713 7),(R (R Z2138 u44 44) u58 58),Z3615,(R u7 Z713 7)⟩,⟨Z958,(R Z2563 u58 58),Z3830,Z958⟩,⟨Z1235,Z2817,Z3963,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1254 57),(R Z2857 u120 120),(R Z3971 u106 106)⟩,⟨(R u7 Z340 7),(R u37 (R u1 Z1672 1) 37),Z3324,(R Z4073 u96 96)⟩,⟨(R u71 Z739 71),(R Z2191 u44 44),Z3620,(R u71 Z739 71)⟩,⟨Z973,(R Z2589 u122 122),Z3854,Z973⟩⟩,⟨⟨(R u1 Z39 1),(R Z1390 u123 123),(R u57 Z2924 57),Z3994⟩,⟨Z436,(R u108 (R u100 Z1846 100) 108),Z3390,(R Z4115 u106 106)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z2341,Z3712,(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1058,(R u56 Z2654 56),(R Z3896 u76 76),Z1058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 (R u26 Z1506 26) 30),(R u124 (R u108 Z3097 108) 124),Z4016⟩,⟨Z500,(R u101 Z1934 101),Z3509,(R Z4141 u107 107)⟩,⟨(R u26 Z878 26),(R (R Z2430 u107 107) u112 112),Z3759,(R u26 Z878 26)⟩,⟨(R u7 Z1135 7),(R u101 Z2742 101),(R Z3923 u107 107),(R u7 Z1135 7)⟩⟩,⟨⟨Z290,Z1569,(R Z3233 u64 64),Z4054⟩,⟨Z652,(R u56 Z2031 56),Z3572,Z652⟩,⟨Z921,(R u121 Z2523 121),Z3791,Z921⟩,⟨(R u56 Z1189 56),Z2797,(R Z3947 u76 76),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1279 121),(R u56 Z2875 56),Z3975⟩,⟨(R u71 Z364 71),(R u101 (R u65 Z1704 65) 101),Z3333,Z4082⟩,⟨(R u71 Z748 71),Z2276,Z3644,(R u71 Z748 71)⟩,⟨(R Z995 u28 28),Z2594,Z3875,(R Z995 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R u124 Z1429 124),(R u57 Z2928 57),Z4001⟩,⟨(R u26 Z450 26),(R u101 Z1889 101),Z3427,Z4121⟩,⟨(R u65 Z840 65),Z2353,Z3718,(R u65 Z840 65)⟩,⟨Z1076,(R u100 Z2676 100),Z3902,Z1076⟩⟩,⟨⟨Z158,(R u30 (R u26 Z1513 26) 30),(R u57 Z3117 57),Z4037⟩,⟨(R (R Z541 u76 76) u107 107),(R u101 Z1941 101),Z3519,(R Z4147 u112 112)⟩,⟨Z887,Z2444,Z3763,Z887⟩,⟨(R u7 Z1149 7),(R u56 Z2754 56),Z3928,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z305 7),Z1590,Z3246,(R Z4058 u112 112)⟩,⟨Z689,(R u57 Z2067 57),Z3579,Z689⟩,⟨Z938,Z2537,Z3806,Z938⟩,⟨(R u56 Z1200 56),(R Z2802 u120 120),(R (R Z3952 u76 76) u107 107),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u30 (R u26 Z1305 26) 30),(R (R u56 Z2883 56) u64 64),Z3983⟩,⟨(R u71 Z369 71),(R Z1735 u36 36),Z3351,(R Z4089 u112 112)⟩,⟨Z768,(R u101 Z2307 101),Z3663,Z768⟩,⟨Z1019,Z2636,Z3880,Z1019⟩⟩,⟨⟨Z87,(R u30 Z1450 30),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4006⟩,⟨(R u26 Z459 26),(R u101 Z1899 101),Z3436,Z4130⟩,⟨(R u65 Z853 65),(R (R Z2377 u106 106) u112 112),Z3733,(R u65 Z853 65)⟩,⟨Z1109,(R u124 (R u100 Z2687 100) 124),Z3908,Z1109⟩⟩,⟨⟨(R u100 Z180 100),(R u30 Z1524 30),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4042 u107 107)⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),Z3540,Z4153⟩,⟨Z902,(R (R Z2461 u44 44) u64 64),Z3778,Z902⟩,⟨(R u71 Z1167 71),(R u56 Z2766 56),Z3938,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1595,(R (R Z3263 u123 123) u125 125),Z4064⟩,⟨(R Z703 u94 94),(R u121 Z2109 121),Z3610,(R Z703 u94 94)⟩,⟨Z947,Z2551,Z3827,Z947⟩,⟨Z1209,(R u56 Z2810 56),(R Z3958 u76 76),Z1209⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1364 u28 28),(R u57 Z2920 57),(R Z3990 u106 106)⟩,⟨(R u65 Z418 65),Z1765,Z3384,Z4100⟩,⟨Z775,Z2329,Z3675,Z775⟩,⟨Z1023,(R Z2645 u123 123),Z3884,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1498 u94 94) u125 125),(R u57 Z3013 57),(R Z4010 u112 112)⟩,⟨Z494,(R u37 Z1906 37),Z3488,(R Z4135 u106 106)⟩,⟨(R u26 Z866 26),Z2388,Z3753,(R u26 Z866 26)⟩,⟨(R Z1123 u94 94),(R u37 Z2710 37),Z3918,(R Z1123 u94 94)⟩⟩,⟨⟨(R Z268 u5 5),Z1562,Z3229,Z4049⟩,⟨Z631,(R u101 (R u71 Z1997 71) 101),Z3566,Z4161⟩,⟨(R Z915 u90 90),(R u57 Z2497 57),Z3784,(R Z915 u90 90)⟩,⟨(R u71 Z1174 71),Z2784,(R Z3943 u76 76),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u30 Z1609 30),Z3318,(R Z4069 u96 96)⟩,⟨(R u7 Z722 7),(R (R Z2140 u44 44) u58 58),Z3616,(R u7 Z722 7)⟩,⟨Z964,(R Z2565 u58 58),Z3833,Z964⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2821,Z3964,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z1274 121),(R u56 Z2862 56),(R Z3972 u107 107)⟩,⟨(R u7 Z341 7),(R u37 (R u1 Z1677 1) 37),Z3327,(R Z4074 u96 96)⟩,⟨(R u71 Z740 71),(R Z2193 u44 44),Z3632,(R u71 Z740 71)⟩,⟨Z982,(R Z2591 u122 122),Z3861,Z982⟩⟩,⟨⟨(R u1 Z45 1),(R Z1391 u123 123),(R u57 Z2925 57),Z3997⟩,⟨Z440,(R u108 (R u100 Z1853 100) 108),Z3403,(R Z4117 u107 107)⟩,⟨(R u1 Z814 1),Z2342,Z3713,(R u1 Z814 1)⟩,⟨Z1064,(R u56 Z2660 56),Z3897,Z1064⟩⟩,⟨⟨Z141,(R u30 (R u26 Z1507 26) 30),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4034⟩,⟨Z503,(R u101 Z1936 101),Z3510,(R Z4142 u107 107)⟩,⟨(R u26 Z879 26),(R (R Z2433 u107 107) u112 112),Z3760,(R u26 Z879 26)⟩,⟨(R u7 Z1139 7),(R u101 Z2745 101),(R Z3924 u107 107),(R u7 Z1139 7)⟩⟩,⟨⟨Z293,Z1571,(R Z3234 u64 64),Z4055⟩,⟨Z679,(R u100 Z2050 100),Z3574,Z679⟩,⟨Z922,(R u121 Z2525 121),Z3795,Z922⟩,⟨(R u56 Z1191 56),Z2798,(R Z3949 u76 76),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),(R u56 Z2878 56),Z3978⟩,⟨(R u71 Z365 71),Z1712,Z3335,(R Z4085 u106 106)⟩,⟨Z758,(R u37 Z2278 37),Z3645,Z758⟩,⟨(R Z996 u28 28),Z2615,Z3876,(R Z996 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R u57 Z2929 57) u58 58),(R Z4002 u96 96)⟩,⟨Z453,(R u101 Z1891 101),Z3432,Z4123⟩,⟨(R u65 Z843 65),Z2354,Z3719,(R u65 Z843 65)⟩,⟨Z1099,(R u124 (R u100 Z2681 100) 124),Z3905,Z1099⟩⟩,⟨⟨(R Z163 u36 36),(R u30 (R u26 Z1517 26) 30),(R u57 Z3118 57),Z4039⟩,⟨(R (R Z569 u28 28) u44 44),Z1957,Z3521,(R Z4148 u112 112)⟩,⟨Z891,(R (R Z2456 u44 44) u64 64),Z3764,Z891⟩,⟨Z1151,(R u56 Z2755 56),Z3935,Z1151⟩⟩,⟨⟨(R u7 Z306 7),Z1591,(R (R Z3258 u123 123) u125 125),Z4059⟩,⟨(R Z699 u94 94),(R u57 Z2070 57),Z3601,(R Z699 u94 94)⟩,⟨Z940,Z2541,Z3810,Z940⟩,⟨(R u56 Z1201 56),Z2806,(R (R Z3953 u76 76) u112 112),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R u56 Z2884 56) u64 64),(R Z3984 u96 96)⟩,⟨(R u71 Z370 71),(R u100 Z1750 100),Z3352,(R Z4090 u112 112)⟩,⟨Z769,(R u101 Z2311 101),Z3665,Z769⟩,⟨Z1020,(R Z2641 u123 123),Z3881,Z1020⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1495 u94 94) u125 125),(R u57 Z3010 57),Z4007⟩,⟨(R u26 Z460 26),(R u101 Z1901 101),Z3437,Z4131⟩,⟨(R u65 Z856 65),Z2382,Z3739,(R u65 Z856 65)⟩,⟨Z1112,(R u124 Z2688 124),(R Z3909 u96 96),Z1112⟩⟩,⟨⟨(R u100 Z183 100),Z1553,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4043 u112 112)⟩,⟨Z599,(R u37 (R u7 Z1973 7) 37),Z3545,Z4156⟩,⟨Z903,Z2488,Z3780,Z903⟩,⟨(R u71 Z1169 71),(R u56 Z2767 56),(R Z3939 u76 76),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1603 u96 96),(R u124 Z3291 124),(R Z4065 u96 96)⟩,⟨(R Z704 u94 94),(R (R Z2112 u106 106) u107 107),Z3613,(R Z704 u94 94)⟩,⟨Z948,Z2557,Z3828,Z948⟩,⟨Z1220,(R u56 Z2811 56),(R Z3959 u76 76),Z1220⟩⟩⟩,⟨⟨⟨Z35,(R Z1365 u28 28),(R u57 Z2921 57),(R Z3991 u107 107)⟩,⟨(R u65 Z424 65),(R Z1787 u36 36),Z3385,Z4101⟩,⟨Z776,Z2330,Z3707,Z776⟩,⟨(R Z1044 u5 5),(R Z2646 u123 123),Z3885,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1499 u125 125),(R u57 Z3014 57),Z4011⟩,⟨Z496,(R u37 Z1907 37),Z3500,(R Z4138 u106 106)⟩,⟨Z868,Z2389,Z3754,Z868⟩,⟨(R Z1126 u94 94),Z2722,Z3920,(R Z1126 u94 94)⟩⟩,⟨⟨Z285,Z1563,Z3230,(R Z4050 u96 96)⟩,⟨Z635,(R u101 (R u71 Z1999 71) 101),Z3568,Z4167⟩,⟨Z917,(R u57 Z2499 57),Z3786,Z917⟩,⟨(R u71 Z1175 71),Z2786,(R Z3944 u76 76),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1620 30),Z3319,(R (R Z4070 u96 96) u106 106)⟩,⟨(R u7 Z723 7),(R (R Z2141 u44 44) u58 58),Z3617,(R u7 Z723 7)⟩,⟨Z966,(R Z2566 u58 58),Z3835,Z966⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2843,(R Z3965 u96 96),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1276 121),(R u56 Z2866 56),(R Z3973 u112 112)⟩,⟨(R u7 Z344 7),(R u101 (R u65 Z1698 65) 101),Z3328,(R Z4077 u96 96)⟩,⟨(R u71 Z742 71),(R Z2194 u44 44),Z3635,(R u71 Z742 71)⟩,⟨Z986,(R Z2592 u122 122),Z3866,Z986⟩⟩,⟨⟨(R u65 Z64 65),(R Z1392 u123 123),(R u57 Z2926 57),Z3998⟩,⟨(R u26 Z443 26),(R u100 Z1867 100),Z3424,(R Z4118 u112 112)⟩,⟨(R u1 Z817 1),Z2344,Z3715,(R u1 Z817 1)⟩,⟨Z1067,(R (R Z2671 u36 36) u60 60),Z3900,Z1067⟩⟩,⟨⟨Z152,(R u30 (R u26 Z1511 26) 30),(R u57 Z3106 57),(R Z4035 u96 96)⟩,⟨Z519,(R u101 Z1937 101),Z3512,(R Z4145 u107 107)⟩,⟨(R u26 Z882 26),Z2437,Z3761,(R u26 Z882 26)⟩,⟨(R u7 Z1143 7),(R Z2748 u125 125),(R Z3925 u112 112),(R u7 Z1143 7)⟩⟩,⟨⟨(R Z296 u69 69),Z1572,(R Z3235 u64 64),(R Z4056 u106 106)⟩,⟨Z682,(R (R Z2061 u112 112) u120 120),Z3575,Z682⟩,⟨Z924,(R u121 Z2529 121),Z3801,Z924⟩,⟨(R u56 Z1195 56),Z2799,(R Z3950 u76 76),(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1282 u90 90),(R (R u56 Z2880 56) u64 64),Z3979⟩,⟨(R u71 Z366 71),Z1729,Z3337,(R Z4086 u106 106)⟩,⟨Z764,Z2299,Z3651,Z764⟩,⟨Z1017,Z2616,Z3878,Z1017⟩⟩,⟨⟨(R u65 Z70 65),Z1447,(R u121 Z2943 121),Z4003⟩,⟨(R u26 Z454 26),(R u101 Z1896 101),Z3433,Z4128⟩,⟨(R u65 Z847 65),Z2365,Z3722,(R u65 Z847 65)⟩,⟨Z1103,(R u124 Z2682 124),Z3906,Z1103⟩⟩,⟨⟨(R Z164 u36 36),(R u30 (R u26 Z1518 26) 30),Z3158,Z4040⟩,⟨(R (R Z570 u28 28) u44 44),Z1958,Z3524,(R Z4151 u112 112)⟩,⟨Z894,(R (R Z2458 u44 44) u64 64),Z3775,Z894⟩,⟨(R u71 Z1163 71),(R u56 Z2764 56),Z3936,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1592,(R (R Z3259 u123 123) u125 125),Z4060⟩,⟨(R Z701 u94 94),(R u57 Z2074 57),Z3602,(R Z701 u94 94)⟩,⟨Z943,Z2545,Z3823,Z943⟩,⟨(R u56 Z1202 56),(R u56 Z2807 56),(R Z3954 u76 76),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,(R (R u56 Z2885 56) u64 64),Z3986⟩,⟨Z386,(R u100 Z1751 100),Z3376,Z4092⟩,⟨Z770,(R u101 Z2320 101),Z3666,Z770⟩,⟨Z1021,(R Z2642 u123 123),Z3882,Z1021⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1496 u94 94) u125 125),(R u57 Z3011 57),(R Z4008 u106 106)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R u101 (R Z1904 u69 69) 101),Z3439,(R (R Z4132 u106 106) u107 107)⟩,⟨Z859,Z2383,Z3745,Z859⟩,⟨Z1115,(R u124 (R u100 Z2693 100) 124),(R Z3910 u96 96),Z1115⟩⟩,⟨⟨(R u100 Z186 100),Z1557,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4044⟩,⟨(R Z623 u5 5),(R u37 (R u7 Z1974 7) 37),Z3563,Z4157⟩,⟨Z906,(R u57 Z2490 57),Z3782,Z906⟩,⟨(R u71 Z1171 71),(R u56 Z2768 56),(R Z3940 u76 76),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1604 u96 96),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z4066 u96 96)⟩,⟨Z705,Z2122,Z3614,Z705⟩,⟨Z952,Z2560,Z3829,Z952⟩,⟨(R (R Z1232 u96 96) u120 120),(R u56 Z2815 56),Z3960,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1388,(R u57 Z2922 57),(R Z3992 u112 112)⟩,⟨(R u65 Z428 65),(R Z1788 u36 36),Z3386,Z4102⟩,⟨Z777,Z2333,Z3708,Z777⟩,⟨Z1051,(R u56 Z2648 56),Z3886,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 (R u26 Z1501 26) 30),(R u57 Z3015 57),Z4012⟩,⟨Z497,(R u37 Z1910 37),Z3501,(R Z4139 u106 106)⟩,⟨(R u26 Z873 26),Z2392,Z3756,(R u26 Z873 26)⟩,⟨(R Z1127 u94 94),(R u101 Z2729 101),(R Z3921 u106 106),(R Z1127 u94 94)⟩⟩,⟨⟨Z287,Z1566,Z3231,Z4051⟩,⟨Z644,(R u101 (R u71 Z2000 71) 101),Z3569,Z644⟩,⟨Z918,(R u121 Z2516 121),Z3787,Z918⟩,⟨Z1182,Z2788,(R (R Z3945 u76 76) u96 96),Z1182⟩⟩,⟨⟨Z334,(R (R Z1631 u28 28) u64 64),Z3321,(R (R Z4071 u96 96) u107 107)⟩,⟨(R u7 Z725 7),(R Z2142 u58 58),Z3618,(R u7 Z725 7)⟩,⟨Z970,(R Z2567 u58 58),Z3837,Z970⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2845,Z3966,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2077240 ok2077240)
