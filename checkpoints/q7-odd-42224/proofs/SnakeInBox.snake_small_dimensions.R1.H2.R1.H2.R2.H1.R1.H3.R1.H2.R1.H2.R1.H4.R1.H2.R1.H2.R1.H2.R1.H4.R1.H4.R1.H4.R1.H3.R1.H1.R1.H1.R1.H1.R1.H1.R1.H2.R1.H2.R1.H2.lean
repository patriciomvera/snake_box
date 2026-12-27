import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2487003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255623) (lf 57349) (lf 57349)) (lf 56628003266595) (lf 1531274456545771588) (lf 13577312605488510992464)) (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 117108525670533) (lf 16912449615) (lf 117108525670533) (lf 117108525670533)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3260711)) (node (lf 6375596059) (lf 1044953874766020804) (lf 16040943787) (lf 3539287))) (node (node (node (lf 872488965) (lf 16912539772) (lf 872488965) (lf 872488965)) (lf 127555161342116) (lf 1540278906820018198) (lf 9445818464107209818288)) (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (lf 1499317) (lf 9298167940976811344028) (lf 3219847)) (node (node (lf 118208171548823) (lf 126459138850916) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672815) (lf 13134568224772871192612) (lf 3473717)) (node (lf 53328528793629) (lf 1925339) (lf 68726792233005) (lf 3424615))) (node (node (node (lf 13221798021) (lf 131951596797976) (lf 13221798021) (lf 13221798021)) (lf 837765199746654370) (lf 136903762043033) (lf 8389615723)) (node (node (lf 1204243) (lf 1597504) (lf 1204243) (lf 1204243)) (lf 4228309031) (lf 140202833862871) (lf 3178765)) (node (lf 972861642219094152) (lf 581699) (lf 131407143297191) (lf 3506497)) (node (lf 123705863905425) (lf 15906611405) (lf 8855504637150434525356) (lf 3391859))) (node (node (node (lf 10268778629) (lf 13087637548) (lf 10268778629) (lf 10268778629)) (lf 1433647) (lf 14967087323) (lf 140754468700348)) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (lf 8120705077) (lf 1585320401323032608) (lf 3522841)) (node (lf 10478164982626875818004) (lf 15369543813) (lf 16712016103) (lf 3342667)) (node (lf 55528894275589) (lf 12396716465226540220432) (lf 140203907735783) (lf 3473789)))) (node (node (node (node (lf 9518817198302440767492) (lf 1105984) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 1531274456545656852) (lf 13577312604388730732592)) (node (node (lf 253969) (lf 136351522422836) (lf 253969) (lf 253969)) (lf 35737416605713) (lf 123709890928845) (lf 141304224751857)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 1135011022429913244) (lf 7181475939) (lf 3244331)) (node (lf 86441664369572614550798358) (lf 1044953874766020744) (lf 68727060930667) (lf 3408225))) (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 122060287959238) (lf 1007699)) (node (node (lf 3288604689) (lf 138550679928886) (lf 3288604689) (lf 3288604689)) (lf 1532087) (lf 1826911) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 131956831289446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200551866551) (lf 129757943210148) (lf 3408183)) (node (lf 53328528777233) (lf 7315529805) (lf 139104127639781) (lf 3359083))) (node (node (node (lf 319495) (lf 98966515908636) (lf 319495) (lf 319495)) (lf 11068262641749675245580) (lf 16711885013) (lf 8523833403)) (node (node (lf 10134659219) (lf 14362001472) (lf 10134659219) (lf 10134659219)) (lf 12819292327) (lf 140202699612319) (lf 3211535)) (node (lf 32437673631771) (lf 1630403) (lf 1071984270166769830) (lf 3195205)) (node (lf 2617548835) (lf 647239) (lf 62129856929895) (lf 3408249))) (node (node (node (lf 10268844169) (lf 136350985551916) (lf 10268844169) (lf 10268844169)) (lf 3154468903) (lf 53332555816989) (lf 1720444884832075870)) (node (node (lf 99516071190675) (lf 16643981379) (lf 99516071190675) (lf 99516071190675)) (lf 1414197357364863018) (lf 123710025212065) (lf 3391773)) (node (lf 121506572230797) (lf 1630279) (lf 16175145189) (lf 3342673)) (node (lf 12148056227) (lf 15101206673) (lf 131407411994799) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 12282355879) (lf 120960776315028) (lf 132507192107185)) (node (node (lf 1187975) (lf 12214337590) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 123709890863261) (lf 1157564759124410608)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 35738356244527) (lf 1876069) (lf 3522861)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 68726792478765) (lf 3375461))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 58826892337187) (lf 122060220711062) (lf 25233924200)) (node (node (lf 11879456909) (lf 13893058618) (lf 11879456909) (lf 11879456909)) (lf 1532051) (lf 69825498701911) (lf 3416479)) (node (node (lf 2214797335) (lf 139654620758136) (lf 2214797335) (lf 2214797335)) (lf 140200551833759) (lf 1892455) (lf 3359035)) (node (lf 53330676293649) (lf 6241755149) (lf 132507057823917) (lf 3309935))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 11068532859376786243596) (lf 15101272217) (lf 1711436586065690716)) (node (node (lf 15944596496403) (lf 16107044928) (lf 15944596496403) (lf 15944596496403)) (lf 104465886920854) (lf 9371950412022486253726) (lf 3326223)) (node (lf 10404368998033204142098) (lf 55531042021381) (lf 66527500755045) (lf 3211591)) (node (lf 11208532131) (lf 1695943) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 102266661453876) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 53332555767837) (lf 141304358887615)) (node (node (lf 117110136283283) (lf 14227767375) (lf 117110136283283) (lf 117110136283283)) (lf 12550758555) (lf 123709890961617) (lf 3178785)) (node (lf 6936696433977169445004) (lf 8486466157489704943750) (lf 16712081641) (lf 3473749)) (node (lf 15369347237) (lf 5839167571) (lf 9372026984762365821102) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 1761367) (lf 132507057660081)) (node (node (lf 1433735) (lf 13893025846) (lf 1433735) (lf 1433735)) (lf 11879686289) (lf 139103053717661) (lf 1157563659344281824)) (node (node (lf 87421443301523) (lf 125359358771296) (lf 87421443301523) (lf 87421443301523)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3326257)) (node (lf 14966841503) (lf 1925325) (lf 68727060930605) (lf 3506533))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 10994736874783114616866) (lf 15101272279) (lf 16712007896)) (node (node (lf 11879587985) (lf 131953878499386) (lf 11879587985) (lf 11879587985)) (lf 12685058197) (lf 69825364418591) (lf 3522821)) (node (lf 88520954929289) (lf 4362592289) (lf 13208364209916567371846) (lf 3375425)) (node (lf 123705863954585) (lf 15906513101) (lf 139104127590605) (lf 3441009))) (node (node (node (lf 1188959098322862084) (lf 136349911810076) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8707709976289488486564) (lf 6241869851) (lf 208915598770268)) (node (node (lf 46731190542357) (lf 1695939) (lf 46731190542357) (lf 46731190542357)) (lf 4362526745) (lf 12986944728738600452128) (lf 3162391)) (node (lf 1286173) (lf 15369609413) (lf 15638257893) (lf 3342663)) (node (lf 55528357404707) (lf 62128917192781) (lf 110621361578709332567638062) (lf 3375485))) (node (node (node (lf 9887797121270329483268) (lf 12080242740) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 51132995575837) (lf 1153061708313116862)) (node (node (lf 99516071190661) (lf 15302516836) (lf 99516071190661) (lf 99516071190661)) (lf 103916399599773) (lf 141302345474209) (lf 3178789)) (node (lf 8117414157133615890572) (lf 15638077637) (lf 7449976939) (lf 3408215)) (node (lf 99517413499013) (lf 5839151123) (lf 62129856946257) (lf 10470088732))))) (node (node (node (node (node (lf 155653) (lf 12214919222) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 1531274456545771540) (lf 13577312605488510992432)) (node (node (lf 918820095555379332) (lf 125356405981236) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 139103053766869) (lf 141304358969585)) (node (node (lf 117110136348821) (lf 17046683727) (lf 117110136348821) (lf 117110136348821)) (lf 139100905971869) (lf 9445746397715736690848) (lf 3309863)) (node (lf 4228112407) (lf 972891882010476680) (lf 130857723322538) (lf 3359067))) (node (node (node (lf 1409359877) (lf 17046757502) (lf 1409359877) (lf 1409359877)) (lf 127554490237064) (lf 1540282755446259734) (lf 9445818464106941382832)) (node (node (lf 2214731785) (lf 126456051843126) (lf 2214731785) (lf 2214731785)) (lf 1532085) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 118209782161559) (lf 131956697071716) (lf 118209782161559) (lf 118209782161559)) (lf 69823216672799) (lf 13134568226422339960868) (lf 3506485)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 132507057873125) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064422562) (lf 15101272277) (lf 8389615707)) (node (node (lf 1543675923) (lf 647232) (lf 1543675923) (lf 1543675923)) (lf 4228309015) (lf 123710025162911) (lf 3244301)) (node (lf 972865490711134344) (lf 680003) (lf 130857454854342) (lf 3522881)) (node (lf 725166411895472272) (lf 14832738445) (lf 9298240007368015970476) (lf 3424627))) (node (node (node (lf 10268778629) (lf 116559775957036) (lf 10268778629) (lf 10268778629)) (lf 3288719403) (lf 122060556427418) (lf 139104060407996)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 8120606745) (lf 123710025212121) (lf 3195163)) (node (lf 10478164982626875817996) (lf 125907840311429) (lf 16712016103) (lf 3457357)) (node (lf 10773132750418740527108) (lf 15101206733) (lf 132507192058031) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 1597575) (lf 1106053) (lf 1106053)) (lf 11745419427) (lf 121510599237829) (lf 132507192107241)) (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 47830433718291) (lf 131955623329876) (lf 47830433718291) (lf 47830433718291)) (lf 1135011022429847708) (lf 6778806307) (lf 3391789)) (node (lf 10805829787) (lf 1044953874766004360) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (lf 25841543503907) (lf 122060287959190) (lf 811091)) (node (node (lf 5436088337) (lf 139650191573046) (lf 5436088337) (lf 5436088337)) (lf 1499299) (lf 53332690034775) (lf 3293443)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 140200551866543) (lf 127558718357668) (lf 3424567)) (node (lf 53330676293661) (lf 5436448781) (lf 130307900350637) (lf 3441003))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (lf 11068532859376786292772) (lf 14564368537) (lf 8255266875)) (node (node (lf 1220755) (lf 15033172032) (lf 1220755) (lf 1220755)) (lf 12819292311) (lf 140202699579551) (lf 3244303)) (node (lf 32437539397651) (lf 1613893) (lf 130857387475110) (lf 3227973)) (node (lf 2885984291) (lf 778319) (lf 69826572574827) (lf 3424633))) (node (node (node (lf 1187977) (lf 138550008840236) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 68725718605909) (lf 1720444884832075838)) (node (node (lf 117108257235091) (lf 16644595832) (lf 117108257235091) (lf 117108257235091)) (lf 1414197357364863002) (lf 123710025179297) (lf 3440925)) (node (lf 121508719763613) (lf 12027664488512300269574) (lf 16712016101) (lf 3375445)) (node (lf 15369281699) (lf 16174948497) (lf 140203773485231) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 15503581351) (lf 118761551593620) (lf 132507191877809)) (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 139103322218653) (lf 1157564759124410592)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 35738356244511) (lf 57731139264581) (lf 3440943)) (node (lf 12819095707) (lf 1695949) (lf 68727060930661) (lf 3391845))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 58827831877675) (lf 123709622509781) (lf 140754200363224)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 1482805) (lf 53332690001951) (lf 3449251)) (node (lf 2214797333) (lf 860289795624386718) (lf 57731273482311) (lf 3391803)) (node (lf 87045020344130017658339344) (lf 100344827939109294114897932) (lf 139104396091597) (lf 3342703))) (node (node (node (lf 1630343) (lf 116558702215196) (lf 1630343) (lf 1630343)) (lf 103915728511147) (lf 136904298930329) (lf 208915598884972)) (node (node (lf 46730922074131) (lf 16643981376) (lf 46730922074131) (lf 46730922074131)) (lf 4362526773) (lf 1843297) (lf 3408145)) (node (lf 10404369013426501148690) (lf 11953868503918561476612) (lf 66528037642343) (lf 3227975)) (node (lf 1351843) (lf 1827023) (lf 69826438324327) (lf 3539321))) (node (node (node (lf 24740957888517) (lf 12080119860) (lf 24740957888517) (lf 24740957888517)) (lf 91277957943850287122169894) (lf 53332555702301) (lf 140754603065566)) (node (node (lf 86321931657349) (lf 14228774996) (lf 86321931657349) (lf 86321931657349)) (lf 103916399665325) (lf 141302345474265) (lf 3211553)) (node (lf 8117288054694580748428) (lf 13356277897) (lf 1974505) (lf 3490133)) (node (lf 12148056197) (lf 6107603027) (lf 9372022478413690945710) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 16107233392) (lf 1597603) (lf 1597603)) (lf 11879637129) (lf 52232641372183) (lf 9445818464107210014928)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 16174686381) (lf 139103053652125) (lf 3162371)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705591) (lf 13134568226422340206628) (lf 3375413)) (node (lf 8191210140627843104918) (lf 1794255) (lf 68726792429645) (lf 3539301))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318601250) (lf 123709622509721) (lf 140754200363224)) (node (node (lf 14027071633) (lf 136351925076026) (lf 14027071633) (lf 14027071633)) (lf 103915996881045) (lf 123710025195735) (lf 3547567)) (node (lf 119307280507017) (lf 4362477601) (lf 13208364209916567371814) (lf 3408193)) (node (lf 88521223381137) (lf 14832738501) (lf 139104127590573) (lf 3457393))) (node (node (node (lf 84122371432581) (lf 98967589650476) (lf 84122371432581) (lf 84122371432581)) (lf 8707655931444491223180) (lf 6376087579) (lf 141304224522429)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (lf 8120705079) (lf 1585320401457348640) (lf 3211543)) (node (lf 51129237069845) (lf 13758931077) (lf 15638257893) (lf 3162443)) (node (lf 55528894275619) (lf 53331750395921) (lf 132507192090855) (lf 3391869))) (node (node (node (lf 86321394720901) (lf 13893009460) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 117108257235077) (lf 16107044943) (lf 117108257235077) (lf 117108257235077)) (lf 139100906021037) (lf 141302345375905) (lf 3309861)) (node (lf 1302559) (lf 15638143173) (lf 7449960491) (lf 3424599)) (node (lf 125905692565637) (lf 1744981) (lf 62129856946225) (lf 11543830572))))) (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 1531270608053633044) (lf 13577312605488510795824)) (node (node (lf 918828892453732493) (lf 126455917625396) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 121510733455517) (lf 141304358969569)) (node (node (lf 117110136283269) (lf 117661971955796) (lf 117110136283269) (lf 117110136283269)) (lf 139100905906333) (lf 9445746396616225063072) (lf 3326247)) (node (lf 6375596055) (lf 1044949476048404616) (lf 1941613) (lf 3318163))) (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 127555161342088) (lf 12617996332616565440534) (lf 9445818463007429755056)) (node (node (lf 3288473609) (lf 131953610063926) (lf 3288473609) (lf 3288473609)) (lf 1482915) (lf 9298154428528259072156) (lf 3252619)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (lf 105015911309487) (lf 130307497435301) (lf 3522869)) (node (lf 53328528777241) (lf 5436448837) (lf 139104396091627) (lf 3506535))) (node (node (node (lf 73735) (lf 138548666662936) (lf 73735) (lf 73735)) (lf 1417261) (lf 136904298930389) (lf 8389615675)) (node (node (lf 1812127763) (lf 1695808) (lf 1812127763) (lf 1812127763)) (lf 3691307031) (lf 140202833862815) (lf 3326221)) (node (lf 972865490711117960) (lf 811075) (lf 130857454854310) (lf 3547567)) (node (lf 1008894837821505680) (lf 15906480269) (lf 9298226494919463764140) (lf 3252619))) (node (node (node (lf 1122437) (lf 125355869110316) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 83417800140907063963435012) (lf 15436636262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120705049) (lf 123710025212113) (lf 3244315)) (node (lf 10478164982626875768844) (lf 125908377182341) (lf 1908967) (lf 3178833)) (node (lf 10773348923200854310916) (lf 16174948557) (lf 140203907735727) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 12282290339) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 62125695672337) (lf 123709890928797) (lf 141304224686305)) (node (node (lf 47832447000599) (lf 136353669906516) (lf 47832447000599) (lf 47832447000599)) (lf 1564735) (lf 7181492323) (lf 3440941)) (node (lf 10805829783) (lf 745549) (lf 68726792478821) (lf 3490145))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 118761685827734) (lf 203417839222866)) (node (node (lf 5436219409) (lf 12482773050) (lf 5436219409) (lf 5436219409)) (lf 1499283) (lf 69825498701915) (lf 3326211)) (node (node (lf 18143619768341) (lf 136355548954736) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866527) (lf 129757741613220) (lf 3473719)) (node (lf 53328528744465) (lf 6241755205) (lf 139104127639725) (lf 3211631))) (node (node (node (lf 1122439) (lf 102265050841116) (lf 1122439) (lf 1122439)) (lf 11068532859376786292748) (lf 136903762026649) (lf 8255135803)) (node (node (lf 1237139) (lf 15301640256) (lf 1237139) (lf 1237139)) (lf 12282290327) (lf 8265145767599913156766) (lf 3260687)) (node (lf 50031738724379) (lf 55531042086981) (lf 1908841) (lf 3342661)) (node (lf 2886000675) (lf 909391) (lf 69826572574823) (lf 3449251))) (node (node (node (lf 1253513) (lf 139649520484396) (lf 1253513) (lf 1253513)) (lf 4228243495) (lf 53332555767885) (lf 1720444884831944766)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 1414197357163397146) (lf 123710025113761) (lf 3522845)) (node (lf 121508719730837) (lf 12027736546106338197510) (lf 16712016101) (lf 3391829)) (node (lf 12148121765) (lf 132506252353681) (lf 140203773452463) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 15503646887) (lf 120960574849172) (lf 132507057856689)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 139103053717709) (lf 1157564759124345056)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823350956091) (lf 57731139018789) (lf 3178801)) (node (lf 12819095703) (lf 1679555) (lf 62129722662989) (lf 3424613))) (node (node (node (lf 13221568645) (lf 10201194520) (lf 13221568645) (lf 13221568645)) (lf 32438747488291) (lf 14564384981) (lf 17181909224)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 3557072917) (lf 69825498701855) (lf 3482023)) (node (lf 10330320810210796666888) (lf 1144019321196232862) (lf 61029942616135) (lf 3522875)) (node (lf 88521357631641) (lf 14027432133) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 103915728511117) (lf 16711884953) (lf 208915598884956)) (node (node (lf 46731190509587) (lf 16912449600) (lf 46731190509587) (lf 46731190509587)) (lf 3691421721) (lf 53332689952801) (lf 3522835)) (node (lf 120409073901723) (lf 11953940561512599404548) (lf 66528037642341) (lf 3260743)) (node (lf 1368227) (lf 1958095) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 12080144436) (lf 42334217805837) (lf 42334217805837)) (lf 11879702699) (lf 68725987057693) (lf 140754603065534)) (node (node (lf 99516339658901) (lf 14362001487) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665309) (lf 141302345474257) (lf 3359011)) (node (lf 8117414157133615939732) (lf 15638143175) (lf 2040041) (lf 3539285)) (node (lf 15369412773) (lf 5704933395) (lf 1974385) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 16643981319) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879620745) (lf 1540282755446358086) (lf 9445818464107210014896)) (node (node (lf 927837191354318982) (lf 117659958689846) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686353) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705583) (lf 107598382910851810972958756) (lf 3391797)) (node (lf 1318945) (lf 1794243) (lf 68726792429613) (lf 3359079))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 16711885015) (lf 140754200363224)) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (lf 103366241058964) (lf 140202833862875) (lf 3383707)) (node (lf 720660063086346376) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 3440961)) (node (lf 123705863938201) (lf 15906480325) (lf 130307497500845) (lf 3482023))) (node (node (node (lf 9731907717) (lf 100067101294636) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488486540) (lf 6107586587) (lf 140754468831452)) (node (node (lf 46732801155093) (lf 14362001475) (lf 46732801155093) (lf 46732801155093)) (lf 8120623129) (lf 12986944728738600452128) (lf 3277079)) (node (lf 18143888187405) (lf 15369674949) (lf 16175145191) (lf 3195211)) (node (lf 55528894341157) (lf 62128917192721) (lf 140203907735787) (lf 3416479))) (node (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 12819226795) (lf 123709890978005) (lf 141304359002361)) (node (node (lf 117110136316053) (lf 16643981391) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021021) (lf 9445746397716005191888) (lf 3162407)) (node (lf 2214846487) (lf 14564237449) (lf 109412288176133265261609002) (lf 3473751)) (node (lf 8412526040113556504708) (lf 46734814781461) (lf 62129856913489) (lf 12080021511))))) (node (node (node (node (node (lf 548869) (lf 524295) (lf 548869) (lf 548869)) (lf 10846928735012479320070) (lf 12544200348022960848916) (lf 13577312605488242360368)) (node (node (lf 918828892453707908) (lf 131953475846196) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622125) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 7822230220957683957892) (lf 125358553464916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 851282596235411612) (lf 6913040483) (lf 3195179)) (node (lf 6375858207) (lf 1044953874094915720) (lf 62129722712165) (lf 3375457))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (lf 127555161325704) (lf 122609976533143) (lf 1007715)) (node (node (lf 5435957257) (lf 136351656640566) (lf 5435957257) (lf 5435957257)) (lf 1482899) (lf 9298167940976408625308) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911309471) (lf 129757943210180) (lf 3359031)) (node (lf 35736342732817) (lf 6241787981) (lf 132507057873069) (lf 3539303))) (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 59926403915789) (lf 123709622493337) (lf 8523833451)) (node (node (lf 10109185061857406386195) (lf 14227767360) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1396149973036613654) (lf 140202699612375) (lf 3162383)) (node (lf 1269787) (lf 1614019) (lf 127558852591782) (lf 3178821)) (node (lf 1335331) (lf 663631) (lf 1957999) (lf 3375481))) (node (node (node (lf 10268844169) (lf 131952938975276) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 53332555817045) (lf 2089087)) (node (node (lf 86321931657363) (lf 16107724912) (lf 86321931657363) (lf 86321931657363)) (lf 1405189058061565976) (lf 141302345490653) (lf 3326235)) (node (lf 103914654638235) (lf 8412670172895966150788) (lf 16175145189) (lf 3211601)) (node (lf 11611185315) (lf 16175079633) (lf 140203773485287) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 15503515811) (lf 120960776315076) (lf 132507192107217)) (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446929) (lf 139103322218701) (lf 141303956250849)) (node (node (lf 47830836371475) (lf 138552693194836) (lf 47830836371475) (lf 47830836371475)) (lf 35738356244535) (lf 6913024035) (lf 3457325)) (node (lf 12819112095) (lf 876635) (lf 59930565189677) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 10201071640) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 999917878962077846) (lf 2039929)) (node (node (lf 82209907429036952849055752) (lf 13087752250) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532067) (lf 53332690034719) (lf 3350935)) (node (node (lf 1677910037) (lf 138555109113976) (lf 1677910037) (lf 1677910037)) (lf 140200551833775) (lf 1062977070777794724) (lf 3178809)) (node (lf 53330676293657) (lf 5167947789) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 1237127) (lf 10469507100) (lf 1237127) (lf 1237127)) (lf 11068532857727317475340) (lf 16711950553) (lf 2072701)) (node (node (lf 1220629) (lf 15435874368) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 9371954918371161129118) (lf 3293455)) (node (lf 50031738740763) (lf 46734412128261) (lf 62129454243941) (lf 3162439)) (node (lf 10699552938607316860963) (lf 1712335) (lf 62129856897071) (lf 3473785))) (node (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 68725987057749) (lf 1720444884026638398)) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559963) (lf 141302345490593) (lf 3522847)) (node (lf 121508719730829) (lf 15503909063) (lf 1908965) (lf 3424597)) (node (lf 11611185285) (lf 8855446076609906966672) (lf 8855513644349823500462) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 990910679573102740) (lf 141303419347121)) (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 121510330736797) (lf 1157564758855909600)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823350956087) (lf 59930162274341) (lf 3309873)) (node (lf 14966579351) (lf 1794253) (lf 62129722662957) (lf 3457381))) (node (node (node (lf 10000375941) (lf 116558433779736) (lf 10000375941) (lf 10000375941)) (lf 58827831861283) (lf 119311441764505) (lf 17181909208)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 169328347742228) (lf 69825364451415) (lf 3514795)) (node (lf 88520954929301) (lf 4362592305) (lf 61029942616103) (lf 3350935)) (node (lf 123705863954589) (lf 14832771277) (lf 132507057627309) (lf 3408241))) (node (node (node (lf 13745036271621) (lf 125354795368476) (lf 13745036271621) (lf 13745036271621)) (lf 6936768500368374268044) (lf 1794139) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 17046683712) (lf 46732801122323) (lf 46732801122323)) (lf 8120623157) (lf 1585320401457348688) (lf 3195157)) (node (lf 837756402579759250) (lf 14295867589) (lf 132506789404901) (lf 3293511)) (node (lf 1351717) (lf 1712209) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 9887797112474236461060) (lf 13087703092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702695) (lf 68725718556749) (lf 140754602934462)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 139100906021045) (lf 123709890896033) (lf 3391779)) (node (lf 8117414155484147122316) (lf 14564253833) (lf 1925227) (lf 3359063)) (node (lf 15369281669) (lf 6107619411) (lf 62129856946281) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (lf 96768164659336) (lf 1540282755446358038) (lf 8892402629997261095088)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 1080961229026328720) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 69823216705567) (lf 13134550210374361710628) (lf 3424565)) (node (lf 35736342749213) (lf 1925315) (lf 59930162339885) (lf 3408231))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 14564384921) (lf 8523849851)) (node (node (lf 7674638256168252833928) (lf 548928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 123710025195679) (lf 3211529)) (node (lf 972865490711134356) (lf 565315) (lf 13208364209366475784230) (lf 3473729)) (node (lf 123705863938193) (lf 13758931085) (lf 139104127393965) (lf 3359091))) (node (node (node (lf 9731907717) (lf 11543248940) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 104576584825608357357961242) (lf 140754468831420)) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (lf 4362510361) (lf 1585320401457250336) (lf 3326231)) (node (lf 10477894764999764770828) (lf 14295801989) (lf 16175145191) (lf 3244363)) (node (lf 55528357404677) (lf 12396644407632502292496) (lf 132507192090799) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 99516339626117) (lf 16644694136) (lf 99516339626117) (lf 99516339626117)) (lf 103915996946589) (lf 9445746397716005191840) (lf 3227943)) (node (lf 2080595991) (lf 14564335753) (lf 16040960235) (lf 3490135)) (node (lf 1368103) (lf 51132995510293) (lf 62129856716849) (lf 12080701492))))))
set_option maxRecDepth 524288 in
private def p2487003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268a48cc63f0b3a194a105c795058a042405380a3013e0094011802700aa007c48c820b13da147400f8055004e008c012809f0146029c08482c50f2a24641058511141a246c11181d383a607f248dc87b04ee02740dc888113f621f451d820d1279082e4e8820b11b7114446d89a2841714444e882590286050407483c5129e0074111820b123606e404e491b8a2200744fe820f06d2246c4fd89711211246e48d89718aa2141c51e89710a79236e46d89fb11c124660ac8109014e028c04f8023004e015400f891910ee220c507887d13f6292c440493d85b621ba48cc9d1139624640fa8a051345246647c890713f624642288143028206e449e809d04ee088a4e5c225044e29540e881f508a2272c52cc9fb12311e5605380a50146027c0128023004e008402a801f14b21e542ba881e941311ec4f8c6450ca91e562a681090ae615942b785751256249447f88890116141c504851f10d21e4c3ca87970d621acc35a87890dd61dc452d814313e20a5404e81b9123a11c42704a5b93ee27324f8c1ed043e23ac47f8143028203a400e820b013a06e44f8891c94b3042402a801f14b62962520ca4113f9296e405805100a61ffc40f838f13a211544fe4a59803e282c47589a31111295e3b787cd0dd529561128051044e050407483c5129d147602b851d105d294e168820d133d29464f48836942b094450a8652949f1ef43f04a4d8aea27a622486388a3b042405380a3013e008c0138055003e27a428e4a27947a23324f4ca3f101223044f482d71122289c159815907f627ec4658a4b88a20504524c0cb020d291e16b889093d3202446288c110e627a40f689fb119611440a18141037203a404e801d148b0a54521c20b043d29061c4838706ae0fba51fca0111a528f628385510a3d288e51187969397238c4e589069477112c38388d9803a0f161a38349070d09661c988d9079e0f441b383848107095c12c83c5010528e63b986310d6e1f4251bc7d70db528d647589cb121928ce50f891c94631e5c3de8770945f1e3c3f1451d8a3a217a516c5070a3e28ae3c98a298d621f24318451d8042009c01280a5145215cc2b2856f11a2233c28e88cc9453007c02a8109143221cc40488c100ae022400180011416234c16b811511221b6c3508005144f231c383870e944b09e40c7809c800b029405180250046008450e847900091c3e155801c800b0014124870f14470adc35a872094430f3c1e88388943f11c450ec16514371bac359871f056d286646088091345285e35d86ec942b1f843de870e92a7254c3c94a1386ba14aa3dbc7b714231f743c94a0f88960d740a0852b01d607ac00e4a0d844e08940e881fc91cf239c28e88e49417115431c4a09925a14744954a0794022432502c3470a55280e358878909c1280622a89ff8aea18e24fec389070e0ed41b349fb8e0226de23889b693f31acc3c549f787e210124fac4550ad715ac31c49f386de0e224f8c47102c927be36d87d70dc51c2e3ee870a93db050c4eac451089610fc440887d10fe11c44ea89b789c226dc3b649eb90be0a6c46849e990e62744463470788961c1a4e5c44b003a1c1e07581408e0311c4204423b92c61f22045c88913a22432002c08b000a1c1c11d89ca858b02240458057058a1c024f3c5750d1218f24f2c8db0039278e1f3838893c3113c4efc68b0c7924f644188e31279276e22a844b121923ce40788f30139147628385970a9e09444ed851c93bb112c1c349db8e1a27663e68794915f22bc402801c93af220c2b3888693ab0fc420349d393a20e3c48349d181fa273e2258140939b115421f8914871f15bc0fa822284770e3c0a6823a93971d74371808d0112001c001815304660e42380c0050006000408a82070dba1ebc3804997932e0cf24e4c56d0c69271e4d787868f6b1fa43da49c5863619b24e1c5cf0b92270604783910d921f5c3ae49bf893219823c6c78f0f1926f622686389377136c4dcc7db136f1f743c449b592ea1eda4d9c9af0f69265e4cb87e68f431f343d049b188e206ac26d49af8fd21f9a4d6c7cd0fd926ae3e687ca9353156c2a249a78a7626964b787c693470a9c152801c9343074c4cfc2ad0039267624c86628e571f34395499b8fda26663e6877a932f1fa439c4491892212041d149958d761c924c9c7e90fb126464bc8722931f03ac208498d88f619524c5c1c1013926263df862c930f0fc423d8402930b007c00446d1811e1abc368498388ea136a4c0c07f017d25fe14d822092fb0d2c202497b853a019c11249798d6e1dca4bbc73b12eb1f743ed4973889a18da4b8c79112df1fa43ce47278fd21c9a4b6c16502c201cc0a5814912d70024047869f0fae1b224b4c5710c691b0e0b2816100f2052c361896780121a9635286a292cb1ef43cb47438d761d0a4b1c7dd0ed9258604980950665257e00483910d461f143af495d874212924adc6b30e3d256600486af0d59255e322865292ab1f6c4a9c7dd0f91254614d861c8e2b1b1c3ea8714929f07a40f9801c929b157c10a8224873f0e7c00e494b840a173c29d494987b211cc270494788d212ac26d494586ba103a4a1c9411242154c49149418aaa1544494493f91421554452493d81d203e40f4801c927718c4469493985a60b6c4444937900624d640482db103d24ce16982d91051) (q (ReplayFast.packedGroup 6 0x28c052810905c21ffc43b86af089610fc43e887f13ee1db4358873b067a0b6c1868a5310dd1abe0458005003e015408482e10ffe21dc16d86bd10dd0b9e24c8410800b022c08480a70146008c0138055003e0b9c002884e82bf1b7c1c886af0ec1001600f8055004e008c05180a70212022c17388730042008c01280a3000a286c0af46e3896219b2173c2e70db30b8442446a1813a007414a81e714850b9e17087ff13aa050443b82db10de0aac065801c8117001408480a50146008c013802100aa007c1738a0f147e04244f482b31402207c475808b02be1bac359876f0db2050407486a100391b66228840908e22472350c15f0dd21ac439d833d05861a82173ca3f05ce042402a899105ce2804444890d00aa04240128023004e007c16988a70db223e452d46d991d6207c35ec14101ce1c3a354c57512790b9e51f89e9000a042405280a300ae022401280230042015400f80030002057c37486b10e760cf416181150db21a7439782e70f2a050452483fb13fe207c51a86a18556229a002c057000a007c28e88e688bb15d422cc44f0c71001600f810911ce01540028a1d0c5e116415f82db126e23044d1445990a6042402a88e70ff203d40a0843f13a2007c0138025013e028c0538005143a04f40da8057011a022400380030002045436d86dd0d421aa4371875502a2117422d84590f0e1e2435e86b10eee1db43c989df11e6241444d841d04220db451e89d290a7007c08488e700aa1fe407a813d037a205447089a290a30c3419e47f9803e015405180a7021200144738a1d00ae02244e8885313be1db435887890ff20b6c42747f98ff22144084801f0006000408a884b0db61a84371815108b22154228814101d21c3a50ec9e9141f03d40a0845513f7207c47589a293d3280442c48e780ae239c4f4882909bb0b84417445988b6116426e49e993d221cc002810900aa27ec42789ed140b112c46349fb804a008c47c89de93db050407b88c693d3239c0028109014e028c02b808900aa000c00082db05c2045442486db0d421b8c0a8845b08b2248c44084dd0f121ac43b689df132221f24efc00500ae02240118027000600044fb81170db61a84371815108ba116420348e780ae239c51f882e923726bc3ec41d1844a074411347b588de13823cec7b50f39239e02b88e71052210c2ba86390892246c41b49cb8cfa18ca490c43d080a0fc441c48e7800a042402a89210aea21644738991889603dc0a04971852e08924a7c29b03e2089a490c00502120154490844b028203dc5058858927b115431e492388a206f40a149219416239a48dc00500ae02240128023004e000c00082d3022a1b6c35086e302a2117422c840711f3264415b48e7800a015c04480250046009c0018001111224e408a86db0d421b8c0a8845d08b20adc391878f121a1dcc20348db85620abc00e472183d6088a105c7dd0dd1001602b8025004e0014105854d0aca15bc2ba883f107a28b4421463b8b5e14a2105c00500ae082c31d88288e3707b435ac29b044d18ee00f851d8fee20cc4d144fb8d661f2c31844ef877a0eec32e4359842a088a105c057000a082c42182e10a39082e02b8005014e028c011802713d220dc31c844f13f620ea002c51d04160b8410580250046009c002854d0aca15bc2ba892b124a141c511851e800b008401180250146082c3ca81590212027c02a800500a6025c40f83890286071427d863c800b01540108023004a028c105851d0f2a007c002810914760aac31c825985a6229a002c0550042008c01280a304161e545108109013e050c002825903e2088c1138277013a06e431c8a3312190b16510838707120d641f74259800a042402a802100460094051820b0f2a0504159801f02b2041c00b8143078a0b1402b809f0112000c000825913fa0da446d81b9013a0a54112894f04260dc420c81170db61a843ae86b5146a10ac277863a8d6b028c04680250046009c0108007143a116423c8391056e1c6c39087230d7a1ad435b879d0f2e1dcc202862b11ce14842c385790a7e24a2473c9231242172429f48db8f2a05041598159020e005c46d88f8800b008401180250146082c28e87950146015c044802500460084001800112362874473847b000a21a44ef886a92370acc00f8159021201540a08107002e23e631c8a3491cf028c01280230042236e50f863912391e5622a84511466276a002c2d3000a28dc08a420b804a009c3ca820b0a9a236c2b2856f110a28b444148db8f2a18bc46d82a1126d236e08480a70146008c0138055003e274446d805502121e54105856f13a215942a680a70146027c0128023004e007c0a1814101d2239c0f688f9134628b447248f991f2238c48d801d0372291404e48e7841615bc2b28573014a00940138021127a238c4738860927b007c4d1491b94b2241a105c109014e028c011802700aa007c105880b00a2014c3ff838f13a2203c4fe89fb08a22052105c7950a3a0b1408480a70146027c0128023004e015400f820b127a275448d494f93fa0f9c1c5836707320ef4312861f0d0e0a042a085f29237050c4a789711476079c111891b044d25c6441887b10ee21f44fe89fb06d222040dc809d052a089410989711109253e43d887703e2283c113887d052a27ec04e81b9110124f64e888db078a) (ReplayFast.packedGroup 6 0x19144f887db0fba1f24171882f145e233c49e8295053202740da811f0dbe03cc030813c927b085447988cd03e224f201cca47000a119446888bd115a27c43ed82e30fba20bc3e489eb0c621534036894d129e00e24c0c551119925561b788ce917b0aa4523474d92aa195a378c3ed0e9912e62b48624894b12e425b89c087fb124411f83fd04b906ce04781b30d8e1f54378439b88ca27c435688bc87270e4c1cd84a48d9b1ebc36648b7896229e224ec3930736127245ac8b7117a12c445a451d87d62602043c0870a39236e16b82e310551efe0f7822686cf0d1c1b34761810e0d9c1c5474d8bba169c31046ad8c7e19521fec08111b50f0e31583fd0a3d0ebe08e842a871b1f2c3e687df0cb100e64668551119d0016523803908ca235c31f86550fb61f743e4863108ca00e417183c311ae18fc32a87df0f9a1dbc41785730fca1d1438887d90fd21efc53184030c5a100407180d7056a001428988cc800b20244608a950a2218fc31688c3117e2304403850f00121ab439b874d0ec20d541c683af000a0a144d04a6380da23141f888c9087e048c2158a6302852a061f884028a3b188c31283c10afe0e8a083c03d020d0f0e1e188d0890301b40a143c388ca166432c87db0fba1f241e18a2f119d0f0e23285990cb21f6c3ee87c9101223045238a7515022332167c06d0289021e1a38349070100e628e82e3148e2a6c4178809118a09142328a99007213a40e08aa0807323044628809153e11943bb84f109c62a8414e895d078619dc33985dd074612040438037007204f4167821e95432a7433b4a9f80c21b7a54ec32f066202723bbc809118a05140a180cf0212048c08f88c907e2100c3b587e90eee107c254850307da02741978676953711943438a9991a2166432c87db0fba1f243188809118215542a98a97919a2a5654088ce93e701b44f94a8f92aa27c24aec067017d1c761cc895c8a5315a42d185288a3b0b8c1fd864f09422a24547871d105e291c40488c5152e0a7414b851d15292a5e2b489a1901229ec0fb89a0952b0a7414b809d06622a4e08f82d104361b7c079813c95230f541e786228e3b2a3c23288cd0b3a196416b87db11221f743e486310a9a154438e88ce951f193c1fd8a8908ca23442cc86590fb61f743e48a8f14ea2332547c5990cb21f6c3ee87c9101218c42a988cf05ae2a044484a2f8aa618c23b9c773145e1962546c6550c521002514c3f108411e4e514879295170d842b7852e95130e541ce849c950f00d410f4a858cb22a0e51487da894f084c2f685448943129c1cb84a09503156c10a86df11cf01944734805900a02722d0c5a10ca929fe0fb852894fb0a74035822494f70b8c113806d105d29e631f866c94ef1f5434d80088e971f143a54a758aaa18c2539c06d04491bce0d987490fae1bca538c4550aea29be036838a93f304340d2841f09b61dee4fc877a9407280c3ed4a6d92de1f62535c4750ca929a63b0839093bf1a2c4ef4a6785b222aa532c48308c5298e0c8846109d2133a524ca4914b129863cb851a94bf11542ba8a5d80da0e1a52dc50d0a1e257a52cc46f080529561b7854294a718a42014a518d1e25a2527c1f50a55292e1f8840314931dcc3c787e30ca929160458402948710f44ff4a3f936a182238ac2910e2a023a51dc5190f2f293c3cb46e18b26194a35dc6bb0dc128de16f88d68d931b240474a358a0e14e2519c08f0eca1f543634a2d8c62254c359423b8476100a50fc68912d128761b485468ebf1d7c1c84a1b8f92001a507c3f1080127b6091842c93d315d431a49df8aea18ca4eac4530c6d274e06e8404934710fc0a142ed828e08a4176499f85c2235a4c9c3610a55262e0dc898a9323048c09f814300621b7a2acc5590a8d24f62ad8220924718fc258846f123719b448d86548f271e4c3ed851b0c4e194a3adc3d907ba0e4403b875b0faa1b02490c7e90eed23ce2aa85930c62255432948e783ee088a42ac19101720272429c5a50c351fe625d84288f2b07dc295476d93261cc23aac29701391cbe07d84128e3f018c1af83868e3b178410a85448e1f15cc312470d817209ec04e469d8d3a1d6c1c846b78b9a12c433746b38a0e146a147c28f0d630f7430446af8aca0dc2350c63f0ca516863e687de8b230fc420f451d836a0272124c5070a75057e32482e8814f06f446540a5850209ec11240a38c8a0c3c046c65512ee0cf2045c7df01131f343b74057809e046c08f801d013a08340f38295043d001612885910b420e42000c05700020014417405584fe0892012c75d0721008e18782ea800b007c02b80010fee20cc0118025004e001442182e1134620a2002c51d0aea294441489ff11f22482000c01f00022864000808b003e001416d82a1100500164d182db05422252000c0050d5e21cc4048000800f15343184001804e008c012800700010086195832d0139001e21f844b118e232447c89f68003015408488c1003e050407388c5003a0abc08480551246042405380a50146015c04f808d0112009401180270042015400f80070006000435089ed10be22b446582b70e3a1c7c39186b10d661adc3c4870d0ee6138412489f708da119c119815f022d1bae466855511a11ba618d88d68dbf0aac4cf46a1828605040da80e70d411af60f3821e8d5f022c00f80270046))) (q (ReplayFast.packedGroup 6 0x1aae3eb86d68bb31f542ec46a78faa1bf2352c7d50e9d06263a28188818f1d14063402f8e8a00ba351c7450e2117ce3e685f28be31f742f845df8fba177a34fc7dd0e651a6e3c7877e87671ef41d946918f7a1eea316c7bd0f4517be3f485ee88bf1fa422f41cf8fd2073a2f9c7c30c5917c63e0862c8afb1eac2be45ef8f5215f222fc78308bd0ece3b183b284e71c4c13941cf8dea073a2efc6f7039d06263778188818f1b5406340af8da602ba047c6cf011d1766363808e8baf1b2c047402f8d7200ba004c6ab001116ae3538008878b0f1452040879522021a2d0c3c70eb508e61e682388b030d1452d457b878a27f228ec57314f913d6225871e89a3154435944cf86921aba266c569129d0e3e036838e840f01241034115808e0452104c049041112861e685d887c30f1c1f04355867e0d521a9c3cd0bad016619f8352808b011402c436d80960db21b5c04b06d50f7e1e383de822f011c08b43ef865219ea1eac3d50e190f4e1e98854879f0f3c1f74127809e049a094c04f025112461ea85ee8433014410c43fd87a6133a1cdc3d50be10e4e1e984d086e30f4c266432786920dc2176c3d50be509f62e6824884bb294c32a417382e618c212dc3f1021a107a0f2c36f14b9064e366808e82eb1a7c00441738b9a1f2c4d6866a82db12a433d407f8e8a1cd202bc7e90e6100e602b8a4710122314122803905c620bc4f5829513160aa446588ad0c8a01fa053c0b9144900e602b8a47048a029c427847b0071029e0538057148e202446288c105c620bc14a82991526027203fc46f0caa1f6c3ee87c900fd029e02b8a471012231445f88c1100e09141868173109e11ec07080a7115a19144f887d90fca1fa43a289eb05321cc43f38725153a0bac17482b711ae052c0e5866b0ba2172c0b6417380ae09e45238809118a0014317864f02e6232c171882f05360a6454e809d0d22066422884fe82e7029c456864500ae09e41868809118a22fc4038245000a11bc4f887d90fb61f943ef87e90fba1d143e682990e621f24392876f013a0ba40c981e5019e05cc12a8174814f015c13c8a4710122314193825c80af00dc45e88ad148e015c12d8809118a029c0dd81b508de02744f882110fb61f743e486310a9a29ca02bc8bd115a015c12dc84f08f603844f887e50e8a1c9415b81d707262a0a02bc8bd115a191452388091182001402b827d0c621f1c3e587e90f9a1cc43ef86530b0a1b7c0f7808101e605cc176825a84fb2024460839303de079c00e811b01ce114409f4057917a22b43228a47119611bc4f887db0fca1f7c3ee87450f9a1f24392876f0736033c46288c100fe18c4468854d14f601b413e81ef00ae04f21cdc46f11820adc20486310a2a15344d088cc8727153453d41e588de0adc52c84090c62072c1fa8515005a00240f2869b0faa1be21c8c12313450c263f4898884fb01a428e425d85320272121c15100121a9437242398722175c3ae87d70f59001e4d787c6800b0014003885e845301840a141398f9618fc2d04083895210a201bc2e3105d001e0038465148e001401c4007948e001c04188091182193c1fd839309420b8c41780371316084416886df027205be0f7821e806f291c00388091182193c1fd871d05660aa415586df061207bc030821f04220b34121813d006e095a041c08304f20c34003884f01c2202445f88c1100e193c1fd8393148e00144f58299153a027446b83270c7e22b41cd87d90fca1fa43a287310fce1c9417482eb0cd60adc0a585d10af6072c0b6c2390e121f1436f86a31309020e003884f01c2193c1fd83930942119415988bd115a0c24171882f010620240ce898b04fa27c43f287450dda1c940b282b700de075c12b4083917a22b4322864f000e0acc184830d109e038440488bf100e0fec1c98a47000a11940b68a9d11ae27c43ec87e50fd21d1439887e70e4a0ba4175866b056e08a40e5857b04d6052c0eb823901061c2400f896682db22f4456864508ca02540498067066a05b446888f313e223343ed81f10fba286c113416d8c9e0fec00384a1148e019c232868708a21dda0b4c8b11009001e523800508ca001c01cc2a9115a191401c89ea800f291c23282a9115a191400388d100732a3c03f400780720b8c41781bd000e05b422882ce80ff20244608a2f11e62a5a003ca4700722314460849105c620bc0b782a9115a191423289f10fb21f6c3f487dd0fce1f2400388d70d0e24f2003c8c5118212442d381bd1012001c1fe85c70b02177c334825d095201fc0b4809d023e066a1fec61d09ea187a0b7c1bd118a23044048465061a1bc446883fd05f205bc0b688ad0c8a27c43ec87e90fce16ac46b8a9d153e257427881448b57202446288c10cd6171c2e688cf042a152c2a286af087626421fec30d037a231446084911012119415488ad0c8a27c43ec87e90e620ba411483fd11ae2a7403f895d04ba13d4272857f0ce50ff637888d11182231424882a9115a191418683fd0b5623cc46646f1861a23144608491101211942d386f111ae18fc1fe82f902de195445687d90fd21cc4174822904b607bc36f43fd8c7e2314460880908ca0ff445689f10fb21fa439882e90452097404086de927b177433a46f18d0e1bc454e449d9506194201cc64f07f612745448a4708ca202401c88bd115a) (q (ReplayFast.packedGroup 6 0x1e943d0869b0fda270c20f4aef86360b1a536c5930b9a29b4576c5070a9e14ea575c87305aa20ba574c93310dd2b9e2ba8ab895cb01ac1134ae3896224521bac54506ea152a570c0f70896105a38ec63f0b9a1a8449e87d9066e1c7256fc03506cd2b76391895b12f21f7c12e467185560d22093c093055a049c154867105a12b6e10a85630a892b662588ad7835618fc56ac475137529ae31f8a6a95a707dc0f583490a8d2b4646582df11012b3e10a85630a8d2b3647f85b30b4a143a2a4c56506de1522529ca530ca110162028acb8c561462564cabb1159230628488c0958f047c1684ac582361c1a561c123086e10b2560c06d043d2986530891894ef29dc3a38058957f047c0a1418d828a06340a04abd842a08940a28141031a1d52132c26704ca14ea55dc6c105c222ea55cc06d044d2ade2da8306956b176c52a4ab38bb61512558c5730c452abe03583849407280c32c4aad850a0892319c6850c6522be15282a7115d2aae0d7846f09b5271e33689c709b52aa63f58a110a311eae3a285cd0f552a9e4d788ec954b24845144aa38d0625a24eac68513a922e62e688b88ef71dec26b4aa1896612ac4e04a9f8c4e146251fca3f0cb12a6e2cc8658953302ec1c145d18ba2172c4e04a4987e211bc5244a9787e2037452c49bb93761952018c031007a088a54ac0350082088a549c1a5130519c63388283066927be4f787889523114c4ff4a6d94da1a82547c4530e91030e06181149513042451449b98ca226e426b477b8ef6107251ac54f0b9a28d213ec54f04f929f6313849c94f71e5c32c4a63821206740a14a5d87060d2c28c4851833a21424d1c3bb06cd191e2ff871f0c8e19aa360c5750c7222b422a882d05be21c416c89a280ef1764360807694b705140648128948b0fc420e4a4181f6104c01a81409467120c208472f86be1cba38fc3dd0e3d28c63158520944b189430d827b05d9286e2cb860293fb120c33049ef92c6100a4f2c4b109ad1e763ce8538938718a447649b587e2100c20e89b392c61de24d6c519146210024d1c2a1111d0d9620982a7054a0d9231dc5690c750d961b283469343223c32288a8932317cc3ef4989833a05124c2c0d908f6291450449778516166419e89770ca51d5614e875492fb0f9c1c5496b8c5a1cb2066c0cd0251253e1fb83f912bd1afe15582ad068d043e08785908d5f016435786be927b1a844da860291df25943f0865291db12c43344783924226bc3c1425b92420fc412d8a8109560c2420080d301b614241a686f891d714643158400825b0fc423786510fb21f7c3f1892101121e34201812d01ba2232472c84b01fe1bba0d6c3dd035a1ed2471c6090c060f741ec89c2825b11bc1f884b114b2107c09684da88bf053422f424d8fbe02242004185846609320bec17d030a136a470c50b0be1237e1fa85f091831d7c285896691630a9c37a4895850a180a43bc2a70ddd21861a1833f08012156067897c9067172429c47db8c52192c32683ad14d11f063e087db0b2a00921efc6030c1209bc51983de903316bc32e48158e4a16cc468481383521382407c0ed01fe1bd2406c46709b5202e181884e8c0f0f1c1e686068df329a434e89590e8e1be41aa4805878e0f2c26f43ad88060eb420247fb91ae19fc468445f87e6119c256845e8fd30f341e586688fcf0d0c1a283088f77192425a87ba8fbb192418e85d10cd51f6e3e08523069a00923ebc5c70a891f562f987ec83f307e415e47cd862a1d4a3e5c6490b9a1d3a3e2c44f0e911f0e2e686688f83161c284851a8f7b0fcc23384028f770c7c33647af8b9a1d4c3d5c9b30c051ea6254841e8f470c0c330478f84a2092c03b82330d3a1b02392c8c50e491e1649089af119e1e0e20e866906d2171c2a1477f87c21a743b247778c920c5437144918afe12423b7c8990036004400c86ee8ec7258c204475d8f6e180a3adc0d908e2100a3abc6490dc51d4e32487448503150c2a3828107351d3e334899b08391d262b086388e8b173433547378bae1acc1b6473587ae1822389c5b50cc9143e0088712839f08bc28781ce8e670fd420147318cfa235a392c01b00320044376471f87b227020a8c0c502a227bc08b471d935e19aa38cc4a908551c4e00d80190de11c4634588ca8e1b08b44b547098ed61e1c382c40909c20d2c1eb838a8dff0f041de84148dfb142418446f98a160c221e2c2af047f0d1c20a423d918a08fc00888c5047a08fc00c86ec858b0b141e2401d902a007237bc8210ded1bd63fb86f48de3207c37846ef90061bba376c8090dd91b9e3ff86e68dcb203c4f246df90261b9236bc8190dbd1b5640b86d68da7208c36a44cf8ff61b4a1e8c3d1099d0e8e40683a28693014c1a4432787a20c9a1b6c3c906d90dae1e4836a86db0d041b6436b86820daa1d1c80b0745006e00d83a2802300441d1401980320e8a00ec8e100391bde476801c8deb20cc00e46f191d60072377c89500391bb6460801c8dcf21dc00e46e591be007236fc8e500391b5e471801c8dab23bc00e46d390c200721cec39d00390d261a4801c872b0e5400e4347868e0072367c7370e311b3639b87048d971cdc37346c58e6e1b12047c785011d00263c280088d8f1e143ab45ab8f5e16aa35cc7c50dfd1ace3e28752804b1f5c01241758fae05d2357c7d70e91) (ReplayFast.packedGroup 6 0x2243ef8b070ca902c62378a4310720fc42ba8a590802033c1a582bd054e0a9437a80650086088c1138255016209dc14f402988de0fc441887f5106a0acc0eb81e903e607d40f686f5107a209c06085930cb21f643f287df0fc21f8c49087430d4602244ec86910f1a09441258a590802270c014834d01ca1d441b68a29083a0b0c089833d035613540d8860504d601da072c6ab02ea039411582310356260c0388aa0830b0a840c285750daa096c46b8a9711a9096e36a81850266290c2ba8a4d119222fc40388c3118e224446b83f10c6a1a14465846f0ee62c2406c884f05fe0bd442f86c10b32191432c87d90fbe0224200825b0696293c466477387e2247c15e82a7054a0a8c37686c101fe261442747118b9a153c3b946d58e22193c33381330bea15d436a4131896204c2388c185148615d44488a4d0c6a27fc463844f0e22247c46a88c90962239440589b3909e0af449ec2a7054a03fc37648e587e227e2402c31b0ead061616c8185162d1dce2c9893c830b2c2c47285750c6a19f457f89b311ca15d431a867d07e20b64099810d030a1dcc0f682a305422bf23b9c2d9054221720c2c46f035e0fc42cc87730cb21f943ef87e30e8602243c6833d10c2296420081ad100a1ed455580db074a12cc2558b0508de166432c87e50d460c44150880100ee061438f49b385b226ca3b9c0d908f61dcc20148e585b223944d9c9ff089e2c3a472ca67054223924cbc2f70d821ddc18a899691cb12c459081af05b222a456e86d790960c0c15382a50dde23940f982bc826715d431a8b130dae2c9c5948b25119612c44178b0d02630fc458e8133026226cc52c46d794a2210416c86d694a32944551884714cf0a845334a5194a22ccc420868910892cce52882d915fe1a2436b4add88e22b7257fc2d915fd2cc619c89ba964306bc58e4b17949a2c42528cb13162e2104528883b06fe0a84415831712452c5e16c8b1305422294528889f035e12c458b8b1d88de2b72589ca4310722324585c2a105b2290c44e4add89b61e1c3c4892112c616440978a80877b0ef41b3410d821a0a8458546b7918e0a2c431410d961629344f486b7021a075c1428b1305be2c8439888c701ba2c7446b8685119611bc56e4b2b85521b02529c9790fbe294a398c2df16561cc446a4b2b85be15d456788cf0b9a2cc411281d103fe2cb40eb81f703de2334595885e966300cc597c2ab165b0ab43764acf8aea18e410a822506ee2b3a595caed0b2e1e7c5088b0296432c4c16f8b211653234434488d4964f235c34188d096432c4c16f8b21164b1a3c4684b21949a0b7c46388cb03ae11bc06e8adc936726cc2c84b13949a21f4590888714a21a24341888111162234439833716262c8e52181d4964321cc145885b03de079c58fc2ad0dcd2c7632785f50aea199c36a4b1b948621fa585c6b716162ba258cc7eb12ea194258bca4d11352c5623289c6961b29344634b0b821a2c2c35b491f83e607a458047118e22247a585c1f303d22c2a533ca6711ad2c2e15386ed05b21bba56ecadd056d2be63c389210b212bce16f88c6954f18fc2588af2952f19f431a46b78d6e211c54b8aa310812a5e086882f154e0a2c54b882a8d6f1adc1bf49c38b262c0a35bc10d13d2270c4158af90d6e2112581c5070a9e146a160c2c10e892be6344882f10822a9e499828b03da209a4e1c9e9021a270c4228689105e21041458a97904e07bc0f389ef855a1bd24e1ca4d106e1ade2ba8639089e10f441d8839105e0cdc49145ff93de136a2ddc1d104310cee2588921135e164416186e2821b15d431a810d13fe113c41d8449106e15d4142822706fa290c41c89c300ca08840ff882f066e0cec2dd883f042a083c41586f5054e24ca2ddc841105e0a2c41385bb0cfa2114237852b107a164c32c87d90fc625bc3c68aed0bfe1ed22ddc8410daa211c2e686b70fde18b4576883d0b7614ba4e1c10d14a220ec4f486830d12211c4178845066e270c51bca431071270e491837f949a20da096ca37111904360868575050a089c03282210c6a04b41bf868316190dfe46882d90dae2be2096c5750c6a0a14113863906fe113c521810d149a019411089c31616235458185750c72113c4658a4d118e199c52186d510e6232431f8667025a161430f8a970b8e2a9c3b54b138c7e12c423786e3138e1fac099896315012c2e19b82df05b22c2c0ea888b10fa248c4404b0b96160a8444e4b0b96162c46150889a96172c2c587c2a1113d2c2e4918aff854222a24e1c68911a20b7c16c88870daf0a84452410d8aea0a14113806504422bfc31c837d089e1b5c521837702191b5e2ba82850442089c0328af88dab18e458586348503141c3ea874483ab232416f887e821b199c2fa805103fe0a840ea82a70a5600741cf86df0daa1bbc140810d13861b5a57fc9e915fe2c3646b82df05b2223415088aa9617113c34a4aff8aea0a14113806504421a1433e8af91486293457f8b0296132924583c645160b0a8c3604b0383aa2c0615386ec95ff0b6414582a1113a226c44f88a910ba0fc41518afd8d8226844c28a491096033c57dc2ff05792266150889895f32be4574cae915d62242574c2df15d12be610682ad15ef1b9c16f86ec95eb15fc1764af388ea06944dd49f988e227e2578c96f15d9270e25885cd15da)))) (q (q (ReplayFast.packedGroup 6 0xdf42a7875c8f970014463408392de26bc51a87c306d2020a3dec925125a164c49747b592a613423d0c35f0202104a3cec65f07821982399c931123a1a1c49640d381a61cca3cac5a10c111e1632685a08ee7154431846f988de1272371c2bd03e61ace15288768c8f07cc377453f88a614fa303c3c70c8d0f7e02483de830711bc31f86550fb226bc476892107e212c420e87df011210043f1878d0dc609c42c88183079a011c26d84d70156175c359836d074a17643b285cd07c10cfe19f86f887bf181c1ef474b8c0e238a398c55f157917461e685d08e3f0f1c38f46d587962a82252c3cb09490b1651082c4845707dc11546c1867e29da355c343129d1a762ad8ad288bf193422f43c585620f120b7c29902dd01962b7806484ab15bc12a468f8aba2ad2287c8ff0a1d1a2615188ae87a3014c1e8432780a60c9a319c6c1117517fe228897c8bdf0fcc1fa89590eb229a41b588328ba711841c945898192050a094c18d025115f623a86588a7f15c4347863c8a67024c03381290285142e1bf850b05be0b8c469422b8ade0d84032822b0a5d149e15686f082df01ac0b7450b86fe2224172887288b315bc473443d8b32249a218c7a10fda1d4a1d6c2cd08610dfe095802886fb07742cb8b0285ab0df416a82e3114d0df644482dd10dd0dde1078544867318fc335411395d2044a194c63f0cd10c463128af50c45096e0848aa483ab141c101822f03b214f42ef879e835f1724119857c835b165c0ee8a2316050616027805105a104c63ce8600825f11d40d58a02825b258c4ba8a8c821b104c208834b08ca29ec28c40dd8026002c00a8af681b7164c47789c2816308840198224811b0a6402e87be805315d401480b10262023431a867d0259023609880b1005215d404682df01b604b408688ca81b715d431c843d0162023416f8339149a00a429f88d503aa037406d8a48811b04c4014857511162234086888115460232086c44f0c6502360148b1b0052221c19c8a4d10fa11bc098888d10f21ff443a8873011a061206dc64516550236086833908de02c40d7808d07e21f643f287df0fc624844b7874301121e3452c8401155606b43da812f01a6036c25484b309560f6412d8641145219ec012869d0ebe1c7c2e387510e8e259c1b6835504022bb212dc339095202c40d7810d0cf6171c15484b30d820cf41888aa10bae16243a5896706aa142c11b85ee811b0c3419486c10c8a0232098c33906fe02c40148ae9016200a459180b104b600a41bb8873035e1ffc08689e9149a14fc36a8575083212c41f88131111618e43448887075a220c2ff8459064e173447687f10f1a137c1eb8527043a0df4295452780ca1ffc35f838480cb01941b08384875b0ddc01489e90162096c526853f0262222c344888707e212c41d684590b9a141c2e943ad8aea0eb21bbc10d005202c412d89e91656293429f8731148607541f884b105be2ca42ba8377119a17fc22c85cd0f9623b43f587ef12c617c434889d30a660d2c30185850a4d17fe10a86aa86ef293429f8731148607541f884b105be15d42ff876b13a60d441bb45ff8612141c3c2437785be230c45f8a4d0a7e15d45948a4303aa12c41f88377119e0eb610a8adb0b8e17fa1bbc3f101ba173447687eb0fda258c2f889d3075a1ef428383768e6329343b9853e8dab2cac3b98a4303aa1cc443987770fe61d0c36a47318aea0b7c59487310442089c106806516591dce0988b228dab0c540d7833c8bab1664350453f95e621f222cc88505be233a19cc0b100522ba212dc0b10052117456840b18aea02c422c883a816302c4423825b067214fc1bf8841107a175441f8215149a20dc2ba8a43107212c41f886ab8fae17fe50e874e8bab293441b85070b9a290c41c83f10ba71f54476453f8052044e089882a86730ce450f8844867320bc526883708de02c4423863f0caa1f8c3c68339146d1356283896f0c7e27042eb858d0ba617bc35c853f039a081a18cc3190baa19aa19cc46f0962248c19c84da84b715d412d882b05560ab437a83610f290dfe3248b2a86ef0d543a3869d0a1a17ca12dc029022724cc57540b18052293441b89e90cfa20bc422893308de20ac05889d90fbe0612058c029105e24cc4158575022602c412a825b0aea088410689ee84ab0194093c1f7044d02c6089802913d220bc499882b149a20dc33e884510522a8c420883d0b26049c567883f01622c0a089c02913d220bc499882b149a20dc33e884508de2a8c0c287df0112044c093ca4d106e0fc451b4113805220bc499882b0cfa21144208829149a20dc2ba840308020ad41a58255107a270c41f821505560ab42a284a7148618e437a8127053e044c0f7822284ab09540fb825b83d627ba12ac5750a5508ae1dc83ce830b27c4595411386ee086c2a340b188de0ad432c808b14b100a65218185107204342ba8029108e02c442289e1107612c408980c1019e0a944078825149a20dc41783f1026706ac23885fe822720bc181899703562092058c1850162117441d40b1830a00a44238a43107204cc1bf84b1016226642c8892305860396150882a81830af40f481f3116102c623784b10c7e1f7c3c587ed0ca2135c2fc88ec8053290c0c28839026617d40868575149a18d441788370d0a19f441d884508de0a8441580290162) (q (ReplayFast.packedGroup 6 0x19243ea877691c7061402788e316460c9c58b8a7b80da15bc53d83869647013c5908b1692a7048c3838952964301b40918143030a2c8415489de964301b4091814305a22bdc108842b07a6095258ecae91229238e0c2804f00f62c5a19ac06313da0aac079834880f701b458d856f0e42236447180f3064e063403d4185812e02640c282a906692c6e08d80e70281238e03189ed01e6039c4714b17924a2c4e1708882961f0b8448a4b0d87d60e223fec4830ff92c2e438877710fd08ee1f8823b0c612c261d389471381018e091842d00c60502583c35d0ace0e02031c0630ce12c1605684de94cf299c42c4af78ce227b2027c455009e2bdc57fc2a111192bf6541865495ef013c57ac8d705c224c256dc1e7043e0a5414c809c809f115402749df831e277c19a4aab8422087a027c2a1009e08ae4658adb123901ee1b0807b04561d5412a404f8542013a546c1e903e61bb2502c551150516060f481f30dc904ee0f481f30dbd013e027813b096210fc464413b809e2a3446785810212048c08d811f02762814464880911a6164449087c70c6228bc2a6855111a223343aa872104aa1bb22c0c04f10e62a344678581109e10fc1938a0511922024469847101c20fc4201806d0112258c3c587c909ae18c41eb854d0aa20e144668a7b86c21afa2c0c04f11a62a34467843f119201b450f87c7135e22e418682ab05a208442c04a1f8c6228bc2a6855111a223343908581042225c22c0c809116a1bb4073858091731d5c55a48b580c203cc2c0404f809e276c027844b0f9920e603381bb02791f36170887c8db30c5453b466f8306222a2c0c13d018b06d450f404f818a042402789cd08cf12c453d8590809f031408f811b009e0424036843f151a2bd423387c7124220e457444678c6228bc2a6855105c2220c44387210eaa095437343438026002c00a8aaa818b0fec546866f11fa207449589cd09620fc45338859055a0aac15485270c66007c0798649062a1ddc4cd83430fe61fac236846700fe17c417580c50b0119be21f8a8d055219bc5748af509620fc436c81ab05c211c426d8871062a2bf2337c2ab055a01b43378af7027919be154806d087e2a340dd81b5125222e457a830d0a9a18c43e389af0ae619bc25888b50f9a244a494c18512520b4245cc2a905920cd413c82248cdf15342b986310f8e26bc336866f0c9222e257ec7870f1624844d789ab083a19bc29a863095ef03cc5554a5188e206ac4e3862914a12bd6170888495e72aac37843438de218cc0308649062a04f40ce89c686830d041a188dd0962107208ac6dd02292bae023804b08452ba6170887e93a701344e94a8d85422a3256ec0e901f21bb256ac1ab15a922c623888b0959f23244d78abd0c922ad615488ac951b2a3456788cb11ae085421f88c9055222b43248abd0fe21fb434d89ab0c62153422588c7143a2ad2567ca8d159e2b6e1708880959f2b6c567888d109206ac15488710c920c5421f887f0962271c238844b10f92b6e567888d089610fc43f821510fa01b42b28ad1044a1ce414282a910e20c544cd833d02120674155813d055a2b4e07986e695a326bc3bb82a910e12b3e1708a8c957b12c410a86690b8e152a381c6c70e052ad62588a448e6f0f2439b4aab85c21b9a552c1a309b52a8607480f90de1266e258875713361642546c45511a6112c5464a9d842a157c2a34a8d887e1154486891d0aca115448a83f1126212c410a854706d2107453dc9990fda1ddc53bc2a90c65299e444890d07e2294252cc1e903e61bc2019c03300820e12520c10305cd254e0918437158629041a44459842a11644a94a5181c204ca4a7c215132e253a527c06102892926067813c946f085416849518abe254251ac199066528b608e8140944707dc0f586f08e6b075c28c8ae706960a1439a8a70944304fc0a2812113a5287e0dd809c94070bec32f49f981e6039c3784933824624cc04e49f18eaa25324f7c81f05a2262c29349e18bda152a35ec16f05321af43784721841a1c8203dc1f700f6010a4efc0950389016e02d8144938701a44e149d380d202724e1c1bb0289265e030821505a2256401880a70279262e03082290282029c01e821e930b119423a841101ee21624bec24d0d59152e2a583d10a89256610a8547016219c200ec4950039254e10a894f8ce21562499c4cb085524a6108809c8ce30ab4338401d8032004400d801c924f0e8c00c801b068d021e1f5808692470d7c20b45278556149a40ac8d10b4a205247fc04f00a610b23fec4950e491cc63fe87308eab1ff43aa40118ffa004200cc7fd0031006e3fe801a814f1ff405345bd8ffa2a72010c7fd00410d8e3fe898a813b1ff404e41fb8b7a07ec1b1852e91df157c3de48ed842a15941b7854691cf103c01f8410816f02dc05e822491cb0d841a348e380a623621d3c4db074e137a45dc92b0ae224a23fec7fd11fe280445d48c588a6277a45dc7fd005223fa1eec3dd102522c61f880e1080522be4ac8758913307cc418487b8c8a23ca09cc1390c6121d64ba86ac8df3164c2aa86f88df718fc47941e3941600a2004c0090df6078a41cc4b10b2120ce23286ac906303e415e408b8802022c328482583ea18ea3fec7fd1189203e0d886d08ffb0b8416d889910f51fd62a88a2c8faf28ac28d475d8b2e) (ReplayFast.packedGroup 6 0x18cc057886891730a1414582270ae624b23b1ca59057628b225ac549044624ac2b98745125902be324847103560c5c4e384a9096224541d78a59096a1c9c05744b594b21ce419e8285051624b445c89fa815f11c432483170356271c25884b5095a207447488fd0256015c175815f029608b41178233128607fc57781170db61b740128175032601d41a780df00020a241ed8763015d250e25a84ad103a23a44a1833d0e821e34270871f125a01b42b9822292870a14560491b92721c5a472c4b51549203e38b880f118e20c616d890c8b030a9415386e50b0220c2407c80f0e2e239443988ef10160bdc23888ad087e0c6c32488c900da12c41f8899b0676271c084876b033a292420148ef854a0a9c44c86ec91cb1c5c18b82db1272238c42c81ab08e222bc17b86330c9210fc57189c6915f0a9455088ae91c70c0c07a88af854e296415e480f8e2e0b4c16b88d28f87203c42e471794021c5a3d9c1ef03ce1bba38bc04f1122226c45387b30e2e21bc15186d708b2223c0d584710c92271c25484b1113a0ebc32388af0f862172457c2a308b21b5c0d58471111e19244e384b1113a12a445788a111c60cf439e874113561e3431884e10a9a15441eb89f31145238e1d78647050a0a2c45286b3117301842b98226915f0a8c22c86d70356223c32481f511720cf439c873d0e8226bc4d5878d0cd618c427085fd115d22e614588af8c76229238bc04f0e2d203e0f687c3860220c435947b3809e224438b886f0dae06ac23882a308b2223c32489c709621c6621f889c8c8f07a43234717914e1c4e17088908e0f1c7c1a982390f660f6c36846eb860a1c4a0fcc0f903f110be090842e8c0f158450542938c7e2cc431f891a811f02b404786070e2e0a4a364c57b00820e1a337c6490c650076241801c82b7056c200455991522b6444e44698346203a233c8af06d902a60548b0488b30c5c18a888e80c715d44de404f809e27fc0318aff15ea018e1508062866b03a408d8140846f15c435a422b807e15ea03dcaf10ed5018e02789ff0456013c11b807b11a6202446a8063066a2b3c3e387d90c6201b42338a6b109d018e46a863f009e233c031884f14d611d43ec87df0fc626bc4d5878d08b20c9c46484b1030618c43e184d7118e154446883d7160e233222cc12300da050c0ce871909b5018e467863f1012013c0318327119212c445c811b023e01b40c188c708d21b244a188d106e718c400387c280f708dc027807b103e24bc31f8459042a0cd44f78915023e060c55e890d0fd625d435086ad14d6119442c80f7082e152c2ac83d106e608941ea81448ab31564477854688b324bc22c8327122a12c43378ad710b119be4978183121a03dc167892f0cde047c08d8183121a03dc258863f103e06744dd84650552105c31987770fd625d4350835d0d921ef2337c183121a207c37544598246018c36c885914d61f644d7871914f101ee11b804f00f6061419a87070cde1bac084821515d212c447187c70c620b842a6888b0c7e2af43f8869b143a108a03dc23708b201ec383cae909620b844248ad7111501ee11b8459009e061433786eb023e046c19382a900f61b244a186310f8e26bc1708b0a8dd703dc0a080610d7e104a337cae905c219bc43e4459809e048c03184588c531c1c07d834888b30b84424888b0c7e1c6456a4237809e08dc469880910e6116419a88c909622b3c3e3863100da119c42789df118e254c08d862888cf20242338b1b0c53047c3ea89f10dd51166439804f119e116419388c911ca18a442749df88e222c43b5808912421e2c2c88a6309b518a6258880914f623342a886310f8e1f2449089af12c622c446389530212046c08f841f0d9218a43e188d092a701b415581410e0e03ec37648e58962239245cc06d143e050c3e381bb036a26bc494830d11712396036880914f6119c46681090aa218c43e389210b220b9c463446796360aac0a080f30dd91166467804f00c6048c027806d0286277c0ff89ed06d22c8452888cc846f11640278237030a0cd4233891510b212c40d58a67122a12c410a89ef0212238c3c384db08ca239c29348e3896224844d7841f0c522af23eac2150ab61a741ac4467809e061419a846715d212c4170884903560ab415582a90dce21c44738649062a2c52233c04f030a0cd458e84b105c221f44248ad10f0e26c222cc04f046e061419a821508b227bc48a810908ce0b9c486445985c221fc56887c708b2220c53a888700da27c40da8abe866b085409189ed055a28dc155898b0691018e03180e706691b2603685730eaa13d4593446986ba15bc1c343f9903e24942b783870e42239211bc8e312a62c5c47187d512a60b84495891510b206ac2588507103a23a447e82a91592192418a8777138e1fcc3f587f108e611a43a1899500fe17c43c6833d05d6057c1fc84df0292056c13180ad13820adc364823703c205d2595c57316192ca607d86f0964f074446c49538faa01b4471804f024627b40a1836913be07fc4a98889110a294628385510a7a26964d2863092a71f54091804f00da0aac4a982e10db2243442c871914a12c8e4d2853c93bf0aa44ef82d08fab01b4471804f16360cd43ea82e781ee0b9a3eac7d5162f2224442887f0aa218c456887c68fab0b844958915121a141c1f882a90c66))) (q (q (ReplayFast.packedGroup 6 0x1cb623d824d131911e623c834d08011c760d3871c8e57165c3d7471d85120cf238cc57313c51c1e2a787068e2f215c432871183da08da384ca910a6d1c1e2c9871c8e0b00a4421856385c211ae150882882e7154c0b9445988d6195219bc537062e116419b8705022621bc45482e1118a229a19bc459066e0c5c29b8705022621bc17088a70a7e114c452856b0c7222842b18711114516264018213041e0d8c2c486ee8e0b116418a870185522aec43846e3923216743cb84d088b30a8415184588dbb0a8c416469f8052247234ac84505ca24ba29bc6670a6d198e31f86230c4a171c2c28b190cd516a607288428a6f14dc1bf85a8899f0a9415e81f303da0a9c267463b854618ca2dfc2d90b7516a62d4853705b20b942ddc2a1114d16a602780290a6e08e417288888a6f013c29b85598052210a29bc04f0472120e41480e585b6039211cc04f0472120a26ac26d0a7512b62df8724890720bc240c2e30052234a1fec04f00510d3e1a68408852711b41ec84e08473013c014823884cf16fc3314239809e0b8416f8842846f03d457d4063831a1d52027ca0100c6013c45588d705b624c20c9c89f05b6232a031c19313fe018a0c9c45500c5023e2d48a7e80c7018c465804f113e0b6c48e4063811e018c0c980fd04ce235411b88c90896104423284b10c7e03f411c89ba84cf023c0c9806301fa013c44882a3115a0c6c22583fd0822232423284b10c92271c11cc19d059d064e02780631122023c43982d7015f29344694063811e013c03180af046e08e40c98972847308e42258267062e0b6c48a88b7130a21d43f5426785b624ba11cc0fd11522274258844b08221194149423781fa10dc209841109020eec11b816b094611841d782a508521cbc1a4423788260af415382a503e623fc1a340af811e02bc4b9808f015e018c0c9c6950ae226f2057c04f015e099a08bc23904cd018e0478063011e013c11b8193069e0c5c1fe82a305b623f4474881d05ce245442c88af0c6612c40d583010c921ddc43487f30fe21d0c03f878d067a057c1758289050e045a1fec0fd08261044241848107fa0ebc15288ff0e5e0d1a1fec19107f9120607e82ce869f1cbc3594193809e064c133c93910dd08de225808e8327023c03180af85a6013c17088a6811f013c047889b118e0b6c503408f940208dc057804f011e224440488d311aa11bc0c182d70d5a232443987d90fbe1c9c04489ab0c62153421f806d032607fc133884f069e089c29b80cf01d203e438088d90696083c467852b13010d3e15d8a2d1519099e17a80f5115a05040848aee811f08e418c81830902135404782db1229023e23786ad0fb226bc18b8a79095a18fc335806d0fc61e3447287df011221843f487e50e860d3c0d5833d09c20b6c49c8267103a1d8c45c808e869f0c5c036846f0d5a1f943a1834f05b624e43b1886910b222e407a898906791356036846f0d5a1f8c3c687df135602240c18803114e227443786310526153425483af0c8e089c111827709aa212c0d58705019e14de0a2818d0172071226ac0f51386063404e44818632060c21f89cd07670b6c44e434f85b624e417f8858863324bc12cc2db115108e61708258846f02bc11b88d50472060c4644237815e08dc1d985370473290c11c4237815e08e4027848105a6013c454846f063221bc35687df0fc602243c68237109606ac070806d0aea1c1211bc04f063208dc4374319854a226443b4237809e0d3c454846f0d5a1f643ef87e30f1a0c6442e86a900da1a5411b87b301ce28b218cc46f11ca26bc2b588a10c7e225c449880103ba16742a4834b069a15d45388a5f03ca0f5c1b488a31372138418c84ad036213522a4c9d9011228c4200448188820d3c24082d30a6f060c43f82a511320a9c36f448185a60ece44582a511320a9c37b434f9152060c44e4239815e013c11c83b3090208e41a783b3912222a4453863f08de0b8443783b3109606ac56a855914d612a43ef87e3075e02244d5878d0c8e18c427082bd0a9a0f5c0678409069629ba1d9c8a705c221bc07a86e2847308e41d9848191a60f6e16b88ef10e50ece11c834f92720b6c45742399152060c38c41178466052458440af847202bc02789e70e92045c193806d0aea297c1c483b5079e025405e85bb016d08e622a80ae822f290c057c0af118e20c438b40af901e1c5c05788d3123621cc477880b05ee11c445686490636045c258899b138e04240ce8480822f23bc17b88ad06360c0442f880b08e2232408b87c70c621534036819303fe08e41638109028605040ce80cf0e1108e62a6864908e2201c45f88c30e521cb4395869f0fda0bac0af87bb0cd6053411682330b8e0d3c46685550aa208e43838075069a167c1d9434f83ea0d3c52a88ce869f1d1431d88d0832701b42a6838f04462334364855112a9045e464831b0c92201c45f88c302561c9c02b89af08be0bac0af87bb0cd6052c116822f0466064c3c4878b12c626ac31883db15de045c36d8175004a037c1a7870087b7171c0ff85370a92233a0c9c14b0f76232418d864908e2201c45f88c30256250c57781170db61b74012819307b6204a4a1c66b0b8e20240ff806d0a92233c3a288d10ae6089411187550576063248dc0af11a60b5c38b40af901e1c5c48d82db11c622bc42c82f70602) (ReplayFast.packedGroup 6 0x1674530406386c60d64496827703ae1174031835d0ace14aa031c36300c622241ac892d04ee075c421892503ba21a42eac06d0ae61ad22c5c0eb16510d661b1806306b2162c2c0435984ee075c1b1884300c61174497806d0b762494383892b127215941ac88a68b7715bc509427780c60d8c2c0858b04ed16ae2b9875503a1162e1b1884308ba199c027848b088e0c542934217842e0b4218ac0fb124509de03183630b020d8c421892f0c7e199c027845d088e09dc18a858b0caa11944a2427786c624bc36c884300da199c027845d088e207c2c586a10f7a0f9c2b9827707160104293458b86c6210c036892f0c7e018c4448667009e117422387d90fca26bc4ca866b056e171c067814102461f143f645819272229a18ac363062e229c18a80630e0114fe020834684ef1144036871906b209dc19341158b56045222ec363006224321b1c3630cce1174027405b81f6016a1b2c453009d0d8e4ff8117089220da086c0ef02021bd2031c1170cce156429f890d01fa013c2238063125e122c20840638ab2045c29f890d0cce0a84453804f088e0c5c07e881f06ca199c027844701fa207c20884650c7e249403681450caa06741b184f909ee1f643f289af0e8619ac19e85c7050a018c49686630c4215342af88bb0b0a141c08640638c7e1c1c4bb892b10d2084c0f680628a7f293408b85590542199c44d8317009e114c2c0853f0eee1d2448589071212153c383890f05ee0c0431988630d6e1caa025c04b009214f22c4c2df1111161e28c89d90fbe1b822adc9d307050e661a68595073114de151886e8a13210c457888889df0fc42f741af8b1606ba0f2c56503c90d161a288c0896b002c4c544078016265a202c55b129d06be32581ae8767002c45a438f802a2b6a0f2c43f03c90d860258736866f112c397406b80d62caa18cc0f50f750076245801c85030a8435942618e8a141c55441f38b6a280a0e6c1cd0411045e01882df05ca0b6408b85bb1111069e277836682b715cc3aa813f0422088209fc5730eaa2b9404e411786fe00c2031c1f3043d00c619b8031050205cc3848117126e14dc03182db027e0d841c7413f80c60b6c40e88e9126e14dc1fd8925034e0c6447188af10b20bdc180863310d21924228856500da0d84111822503ae296436482bb0ec60a141b4813f028205143cb8261052e04240ad83f1125a1ce439d859712420c243858251084a142403a807109490d8603684510426083c1b18aa1028904fe1b18145027e019c08c809c83e701844fd41a780c60b6c49b85370c7e11442b2806d034e21644c687e50e86056c0a280e915422964107822282b706741b1833d04262ab2031c9370a6e056c382806303ea1012031c15b0e0a157c49b853707f6114403683e70e3217fc1b7834b07660fc40d3884b06c20c64346840503e6191c1de80e900c61892202c06d08a2157c11382230eaa063407c858886c318fc39641a7837a03d40a2415b926e14dc228856500da056c0fa838f0a56084c1b083630b1205120adc5f507f6229c4498897100214dc450893f080a0c6415186d7111e192420383b314ea056c3e387d30b0e16544d787430cd619b43ee85fb094a069c19e440780da1594228836f03ca0e242bd86c907d203e454a8227057a084c180829e82b719241f88a750f8e1f2402b89af12c62844335866d02b6172c25b834d06a20cfc0a582ea880b229c2fa893f1506101a0adc519080a18ac0ad82ea880f18fc2ea898d10ba1c4442543999596101a140c031066e0a0438484b50732045a25ac8a305b624aa1ccc9370a6e19bc382839903ea11440368277064e1c621ccc66f0e0a24dc29b866707f612d41cc83188e0b24b4290c2db11490e6603684510ae60f9c38c868d0bfe0c9c13b81f3077a0d9c1cc8a2484ef15cc036845104ee088a25ac06d0a6e114433789370c7e1c1416d8925125a141c2b987190e3617fc1938869069624642ce87d90fbe26bc4ec866b0a42171c0eb84b504ef089c13b875506c604840a1470580da229c45288a10ae6141c2a8871b0bfe21741a589190b3a28ea337c06d0cde0e3c0fa856f044e09dc15282188cdf1c1418c871705b62494457854f0cdd1c5e2e685f5114e228449f82a3111e1d4c3f7869107361f0a337c30110d20a2c2cb87ab05ee19ba1d9c3b312291c2638482808e0b18fc3a287eb12ea1c1c4c685d50e2d0a06018817390560b6c2ac40318a6e199c1fd870505420a0417087ff02e60854228856500da089434e811b023e1f5401881230f8900c603682250eaa1144018469d946e029c0a1439b8516286a0b9c2a105020b843ff8705066e14dc228806d02e6048c0a181b903820d8c494821113162bda0b9c06d0a6e11441708885064e1c6444381730c921c02140c7050a6e199c1fd8281042a061454784510aca01b447689ef06b2089408d811f0d3a1d543e28031814a0e6c3d9809d073200c41f487608f8b08542a5428185421c1419b853707f61f14036853708a224ac3f4812302362c7419383f907e21c6449682810c9229da3f6c06d08a224ac091811b064e0fe438c870712591fa640f89ef028608441b147c58cce061452183270eee114c2ba806d14be1b242bd8ae7044600fc13b87b28f77039c56947b388a20d8c3d7c13f028a047c4e947978f8a24523bbc4530ad5)) (q (ReplayFast.packedGroup 6 0x1dea2b6c3cd07920f1c2a685710ada23ec47b85930a0e04c23eec90300c6230a074c57508aa03a2250c1f709411f5e17088c28fab138426d80ad0da90abe15786ec89bb0b8c26e47c585320a5404e47c38ae62ae23ddc8f30f2f189c3eb44a18ade264a0c9c7bb123a064c25082a111011e0e23d8a8484ef154428382768d3f01b42f144a18f2e28043c1869e877709c425043b787760edc1c547bd854e03f422682bd054a14fc20947bb86fe280441d411d86de04722dfc0530ce5007600e85be8f670d0c2c14427884e050a3d5c5fb08b11e5e48e82e111951e0e171883a8eef08542af476d87661d9e08f809c8eab084c04e40c581fa10da005c00b018914fe005853e8167002c059470580161c1234ec00b0d3916ae00585aa827f002c09f415b8016056a11fc00b047d1cc600589328e57002c51045e38016178a202c00b0809159600585648d7f002c35f46e580161d521e2c00b07890d1e0058346873b002c1ce45bd801623621cfc00b073d0e560058394814f002c0534435801616f2010c00b00410f5600583d487a7002c1e9409d80160272188c4350851013e00587230dea199c0278395073a0e7c18886e48e4704ac17280290de11c5e17b86608623134c223801d06211c362b983eb155d14c623d80e1056e1c8c4ad8a52816b14c405a46558e5619522afc55f0ca910b62168654892314c424847058e0a1952381c7170ca91a7634e865486ef0ddc32a46078c0e1952359ca9d0ca91a3e3ea86548bdb26a432a45e992b219522f3c9510ca9178e4f886548bc328dc32a41e583ca1952203c4070ca9101620286548a97152c32a437586ea19522edc5311449162652a86548acb1cc432a45618d1e19522aecab30ca9155e3c18654894f129c32a4213842619522a0c5410ca9083e107865486df0dbc32a45478bc619522a2c5ed0ca9150e2f386548687176c32a43278bd2195210ac2150ca90bb62b28654858b158432a42198aba19520f8c531043106162a2865482d3151c32a40dd8a861952048c5311281014e2f0865480a314c4193404d8a620bb200ac94d0ca9004e2ab86548017002c00980dd00a2207c0488053009a15d416284550051004e40480150026002c028881f00c6198c36989d50fed037602880dd1046018c40440dd80a22a8c40f409986da1c0c10440978a9a0d2c28c85650a0e1952028c0510c5e24d2028c80300a2199c0c24051802a004c00586ed1006014431782a115e5014600a800b00261b4c02886b3103d0146404801500a2162440182a101b9014641080970c8a02640488051009a0054005801302d2018c40f86d30c0e2a8c32a881b0686205c2b68225044607c414f434380a2013406d81d70aea088a0b4c80305420d0a04bc8030132025c04882a902d11b9608b86e4871b164c1c68a748817102c20681448cab1954386476388ea2a123b0c67d009d19563b086551109049e0308126886f10dc20847618ec21c36386892a8ec3233c15082db11451d2633f865c8e7b19244e2471181f2069c1c1423b88ca08ea386c8cf0cc6280441f46cb85d61db432946c585c2018a336c35d09322b8232ac2e1119d078e2ba81e286ab1154036818c805700ac1aa4629892e0d5c570459994fa146a2afc06d0aca088a263c0a111a50efe036843702462b0c155862902810d9e21487f9098e013a01dc03b077e0d9a27dc649061110b62af8958823b047421644ad88ea2a6a22cc64905d6057c0a4814b0e19103e2aa83fd85160cf427d873c8757160446943a385aa20a41d0c8db108506060c0885e86230e8c00d801100320d1c207425d8c8a0c220c0c5ad095902d605a809507d60c42050c0a112d223420a9c2f5109d0286468868307f901e6320858d0ca1000e0d2847b01b2230c45f825d0f1213844c1848110e60e843ba8089142e1f7c33781651412116432c8655030202841d5864114d2009436286cb0ece054c00180790b320f82240c12b09010e8638883a111a619ae16e8467854222421d0ca43119109764b1897504b90e5e1f58622863f0c7c17581810cd909ae01b887281d303a431e41d3863a0ba4135866a81d3272c345804e815f03a4439803d03a6079c05741d381d221cc01e81d303d602be37680eb105e0b8c05741d381d200f40e94119872e0e842e040f1872e0e842e240e981e22a3200bc00d002e04640fe80e9027910761f88591083a044423340ef820203bc37643fd964a0ff23a2c47515f91cde106838e8e5f018c42f472d919a235442f88ad0b3a255a094c12902811cae10989e08e37159c58647198382013a38bc2150a8d10f6145839b087a180a02ec05d03de010a388c0d9130d1c3e1c583d10705072e0e582e88e131b6423b470787d61c3a059c0a701660892382c09d0b7a17b433a4701869615341c246d985be1ade1508888869f11b41a746b5831e0cca331c2df05ca198c15084768d6715d454b46a187e6100a337c47102c1198e1bf888887df171c1f7447785ca0b641bf88a6825b11dc1a6812c88b3190c22c45ff85ca018a2fdc22f02bd00c601880630bdf0b6c170889b054221f21acc57306b11626009800b0de9117608b890686b301b438d406388ba018c2c4845d06b116fe473840f06ae249a130c54f04c111761bf80628487090c4b384730ebd0d8e0a482ea86b316fc031427783ba) (ReplayFast.packedGroup 6 0x15bc39082ad09421b7a343c255017a01922fbc2e11191172e2e585d9854221fa2e5c5cb1191174655f85e28b971b1448b457980c20aac36f4535852a2aaa0f4c20d03d2088a26bc0610f7d11ce108809c88b328bc2cb87b488471f2453a43f78d0e0df2003c007088d0f6e3188627134d0ea603684510285001e31880070ead0e9e2308370874b162c486436d838206e404e4353848a0c1a010c6730cee10d401082830d690ca60e083e903250c8e1f4850486430a24143856c862f110c1f38504859f111c245898e83671144167414981fa090a055c2d700570e940a48323062e12c40d9832107e20b7416185910ef224843c387c70c6223544b1863f08de17c405584db0de600aa190c1b3074e052418d832105ba1b72190c32105462132190c2a31166112c3d0868883670b740a482c3074a0c84191831711aa12c431f847503661e1c3c4878b124226bc4ba89ab08460ca432886310af217dc29a836d0d8e0d4a0d9c4750c7e12c405584d707b624844d787e715d6107c21183290bb20fdc1b08765036614d41f0863107521d321edc7d90d59054e0a988ac874f052418b8872874b052418b831b05ba20bc1ed833b06830b5c43940ab8156136a0d9c5cb0ba21c7c1d384d708e606ca19dc2f71159052616b814905b621ca0a4c2db05ba0cec0a4402b8806100426b8513074a00aa19dc3f10962201c45f882f11de060c46a880b06020bdc238885f115a1924402833b138e1fcc3b581a900fe100c06f813082930b6c16b814910e5090e036844b0289052615382db05ba12c420c88810fe61fac3f8807f12ea1a6c3c6834115d60524463882f01fa0cdc15286f7106608fa0a4c82f11de202c180887910be0a9432485fb05d60ba4376814d0292052c119801f08b2090c43a4881900a21e615188ac90ef08cc116877a90eb271c055c0ab09ad07ce11c81f290af0d343e0485387ce06f42288504908f150430f481f91ae207c3318846907f167432c483b8386025409f45f987ae17e452e48358ae60f9c1c5481f9402207c498455d842625c2204c59f0b1e20c21f9c219042a15721e1c9631422100420483f307ea037c1e1883183b21f02411c963142223aa40fc2a1103d20860fa800f00c2049c1508223052e07c240fc8ab05b6235a347c48b0cb91016202811b0d1d206e3728620902f047c09e48138c6a1f320dfc1bf01391e8e24387a2901f12f42df43cb8aea0f2c31e4809829605343e0480383da085410c897e8c6b18d446382db16211ffe1bf890c8ff31fb40314635921a18d42ba890c8fef001c33447ed85ca00c23f4c5730c391f761f383888fb70fb40c943cd8ae60f323ebc6e50c451ec623f848f009d1b1e36387b08d5f0b94448431189520c42022c6af008910de21b898f02511eae1a58a9e826304c43d54459826211623bfc1310efd090e09882428f8304c44af434582620d12234c13108d106ce09881b289df04c4277471582621c5203bc13100ed1aae09886aa8f1f04c43ed477b8262270219fc131067d1d8609887c08ebf04c43c7402582620092368c13114d117b609886d08bb304c42ec45d782621d7a2b6c1310bad05fe098896c822b08542f64047808e05fc08a404f8e4a006400d8011009d11061f48382878f18441e343c9927a03d433180ff01da0a9437a43c7898a19e2098c3c7026223f21e3c3c7120215b41e389010792110441a46cb82061052222c4450c6d0c461b783108d3313fc05d84fc803b00742d2865c8d1b0f9c27e43c7878e04c42ba88fc878f04c447e8a970fb904c646183c702621a3443c46978a0e154428c43cd87ce18921e3c3cd078e21e2349c20f02d10ed61c48387076a00421e6c3cd11861a3615082db112d0f3646188fd058a282c1e6468b89161982343c54f14551a1632286ca83a719240e9431f8c920c7a2b6c56d05890076221801c823b10fc08e431588960c52269c4d30d25071626981c48947134c251449f89a6127a340c4d30d2d140e2698698879f134c1e7437189a60dc20c9c50303251406280819289ff13fc0c944fd89fa064a282c505032507060e08192836f06dc0c941b98372064a25dc4bb032511fe23f819289f313e40c9447d88fa064a275c4eb032510ce2198192887710ec0c944398872064a228c451032513de27b819289e313c40c943ed87da064a276c4ed03250fa61f4819287cf0f9c0c944e989d2064a272c4e50325130e2618192898b13140c944bf897e064a25ec4bd03251306260819289cf139c0c944898912064a247c48f03250f8e1f181928c731a1c0c9448d891a064a0dec1bd032506fe0df81928927124c0c944e389c6064a279c4f30325111e22381928917122c0c9445388a6064a2b8c68d032515ae3408192888b11140c9444f8d0a064a221c443032511361a18852847319fc346823882d30dbc0b443cd8cc620d21e3c3c70fae23f21e5c44f03250f1e09882c5078e240454b86350d1608e21e3c3c7106a0f2633188c2878f04c4162844082630f341e483c70fae23f422688f70a0e15ac4618063120615c448083cb0c721a0c09846398ada18f22b8c7d711fa03a42b5c7d7005223f2226c7d711fa00a43eb88fd1186018c48189d5139215ac3b083cb120111061e58638826323ec2c9854f02610f2e1e583c9078e1134220845311e223d40c9846f07e2))))) (q (q (q (ReplayFast.packedGroup 6 0x47c04e87370a6a07bc37880bd0da502e617080068123085405b8419086a0b4432a8766807711441cc811b01261cdc14c8007007608540b78225073e0e541ce82c505c2143a01dc3990236024c39b803b15e6021614c8084807702dc20c805107d215d41c44007800e024401d80bf01720e6205fc00708a102e603380930e6e1f140e0811b0dce021603e83e9017d00ee00380910382019c04980b9010a02dc20c81f7110e1a7c37283ed00a202fc01d870c83ef216c05b8419000e02e4441809103ee08a41e588890aaa165c20c8a750f921f3c50886910a320e6c28385c701d708542a54091845202e40958085006222344418007086a0ab415586750cee02f437385c7098a2224030809d0e0a08442f2827b0122087c44381d703de03ac42d4229817204ac0428031111a220c003844f0c7215ac4448887111615542c986310f9225d4154895710e107de033834b08a20fa438740eb8b2e2c0c3db839a810b021407d80eb06a9049e36686d0810b01b400384470282046c1aa8007088e06340a281c1013a08440a0811b0172220c05b8419001e02140eb853f03de105c42d82a908ca122c244847d09f221c4445801112e619142ce88890cae1f7c4ec84d1064e152a042c007088e06340a281c1013a06f429a88e7091202141af8042817308ac2b780b706ca0184202841900a207dc111821101721a1c04e40b986ca01840fb8223042202e42fa8405000e024c0dc813d01f600fc43e852f022e124444684c504a902e61b281f700c200342888007110e275c05c8127023e06e4114813d088e00fc1d6852f0c720cc41e3439180da11443ee41278dca02e615581270dcd001e05c800702360aac19b86e686ab0aac3734255886a19ea05cca0104aa02e4095800710fa02dc444822b00622234441810902360aac3738355110e29d42aa87c70f9e24844b786910b2212a433d85c70736216c0b781ff15da08521aac0b9012a001c05b811f08321a7c02883198e1a010409f42558596001a05cc12b000e22241158031111a047c08d809d086a084415580b90dcd08ae08f811b016e1064036856f080a1c8402886e703ee1a1c2398222817302dc030887d07e2001c0848419025600c4441888d055221c432a85510a0e18c43e387cf12420c2434885910c8a12a444586770cf619fc2e3827b110e0e6c10f81ef10b5001e00382ab05a2084405c884900160c641e940b9816e001c2f0841900a20b440ff82ab072221f41f8835500ce103c1e983bf01720ab4373822b10fa11c402888890766095444185510a0e18c429d87d10b8e1e3433d8455895226c21aac355081f033c1c8887d08e202dc00385e10832014415582ad0dce018411584a11112220c540855114710d5600389290722178416881ff05560f4c0c883ad055a19ec37385c706aa128444488830aa2141c4d2853a87a70aac09e8061163d0e461558391163d0efe033871902790e4603083908773259c06f817e8457115452f89f50aea08ac0a043b38f3e25bc4b187c7080228bc1a5870d110d0e4607d89ce800f0b24003836585562c7a003c4b5000e10d41b2845511110d9600784df035605bc42d830d0a3a1284443840f1105001e25a8061061a02dc1b283ad111a222407d813d014e063c38c8225013a1534192800710e102de05b843f07210eb643e811711190e461c880b702460b2425a8af68733019c0e08142872302dc091839108762bdc2158229098607044944391816e290c09185e105a208440ff82ad05420e4415583b90a0e0e642a886310f8e1f444b7878d0a7a0da41d684a9077e26c41e986e7076621221e9c0b714860e641708390877f02dc521839907220a841df87cc873302dc15486330542048c2f083bf07720e4409580310a0e0b4410881ff055a0aac44486f111d220744868931003e01841d9885901c206ac238843f13da10ac114873102820da426583d3013e041c0ad8227125a15340d6853d0f4e1e7c4ca8a1712c6284415b83990b0d0ee605b83b9087e2bdc2508a4312490ee605b82a1072210fc57b84a116250e4605b82ab055a1bb42bc803f007a01840918391087e172c46682550ade2a2c05380b9071624a430c83b9079e06e22e5c061072206742bc803f03ca10fc07d88c701e6213c01e81230a0e172c16881ff0422290c4f6842b11a60da425481910aa214f404e87a503821e3423884da8b97018425a80a7031e07fc108822715ce02742a688d301760e0c31883691645161e0ed86c28af30aac596812300c210fc0a044df90920c6441c40b7855602da253c51914221f2451740b7816e137c15685790a7e088c4648575094d137e05b88c9055a15e41a3803f05420b3443f814105c227321bdc37b011912be2a785070b2619142c344a7894e245209dc0f90275129e1508ae8816f02dc2ec4469838206ca09dc07d00b902de2fb80b707a2297c48a40bd88a6113c31b40b78b96232434d80b705420ab4155887f0dbe02f40288a5f161d02f610a84a70abe17a40f7829e816f1a6c48986891222232405e82150abe0ab405b813b14e22c7205ec09f00da237440880510a0e153c52f8387070a2454225845107ae02f405b8a2f120a089c0ff87c70f921f440eb896f14221e3429d853d0b9e0dac3a887590ec217b423484af09bd1a6e2e588c905422a8c58e468980da) (q (ReplayFast.packedGroup 6 0x3260a180c902890dee1f384b8800b0014429884e86b70d6c0d3437988fa1c921bac5ed0ed10c06180807c86e7154c258864906e50d961af882f005216a21afc82900521374421435d859620ba1aac84306aa20aa1abc5710cb90d5616d882e864f08642c443078b4a16cc02742d589ba11aa166c57110310b2e03184dd09050b262d8807c84930f9c12442c583c6222417288290533078c44482db051f001c437428d8fee18c213dc47f091e143a13cc01b002200641a442718cc620f2137c1d103e106be28681ae84db281448c425583c624e4439424986da064a0afc31b02bd02ee501807c80b70e242bd83870176016a11fc2790ce9028644888c90142235c05588d2816b159c2b8845107ce1974312861b08fe123c13d872506da17742268193016a02741c884c300a102d62b38093016a0e4c213871a8457141c1a684ee840f163c2cf8024837f09c426a41b784da081a0cdc64905d617ec404410d836e06fa077c65b01de0434439819b082a0a94153835f047d07ee16e882e833703bc08682b910e506263e9814f932a0ada086c2b3117a0c1a077c8c7031204340774133837a06ca086c30310e6291c18188730932137457083150d7d03be46389bf0312231c0fd88730472043446888c7033626740c4807d0b8215fc16b88cd133a16144488133055603ba099c5550c6212643e48a1102660df41a58ae1082e053c10a837484530a3435841338aaa04ca0a7c6af10550436336835d029e0b8c08681eb0b7507ee4638499054a1b2c1af8b0083370624463862906ae20bc0cd81f785c621ca0cdc4990d950626463818911a6112452088728313066c01480410311066e07488d283130acc16a83a082df084c10f414f8932105209dc041114d04ce0ee8522826312ac20e410586be0414209411b8bea27ac3f440bf8aa61d2a042c5c71129004e295852d0026170a03ec07d010a02fc42e40ad8c0602b4300410f87ce188a05fc2db10bd01a61f88451012a01a405f8855028902b60568714810b217c03e82e10109038e0ff8249042902ce29c853d04de081a058c2ed0d250216150885a80fb021403e408d83320e9a03ec82710d215d4434808d152e01f2046c85f10d602cc058850710d20234031886d0d521a0c4de886710c6164c2a7846f0cb21f7c3f089d90d221cd458140b390ca27d443440b18c0e21a2048c3f10962155a046c86908a618f4227807c810b0dfc434407d8e5e21b2032c07300e204c2023c16502c201cc03a88088083002c42186d911a500f60208a86803f210c44482df11a5002e00f892d0016085410c80468017002c43488d3003e24b405b841900a200f4492806500da15cc02382110542001c0ee80330126149c3b6885900ee01ee45880e111f100ce2b986e5027e02740198a0c80cb24b405b841900bb0144021404791a6018c498897b086a149c16880b1023e1b92021c573072100f6250852680670fac019401f8552010c0eb800b10d2234c1458063126202dc31982a1055a149c0038a23124a165c01e809106fa1e6c351824b04a208b411780470a0e0df44ec81af0f721e643c687910a9e165c00f828b103a23a4147860907b20cdc36a86ab121a26c43c28308807b0ab451189250a4e00f403088d30542001c0eb80b7083201f402e82c9059604f4032807a80bb149c03088d30542001c05b841900ba1784032813c80bb234c15080070a4e007c08482cd00ba01de19b890c80bb234c04f8597051602dc20c881d11d20fc402e854b05da171c381836914521e043bc877d0d46258c348824b04a222c4302822d04660f642d080770daa068c0a78313031101f6293803d08d101ee17680b280cb06ec42c8051035a038401d890c8087010c293405d8b2e07741be879b0d4609443cc89790f22141c04f88e9035a0c2407180e10c9a1d7c1a683b10801010e00588690eee010c023405b807e0512023c00d016e1064028806108a20fe446982a1066e001c48681ad019e03840d981bd10b1010e05b8777003e21a4469828b11d20a8415484a1066e001c3198925121a0df43ae81dd035a165c283854f07e21e443cd89d90b92038418486a30f7219343ca82508077112c1af8a9900b5002e155803b055a1bc403081ef0a6a0db42ea892d0016112c2c5835f031a010c03e809c8017243402e80b705561bc40f787770076018429a800b10b2067446980631262019404f86bd03fe1adc2a783f10a0e018c498881d11d222c407080470ed604cc319896f09520fbc5764065816e10d404e82a1023e064400382d104aa22c40ff85c700f5017605b841905561bc40f7877700a2018449283f90ade1a1c03284cd08a207ec1e7404787e222c4070876b011204cc4b783090f1612cc255853b0c960a4c2e7877a80770aac15686f100c207bc29a803b10b227e4040876d028a0dec02e403b80c207bc29a801f11a6018c49880b702560afc4748085086a027415082a9023e2afc2508007007618cc4ed8925116203840d583f10ed61dd44908995142e0adc33781db028e052c02387a90335021605b806111a60a6403e808d12ba02141eb8379035604ec02e8007074a26dc45840bf813a274c0e0844102860da454440b98966043a01dc007007607040dc82e1013a14d40f7873700c602fc4948435055a1b4a01dc03b0172018c1d480bf8236) (ReplayFast.packedGroup 6 0x8429081e30ae200742b783430f660ed42fa861d04ea094c17782f706ee0902038c01d004214842b88819021a1ec200ec0210a4215c400e88190b5e122c3d8807100fe0eb42b48529011e0dec0f5821d073e0a5c16f836508a20db4064407f8b5e008429081e3076a21cc05a84dc80e3209400ec57100e2122c00e4071869215c41f380210a4217d43fc88150722008429085710c6a1fe440388bf059a141c0f183b50aa213342bb865d0cbe119419d880b086a1174464843901b215c432e846507ce008429083cd0ae61b9430d817b0b8e130c0de819306d2067429c87a70f3e01fc50b896302ca1a8403a807100e6066c18e877a88bb0364324850707e22a04184876a886b0d9402e857108a20f3414b86e509860922204c807117e141c2a88a270a32077c2044349804214840f183b50ae217d421a85a50d1e0d2421a85a50ae2135a226c57109ae008429081e3076a15c42fa82ef0add10d61f380210a4215c402785b3072315cc2ed434985de1f3446342ef8a420b343fc82ef10e50cfe1b6843b0e550bbe00284dc859b1174466410d8ae2043211fc34d06a20cfa086c3e704321132010c021021a123c3a4410d80421d242b382cd021a1c942208019003600441a3834905de131427285710042156c2f2823f0c410bbe2b88567059a1c94220810d0ce6179412442cd804211fc3a44021821a159c2b885b305de0b342488725097a0082177c10d0ae2078c1778acc859b16cc08685670ae20b8416d82c5059a0bbe25e847f004313fc34c8020859b0044140410d8ace17d408684bd059a16cc40a845108810b3608684e30e9104362b8810d09e219cc3078748821b15c433b85710ace193c0f185f5086a025428784910a02029c08682cd118e12d41c882ef09390ef616e8468859b0fec2b885bf059a10e404a80510779143e331845106c90bbe34582ef14c912764b0856f0d160a841a94435886a159c0f18579093a11fc247850f05b61dba24ec5710939161e16d88a08af315c42b38491093b0084280449188fe123c39242cd8ace15c4166849d0921159e2b885dd0ace19ca2bac2dd11a515be4868813118d159e2d285dd0e9216942b884c509ca206a00fc2b30052137400f456183c622222abc8730f9623522a9c2d70e25095612a886e8a5f078c29788a708031004448452f8a5e14d649c88d28a630d04448452f92720d02200c2e110dd0ed603188d28207040c26a435b8696167434b41bd87020e241ad8ade820f02244d584010e0218c2050c5710d162adc347407b901e1482002c52107f61fe4468800507f61fe40ee815907f60acc16b88910742106403d806d08a2010c02887770aca0ab408340058a420fec3fc81bd000a0ed44688507043218ac313852106ce232405084b10a5e08541b481850b8e1d3a1dac52105ae14c21b3c43f00da15cc2b0836f0a1a0d9c1da453187f61fe444884d511a20e842b9806d083214c402882150aba25ec3b686708a6314c42a886b28a630fc41fd87f90c621f1c27d8ab4800b13541fd87f911a2001424988528a5f141c359400587f61fe446a82d709960e840c18004899716740ee8530837b077429083fb0ff20ecc11c81bd09aa132c46a41bd8a420fec3fc81e311a60ecc11c852107f61fe40f184d311aa06f413b82d71122114403685d08a5b198423f81810cbd149e0de84d48a0b14142e98192882f119423a841701ef03dc26a4523887e1432034c45100da2afc034452183c624c440f899f1119123624684d48a3f0db43d743978ae60e5a288c51b0a32077c0ec86c08a1b0bb403680b1023a16f227ac0f9149d04c609887c089df192c37e44df8c4e193442b851e895712ac40644d785360f32034c7c912c61f1c49080690139135642781e310b20b8442482db0542212a266c3cb0602197a265c59d0a6112e605b889c896b0f2c347426f84de08921dec0930e0e1c3418c83bc8883006c220440d881a00fc4d1423b869601b42288383106a297c46984e5096a033c11d8429119108ee1d9854f047512d61a5845100da06cc27b8382893b16e4247865c892311fc39244838aa2155420e83b287eb0fd406a840288e7078c37882a10dde0b6c376446b85420a0407c882a88d32244229c66310551126500883684570d441154441803200441e4c7230de909c613888cc848b0f24427407d89ae01f208cc245023100ce122803281df09140774013848a004a218c53500f9109e2ea807c84cf099c03e41f383e601f220ec80300f907e60fc807c881f1f1403e44058bce01f200bc245002d03c612280f087f31cdc03e43ef848a1cb21f6c6eb00f90d661ac807c846f08dc03e438f871e01f211ec23d00f900e601c807c84a7094c03e4295852a01f21f4c5ad00f90f6612285c48103020403e4305860a01f214fc245053d0906122824083fb09140fe425f84be01f2185c24506150f4e2d3807c879f16dc03e43cb8b6a01f217dc2fb00f90bce179807c83df07bc03e41e783ce01f214dc29b00f907b60f6807c85f30be403e42ff85fe01f21e3c63f09390ece46883b3125a14841d9892d05c20a8444343bf91a20b8444343b386fe2804420427d886209f212bc25700f90ec608e836f00da0bb405884f50b790e961a38412874302dc44843958b9a154c1464393946606021c8c8d5102a1a3a1c3c30f0dd1))) (q (ReplayFast.packedGroup 6 0xb4616883c7062d0b461e380da843701741e084e708c2139427183ad07e615fc1de86230dca06640cb84c305a2014410d8388877b078c020800500ba0ec42a6858508ca2a121d8c69511a90e7e10c8215044109c60eb805d03c601041e0800504e211f41d685a307e60f4c1cf83b105970b9416543b191aa1b8c46643ad88821c921cfc0db0afe0c1c18b826909ca0d0a138c1d700ba078c02083c10b0a00141ce81ed03ea0f6413887f507e50e5e2bf831680bb02dc20c83970dca0174216439d82ce155a1ccc39912510e5e0dc811f075109e61f382190715037613c80dc8723151c2a0851d01390e3e0b38062870f15541cd40fb81f62cba106c20d089601b41c7821f023e2afc05382d086ff23340f188d306f61f244ba8a110b260a8408e882f01fa196423288f30f5610521bdc1e312750abe21f805081970f1406582ae81ef111c07b848d08210d5e08e882e864b0c941ab4375859a0c5a1b1c1e706c307bc376435b87e20d84210435780e21c92079c91f0579039e07980e70dd90d4e13a809c869303d417f84ce86871b94558415982b20d4a185c159061507160ac81c48663056424f432f82b2128a0b8c17109a905de0bb84d485ff0bfc26a4305860a1352196c49309a906d60da84d482d705ac26a408181021352079c0f309a9040608084d481ff03fc26a41bb83761352195c49909a90bf617e84d486070c0c26a40e781ce1352076c0ed09a903d607a84d48653125c26a43258936135218fc6670d010c7633384d2809b199c02643198cf6148218bc6730a410c4e33b8520860f19d429042f98cf2148217ac4c50a410bce227852085df150c29042e789921482166c5eb0a410b061958520853b0cb42904275865e1482134c3310a41099e2a2852084a7179429042498bba1482029c0530a41090633f8520847719f429040ef8bfa17e2049c0930631017e1fd80ee8007198c001404588a2092201dc05f0075009e0138044846f15a4410421782ce085a0fdc29d072d0736228832882a308642ae413f853a1c1a09bc269039904ce0f18acc823b11dc11b400983c60022058c137118d00ae44888c7016200ac0fd40b189aa04cc17f402b8c7e0acc23d86ad0fb21f7c4d789d900da00ac464843f02a21be43a288d10a9a15442ae80b1023a2b74546818d027d054621f815111a208ec17680b103ca143456e8a9504260cfa11dc63f058229b20a8c43f00da010c1ac883506b60dba015c06d0c7e00ac1f8845112fa23cc1a5883511a104ce16e882f056613540a980f502a200ac099415192321f644d7873d00ae199c1c3863f05d6116c254831f05ba20bc39388c902a210fc1d78aef151a07fc136855e8387070c46a4237912208761bf8574842f21cc16b83a083d70bb453941cb8a0e119411d89ac838700141d941bd86260d8a0cdc1e3103905b62e3816d0a41062e25e8520824b0494261842a82f7078c4744179892a099a0b0c56b0a4101ce0b0816500e620220b3c2e1058904de09b85ef1219055e17c84d482ab0bd426a407d8536086403e4137826e112205ec0bd0a4104de17287fe81b718e429040779322194a030c4c10a41016e0f18924805b112c1d8400b922a02c41b782ed154201b44e681e5031a016c2868755152900261ac8137125e01dc17986330016229c469830f05fe1354030892d056623a440e8009124a12844fd40098c8a164c25780db0dc21a1401687d90296015c0e58008826f0c0403bc1f913f5018646981ed054a08dc15382a309aa1bc431980770016229c18782a5154228243f2874300c20bb403e8285081e0cf40c681ab08a1048e0bc84d4821b18cc32289db07e217ca06cc37507c101d6128824b00ea21da038c48709a900c624284d48043078c1598534803b078c2fa83b50e6500160388005058a008429081e3076a0b84002c00503c6008429083b500e214c2002c1e3004214841da80310fda00141e58122800b0084290857103c6007423f881900620b341da807110e6231c2fa800501430b8c1ae40318062078c0108521076a01c4223835d03ee00842908031088e17fc1ae403183c6008429083b500e200c417281f6806301c4010852103c60ed42b8801d08fe20642fa836501420fb417380308143007408684bf06ca036403880210a42078c1da857108fe20642fa83e70a0a0db409183cb0062263c050841111ce0c9409b8217073900c60188520824701c42b8801d08fe2064347844c821b15c400e847f0d19036600e84bb01b20d94091843b08550366038802103c6043406c801d08fe12ec231857109fe059c33040d98a4203641da410d8256007423f84bb08c601c4010852103c60ed42b8865d0cc20f2c1a9815501b213fc34c81c281b310cc17183ad10e502d609583bc80e302d40f180210a421fe4038866b076902d6038812b0ae2007423f86610f460f9c18b844309fa104425f82bb1075023e17288cc80e30d9400e857108fe1e8c38b8071097610ec1d7846309fe062c0ab40718ae201c4021805104320f9c021806d0c461504112407f845e08cc3e040718ae2007423f80710cba186428084bf0dc900c6166803110e6001446340718ae2007423f80710dca064427e86190cb901c600e847f09d61b940c58462803b008429083070ae21a3c0108521003a1ec41ab401d8ae2007432f821900e2) (q (ReplayFast.packedGroup 6 0x10941b48389012e0e0a13fc06d08a2296c1d440bd817a01ea133c62f011d01e602d8079007907060e087da80270f9c00983cc83eb00241d540798cc601e41b2417382e604b40c540e38b8e038a0b9c66302e5072e16d818b8cc6156203cc0b100f2034c096c2a102cd01a61b68069016d034e0f1804080f301e408780d302ce0a741ac83b281a70d240b34079801215840f1807a807b00f4417825900f2031e171811880f300f41ab4067825a25d450889630b3a034c411859900f219441a881d90c861f0201ec067088e00f407d851f04ea01b4208814509d213e4189403d80ce111c01e8259112201b4063841903160b5c43980fd029213e421b418b81ee01b4223818b10e603f4026814911de10dc185836d003206b627482c1059a0be20c5c89102b70b5c12c414f8aaa0eca063c0c70422019a063c25902f221ca033c067018e04661508872818f02c403380b707e2016c0ad88d5000a0ecc01e816103ba031c0708119029e06b4164414f816e114425482f5083e04241d4839904ea0db208cc14f0f01031e14a806788a2096402d815b11aa00141d98555007a165c0b080b1117e201c44882d710e60bc447782f70676060446483f100ce01440e5865d0232031c0a084fd07c60e5c39240c78a0e0fc42aa85970f021de44cc8963142217c40d784790a321344326835103b21f0440480d50222031a033c45102b623540b08067062e099c177836d092213fa033c25902b623540b0889105ae21cc47782f703020bd447780cd0316099c1b6809d00ce0ae409e418b860e152c13f833282b702c401e805b04b2193c0ad80db0766062c4488a750f9225d415483ee831709642aa859d05ae21cc3c182f082b7016c01e80b104b2062c228806d052a132c4398335053a2a3446881f502b50a5629381b304f30aac073418b8c9e02c401e825900b6224416b887305e2062c14e88d104af0f9c021805103ea0e441a1418b85e201840e6801b061623ba00dc0610036095c189417780da1144176852306de162411384f502ee0f520a0c3f100da11442548a45083e0da408483a9028213b4388418180c2006c18982830d6a0ccc02ec195075100f612c803d11aa058413c887301ba137402e80b10d1e03ec223839280bb00f446a816104f221cc12c80dd09ba017418981cd04d20d4a02ec03d11aa058413c887304b213740bc805d01c2062c0c0865d095201b4228846509d213944da81b306d210341c1405d82c20c14296403d83c6017401e83a50423111c07e82a7054201b42088129028a0064030833f09f20dd201ec25910e61374439805d04b2111c06e80fb0a3e0a54108803d165d01760f1805b01620d5402e839f074b0a84047439f873e23444f5805b01620d5402e81ed0f850e7e02d80b106aa11ec1c68258853b155414e439d88f62a1412c405d88f60964439817901c22a044b187c914ea23444f580db07ce15cc12c84d70c460f4c1e782530e4a062c171805c86ab0d541bcc1ed05fe26ca1aac0b1068f0bec439432380a6101217dc03904b10bc629380f503650b4617987328033122400c427b88a2099c177836d013a09ec19142c9862e0c4c0e6826704d2027214ec47b0b262a1213cc3010a5909c6028838283eb026c0fa40ff81fe0f2212cc1e311a5095e1418237853a0272009c01309f907d617a8044807b00f4209405b919a07d40b3805a8437080c0e741f583ea2332092c12502b507d60f189250542161a0cbc241099905e610b84dc82ef10ec17a842e822f1f04404864d05d504064b083128023020408081ef0536097c12b86ff07a60bc4008803102ed045602983068227018c0898166809f0bec02741138ff2018c16d82e506ba02ee19b8280809f05e405d89fd07d2013a026c44301fa01b41678128806b0a84087401d80da05240a8836c8037018418b401988fa111c07e8011003600641d240138026184400283c10afe007408a81e3009a1f0c047401d802615fc02683c1000a078c00e4013809a0f0400281e3006a004c00ec01d0755004e01a83c1000a044c08a80130c2e1f0a009c005078200d408a81130f8600141e08035022a044c009829b052e18541ec8237054e14ac1a3801b08c2011208ac1f507b207b2089c04d03c6023a01ac5a3009a00d2087c25911a903760b38a46815f059c298403583c615cc047803508a201b40d9840d1069023e08e835480f700844534035837213e427b87d680270134009803501b613cc27c811d06ba01b40d9840d04f100d6026803507ce086431182970dca04741ae836d00f6064c0cb83a880f70474228835c806b086418b830709ca06643eb401d873a059c1bc4013843201341e0800503c6168c03d801303ea14941da839d0226059c22380af0825004e1e082190b460b24002808f044e088410780dd003a004c01a8347003211f4153839c81bb0864087407b81b601ec06e408f8b4601341e082970dca185c04782f5062d023e08e81e3076a023c3b782db0e49023e230847d0162045c02ec045105d01361e0800504e201341f9839f0536184408a83d8809b078c002805d00820f0402685a3075a11f4150839c809b078c020821b000a01741d8827107821614232808f0aa20ef41ec829b05a2182c306822104220134189826902b50ef60f180410aa200141d885850afe0b42047c08f1079) (ReplayFast.packedGroup 6 0xee008801f0206002412c802102aa18cc1878a01125e19144bb819d048500863de88ae803f0964331855900b602c4008825900120a2c2cb801301ea007c0aa8633061e2804497881d12ae11bc32287d90fbe028c3938057033a06c40d1806d05d2051409e822d045e2734084856d021a0b1c35c85070411007e0048259002203d402d80b10516165c00982bd03ae0a8c319830f140224bc23786450d0a028c50a8147033a01bc0b840118ac2008409d8a01003d002601d8011001202f4026805d0542114a02ec16701790136095816703da0c0423582bc801300ec16c803b05b600242b082d300770044009805b04b200ec1d9819710e613741d9819710e60f2c3fd89eb015222441d0841900ba01c402680b080e30964191855111621dac4b7806d0ae6046c071822480bb0f2c1828665064a01c402e40a98766065c0ad88728077096401d821d018e224201dc0a90162004441780b3083202fc02880c5112203ec225806d031a2b1406b809d07f200ec37640c584b2036c1a040bf84b220bc06d887305ae03bc44840b3905e004406d821704b102a60548481018a21ca056c0b302160daa054c01304b2016c2aa88bf100e004441786310f8e1f4c3e487d1135624844b7899512c628443c680db10e6056c44883a107e222c403680ef0a0e0aa445684ef0be2193413c80d701fe02a40ed80bf09a2289c15b859507fe02e405640ff86a2078451e40d7886207bc59740bf837e173c100823504ca09ca05cc17d09661642056c77b0e3e027c270809d033a205a054c3f10aaa18c43e485070be219343e384ef0f9e1a443e8878d1422258c3e9899512de248406b81d7056a10c41a789f70f1e1f0428b86cf017202fc1328291015a027c05485c7013a12a4134831881af0adc06b84de81f306ec0da809c81df0ab41b1877681b70c044774045869a208a008c0110cc6011406d821f0021011600880ef008a0ecc0f1816706b20e92077c0110026016c06d862f01de0e940b340f788de2a12077c2e1058a034c1a440ed940204ea06dc0450021032e2b082d3017b078c09d40118026016c00880bd018b0a8408e40bd84b207dc00840b784be020450c4011905e02dc0588011054e0a9419b86ec802320bc46a825910e602f41d989eb002211d406e80c504b22bf43228ab4802302f44f583b310e620bc05b80b111aa096400888ad0c8a037406280b1105e096457e844b00da15cc3e18ac5082e00c60e8853e80230ecc008832900621c9411e83d30492160a008c1570022032a05ec0bd11a9034e23a838c817b164c12c855510e603741bd87c912ea255c55a40b791aa02dc1d98359017903162a8806d002902f61a388d4816f0964237838c812f28d418b408d80a60454046831680f703b407f407984760904496405d84920c1c18b826906e1013632e87fd04920c1c18b8269074d00f60a7805a8013078c004884280330b941b24013807a00641728019007a004c02685631055013600c82db0079004e00c803d02ce084400940198026017401e81cb057e004c00c848b00f203140264079807a018616985608033004c00c805d80ba04ea00cc01900260afc047805d85e6111200cc013088e078c02081f500f6158407e88af0822104c07b806d0032102c185836d09f206b2009c03d0cc6004c0b0836500ba0b840308419016e025a030c013000a0ecc02d805d0aaa018401e82e10516165c058866306ca058416d84b914ea1f1c3e987cf12421d0c348860907360f5c2e3828f028211440c9885105f10176009803d0cc60d940f181610082229c02e82d30ac2142417b818080bb004c01e866306ca078c02088a702c20b4c2b0850905ee18cc187845100da00340d3807900ba02f401e866300260d940b081cd00c200141d9805b06da027414f81b307520aec084819515820be40ff85c7058e25ac57640bd82c20c5c141831280f301b422881e300820bd413f84ed04e201e2006c00d01f204a203cc36d00da078c17680790426029c112405d83c6058403c831704f606e402e407982c20c4c18382f504f5018601e8061025a01e204bc2db0a6e060203cc03d00260184331836505c201e4437830103f20a0203cc03d05b60186331804586ca078c00480d30b01004e01e801302e5006e1508266802701e40588097083202dc00d810f012e10ec03080bd0766036c0098297008902f601e809702ce10ec03083af083202dc03682f105b6191c05e8176803702c403c80970876018420c80b703c600f4497807b0ac2002c03682f1017a0ecc16881c10036060205ec47b00b6141c2ce828b0a9e2a6c51f87d90fca1f7c3f0896f0e8627643488519087a0d342e380ef06320da4186853d067a1c740cf83de812f00f404b80bd043f04b408740bd812e00f402d80bd043e001e1508006843f00f41708096817b02f41d980db04ad02f61708255053a0bc204bc0d3012e078c4974097812e0ecc1688256814b093441f4097807a016c2ce828b017a15840f18915114e0fc4178847b107e1f643f287df124225bc3a189d900da025c10f819d06da0cf418682950a9a029418c429580b620fc3f08691087a171c18c421f80da11440f185f50b3a06cc064827f154214cc52c809b053e087c11381ff041e15341e8850715da03bc51f409780da114425482f504fe0674276833d0586)))) (q (q (ReplayFast.packedGroup 6 0x2c12c800900b621cc0ee800f11aa167416b804d112202c407d844b0fea1592007c3b3003e00240098241001e014c1b3811503f60c5c0468199013a0b040ac8660801f0ecc120800b10e601b412c801f001205e406e841900a201bc189830704a6092401982e70e4a0aa40ac879c8017002c01482e501ca01b4014800f0016007c004801300b6006401180b101fa0a8422589d1005a06340664023835611c42aa83fd0c620c343e887cf0f1a1a4426d816d070d006602d82db003202ec05840198a0e15542cb81ab08e228bc1fe87f50f8e1f243e881d903be25bc4b1878d009606fc43083f507ba136c4b381870ad9003e00580290036016c0098009003e00a4005800f0766008405880190b3a00d2010c06d0ae603f40a482a10896063421b83b70dca07141978225012a0fac03580f104de211a00cc06d0256003c1d98573035611c40108053064e0a8416d810f1002224c25c857d025e0fc43ec87e50fbe1f8c1eb80a5020e248435180890f1a0d341a88369130e12ac05c8a2900322a141fa80c30a2a1b6c12581750462009200cc28705120362007c3b303560064120857300da003c05880fd0292112c5198411031a1b9404381c4801f01b4120857308e2003c2c2859f0b1e19740118053064e0232011c4710a0e154431887c70f921f444b789630f1a012c43084e107860f5c1a58060801f01b41208573001e1b940108053022a066418b40218aa218c43e487d110461e341a584e107ae0182007c06d048215cc11287c303ae1fd40298215004604540a880968017062c0058029003e002400780b100420a8c185400f8012003c145801300b6165c2fa800b003e06ac500892f0a0615f43f287e30e861e3419e830d08aa0c4a007c06d0052002c00f8009076615cc00780b113b603f4010818d061616ac19b82b10b79008e029811502a207ec11b400f8052002400f8013035605ec0cd81e30276002c497805b08ea16742be87d900ae1f9450b863b0c8a028c18782e9004606f41438289045e052c1dc83208017002c007823b13d1003e38485588017002400780130052007c00580b113b6078c08289fa80170a2c02d859703560fec2388a01027623a440e88af05ee18cc187833d0e721cec3a089210e16258c3c6804700160fc405c8a0f09560f7414983f509de0d444188074808f0a2c0d5830f067a1cfc348873b1422082c39c896f00ae11c42cb85071606153c4a5851903b2077c1cd8229069a17240bf80d5022d01060ca818f0279003e03c83b30052007c009806d001e02c44ed80fd029228cc0c68133002f04fc0e2400f876615cc0368013005201e40f18041115e0bdc02e8633033605ec00f81ab07f6011c02a82970dca005c0f8800f034e01841f286130c320be432e82e7066101861c582af07090156238857300da01043e1826f0576296404a809b04a607141a182f9019204f41eb84a9139a042457c84d8808f007c009847100b615cc0368041005200240d58055052e1b9405381950286005c09e89cd03e2033c1f881c708061dac3ba84ef142e011a02ac05504dd01760298115062e25840cc86e5013a084c0f54017801201b42b9822504461b9452c8017006f06440c783128053059c065401f80ba00dc439801f105e19ac01440378052007c02e8036803f007c02e806100e30c0c477406180b6002402e887300520184468803d0b2e18c43e487cf00da2844348837d05da0b5c4488215044a02140c2406180ba21cc01482d711220e8420c801f04820174004806d0556039c030805100de0c1c12980f9102e00ca037c00904d209d40194061822a09a42f1405d8052007c02e82a105b61b5a02ec1670053007c12c802900ba198c18180c1054a01ea02ec303140222ba014c2590ac20b7c1af801f005203a409d402980c2096200fc01f00ba0064014801f043e0172014c05b0026002400f8029076601740b3806f016202ec00f82db00b901be2ce846f107e1f7c4d582db0ee626ac044846f00a601bc19384b90c621454507406f80a627642a485990a260c9c15084b907e20a8c4d0807680bb007c02e8067905e1374335887280bb004c00f80290766016c004805d01ea019c058803b11dd019e46a859d08de2a142a88053064e23241f886590fb21f7c0448a0f0a26097443c405d803e235402d80090b3a00a41d9887303ba0b5c44883a108321e4c2a8805301d50136439801300b600242ce846f01ba2a142a8806d0bc608541348ac68053016c00f804d00520174172884480bb0b8402e82a305ca21ec416405d85ca20a2014c04d003e016c2aa801300122354417802910e60dfc45f880700b61554058846f00ce108a026c013003e002402d804d05c20a6402e82db017501761708299006a02c42aa859701ed013602d88d5005221cc477887b02a500a62aa859703ba1eea00fc1e30082023c02d80130012096400f81e3027624e407a8029004200ee0a4844b02d61042014c25903c605ec0cd892f027624e407a83b3016211bc41f87d90fbe1f8c393805701121e3401481550c660c3c32282e9045a08cc03685730076028c142822714b2013448a89cd14590136507834d0fa900ee319830f033a06c40d18145027a15b44e6810d02121ae42838137058d00a60f1813b115e24e200fc01f027600a4076801f857e007c01d8a4d011d) (q (ReplayFast.packedGroup 6 0x9400784dd05da08541fd8003001e17d401e83a10eee114403686c9044a18c41b4869d04b61f1a012c05b03ba000c22c800e80431004007401f8012044c439805b001e000c2cb800903ba1fd408985f5007a0bb400e8891042a007c058837b004e137200fc0030012003c2fa803d00b6165c31887970f8e02440b488c8803b0b5c007401780b6000c004831b04fa012400b401b8e4e015c4908aef02be17ec210822d0131005e02d80030a9e141c00486490b2e1d4c13e82610fd61fbc10185f10c5a08aa007c0090017018c12c400380060eca002c00903c602d41da4003803600241ae8005001e0024005863f00b6167400182f1003a1144021806d01621fe41b7883508f623241a583f10115003e0f18009076a00ac005c01300070ecc0058005001e000c00b80090162008400f835c8043016c0048a6b0fc61e341728aa704da2a4c18888c8803f193c0104017800a00240898467002e0b7400540178012044c00280030162003c00588d506ba23bc02f8016800700241fd87f9001e002c002805b003e2354001818304da0d7446481e5004a00fc291401b8036002a00fc00b003e006e095801a803f001400483fb0ff20d74477800907f61fe4005800f000a0cec00483fb0ff200dc2b9806d003e009446480ab08cd007e004864907f61fe402d88bf100e11c428385510c621f1c3e487d100ae117c508801f11be1e34204834b06a2018403f83d702be27941d0402580da148c21f802506de05440c68093038900de00483fb0ff2201c45f847100b6033c56e82bb0ae601b40f482231122083c055831b0aa2232431880250f8e1f4c0ce8057142e01940b2400f801e002c00280b1006e002c00dc01b000900de01b8103054223bc15382bd05b6191a01bc62f074a040c01d402b80b609b4004400f801e002c002800907f61fe412280f300120fec3fc805b054200aa007c0050012044c005866b0012044c00288d500e20d72002c005058a21ca002c00b09ba002c002800f0765001600280138012044c0e14005806a0014005862f05c60ecc00982d50745004e02d81dd042e00dc00984190c6201443e4857300da258c50888b1147a02c41a589dc806f016c2a88012800b001401ac00900530e3c439401f88da167c022400f8012016c13b800f0a5d001600580050766002402d82e304ee004c1ae40058016137400580050766004e004811305ae2244007c2190eee01b415581fd0bc6047c203400587660024089805b03ba235411c800501620cac3fa85850cb9001600480050472016c2a8850703ba1fd431885850f8e1f243e88a110f1a289c1a5857300da01841eb82d707420fc44f284fb08ca22b417e86648017002403184c68013002c12c801f0012004c02d800f0aaa00a446a84ad0fbe26ac1bd402984b200a40334033874a21ca014c01904b215542cb806d004602c4225802d14ea009c43980fd02920a8447782a31466063402f81c506e20402013c44b00da0bb412c81dd05ae062444880cf042a090c0c6818507aa0892011c06d04b222fc40384710c621f1c3e987c90fa2248435189631422208c3c683f506960d341a881e5119222c41f88a8110e60a8c456802303ae07643bb889109de04c2011c0cf08e202e428d8029128e0d1200cc259117e201c011882f0032034c46a40238a0e15542cb81a5145e1fd43e387d30f921f443e781d903be25bc35d896314221e343488519129208a4011851100b2009c0688747026a1a9435382dd0159008e115875a803309641fb88730a0e15542cb88bf100e23bc19d8019016203f422584130696129a00cc5070aaa165c2388a2f0fea1f1c3e489ab03b2077c4b78963104606bc11583f5069a1f043268308801f002c12c8067076615cc02d800b04b222fc00f8009002601b4007801900a60c9c150815106ee232456e802300422354058859d08ea19641f88a850fb21f943ef87e312421a8c044878d01722a0450784790a26145401484e109b612ac25483190082027404f80770c821dfa014c19d0352057409e8251049e0424131835a80470904151811500820cca00cc00b04b2007c004801300b6154400c88d50b3a1d8a00cc00f0542007c009800b001e0ecc1208017016211c4477833b00b6096445f88070012224400c80331192008c2cf858f005207640ef82470a2e20245078a5702c500a61d98241001e016c0098009003e002c40388bf04b223bc19d80170162224400c80331192008c2c2865d0b1e167c1f884710a0e01b42b980290ed61dd43b88309142e25943268a270bae0d4410d896701aa01ca014c58f0b3e11c42a8850707ea2a0450780df069601841eb83e50662115c10387c10f5a08bc10181d50bbe1ca43cf87890a7613641dd841b058d008e1f8847100da15cc01485070aa226b41a8834d09a21e443cc84ef061225e432683f5004500ce120806d0ae6009401b86e5038a02541374019801623bc19d88910162007c009824104b2016c2a8806d0ae622fc4038009006618c423887c90032258c1fa403380da15cc3fa802983ae1f0c1118297054a07c2012c06d087e05140a18add024216aa00bc06d076603f40a4844b1466063440a80168047086c3e040198352068423883fb0f921f1c2c2859f0b1e19741e1834b0a2e0d4403083e50662115c3bd87c1040a073a007c06d0766) (ReplayFast.packedGroup 5 0x160028003802a0afc004800300260fec3fc800106ba0e8415488ad06e603ba00ac01900120fec3fc8001003600541ae401b8aa6000e1fd80028033002431f83fb0026016c00186f90031004e00480130ff2096400980b10012004c3fc8001003a21cc17d801d0012004c3fc88730036000446a832d060a137406e852704f2048c0408b2e803b002400987f9003600041bc401b8036004c05880090ff2000400e83b3038618fc1ac847b10e6085c0708a4a803b006c00980b100b600243fc80010aaa007415980150b260e7200ec0090036004c058805b0ff2000443980dd01c229d43e9899500da01a421881d7056d006e00480130ff2019a009c0130002002402d8443003601b400e863f003e1b843ec802901fa07b40a482a1054e06341b68129081e020c0b7401f83c600241da806d0886000415986c501ba03ec562851f031a10c41fc8360803b078c00483b50002044c00a88d509160b3c18a86ed03ce08342a9401b8012002c31780090226137401940138766078c0008009076a004c00d8359071e00041ac85308037004c223800107660a6c2b9806d084e2b1401888348027078c047800906ba078c1da82e50766004c0f18009076a006c15f857308860f9c000829b117e232400e841d04d50076004863f00b6141c2a880510c620e043e387c9069625bc4d78a11147a14642c2858d0b36187c2e383390a7619a40e484b7024e06da00dc4430002006c0f681248037137401a4019801a000c00483b30ff200641ae82e310e6000400487f900320d74237863f00b60b74448848315f90066000801906b221ca00cc0010071003600180090ff200340008015002f18bc019401591aa036c439400d801a000400487f913d6000c1d984dd001f002402d800111aa22441d083cb047201b42b984b10236005411285c70aa207fc1ed828c801b0b5c001c0090ff20962000c001001e016c00186fb0011000600e80090226119c007862f057e023c15f801d0012044c46a801908a201b400080b1091603f421b40018012044c46a801d11de0cec18d864900da006422882f1057e201c45f8003001e17d401e805b07f6005c176801f119200341f8857b0c620da43e387d30f92015c49089af003613bc4b188e105d6074c0328a45022211e40a68809094a08fc0ef80df000200ba00fc2ed00da11441b78523071213d427684288033006400e80090226119a00cc009001e02ac15f801d0226000c2fa803d00b618bc46a88c9011e165c477880b003200b401180b0803b00240898873003e0074010800f08020024089800f11aa02c4245844309ba03ec2084021803e007400481130042))) (q (q (ReplayFast.packedGroup 3 0xcac0898661063e08e408c4007800e0b8400380150012001431f800d057e004c02d800100321fd40eb84dd074212c41ca842711a10066006800101de1374003c00d0032001c00482cb0033000c058800110e607b408182ff0579005600a82e1000a016c2c9801505660efc2c280090c7e18bc009831d001a000400c855109ba085c258828d0b8e046a00cc0010536085410c84dd00fa088415681e70dd9005600a800d057e0064150828e803300541658008802b001402d85930b0a000443989eb05fe07b405b400d801204741ae8553001200041a48028800b002408988d48007004c1fd8019001a000c00282a10a15) (ReplayFast.packedGroup 2 0x18bc0008017057e0a8443980190aa20014327800d115a0e841b988d113d6003a002c0130012001c00284750271006600a8017000203ba00bc553002d00360098001001a002200bc01510e60a9c152833708e5005600b80a1001100360f9831f009d001e004800b000602c40098001001218bc0068007060a)) (q (ReplayFast.packedGroup 1 0xb6c00082808007001415382a50005001600282ad015d00160b380af0556000e376800189420024005800102260022000c00301620054009800900b6) (ReplayFast.packedGroup 0 0x1e3000a000c00089fa800b0044001c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487003 : (runProg 6 (evenMask 217) (s2487003,get4 s2487003 0) p2487003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h64 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3905,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,(R (R Z2138 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z290,Z4027,Z290,Z290⟩,(R u71 Z1174 71),Z2359,Z3293⟩,⟨⟨Z484,Z4128,Z484,Z484⟩,Z1544,Z2485,Z3503⟩,⟨(R u7 Z720 7),(R u100 Z1865 100),(R u101 Z2742 101),Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3936,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u84 Z1018 84) u92 92),(R (R Z2194 u44 44) u59 59),Z2909⟩,⟨⟨(R u7 Z338 7),Z4044,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 (R u89 Z1265 89) 121),Z2378,Z3320⟩,⟨⟨Z526,Z4153,Z526,Z526⟩,Z1571,(R Z2566 u58 58),Z3568⟩,⟨Z762,(R u101 Z1901 101),Z2773,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1070 u69 69),Z2259,(R u57 Z3110 57)⟩,⟨⟨Z387,(R Z4066 u96 96),Z387,Z387⟩,(R u28 Z1346 28),Z2414,Z3372⟩,⟨(R Z596 u92 92),(R u37 (R u1 Z1672 1) 37),Z2639,Z3618⟩,⟨Z802,(R u101 Z1939 101),Z2802,Z3835⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4004,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1129,(R u101 Z2304 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R u28 Z1407 28),(R (R Z2461 u44 44) u64 64),Z3439⟩,⟨(R Z675 u30 30),(R u100 Z1754 100),(R u100 Z2681 100),Z3670⟩,⟨Z884,(R Z2034 u36 36),Z2837,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3910 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z940 u20 20),(R (R Z2143 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z304 7),Z4031,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1196,Z2366,Z3301⟩,⟨⟨Z493,Z4135,Z493,Z493⟩,(R Z1549 u96 96),(R u57 Z2493 57),Z3521⟩,⟨Z728,(R u100 Z1869 100),Z2755,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3942,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,(R (R Z2217 u105 105) u123 123),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z4048,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u89 Z1274 89) 121),Z2382,Z3324⟩,⟨⟨Z545,Z4158,Z545,Z545⟩,Z1592,(R (R Z2589 u113 113) u122 122),Z3574⟩,⟨Z773,(R u37 Z1908 37),Z2784,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1097 u30 30),(R u100 Z2263 100),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z415 65),(R Z4071 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u89 Z1378 89),Z2424,Z3384⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3633⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1971 7) 37),Z2807,Z3859⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4014,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u7 Z1141 7),Z2333,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,(R (R Z1469 u25 25) u30 30),Z2465,Z3452⟩,⟨Z687,Z1765,(R u84 Z2686 84),Z3696⟩,⟨(R u84 Z892 84),(R u100 Z2055 100),Z2845,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z948 84),(R (R Z2166 u105 105) u122 122),Z2889⟩,⟨⟨(R u71 Z319 71),(R Z4035 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1203 u20 20),Z2370,(R Z3312 u96 96)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,Z1555,Z2541,Z3534⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),Z2762,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1030,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4055,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 (R u89 Z1280 89) 121),Z2388,Z3331⟩,⟨⟨(R u28 Z552 28),Z4166,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1598,Z2594,Z3589⟩,⟨Z778,(R u37 Z1914 37),Z2792,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1102 u30 30),(R u100 Z2267 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z441,(R Z4075 u96 96),Z441,Z441⟩,(R (R Z1392 u92 92) u123 123),Z2434,Z3390⟩,⟨(R Z621 u5 5),Z1732,Z2649,Z3644⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1997 71) 101),Z2815,Z3863⟩⟩,⟨⟨⟨Z261,Z4018,Z261,Z261⟩,(R u7 Z1149 7),Z2342,Z3246⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,(R u89 Z1490 89),Z2472,Z3469⟩,⟨Z699,Z1817,(R u84 Z2691 84),Z3712⟩,⟨(R u84 Z903 84),(R u57 Z2067 57),Z2856,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,Z2170,Z2901⟩,⟨⟨(R u71 Z328 71),Z4040,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1220 84),Z2374,(R Z3316 u96 96)⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,Z1562,(R Z2562 u58 58),Z3551⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z2768,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1046 u5 5),(R u100 Z2254 100),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z368 71),Z4061,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u89 Z1320 89),Z2401,Z3338⟩,⟨Z577,(R u28 Z1612 28),(R Z2615 u59 59),Z3614⟩,⟨Z791,(R u101 Z1934 101),Z2796,Z3828⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3977,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1124,(R u37 Z2285 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z453,Z4084,Z453,Z453⟩,(R u28 Z1400 28),(R Z2457 u44 44),Z3422⟩,⟨Z652,(R u100 Z1750 100),(R u100 Z2676 100),Z3651⟩,⟨Z871,Z2025,Z2830,Z3873⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4023,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1163 71),Z2347,(R Z3262 u123 123)⟩,⟨⟨Z480,Z4121,Z480,Z480⟩,Z1534,Z2477,Z3488⟩,⟨Z704,(R u100 Z1856 100),(R u37 Z2703 37),Z3718⟩,⟨Z907,(R u57 Z2080 57),Z2862,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3906,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R (R Z2140 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨(R Z295 u69 69),Z4028,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),Z2361,Z3295⟩,⟨⟨Z485,Z4130,Z485,Z485⟩,Z1545,Z2486,Z3505⟩,⟨(R u7 Z722 7),(R u100 Z1866 100),(R (R Z2748 u113 113) u125 125),Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3938,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u84 Z1020 84) u92 92),(R (R Z2195 u44 44) u59 59),Z2910⟩,⟨⟨(R u7 Z339 7),Z4045,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u89 Z1268 89) 121),Z2379,Z3321⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1572,(R Z2567 u58 58),Z3569⟩,⟨Z768,(R u101 (R Z1904 u69 69) 101),Z2780,Z3789⟩⟩,⟨⟨⟨Z87,Z3957,Z87,Z87⟩,(R Z1075 u69 69),(R u100 Z2260 100),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z389 1),(R Z4068 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1347 28),Z2415,Z3375⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1677 1) 37),(R (R Z2641 u113 113) u123 123),Z3619⟩,⟨(R Z805 u96 96),(R u101 Z1940 101),Z2803,Z3837⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4008,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u7 Z1132 7),(R (R Z2325 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u28 Z1410 28),Z2462,Z3443⟩,⟨(R Z676 u30 30),Z1757,(R u84 Z2682 84),Z3675⟩,⟨(R Z885 u20 20),(R u100 Z2048 100),Z2839,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3914,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z944 84),Z2154,Z2886⟩,⟨⟨(R u7 Z305 7),Z4032,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1197,Z2367,Z3302⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,(R Z1550 u96 96),(R u57 Z2497 57),Z3528⟩,⟨(R u71 Z733 71),(R u100 Z1870 100),Z2757,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1024,(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),Z4049,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 (R u89 Z1276 89) 121),Z2383,Z3325⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1594,(R (R Z2591 u113 113) u122 122),Z3575⟩,⟨Z774,(R u37 Z1909 37),Z2786,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3963,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1098 u30 30),(R u100 Z2264 100),(R u57 Z3123 57)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z4072 u96 96),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,(R u89 Z1379 89),Z2427,Z3385⟩,⟨Z605,Z1712,(R (R Z2646 u113 113) u123 123),Z3635⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1973 7) 37),Z2808,Z3860⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4015,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u7 Z1145 7),Z2335,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z470,Z4098,Z470,Z470⟩,(R (R Z1470 u25 25) u30 30),Z2468,Z3454⟩,⟨Z694,(R Z1787 u36 36),(R u100 Z2687 100),Z3707⟩,⟨(R u84 Z894 84),(R u100 Z2056 100),Z2847,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z950 84),(R (R Z2167 u105 105) u122 122),Z2895⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u20 20),Z2371,(R Z3313 u96 96)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1556,Z2544,Z3539⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),Z2764,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,Z2250,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1288,Z2389,Z3333⟩,⟨(R u28 Z558 28),(R Z1600 u96 96),Z2597,Z3591⟩,⟨Z779,Z1931,Z2793,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1104,Z2268,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z444,(R Z4076 u96 96),Z444,Z444⟩,(R u28 Z1395 28),Z2435,Z3393⟩,⟨(R Z625 u5 5),(R Z1734 u36 36),Z2652,Z3645⟩,⟨(R u89 (R u65 Z845 65) 89),(R u101 (R u71 Z1999 71) 101),Z2817,Z3864⟩⟩,⟨⟨⟨Z264,(R Z4019 u96 96),Z264,Z264⟩,Z1151,Z2344,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z477,Z4115,Z477,Z477⟩,Z1531,Z2473,Z3470⟩,⟨Z700,(R u100 Z1848 100),(R u100 (R u84 Z2692 84) 100),Z3713⟩,⟨(R u84 Z904 84),(R u57 Z2070 57),Z2858,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3932,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1002 84),Z2188,Z2906⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1221 84),Z2375,Z3317⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,Z1566,(R Z2563 u58 58),Z3563⟩,⟨Z754,(R u101 Z1895 101),Z2770,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1049 u5 5),Z2256,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u71 Z369 71),Z4062,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1331,Z2409,Z3339⟩,⟨Z581,(R u28 Z1623 28),(R Z2616 u59 59),Z3615⟩,⟨Z795,(R u101 Z1936 101),Z2797,Z3829⟩⟩,⟨⟨⟨Z178,Z3999,Z178,Z178⟩,Z1125,(R u37 Z2291 37),Z3200⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R u28 Z1401 28),(R (R Z2458 u44 44) u64 64),Z3424⟩,⟨Z659,(R u100 Z1751 100),(R u84 Z2677 84),Z3661⟩,⟨Z873,Z2026,Z2833,Z3874⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,(R u71 Z1165 71),Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z481,Z4124,Z481,Z481⟩,Z1535,Z2481,Z3495⟩,⟨Z705,(R u100 Z1858 100),(R u37 Z2716 37),Z3719⟩,⟨Z909,Z2117,Z2863,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z297 u69 69),Z4029,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,Z2362,Z3296⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,Z1546,Z2487,Z3506⟩,⟨(R u7 Z723 7),(R u100 Z1867 100),Z2753,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1021 84) u92 92),(R Z2196 u59 59),Z2911⟩,⟨⟨(R u7 Z340 7),Z4046,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u89 Z1270 89) 121),Z2380,Z3322⟩,⟨⟨Z538,Z4155,Z538,Z538⟩,Z1590,Z2586,Z3570⟩,⟨Z771,(R u37 Z1906 37),Z2781,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3958,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,Z2261,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),(R Z4069 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1349 28),Z2418,Z3380⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1678 1) 37),(R (R Z2642 u113 113) u123 123),Z3620⟩,⟨(R Z808 u96 96),(R u101 Z1941 101),Z2804,Z3854⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4011,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u7 Z1135 7),Z2329,(R Z3210 u122 122)⟩,⟨⟨Z461,Z4094,Z461,Z461⟩,(R u28 Z1413 28),Z2463,Z3445⟩,⟨(R Z678 u30 30),Z1758,(R u100 (R u84 Z2683 84) 100),Z3689⟩,⟨(R Z887 u20 20),(R u100 Z2049 100),Z2841,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z945 84),Z2161,Z2887⟩,⟨⟨(R u7 Z306 7),Z4033,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1198,Z2368,Z3304⟩,⟨⟨Z503,Z4137,Z503,Z503⟩,Z1553,(R u57 Z2499 57),Z3530⟩,⟨(R u71 Z736 71),(R u37 Z1875 37),Z2758,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R (R Z2220 u105 105) u123 123),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z344 7),(R Z4050 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 (R u89 Z1277 89) 121),Z2385,Z3327⟩,⟨⟨Z547,Z4162,Z547,Z547⟩,Z1595,(R (R Z2592 u113 113) u122 122),Z3577⟩,⟨Z776,(R u37 Z1910 37),Z2788,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1100 u30 30),Z2265,(R u57 Z3124 57)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z4073 u96 96),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R u89 Z1381 89),Z2430,Z3386⟩,⟨Z609,Z1729,Z2647,Z3641⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),Z2811,Z3861⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4016,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u7 Z1146 7),Z2340,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,(R (R Z1472 u25 25) u30 30),Z2470,Z3458⟩,⟨Z697,(R Z1788 u36 36),(R u84 Z2688 84),Z3708⟩,⟨(R u84 Z901 84),Z2057,Z2850,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z952 84),(R (R Z2168 u105 105) u122 122),Z2898⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1209 84),Z2372,(R Z3314 u96 96)⟩,⟨⟨Z514,Z4144,Z514,Z514⟩,Z1557,Z2557,Z3545⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z2765,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1034,(R u100 Z2251 100),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1302 28),Z2392,Z3335⟩,⟨(R Z568 u44 44),(R Z1603 u96 96),Z2600,Z3596⟩,⟨Z785,(R u101 Z1932 101),Z2794,Z3826⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z1116,(R u100 Z2269 100),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z447,(R Z4077 u96 96),Z447,Z447⟩,(R u28 Z1397 28),Z2444,Z3410⟩,⟨Z641,(R Z1735 u36 36),Z2658,Z3647⟩,⟨(R u89 (R u65 Z851 65) 89),(R u101 (R u71 Z2000 71) 101),Z2824,Z3866⟩⟩,⟨⟨⟨Z267,Z4020,Z267,Z267⟩,(R u71 Z1158 71),Z2345,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1532,Z2475,Z3477⟩,⟨Z701,(R u100 Z1852 100),(R u100 (R u84 Z2693 84) 100),Z3715⟩,⟨(R u84 Z905 84),(R u57 Z2074 57),Z2859,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1008 84),(R (R Z2191 u44 44) u59 59),Z2907⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4042,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1227 84),Z2376,Z3318⟩,⟨⟨Z523,Z4150,Z523,Z523⟩,Z1568,Z2564,Z3564⟩,⟨Z758,(R u101 Z1898 101),Z2771,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,(R u100 Z2257 100),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4064,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1340 u92 92) u122 122),Z2411,Z3341⟩,⟨(R Z593 u92 92),(R (R Z1630 u30 30) u64 64),(R Z2618 u59 59),Z3616⟩,⟨Z797,(R u101 Z1937 101),Z2798,Z3830⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4000,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1126,(R u37 Z2294 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z456,Z4087,Z456,Z456⟩,(R u28 Z1404 28),(R Z2459 u64 64),Z3427⟩,⟨Z663,(R u100 Z1752 100),(R u100 Z2679 100),Z3663⟩,⟨Z882,Z2031,Z2834,Z3875⟩⟩,⟨⟨⟨Z285,Z4025,Z285,Z285⟩,(R u71 Z1169 71),Z2356,Z3291⟩,⟨⟨Z482,Z4126,Z482,Z482⟩,Z1536,Z2482,Z3498⟩,⟨(R u7 Z710 7),(R u100 Z1859 100),Z2722,Z3721⟩,⟨Z915,Z2126,Z2865,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3909 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z938 u20 20),(R Z2142 u58 58),(R Z2884 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4030,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1184,Z2365,Z3298⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,(R Z1547 u96 96),(R u57 Z2490 57),Z3519⟩,⟨(R u7 Z725 7),(R u100 Z1868 100),Z2754,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1022 84) u92 92),Z2214,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z341 7),Z4047,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 (R u89 Z1271 89) 121),Z2381,Z3323⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1591,(R (R Z2588 u113 113) u122 122),Z3572⟩,⟨Z772,(R u37 Z1907 37),Z2783,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1095,Z2262,(R u57 Z3116 57)⟩,⟨⟨(R Z410 u25 25),(R Z4070 u96 96),(R Z410 u25 25),(R Z410 u25 25)⟩,(R (R Z1367 u25 25) u59 59),Z2420,Z3382⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u123 123),Z3632⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),Z2806,Z3858⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4013,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1139 7),Z2330,Z3211⟩,⟨⟨Z467,Z4096,Z467,Z467⟩,(R u28 (R Z1418 u20 20) 28),Z2464,Z3449⟩,⟨Z681,Z1763,(R u100 Z2685 100),Z3690⟩,⟨(R u84 Z891 84),(R u100 Z2054 100),Z2843,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z947 84),(R (R Z2164 u105 105) u122 122),Z2888⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1202,Z2369,Z3307⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,Z1554,(R u57 Z2503 57),Z3531⟩,⟨(R u71 Z739 71),(R u37 Z1885 37),Z2760,Z3763⟩⟩,⟨⟨⟨Z61,(R Z3945 u96 96),Z61,Z61⟩,Z1028,(R Z2221 u123 123),Z3052⟩,⟨⟨Z360,Z4052,Z360,Z360⟩,(R u121 (R u89 Z1279 89) 121),Z2386,Z3328⟩,⟨⟨(R u28 Z549 28),Z4165,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1597,(R Z2593 u122 122),Z3581⟩,⟨Z777,(R u37 Z1912 37),Z2790,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3965 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1101 u30 30),(R u100 Z2266 100),Z3158⟩,⟨⟨Z440,(R Z4074 u96 96),Z440,Z440⟩,Z1384,Z2432,Z3388⟩,⟨Z615,Z1730,Z2648,Z3642⟩,⟨(R Z833 u25 25),(R u101 (R u71 Z1988 71) 101),Z2813,Z3862⟩⟩,⟨⟨⟨Z247,Z4017,Z247,Z247⟩,(R u7 Z1148 7),Z2341,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z473,Z4102,Z473,Z473⟩,Z1476,Z2471,Z3467⟩,⟨Z698,(R u100 Z1799 100),(R u100 (R u84 Z2689 84) 100),Z3710⟩,⟨(R u84 Z902 84),Z2061,Z2855,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R Z2169 u122 122),Z2900⟩,⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1215 84),Z2373,(R Z3315 u96 96)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1560,Z2560,Z3550⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2766,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3951,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1041,Z2253,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2394,Z3337⟩,⟨Z573,(R u28 Z1611 28),Z2601,Z3613⟩,⟨Z788,(R u101 Z1933 101),Z2795,Z3827⟩⟩,⟨⟨⟨Z152,Z3974,Z152,Z152⟩,Z1123,Z2276,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z450,(R Z4078 u96 96),Z450,Z450⟩,(R u28 Z1398 28),(R (R Z2456 u44 44) u64 64),Z3413⟩,⟨(R Z646 u69 69),(R u100 Z1749 100),Z2674,Z3649⟩,⟨Z864,Z2011,Z2829,Z3868⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4021,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1161 71),Z2346,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1533,Z2476,Z3479⟩,⟨Z703,(R u100 Z1853 100),Z2700,Z3716⟩,⟨(R u84 Z906 84),(R u57 Z2076 57),Z2860,Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,(R (R u84 Z1017 84) u92 92),(R (R Z2193 u44 44) u59 59),Z2908⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R Z1232 u96 96),Z2377,Z3319⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1569,(R Z2565 u58 58),Z3566⟩,⟨Z761,(R u101 Z1899 101),Z2772,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R u100 Z2258 100),(R u57 Z3106 57)⟩,⟨⟨Z386,(R Z4065 u96 96),Z386,Z386⟩,Z1341,Z2412,Z3352⟩,⟨(R Z595 u92 92),(R u37 (R u1 Z1666 1) 37),(R Z2620 u59 59),Z3617⟩,⟨Z799,(R u101 Z1938 101),Z2799,Z3833⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4002 u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1128,Z2299,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z458,Z4088,Z458,Z458⟩,(R u28 Z1406 28),(R (R Z2460 u44 44) u64 64),Z3430⟩,⟨(R Z673 u30 30),(R u100 Z1753 100),(R u84 Z2680 84),Z3665⟩,⟨Z883,(R Z2033 u36 36),Z2836,Z3876⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,(R u71 Z1172 71),Z2358,Z3292⟩,⟨⟨Z483,Z4127,Z483,Z483⟩,Z1543,Z2484,Z3501⟩,⟨(R u7 Z716 7),(R u100 Z1862 100),(R u101 Z2729 101),Z3722⟩,⟨Z917,Z2135,Z2869,Z3904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487003 ok2487003)
