import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2446112 : Store4 := (node (node (node (node (node (lf 1106053) (lf 105015642841239) (lf 16175145169) (lf 1106053)) (node (lf 99516071190675) (lf 963883583311200390) (lf 3457393) (lf 99516071190675)) (node (lf 8117414155484147122316) (lf 136903762043093) (lf 10469629980) (lf 8117414155484147122316)) (node (lf 15637717129) (lf 1062975421309026468) (lf 15435874371) (lf 15637717129))) (node (node (lf 13221601413) (lf 846779546229620890) (lf 2040049) (lf 13221601413)) (node (lf 7822230218758660702340) (lf 14832771277) (lf 3473789) (lf 7822230218758660702340)) (node (lf 88521357631641) (lf 1810525) (lf 123156845821996) (lf 88521357631641)) (node (lf 6936768500368374268044) (lf 66528037642343) (lf 14362001487) (lf 6936768500368374268044))) (node (node (lf 95117487743109) (lf 12819292335) (lf 3506485) (lf 95117487743109)) (node (lf 88520954929301) (lf 62128917192721) (lf 14228185172) (lf 88520954929301)) (node (lf 11611185315) (lf 1576312652513787934) (lf 131953475846196) (lf 11611185315)) (node (lf 1369121227842879504) (lf 16040960235) (lf 123159664394326) (lf 1369121227842879504))) (node (node (lf 11879456905) (lf 565315) (lf 3342687) (lf 11879456905)) (node (lf 102815008776339) (lf 121510330671253) (lf 10201137176) (lf 102815008776339)) (node (lf 8412526040113556504708) (lf 15772475619) (lf 1523784) (lf 8412526040113556504708)) (node (lf 12550856883) (lf 1080994218401956012) (lf 17047535718) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 104465887019174) (lf 15168323762) (lf 1204359)) (node (lf 117110136283283) (lf 12101532530700077023240) (lf 3408249) (lf 117110136283283)) (node (lf 12819112095) (lf 123709622493337) (lf 125354795368476) (lf 12819112095)) (node (lf 127555161342088) (lf 1612349146718330918) (lf 2080835) (lf 127555161342088))) (node (node (lf 73735) (lf 12685107357) (lf 3350935) (lf 73735)) (node (lf 87421443301523) (lf 13758931085) (lf 10200743943) (lf 87421443301523)) (node (lf 10805813401) (lf 6510321693) (lf 136350985551916) (lf 10805813401)) (node (lf 8707709976289488437388) (lf 62129454227529) (lf 16107044943) (lf 8707709976289488437388))) (node (node (lf 9961593105864873607174) (lf 17114325151) (lf 3424585) (lf 9961593105864873607174)) (node (lf 119307817394327) (lf 14295916691) (lf 15436144742) (lf 119307817394327)) (node (lf 125905692565667) (lf 140202699579551) (lf 13087719478) (lf 125905692565667)) (node (lf 16174686383) (lf 1941613) (lf 17047404630) (lf 16174686383))) (node (node (lf 10134659219) (lf 1728707) (lf 3514795) (lf 10134659219)) (node (lf 981886983952621714) (lf 990909030104334484) (lf 123155503644696) (lf 981886983952621714)) (node (lf 12282355879) (lf 1603340847951945796) (lf 15302344804) (lf 12282355879)) (node (lf 12550824083) (lf 140203907735783) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 1597603) (lf 3691421721) (lf 16712007896) (lf 1597603)) (node (lf 99516071190661) (lf 1794253) (lf 3506553) (lf 99516071190661)) (node (lf 14966579351) (lf 1008925627905638552) (lf 17046929436) (lf 14966579351)) (node (lf 102815948431523) (lf 1071984270166999206) (lf 14362001480) (lf 102815948431523))) (node (node (lf 1630343) (lf 12685058205) (lf 3514795) (lf 1630343)) (node (lf 118208171548823) (lf 647239) (lf 12080701492) (lf 118208171548823)) (node (lf 15100813465) (lf 123709890928797) (lf 13087703092) (lf 15100813465)) (node (lf 12819243183) (lf 136904835916005) (lf 2080975) (lf 12819243183))) (node (node (lf 1302663) (lf 140200551833775) (lf 3244363) (lf 1302663)) (node (lf 972865490711134356) (lf 1744981) (lf 2080775) (lf 972865490711134356)) (node (lf 15369347237) (lf 1585320401457348688) (lf 116560447045686) (lf 15369347237)) (node (lf 11879686289) (lf 7584194605) (lf 136354475212896) (lf 11879686289))) (node (node (lf 12013723795) (lf 55530236715013) (lf 3457381) (lf 12013723795)) (node (lf 121506840682651) (lf 188022327394326) (lf 136349643374616) (lf 121506840682651)) (node (lf 127005875364007) (lf 130307766132963) (lf 2080954) (lf 127005875364007)) (node (lf 169328347742228) (lf 9372026984762365821102) (lf 169328347742228) (lf 169328347742228)))) (node (node (node (lf 11074084997) (lf 105015911211163) (lf 140203706269886) (lf 11074084997)) (node (lf 117108525670533) (lf 1794243) (lf 3375485) (lf 117108525670533)) (node (lf 53328528793625) (lf 14832853147) (lf 13087637548) (lf 53328528793625)) (node (lf 1053944579064422562) (lf 1908841) (lf 16107044936) (lf 1053944579064422562))) (node (node (lf 9731907717) (lf 12819325111) (lf 3211535) (lf 9731907717)) (node (lf 118209782210711) (lf 1695943) (lf 1597575) (lf 118209782210711)) (node (lf 11476983971) (lf 1008927827197329564) (lf 117659824472116) (lf 11476983971)) (node (lf 16040452263) (lf 16175145189) (lf 126458065109076) (lf 16040452263))) (node (node (lf 3288473609) (lf 1564849) (lf 3490133) (lf 3288473609)) (node (lf 87421711769747) (lf 1531274456545656852) (lf 98966247473176) (lf 87421711769747)) (node (lf 99517413499013) (lf 15101272273) (lf 131953610063926) (lf 99517413499013)) (node (lf 12282405043) (lf 132507057823949) (lf 136354743648356) (lf 12282405043))) (node (node (lf 46731190542357) (lf 954875284410613892) (lf 3211631) (lf 46731190542357)) (node (lf 121506840682637) (lf 999917878962176150) (lf 100066027552796) (lf 121506840682637)) (node (lf 15637733541) (lf 1062977070778040516) (lf 14228676692) (lf 15637733541)) (node (lf 99517749035156) (lf 13577312605488242360368) (lf 99517749035156) (lf 99517749035156))))) (node (node (node (node (lf 1204357) (lf 100617327796375) (lf 1859795) (lf 1204357)) (node (lf 117108257235091) (lf 1035941177349128326) (lf 3482023) (lf 117108257235091)) (node (lf 8117414157133615890572) (lf 119311441764505) (lf 116558702215196) (lf 8117414157133615890572)) (node (lf 96768164659336) (lf 1062977070777794724) (lf 15436636262) (lf 96768164659336))) (node (node (lf 11074183301) (lf 855786745484361882) (lf 2040033) (lf 11074183301)) (node (lf 7822230220957683957892) (lf 15906513101) (lf 3506557) (lf 7822230220957683957892)) (node (lf 10805829789) (lf 6510321749) (lf 125355869110316) (lf 10805829789)) (node (lf 8707709976289488486564) (lf 62129454243913) (lf 15034081376) (lf 8707709976289488486564))) (node (node (lf 95118293082253) (lf 12819292319) (lf 3522869) (lf 95118293082253)) (node (lf 84122774184073) (lf 1080987069898670284) (lf 14362402902) (lf 84122774184073)) (node (lf 12148056227) (lf 1576312102153994270) (lf 136351522422836) (lf 12148056227)) (node (lf 11879702701) (lf 15906726059) (lf 125358687682646) (lf 11879702701))) (node (node (lf 14026940553) (lf 581699) (lf 3408225) (lf 14026940553)) (node (lf 120407194820755) (lf 990910679573217476) (lf 10201194520) (lf 120407194820755)) (node (lf 1368103) (lf 15504007331) (lf 1695930) (lf 1368103)) (node (lf 12282388643) (lf 1957999) (lf 136355548954736) (lf 12282388643)))) (node (node (node (lf 1335431) (lf 104465887019158) (lf 2039929) (lf 1335431)) (node (lf 86321931657349) (lf 181424653697090) (lf 3424633) (lf 86321931657349)) (node (lf 10671579287) (lf 136903762026649) (lf 126454307012636) (lf 10671579287)) (node (lf 127555161325704) (lf 1612345848116068390) (lf 2080963) (lf 127555161325704))) (node (node (lf 1122439) (lf 103916399665325) (lf 3416479) (lf 1122439)) (node (lf 100615582834835) (lf 15906611405) (lf 10201653272) (lf 100615582834835)) (node (lf 10805813393) (lf 6241820749) (lf 17047060524) (lf 10805813393)) (node (lf 3288719399) (lf 66527500738633) (lf 16643981391) (lf 3288719399))) (node (node (lf 1187975) (lf 105015911309487) (lf 3457353) (lf 1187975)) (node (lf 119307280507017) (lf 14698602707) (lf 16107233392) (lf 119307280507017)) (node (lf 125906229436579) (lf 8265145767599913156766) (lf 12214403126) (lf 125906229436579)) (node (lf 16174686383) (lf 7584194661) (lf 125359358771296) (lf 16174686383))) (node (node (lf 10403094675) (lf 1859779) (lf 3375461) (lf 10403094675)) (node (lf 1286173) (lf 990910679573102740) (lf 125354526933016) (lf 1286173)) (node (lf 15503581351) (lf 1603340847951945764) (lf 15436562534) (lf 15503581351)) (node (lf 6863008549520194945170) (lf 140203773485287) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950718084) (lf 8120623157) (lf 25502253148) (lf 873787397950718084)) (node (lf 117108257235077) (lf 1925325) (lf 3539321) (lf 117108257235077)) (node (lf 8191210140627843104918) (lf 1117015867454570648) (lf 98967589650476) (lf 8191210140627843104918)) (node (lf 129205167038635) (lf 1044962122311188646) (lf 15033172040) (lf 129205167038635))) (node (node (lf 1122313) (lf 12684992669) (lf 3547567) (lf 1122313)) (node (lf 118209782161559) (lf 778319) (lf 12214255623) (lf 118209782161559)) (node (lf 11208532131) (lf 123709890863261) (lf 12080185396) (lf 11208532131)) (node (lf 16040468655) (lf 15638257893) (lf 117661971955796) (lf 16040468655))) (node (node (lf 1433735) (lf 140200551833759) (lf 3391829) (lf 1433735)) (node (lf 972861642219094152) (lf 186923151433796) (lf 2080903) (lf 972861642219094152)) (node (lf 12148056197) (lf 1585320401323032608) (lf 123157516910646) (lf 12148056197)) (node (lf 1450129) (lf 7315693613) (lf 17047486560) (lf 1450129))) (node (node (lf 12013756563) (lf 97926681115943859833552900) (lf 3506533) (lf 12013756563)) (node (lf 121506572230797) (lf 1540282755446259734) (lf 17046896664) (lf 121506572230797)) (node (lf 8486322024707295297670) (lf 130307497681093) (lf 589891) (lf 8486322024707295297670)) (node (lf 103915996881045) (lf 1974385) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 13221568645) (lf 855787295844221098) (lf 2089209) (lf 13221568645)) (node (lf 117110136348821) (lf 1925315) (lf 3391869) (lf 117110136348821)) (node (lf 53328528777241) (lf 14967070931) (lf 11543314476) (lf 53328528777241)) (node (lf 1417261) (lf 62129454243941) (lf 16643981384) (lf 1417261))) (node (node (lf 10268778629) (lf 12819325103) (lf 3326223) (lf 10268778629)) (node (lf 7895918115861830975622) (lf 1827023) (lf 1105992) (lf 7895918115861830975622)) (node (lf 12013854883) (lf 1008927826794610844) (lf 123157382692916) (lf 12013854883)) (node (lf 16040583343) (lf 16712016101) (lf 131955623329876) (lf 16040583343))) (node (node (lf 5435957257) (lf 1548465) (lf 3359063) (lf 5435957257)) (node (lf 102815008792731) (lf 1531274456545656852) (lf 100065759117336) (lf 102815008792731)) (node (lf 125906229502117) (lf 15504023779) (lf 136351656640566) (lf 125906229502117)) (node (lf 12550840499) (lf 132507057823917) (lf 17047519332) (lf 12550840499))) (node (node (lf 46732801155093) (lf 1026932878448541828) (lf 3375473) (lf 46732801155093)) (node (lf 6936696433977169445004) (lf 972895731106496662) (lf 12483526684) (lf 6936696433977169445004)) (node (lf 11879637129) (lf 1062977070778040484) (lf 14362894422) (lf 11879637129)) (node (lf 103366241058964) (lf 13577312604388730732592) (lf 103366241058964) (lf 103366241058964))))) (node (node (node (node (lf 1335429) (lf 105015642742935) (lf 1859763) (lf 1335429)) (node (lf 99516339626131) (lf 12101532530700077023300) (lf 3252619) (lf 99516339626131)) (node (lf 6375596055) (lf 123709622509721) (lf 117658213859356) (lf 6375596055)) (node (lf 127555161342116) (lf 1892455) (lf 16107724912) (lf 127555161342116))) (node (node (lf 13221666949) (lf 12685107381) (lf 1974497) (lf 13221666949)) (node (lf 1237015) (lf 14832738501) (lf 3539325) (lf 1237015)) (node (lf 10805829785) (lf 53332555767837) (lf 126455380754476) (lf 10805829785)) (node (lf 8707655931444491223180) (lf 66527500755017) (lf 15301640271) (lf 8707655931444491223180))) (node (node (lf 95118293049477) (lf 17114325175) (lf 3227973) (lf 95118293049477)) (node (lf 119307280507029) (lf 14430150867) (lf 15033491552) (lf 119307280507029)) (node (lf 15369281699) (lf 140202699612375) (lf 17047126068) (lf 15369281699)) (node (lf 11879702701) (lf 16040943787) (lf 131955757547606) (lf 11879702701))) (node (node (lf 11879587985) (lf 1614019) (lf 3440993) (lf 11879587985)) (node (lf 120409073868947) (lf 990910679573217428) (lf 13892780056) (lf 120409073868947)) (node (lf 12282290339) (lf 8634112179769926238370) (lf 14228602964) (lf 12282290339)) (node (lf 12282388627) (lf 62129856897071) (lf 17047617648) (lf 12282388627)))) (node (node (node (lf 1335443) (lf 100617260679318) (lf 25233924200) (lf 1335443)) (node (lf 99516339658901) (lf 1695949) (lf 3449251) (lf 99516339658901)) (node (lf 12819095707) (lf 136904298930329) (lf 131951865233436) (lf 12819095707)) (node (lf 96218878664867) (lf 131407277777063) (lf 647240) (lf 96218878664867))) (node (node (lf 1237127) (lf 103916399599773) (lf 3449251) (lf 1237127)) (node (lf 118207768879251) (lf 14832738445) (lf 10470088732) (lf 118207768879251)) (node (lf 15100813469) (lf 6241820701) (lf 100067638165556) (lf 15100813469)) (node (lf 7449485359) (lf 66528037642313) (lf 16644694136) (lf 7449485359))) (node (node (lf 1302673) (lf 140200551866551) (lf 3490121) (lf 1302673)) (node (lf 88520954912905) (lf 14430134419) (lf 16643981319) (lf 88520954912905)) (node (lf 12148121765) (lf 9371954918371161129118) (lf 12214460470) (lf 12148121765)) (node (lf 1450157) (lf 62129722662957) (lf 126458870415456) (lf 1450157))) (node (node (lf 14161191059) (lf 1613893) (lf 3391845) (lf 14161191059)) (node (lf 88521223397525) (lf 1761367) (lf 126454038577176) (lf 88521223397525)) (node (lf 15503646887) (lf 1603338648727093284) (lf 16107651184) (lf 15503646887)) (node (lf 1482805) (lf 140203773452463) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 8120623129) (lf 17114718431) (lf 4630585349)) (node (lf 117110136316053) (lf 1794255) (lf 3187075) (lf 117110136316053)) (node (lf 1318945) (lf 14967087323) (lf 100067101294636) (lf 1318945)) (node (lf 837765199746654370) (lf 1071984270166769830) (lf 15301640264) (lf 837765199746654370))) (node (node (lf 40133852209157) (lf 103915996946589) (lf 3178761) (lf 40133852209157)) (node (lf 100615985488019) (lf 909391) (lf 12214919222) (lf 100615985488019)) (node (lf 11476967587) (lf 121510330736797) (lf 12080242740) (lf 11476967587)) (node (lf 11745452199) (lf 16175145191) (lf 123159530176596) (lf 11745452199))) (node (node (lf 1433759) (lf 12819341489) (lf 3424597) (lf 1433759)) (node (lf 972865490711134344) (lf 186923151433748) (lf 85772107743256) (lf 972865490711134344)) (node (lf 15369412773) (lf 15101305049) (lf 125356540198966) (lf 15369412773)) (node (lf 1974449) (lf 132507057873125) (lf 126459138850916) (lf 1974449))) (node (node (lf 14161240211) (lf 125908377247941) (lf 3359079) (lf 14161240211)) (node (lf 88521223348365) (lf 122610110881943) (lf 94568469331996) (lf 88521223348365)) (node (lf 11879637157) (lf 130307766132933) (lf 1597512) (lf 11879637157)) (node (lf 103366241173668) (lf 13577312605488510992464) (lf 103366241173668) (lf 103366241173668)))) (node (node (node (lf 10000375941) (lf 855787295844221082) (lf 2089201) (lf 10000375941)) (node (lf 117110136283269) (lf 1925339) (lf 3416479) (lf 117110136283269)) (node (lf 53328528777233) (lf 14967070875) (lf 13892943916) (lf 53328528777233)) (node (lf 97318390292621) (lf 66527500755045) (lf 2080840) (lf 97318390292621))) (node (node (lf 10268844169) (lf 12819325087) (lf 3178801) (lf 10268844169)) (node (lf 7896026205551422750854) (lf 1958095) (lf 1105999) (lf 7896026205551422750854)) (node (lf 1351717) (lf 1826911) (lf 125356405981236) (lf 1351717)) (node (lf 1450033) (lf 16712081641) (lf 136353669906516) (lf 1450033))) (node (node (lf 9731940489) (lf 1450145) (lf 3490135) (lf 9731940489)) (node (lf 102814874558611) (lf 121510599237829) (lf 12483493912) (lf 102814874558611)) (node (lf 125905692565637) (lf 15772459235) (lf 17047142454) (lf 125905692565637)) (node (lf 12148170915) (lf 130307497500845) (lf 131956831289446) (lf 12148170915))) (node (node (lf 46732801187861) (lf 1630279) (lf 3408241) (lf 46732801187861)) (node (lf 8117414157133615939732) (lf 999917878962077846) (lf 13087506460) (lf 8117414157133615939732)) (node (lf 15637815463) (lf 8707908163813707907236) (lf 15033983072) (lf 15637815463)) (node (lf 1499191) (lf 16175177961) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1597573) (lf 855784546461073558) (lf 1728691) (lf 1597573)) (node (lf 117108525670547) (lf 12101532526851584983048) (lf 3375481) (lf 117108525670547)) (node (lf 10805829783) (lf 136903762043033) (lf 123155772080156) (lf 10805829783)) (node (lf 127554490237064) (lf 1612349146718330950) (lf 16644595832) (lf 127554490237064))) (node (node (lf 13221798021) (lf 12685107373) (lf 139654621692128) (lf 13221798021)) (node (lf 47832447049751) (lf 15906480325) (lf 3383707) (lf 47832447049751)) (node (lf 88521223381137) (lf 6510321741) (lf 131952938975276) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 66528037642341) (lf 15435874383) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 17114325167) (lf 3408201) (lf 112711552966797)) (node (lf 88520954929289) (lf 14698586323) (lf 15301927012) (lf 88520954929289)) (node (lf 99517413499043) (lf 140202699612319) (lf 12483739702) (lf 99517413499043)) (node (lf 1450159) (lf 1071986469458690218) (lf 136353804124246) (lf 1450159))) (node (node (lf 7674638256168252833928) (lf 1630403) (lf 3490145) (lf 7674638256168252833928)) (node (lf 981871590655615122) (lf 972894631594852500) (lf 116558433779736) (lf 981871590655615122)) (node (lf 15503515811) (lf 1876069) (lf 15033909344) (lf 15503515811)) (node (lf 12550824099) (lf 1648378493358686254) (lf 17047683192) (lf 12550824099)))) (node (node (node (lf 1597587) (lf 104465886920854) (lf 16712016089) (lf 1597587)) (node (lf 117108525703317) (lf 1679555) (lf 3473785) (lf 117108525703317)) (node (lf 14966579355) (lf 1117015867454570708) (lf 136349911810076) (lf 14966579355)) (node (lf 102816082665643) (lf 1071984270166999238) (lf 14227767368) (lf 102816082665643))) (node (node (lf 1368199) (lf 12685058221) (lf 3482023) (lf 1368199)) (node (lf 100615985504407) (lf 663631) (lf 11543830572) (lf 100615985504407)) (node (lf 10805780625) (lf 123709890977949) (lf 12483723316) (lf 10805780625)) (node (lf 11879702695) (lf 132506789404901) (lf 2080847) (lf 11879702695))) (node (node (lf 1433745) (lf 140200551866543) (lf 3195211) (lf 1433745)) (node (lf 720660063086346376) (lf 8043744303020015894674) (lf 16644104312) (lf 720660063086346376)) (node (lf 11611185285) (lf 1843297) (lf 13893025846) (lf 11611185285)) (node (lf 11879686289) (lf 7584194637) (lf 131956428636256) (lf 11879686289))) (node (node (lf 10403111059) (lf 55531042054213) (lf 3424613) (lf 10403111059)) (node (lf 88521223397517) (lf 188022797295686) (lf 131951596797976) (lf 88521223397517)) (node (lf 127005875298467) (lf 13134568226422339960868) (lf 16644522104) (lf 127005875298467)) (node (lf 3557072917) (lf 8855513644349823500462) (lf 3557072917) (lf 3557072917)))) (node (node (node (lf 10000343173) (lf 8120606745) (lf 17114587327) (lf 10000343173)) (node (lf 99516339626117) (lf 1925327) (lf 3219847) (lf 99516339626117)) (node (lf 53328528793629) (lf 14832853203) (lf 12483657772) (lf 53328528793629)) (node (lf 1053937981860438178) (lf 1071983720075411622) (lf 15435874376) (lf 1053937981860438178))) (node (node (lf 9739988966106397196292) (lf 851282596235411612) (lf 3162383) (lf 9739988966106397196292)) (node (lf 118209782145171) (lf 1712335) (lf 1523847) (lf 118209782145171)) (node (lf 12013838499) (lf 1008927827197329612) (lf 116560312827956) (lf 12013838499)) (node (lf 16040452267) (lf 16712016103) (lf 125358553464916) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 1564861) (lf 3473749) (lf 927837191354318982)) (node (lf 972865490711117960) (lf 186922681532436) (lf 94568200896536) (lf 972865490711117960)) (node (lf 15369281669) (lf 15101305041) (lf 126456051843126) (lf 15369281669)) (node (lf 16174686353) (lf 130307900350637) (lf 131956697071716) (lf 16174686353))) (node (node (lf 1220629) (lf 125908377182341) (lf 3506535) (lf 1220629)) (node (lf 121506840682645) (lf 999917878962176198) (lf 98966515908636) (lf 121506840682645)) (node (lf 11208532105) (lf 130307497435301) (lf 1597519) (lf 11208532105)) (node (lf 103366241173652) (lf 13577312605488510992432) (lf 103366241173652) (lf 103366241173652)))) (node (node (node (lf 11074117765) (lf 855787295844155546) (lf 2089185) (lf 11074117765)) (node (lf 6641530511650192507012) (lf 1053962173398220994) (lf 3441021) (lf 6641530511650192507012)) (node (lf 53328528744465) (lf 14698569883) (lf 116559775957036) (lf 53328528744465)) (node (lf 103915460010125) (lf 57731273498697) (lf 14227767375) (lf 103915460010125))) (node (node (lf 684626317392527492) (lf 17114325179) (lf 3473717) (lf 684626317392527492)) (node (lf 1253401) (lf 62128917192777) (lf 1695879) (lf 1253401)) (node (lf 55528894341157) (lf 53332690001951) (lf 126455917625396) (lf 55528894341157)) (node (lf 62125695688749) (lf 1117024664621465828) (lf 17047388244) (lf 62125695688749))) (node (node (lf 10805715081) (lf 104466222547104) (lf 3211615) (lf 10805715081)) (node (lf 120409073885339) (lf 119311307415701) (lf 13087473688) (lf 120409073885339)) (node (lf 125906229436549) (lf 15369789603) (lf 1597626) (lf 125906229436549)) (node (lf 12148170899) (lf 1080994218402152652) (lf 136354877866086) (lf 12148170899))) (node (node (lf 86321931657363) (lf 56630687899719) (lf 3441009) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 999917328870719638) (lf 10469572636) (lf 8117414157133615939724)) (node (lf 15637733513) (lf 1044961022799544484) (lf 15302418532) (lf 15637733513)) (node (lf 105015642841255) (lf 16175177937) (lf 105015642841255) (lf 105015642841255))))))
set_option maxRecDepth 524288 in
private def p2446112 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x122c246849f08251b361e483828c970544325437d808611b218bc15106b60df200dc21700361b3418b46d1884a0c3a366c4f30b3a084c2ae82d10d8e0c840ea86d10be217841d2840d09121274229857105aa08e403e86cd04bd1b46269858b0b6200f401d83330c6a19461058209015e1942366c2290a211b1e094813106711b1601180a2862f006c2f2801b06420c5a361c40d0c8b0e841d68596862f0f44209849b093a122420683ad0b390bde18b831505ed18d6121824100ad168e0e9863484a700f401d833304a2082c10480ab0c890946128825300ad006e20f801a8b2b0f441d686c888db00f403343d587aa11561ae837a803710741908217003613bc1e884130936127424482d8871b0e8420642d9881a0eb4270401b85a2066c36286cb06420ce4094801b027a0b641c6824508da0e0c13682a5066e0a7414a8315083216541e88413093e123422a81ef05b5165626586c307de06cc0dc818488db0e640d8841307a215b40f08229041205f412f438d88da084c1c6446d85b204f41c1826d042607bc2ac82db07a2116622c846d0825129e244845b893a114c16942d9827e0cec20981b10b2a175a00dc32100360b64122833b0826126424d84a7093a116c244840d073217ac2d185e9874e16561d685948b4705b4104820f080a029405983930b8a09f4178433b87a60f442eb42d9842615642f4855502ff0f4431b401b8642084c366833b05a20ce4094819b0d8a1b2c20582450b460b64202835f0416082401680b30156004c045801b070605fc094808b0d9d006e00d86ce8b470b4436583390d8e082c104802d015604cc2d146cb851e0a6419b46c78d8e00b40ab83328d8f083c01783330116006406742d985a2066c36282d9054a0e021c6c3990d950b66190821305a20ce4094819b0d8a102c19b829d05320a5418a838104da0b6403b837b07321b2c12284190d8e0e341f78053036606e4199801b03050e361c68279041e006c05986cf861e035a366c55907a2104c24d849d091210341d6854a8d9715641e886c9882606c60d8849a8d8f0914104841903720e341f746c585560f8414e83368bdb0afc1fd45a382ae004a19dc2170b4613a219cc33b05220ce22d1c321083a084c2a982450b9e0f44209849b093a12242d186bb0b95168e2d184c50afa1b0c2f6840c8d870ecc0b6835b041e0e4c05982808c570d6c31546c1896e015a35fc3c5032d1af60a081910341121602181270205111624284448d770e9c20646b98916123423f462b87d20e3a066c62b0935017e02f8017019a00fa35bc3bd08211ad617482eb058a0c4a359c16904111ac6103817703f11abe0fc840705cd1ab611881fa8d570f2c20946a9803600fa353c08b0d4b01fc00946a386460b52350c15506fd1a7e13783688d3b09b41e483808d370ef41dd869b0bc9184e30983fa8d370f2c2ed465d84fe0e2a21ec1d10cb907060e0843d00911a6608d83528d2f085c2f34695842e13ca349c09b03ed1a460b682088d1f08542f34637881a18dc1b5445182aa07d2145c45105151a3605982fa8d1709bc1d4836e8cef01bc33b468580fa1a12344c26f06d91a1e13782d68d0b0c94341c26f05b51a060a8837a8cff02dc106467d8166082a063c0c7030519ee0b282088cf306d409c81988cef042c07446758cd2055c0c3837b06fe0a9c00d82788ce702cc106467187660612337c4a708b519b60f08239043919ae15583c3053d187e112861e829305740a480128cd3055c13b837e8ccf02bc02b41d787d205b41c841cb83ae072c02b4665843a0c7420c42d986460b640f84441893e10c6246845485b31104218845905b108f60e6823c8cbf063c32f444f889e0a2a331c1d903ed198621981f08667078c199465f81b6015a11ec141030508ee11d823c8cbb070c02b465b849a082a32cc08503ed195e121825e8cab0624099818a8c330c8c1a944758c3211d2329c239041519460b480568c17182c0f8464f83d2079c009464d86b60de2325c35b06fd10b623f842d09161032324c16d030d191e04081f88c8b05940094643845e07d2238c165030510be21784708c8307640fa463f84be0914213463d88b210342188490847b08f402b463b82d2090410745f38be6004a236c469094510ae23681b18856122420641098362042402b463982ca078c106443f838e05a40c4442f83e210bc21f46378bee11b231ac1c700ad18ce24e846c8c63050c0fa462f847e0872316c1dd03e918ae215846306a518a616382e48c4f077c04081f68c4b07340a681828c4717e42444621829a148a30fc1db03e915e62bc801288df1234237461d8abe12dc009461b82aa07ea087c10f01cd1866253847a887301241458439092e113a233c46908cd185e18584108c2b0b1417d46138c0211f2308c1df011207da307c48d0915110e1ad83b307210cce0f28012865f0ccc197829e886710cc221460d858a0bda305c6030881182619682d48877010c0d44429809210a421d4607827205ca302c1d50309180e2188458826b06a40d381350331180624e849a8bff11ac2fec4a708e917ee24184708bf3127422945f7893a122221ec437092a10f22fac22d0432069a2f9c1e3041517c61da816d031117be14d80128bdb17341d085ce8bd717ac2ea83a10bad17ae1d3839d0bb917a62aa83a70ab1) (q (ReplayFast.packedGroup 6 0xe1a2bec2c5081115ee0c2818700c200fa2bbc1f90d5e077c0ee85768af30d6c1c9457784ee09922bac3010c19069e0f381a6845705340ed822b03e9157e0ec82088a9f0784329454985ca009412945318c6a082410581710ccd14760f181e504c9146611884fa89fb1484119850682b707dc0fd81df03ba056c0af836489cb13e404b844a89bf077c0ee844c823f0b0408f861888770afc08d861883a3074421d44d3856a0ac41ad83870b4d132e0ad864288f311e412f44c7846208bc27a44c58a0e021404b84528987077c22544c1855e0ad41fa42cb8596102223cc43b0c690b3e23c82ce897f091410544bd823a0d4a25dc26904d610220acc15903f512e63198446896f0f0414144af80d202ea256c079064a0b521bdc35b07620dea255c38f072606e40e2427d84fa0a1224bc007092d12560038494893b025c042844c828f07740a381f48937077c32c44978022003c30e44958022003c22642a786fe0dec153827884970fac1c741cf83c205040b2820d041202bc1258057007a073c0c1448d8472089c242c1cd04bd03e60f480f9001d088e0f0824d0445019e0f481e7053100e601c80668907079c1104481880e0ba2072c0e5053111a620381e708bb099417440138996004a229c4c508a5113e255844e889b133c226444b896a112a224c4b1089110de260857887ff130c21b43f189920ffa1f7c4ad07e10f9e26383ee86fb134c1f34365895e0df21abc4bb06c90a7e25f829e857312f41ab42678062099a14dc02f053504e615c8138826b0ae409a429f89720a7a008c011053d001e003829e801f003c14f40138b0a004a229c57d0025113e26f8012889b161c009444b8a92004a224c531002510de2bd801287ff160c00943f189fa004a1f7c57f00250f9e2c5801286fb146400943658aea004a1abc57700250a6614c801284cf099c009426984d2004a147c28f00250996132801284d709ac009434d892e113a024c49500910d2e2468448868711a422e434188d2113219cc48309010cde241844a809310dc0244333800e19d218bc3b3062d0b3e15a83e685870acc1a1427385660d0201bc26104e500a60148036856f093420c42ad80561aa213cc26504f100fe015803e85470adc16140bb805a02ea05ec02d01790a6e0da860685070af41f74173805e05ca140c2bb069909ee13482ce84a7099413d41c5857a0fc20ccc26b06c9052615d834a8273099c140413584ce0a0a02fc1b70d7d0106015805e8037006c020821709f60cb403e84dd0ae21074084840d01ee0e642af85630ada094c1d3818b02a215a2084c4890143127422982d48083089c109825f047208fc2ae401b80360b440f682330082085c26d825f09ca042411982410486028431a40ff86b60dea050c04301fe040c03580e901420a74002814f03320682084c233038a08ea020c233003602fc109825f00820adc156854e808308cc12f8041021218d412082430086121407f807f011603a4148829d053204d400981390086091414d4109808203de1098546808308cc12f8213047208ec2a48043090a03dc020807f0116042209cc42507be05240d08139047b00f411e429b8816109c1ff846c84bb0cf420c410988da1af40a883ff0546004c14d83de80cb01940844219893617dc1c64207816e082a0e2c0430082040c07f802301ba02820d3c191043503de1168043090a069c03f808b0389010611680ff0432068200dc01b008203dc10382d10672107c295420786660d5c12e83370a3a12bc28c81d3038e081c02b807f011602bc2f9435786660cdc16886c704be08a428b4333842e135a103c1d3038e015c05780cf007605ec1998206866f091429540f7808203dc0e6833686ab02e41054337866e0b4419c841f0d290cde16883390d8e04b412f8227083e15c2096c239048a15c207bc04101ee0734096432f8ac61b02096c233025a097c096821706ae0ab611c8563096e13741be863481f3064c10d40f7839a03dc1f982330082102c168821701f212ac363863e81f303dc1f9823305a21b5c365804108160ab412f80f90256048c213805702d20824199814f0352068433581b7062a106207bc1cd00820b4410b80f7096e0b4410b8233055a097c36384ef083a13ca156c2d1042e03dc11986d70816091412086350086109c15684f305a21b5c31a812b08d90ab615083ff066e0a7409a40f7846608e412f86c7095603da0e2c1910025010600d80410da504ee09d8408833b00f406740f381ce0872020c4db055a084c020854681470eb420640418a9e12d416886c703da089c07981cd04be08ec1ab8355007a11b406b80d50082028a079c2270a9e12d42a4832f032603cc0ce825f04760d5c236419d844e07140e8823b033903ce11680f2855b006c2fa86d281ef04ac07b82ac8beb0b4436b86cb0672102c10984db096a1b1c2a38233039a097c11f823b084e010c01e846d0d7a10041ff818b0bea053c35280fa8c9f05441c140a380d2028a0cec05701b6087c0c8819d0d4e03ea156c33904661b5c15680f10246015c0c7821e855b1b2c19c864f055a0aac19b42ad8dae1b2c19c864f066e0ab407d865f034d193e18c86d901f6011432746d98632087236bc28d052a0cda26dc213042e136a36ac14f03151b4e109851481e70114079864f04410be605682f88917) (ReplayFast.packedGroup 6 0x8d2079c29d01e51d0e0a983ee8e8305340a1815306c91cfe26e822b09ad008601082788e7b076c03b81f68e7707ec0a18153089d1cbe34d8616846b023411a47058122057c0fd46478c62189c36e870506f9160e0ef86468a9315242c146498756103222bc6310e5e07ec0fb81df0e25088638981fa821b086c110810d01cd0566048815886d30da422b425384a6009c17343bd81a6176a19bc337091d072e1de81ca8adf05b41d9856f0c91072e0e58188863f024c226427b863e09ea39cc16903051cde0a1815308a51c460a1815307fd1176134845c824f00f409380ce854b0a94388820e8297057c0a58452867f171c18585b285e70cfc17940fb84fe13fa074c0e9021a03ea24ac32509291a0e34183ab0c791cd6243840c8e67022c224473185020bfa397c0810122113223ac3b108e91c6603f808b07fd1c4e0a1815308990836202816d0e321c4a032c16d00ca15e414f820c8e5b05b4340472b82da1a040c447298076035a393c345083100ce0198077019d1c960b6820e8e4700f406a4721825e049402b471f8166153a223c44705091c760ab8145089911ae1ee83d708d51c6e06880d7016200f402b462b811601fc226439587da0e5a128c1390c55046e08d825106310bf618382fc80cb00ec0b6820f041a1c541ca8065019d1c661d983328e2f0edc018439782720e5a351c6a3005e1bb238ac40502da0e4c370829e8bd317a42eb83ab0b311c4e0b6829f0af11c460b480568d7f00441bf429f83ca1afa008c27704ea0a7c007801104c9001e0078011000e0fc232dc1e10cb51c3e0f084088de3078c378470d88461bae20d85d289070fa41c8428d851a120a2d1c28d0b4511e614684788db30a3436c4681851a1a02352c28d0d491a8e14686a2816b0a3405a4651851a1baa1edc28d07b514c61468530800f0a34003400f851a003a07cc28d01f110f6146843c839f0a340e74011851a004231ac28d0c690196146806484a30a341284319851a19420e5c28d039508ee146823a80af0a3402b40e981f6040c18c80e88bf715bc33842e587661c32171c2e3004a0b921b4c5fb06d11c361ad856f066615ea385c5870ba91c260f0820c8b630edc30b44bd84fe1bf2160c2c10979125603e82d4857b054c382428d851a16c215dc17b04bd006e0e6801a852f0c1c2c3429584fe0bba146c297052a0a3424a82bb057a08fc20c47078252097a382c09103f51c0e04686ac8e0302ac10646ff80ee04f40fd46f7829a07ea306c3030c191b1e1ce86368d7b0c0409c4483845a064436386bd09051b1e11686c7034d1af606d800b087a1af2363c00b008608ea1b7c3cb06dd1abe183813889cb08fc10d418d831a068217cc2f909c91a7e0ea825e89cb03ac0fd815309ca130e0ee84c285f303ac04b80850896077427240df81be0872166c2cd05f119661ee83808b5b0d0414241d1846607420e7c00b039d02d600480b480b70ebc02d456f87661aba234c1e908d1158e1cf869e892f108c363424b86c2092a24ac563092d11ae2d68494826b076c32c4031806204d216bc6130add0a1e11886f681a709fc1cf826f06da11ac239866f0682180c178828705ae0294019807701a51bf615f83a305091bee13f859c8df316741e880cc817b013401e80bd01a91bde24d86310db60df237ac39f06d511e611984788de719bc17846f183ca1132377c16d0af11bb611c81e1041115e61d98578807f10fc0b481c7007e00640c2447586b60e3c2558293078211d201fc04f007e10fa375c63506aa015a369c13f079a1b4a374c6e90422085c2ad46e98a8606be10a852c802f001400b8395004a062c1bf81af06b605ca373c36302ce0e4205bc2cd016e0bfa372c39f0d111b8e11680dd020119761cf865c86870d0c239442f879a04fc21786d2854b00b4017820e8177079405d41f1827e07c2129c2e705ca0a94129411b805a00bc10640cd857e046c19480cc88ef0e2c23b834305e11b860c28019031119ee0f1867a8dbf100c17446c180de1b02351c1e1047208a4105820902d21b640e98057021619b2220c157031507be19181ef0826110435146dd8286054c1be463183ba18c236dc0970db501e603c832d08b20b5236dc15303f5139627c849b03ea07dc0a184e48db308a41ed825e8daf10842ee46d387360daa365c41b08421792363c4210b9d02d60f28635016908d611a81fa816b015c05a820a8d83042c05d46bf83c6099a030c18500c2061a09cc031027119fe0f2867e8d5f0d6c0ab814504ce0e4a354c5db0b3a16fc34285448d4f052c31646a58022003c003829f03d612ea340c1d3038e18d402b8675815e083a30ac0b306061852335c21709b9199e049861c871302bc06a41ab835a06ac1c443db8256048c02b405b86b60f6c340405980b2016c1fd462b875e18aa066c0cd08250c0618084108cbf17e4351465983ba077c30e4653811e0baa321c30b0b0d184e20d857089730da425c82848c0f0c9c2fbc3cf082517d61d884108be7044405e458b8c26104a1fcc3d108250e5600b8023030d0e0e1db8394855b180420941d1877607340a8818b03a20ab41c143e5874609fc1f283f8882f0e8c13f828885fb02cc34682fd080e105c1054587877610422c2c22f0c8111d61bd847506f1160e16282e28aff0d842044475804e09e21fcc3f908ea))) (q (q (ReplayFast.packedGroup 6 0x423c447180021b62234c0010d01110e000865087b700041ed443d80021472192c001064910ce000857680cf00040334423800210f2132c00104c909ae000826a8533000414c4395800217ba134c00104d10a3e000828e870b000431a431980020c6211dc0010475015e000805686c300042d1404b84261562015c421081e0d82005c68d01660c14398400987520f2c025400180160004004802b06f906de1c281b6800f0e5400340ff81fe001a201c6f5000d075e0eb800687e315fc00343ed8906001a1f5c385096d098e1c2826287d31b9c00343bf8d22001a1dbc6ef000d0ed62b78006876711d400343b18e5a001a1d7c443000d08361068006872f1c5400343938e4a001a128c251000d0e463258006871f1cac003406580ca001a1c1c397000d0dee2d8800686d317ec00342e585ca001a1b1c579000d016e02d800686c312ac003435b8c9a001a197c383000d0c9e2fa8006864b14c4003431786f6001a125c24b000d0b8618b800685bb19c4003417182e2001a0b5c16b000d059e0b3800682df05bc00342d387da001a167c3eb000d0a6e1b1800682db05b4003428d8762001a141c3b5000d08b61d9800683e30edc00341cf870a0a6a0dfc385050505ce1c28172833f0e4400341998726001a0c9c38f000d06461c285ea82bb0fa4003410d870a0662079c361000d037e1ad800681330e141df4031870a00c2029c5f1000d01461d78006809709bc191836905a500ae015841b099d00be0ed82250c5d00b611281f68057002c004800106fa01440258053065e08fc01680eb001600040048099005e00ac10984b101be04d436b862501e6065a016c0010012002c1f7810d0132084c094802b001600b439980ce821b002c04c82150ea5037e00580010012089430e4099896a014c028804b005e00b4384832e800f001c2e6841f0bc1001e211853f000e155c1098098800f001c190819f0bba169c2c087570bbe165c32282bf081a1224248848f0c02119c19c835301be15ac08a848d0a4903e61e5848b0d75021e16e82e101ad001e04c84230a7e067c00385eb081a122431980870a161754205834f042e084c276855702520394292813f0cc9039611981cd0c7d037620684890c020c8c3554087833e001c2f585d5033e17741e5806b86521b22003c56b01ba142c04385b900d6132400382e904ee09d423480f90ebe14942f0822709ca18bc0d3819301c9001e2858403080e0b1c16480f90a4a089c086819103260fc4003801102ba196207cc329033e177436183f881bb021c2dc819f0bba102c035834f0b4e16042cb8645057e1034244848f0c020ce406f852501ba15aa06fc3d107f60fd40df8413064e0d3416740dd8452132406f86e301ba0a3409480f907e1037611680dc81930514238409f8e42032431d408780d60b44043850b08160d3c211853f0992085c10984ed0aae04a404f81cf007600f4187863501a202ac33d83f0839f027c09486ce810f067c2ee84230a7e0c9403e808705a9027e26480b3033a18e431d8721016a033c01d83f080d7067c2ee87570bbe191403587570bbe10342dc80770cbe1222043c6450c7901ae2b584230a7e01ac37e84ec80d7024c04183f1011e01ac03b80870aae059437640878a1614940cf85dd084614fc10985df06161b7c252843303e21c2a035c423010e1c1c03583f1013e0264211853f0426073a383c09309da108c29f86fd842e02663ab85de80d701ac0f482270c5e1782043c099010e1d5206ec28d01fa1bf406e419f883a17820b0c19f003e058236dc22904721c1a220c03b0881039607280068daf076c2724423884608942b546c3893e183c3614423884617540aa84230baa1d7435387590aae07ec0fa840503be0fc4012874b06fd108e3b085df0eba1b5c21185cd0db615cc2cb47618eb2155c10a875c8ebf15ac11f85e08ebb13b43138631057a0fc23adc09d03f51d2e1dd875a8db7142c24d86db0e951d6e10a85de8eb307642b58239044a187c331820b026e008c03483f0811302240fc4757883617823a5c63107e11bf6022874a839f073c2ab46f5876a1c5434846df86520fe22ffc65d0bfe1bd235ac6e909b2136e26d84f08c9f08542ac445b8166196a223c45b088d03e613b86b481bf0a340238043008a08ec22e846901be03e2227c44f03be07e21eec6df07010f5e1dd864e801f0f741eb800e83af0ed40eb420783b2081a332c3d306d50e560b58394855b103428b856909120f4c1564137826604dc104438b84fe0e941c5445587ae11522fbc1e5040d15ce1e580cc87b300441ec426384c609842b986fd0b0109ce1e9813f0de904160828272878b093410442218442143a03ac075044506de1e281b705050cae2358528821f0c7408742b7856e199408742a9865617da010c2a900411d5614683f08ea70024000844e8ea317d4018426783d2099a3a7c09d011211321ecc3d906f11d3604e808908a51d2e04c81028e931a442e6431f81060c7a013c02704c91276049801284f70274044844e82bf02440af81f881bb03741f842218c62126c24e822080eb01d413d47478e8207ea032c3b300c9005e0ab80168c970ecc32542f984620be20cec12f03391cce04687328def08bc37b44c383b2130a05cc02d0172015a07fc3b301fd1d1601e80d68e6701fc3994235829a) (ReplayFast.packedGroup 6 0x5cc18d85da82e715740af84f302e61a3c0c3c4210bca00242ce417382be13cc2ae870d0d1d057e32382250ae100160aa8005007611040af8187039205ca18dc1550c3e15c20b7c081015605ba187c30f097500ce13f8499093e19bc1a5843105e2105c16a80a500650c4e045807f06f90c3e0f181e506f90bbe03280ab07690b2e165855085d30a4414e83de8597085427342b981be05541168333054d0ad61ea86be8517111414541c187c6064a006c00d03810ace0068438856300341a642af801a10a2024c00d00910a2e006828a850b0edc0b6867f027109560b683ae824f0c6c204412182aa1882084c32307f103d603b80e98646042420640e586460ab2006c00d01ca169407485ab01ea167c093858c81cb1634072853501ea03a42d580df04aa153410a84e3045a05541538121088207542d442558b1a039429a81d9045a055422883bf02da09540c2425182aa160a090c0e90b560eb414240f581ea0ac415781210b4a163407283ab0a6a1034128849104da16b2090c2b5024209442c68399074a037c3504251861e0acc15882af081a121c248866f08ce0d4419083290a02026c17482c505de1682090c2b1055e09b413b858d0b5e0ae4090858d075a0e942d482cb04a10ae60ef81dd05710c3e0c685ae85970b141f880df05950ad61878534850b0ad415882af081a121c248848f0bfa0d0419c84d3050a1a741fa4311858a1522187c0e50b19049e15882af024d0c361cd842a8057106c01542b7849a0ada184c29107b1027e097809e860f0d3c2134305869e0c3a17ec34f06250a8e1a7831085030d3c1514149869e0a02098c34f0291000e098800285b70c14001424b86b2000a120c331000508f62128002846b0c2400141d7861a000a0c6c41f000505c60a880fe81cb03a42d582b1055e039413681710b520eb409041718b5e03a42d5800d02e20eac0c685a482e3039413682b1055e05c419b8284831b037c0eb82130a9903962d780e90b56003407285a5045a0d6c1e4818d083a16a20c6c3ad085a1302072c0e90b560ad415783ab01ca16a4206848f06720f2c1fa417181d210342d54127875609bc090c28506821244206400d801a03d62d580e9883616ba006c0e50b520e8400685fd090e0e32072c41d0b5d003615882b5070d000e00681710a0e000c27481210dd6174410b82150a76154c0a686ad01ea07340c280e901ca0ff423a412187da000c2748171042e085429d855302ca03d2001c1710a0e003411a853b0006142c2a9400382e2141c0068121024e06340cd84fd02521b6c12f8003070a114c0b2823c824f02ac03f812700ae09041524121831a05c4283800d0336048427e8656831b07340064171831a05c400681cd0496122c063863b0282053c055845284970634006848d0acd031e2458169018e18ea029c40300a506360b8800d0aa61bac2e882130a761bdc03b8095012216d4272832d0996172c341859282e313a40b883ed09d2003410b853b029a161207ac00d098a1bda074c23307b603d40c640038006022c02280e88463079438041718dd6133c2e8400d801a174a0a5c14302ce0a0c302400d883a003203cc1dd028607e203ac2310d250036006813d00ea14ec37585d10b9e14841e881550b9601461d38636801b003403a853b0b9e14841e8805109d2052c0b8824b00f216d2030c399074205b41df80610709092e3a681f882e301d429d86eb0ba201440b884e88297003403a853b0dd6174402884e9098a052c0b8c1d9099d052e03a81f90a75003600680750a761cdc31682250acd014603a853b0dd617442908171011a025428385b5065a01440a585cf04330f4410c8412829701d429d817101220204229824b0b960d7c0a5809507720a9a028c0750a7605c4048808108a6092c2e585d305b6173c0b3805085b701d429d8171012a16d40468507065a1bac2e8852107a2104c24f860f0146164a125c52107a601d429d8171012a16d40468507065a01dc2c9826f08b20b6a0b8c07502e214ea0cbc12f0e8905c62b3802d83b600b20b7c1d90c76067424583850d62033a03ac5d30a16154c03a816d0dda159a03ac0750ba212c428585530b260e940b785c1081a121c2fe85670a4a0e2a0b7c71f0acd01d624b85930a16154c258845b0b96174c0b780750c8616d20b7c3070ea20bf203ac2d10ba6116c2e5850b0aa604e42e0856703c2196c1e280a502c6129406f828d049605c40b7870f032e01d2252c3a308ef09fc23b445b8a420f44258850b0aa604fc2c985d30a6216d42b381e1049a196c22d8749014a12942e0453186f612d42e085ff0ace14960b181e1078912c625883ec85970b2c008451d86be09aa1d9c37b064e1abc1d9450b84260fb637585d080a3014406f83ec89db189c04a830b03ee07ec20381dd004e0b9a16fc2df03f113960ee81df08a5057e0ec815e899f08542a944c9807a12ee1c2831880c7101c245812f04820c6202ec1650cf611a412083850caa122c02e806308d912de24580d4896b00c430a423b84760872201c403007a0e12258c21709d112ae0578056894b09fc17883430ac5004e3138012813f074c23640018002027a013c001004d006e000801a839700040e5445d800211721d8c0010761122e00087208907000438d438f80020e3a032c00100c911e600084ba88eb)) (q (ReplayFast.packedGroup 6 0xf3437081630bfd02de319827280db002c0558001083601b40ab814506f901b60058063000e106c18580a5000204f403685db0b7e09fc17883430dc901b6031800b015e0d840eb80ab000204f4003833f0b861c44137839f0a720db423986030d0a141436d82d680c7002c0578001027a001c063806d0006018c24580c102d202dc2c381cb04a6106c05c85b30b8a00242e140b7818e01b409783850016030403180ab000204f400385c7063219ec378802702ae0b9c05b85d8818f000400c803d03020e1420886f1063102de06985bc80db000406b8023001602bc1b080ab000e02dc063844d00da1952063c001082205e4061c6ed05ad02e61de85be816f107435b85e680db11340a28098804b00040bb803d070a083a005c54f05ad000601280070002002c0b18169091602dc03680b90186107425f841b014a178c252859a81870004005816302ca05a400e8025091602dc03680b9000e179c365870d0626161c28885db06520f2c20984990bfa19742ce40b98b8e106c2e440b781661c8c0b9408784fe0e9405c406d800e00040058169003a021c05b80a5015e030c1b0818b073201b413f80b98de61cd2036c00b02d202dc000801d015605941ab80930002002c0b4801d016e030c057836103160e64003808702ca163c05580a500ee103424384890de617e41ab808b00d902de000800b02d2122c01280b6810f021c000800b02d2122c01280b901aa02cc2c840b9807a05cc2c840878002002c0b4848b004a021c05bc4c901a9021e00383a50002002c0b4801d00ee059405580b307fe1c6404985050b661034029c16f09110076245819709560342005c02508d213240c140018002002c11c82d68017000401280070cfa002c0b18087014a02bc06583610316103c2cd836103160e6420784770b8d002e234820f0196060a000c00100a6002c0c68235003a097c1c2803d0306062c0b282050732033c03b840d091217e418985bf0c121442036c60901f5007601280b88017102c000802500160d840e98469015e046c0b9816502f6033c18280930189002e00580530816000412f8245060d002e02980070816000401281d50d3e10741c28243007a060c0c58165040a0ee420080cf08da00740628031060a11e403680b700160a7408681268173074c12c831880a7009412b867d0816014c1688305031a08f42ce80658cfa001c032840d090e122433786010b9217942c4829504fe0aa415882f108be0412029c02504ae19f412d80070816014c05c80cb0306062c0b183990132107420684870bfa17242ce865d0bb50316041837c8173095c043c0250415014e12b825b004a014c0c5803d0631014e01282570416014c1dc802504ae19f412d840b0002001c05280ab015e032c06281830192058c0b480b9046a031c043838101ba0d7418380e5837e106206ec3150261031e13b845c80a70ee401282570cfa096c003840b06e2014c05280af0196060c0b1816907d602e411a83070812106416381308173163c2dd84a50b65014e20584bf060e08d42df4025800e10140ec81e503c2078c02980b90306062c0638169040607fc1cc825f01aa033c207802501ba0ee41c083eb01ca199c2b240e581ca06342f38077081a12240b783130a2105be19680a081cb0b4403b8307060a1c9c074862b08d608da06ec40f03c2001c0b082d700ee0e6407481e103c603740f280e482c308f404c40e58c3a024c2df40dd881e001c20e80988173014c0f181e103ca0764202800706c211a409280af02fa033c05c841b004a0dfc06e4025804a10f206ec077039a075406e8093069a11241b2842f07cd037603b852f039a07542b680dd0b6e17641d080e503190376217839b0a3e14a406e818c81730d840928053015e033c03b846902fa07340ea81d9080a001c05c802506fe17942a285db085e14aa05cc1d3061d014e0f281e30076013e0f0861c800f05b41d8804f030600ec01e8325070a10141c980af0166015c003830e809f0ec4027803d03020e5c192404f8762014c0b680b9009e05840ec83bf02de050c0a98673048a06ea0b0c161077e0914198857083770e5413581c50705058605c812f009a101c0f281e302c202cc1c980cf048a008c14f8299001505860f181e5080a02e4097804f0762014c0b6838302c2091410081c5019e008c1ca4161880a05b41c181e503c6009c05c812f009e0e3c0f882ef0762014c1c9825f02c211b40dd80d700460e5414781c5050206320ddc0c504960c1414082a1090102e61c781f107320bbc1d8805306620c941c28405080e07640f281e30726009c05780b300ae001c0dd80b90bce097c09e840d091218cc1be814f060e08dc2b4856104820dba05cc3b100a602e20ddc38f03e20e6417780030252030400082e70bce103424485f90d52144205cc3310ad901962f483a5076e0bbc12a8065041a0efc09c803d037602e213bc15704ee0f72134c2c904d10d36041849c866f076c11284508667089428c42f98a5a0be427c424184da09bc2df82350482194a198c16d0dd903860f4823b01c2015a18dc213050f15140afc15f0ae2089430f86630a9e01a436e41c98e1a179a0b9c3850d66110a0afc15f09e605cc2df828706361444117852b03921c3437c86ca839307242ae431b8c2218c436e875b06f9072634784f282e7) (ReplayFast.packedGroup 6 0x1d6c1f7403784c20a2c01b40518002152a026c1ed0dd2136a011c00b0ab5007e00f80230a3d00e61948698803f007c01c8512801b047408b800c8073145c0ed82250c6200e40fb402f857e0fd40d6828900b200a421a8049014e0bca016c3c906ea0dcc0e083f48047008c289801f803e1454109802e8047008c03b802d09ea131c356849b0e8100b60118077005a0cb4026802f00a20ab2011c02f003e145401183230142122420682130a260144026c1550099014601785230756146a011c02f003e1454029802f047a149c011816f0912028c28d4023804608f42938051005e007c28a84f50e060172028c02f027a0144090405d842a135a029c2130a25013630f8516804701741e58523005e008c26b83c9003e1454109851302420134381838d00a613d202ec527083a14aa026c12101fd008e00f8515042a00ba00fc04d0a360194017801f0756048200fc02f003e146c032813d00ba10342448633047a0484293826f06dd007e28d806500ba14ac1228137003e144c0ec84bf0046018c0ad8523083a00242934063803e018c2894023804601a41b24065809a018c320405d803e144c28f805d00c7089428b405d8c6200e4331404d8a26007e0178217003d00e6308809d06c900be294841b0a55007e00084d68033184431887130e9e07ea005c5e7003e0764061816900ba091400c800b040e105416b822508e20adc017400b80720064026801f03b212fc061818d00161b04098802f053a19e40314039803e030c0b481d9097e015c085802f05ad006620e801f0072091400c81d905ae089410d4063801601b200fc0c300ba00e400584f100c616f42f38245083a007c032818d00fa013406e8131010e12bc17e8628810f0b1c25f86f105fa0b8a032c0c30bce05a402b808702220192043c00b0072017406185e7083a13c400f824500fb0064036c0650d82088c16b40658cb60b5a00fc2450bee05a4032825f07b6007c16b406580ca089c16b4065848a178c0b4818d00ca14a41e8850f019a166a031c5e702d203040c6824500c6019623882d680c7150c278807b0646028423185e30a1e10ec2cd405d8b3600e40ea81cd0a520d840de805d03c20b5a02ec24306aa171c13f85e307460f442f384bf014a1bcc23d85ed0319013e07981c480730cc416b4025892a01f4305401f849a078410d821d021e006200ec1c30e7100660db8418800700ec36a40018006000400c818100b900660008003004a02cc05580a50032001c086800a80070004003801d018e000c05986730cfe00c4031806d041e18e420382ff00460b6c12282990291000e00e80c706c206241cc800b010e000c07a80650016021c001801f00da02ac00e80c706c206241cc800101ae04a401c815502ae11241f7840d0c46125201cc01f010e001c000813d009e107401c85c880cb00040a2800b010e007c03680a5003a031c1b081890732001c205813d013210742068487091219bc31980650df60bc2032c5c30d12164201cc3bd0b39000e00e80c706c20624005840b0002001c0828001003e000c06b802300da02ac0038087027a0ffc01c83e701a60d5a01cc0870002008c055801d018e0d8416881550d8a1b6c30e401f803a00e4118801e8073007406383610312021c168800b0816000400381450071013e00e80c706c2062400580070816026200fc01d018e0d840c4800b010e0b44003840b0002007c0ab8039860a058200fc3ff003a031c1b081890732002c003840d090e19bc00f80a505e209fc1ab401f841e09141be401d803e00040b4804f000e02cc0b280ab014a002c00e80230219007e005840b010e0b440008175009e02cc1028165015605a405780570da2122c101801f060a063200fc00b08160004183824b00ca0d5c00f8038809f04b4031820b0002008c0b281e5009d021e05b811b010e031405c8436818b02dc043843f0916002c20580010046007c031801d015e02cc1b0805700720c141254087823610fc245800b0002001c25a80c50046007c03180c9014a02bc1b08057031200e41028087083a0a04148829302620392043c5c9010e167208dc001026611a432a40c7848619d2062c001018a05d423440c58016001c0638357074a046c11a843f0916000409e80c5048602bc12f806303e601dc224840d0cc2124a062c0c7000e12d41ff8299072a0d5c0058131010e029403180c5083a0914072411b818e001c25a843f0916002c0368389014a0d8432a810d86ae021c1ff40fb861a1b4a05bc0010016102c00380b7017204340ab80fa821b0004005840b000e10dc0a280fb813210742df40b983ca02ac25f85be816f02e40008179018e03ec05b86ed0c3902de0058007081600040a081450286026420e852b0bb602dc2a24105828a058207dc0070172002c205800102a6055c04c841d0a8a002c20580070002055c04c841d029e176c29580b78c9202dc24440c9800608d406b40b98002163c06380c906ae055c05c40c98002051405c40c78156020c03140b9800e002c2058099083a1672036c63b096d002e036800b08361672036c00b0b35018e31d848b019d002e005871f05ad002e0008007001602ac057836100c6032c036871d0172113432a8099018310742f340b980da002c05580010e3a17642e380af06c204f4003814f0a52179c20e85e30132)))) (q (q (ReplayFast.packedGroup 6 0x14cc053806b028706f4297812901e104ee1e986c680db01f40ad806101da1b4c237849f0dbe0184369846f08fe056c09480b70b3601b40de82d701e3046c0b140ef80da166a076c103002503a619980e9011901ae1e9806a81d304f436340e589da115a064c0090b3502f6045807f089902ee19186c8816b082405d820e811f059c3a7408780161ba202cc151004a06cc02c40818cf20392034c3cb0d91009e013805680c3018429e80b7011e1762013c10d0182059410f81e901e203bc0768481004e02e2030c061044a15a2030c061010213aa023c15d008e021a030c15b016a04ec2aa81d903f204ec2aa812d0cf604ec2aa81d9025a082c03480770206175c05a80b70bb20f9c04e85b700c203a205ac13b0aaa050c06480b70bb2040c09685d70abe02f40b48175071a02d424486010dbe0ccc095825e82e704b405e41538476036c02b413b817e02dc09d85d88287054c0a183e682cb05440b2408d811a07ea0b8c215098505be2f480130bb20ea42cd416d83d2079c22441658182086a0b1c15f04bd052601e81418292050402b4161842a138209dc21509d5041614d813a811f085c109808f09d504060828101036e086a080c105004903ae06d811281cf03ac07340538202014a07ec0fd00a5048e09180528087010c0294045808a014a045c08b00a5025e04b805281db03b4029412b8256014a094c12900a5057e114805280ff01fc0294085810a014a046c08d00a5011e023805282bb0cd402940f181e2014a06dc0db00a5036606c805281df03bc0294025883200920adc18d00490566167802482af0d1c0124151849e00920a4c249004905061238024826f0d14012412f8692009208fc2d30049046e11f8024823305740124105849a0092081c41d004901860ec806080570a34015406d875201b2002c3b900090316025812e817b07641df40b788360092050c3e304ba009204dc48b06060c7c241409985260c22040c2bd010207ec0a1862707cd020615e80810c620f9a047c0010aa9021e081805280a3084c028407d814a150a03dc1c704bd017601d80d7019e0bd42f9403f820a034c05c40358136014a017c03d016e02f2012c4d102be151401a803f0bce10842f2821109e600942df861706f60c2c2ce839907761c5c38685db0e5e00bc2e482c505f615d4058814905220bdc188402f857e09fc25c826d04e20174209858b0932127c250866f06960ce4017405d86420ca41758033811e014a012c15f0a8a00d410884f3007e179c21085e500ba0c8c03d85db07660eec14b859d0b920e8c15f827f0066111c029826d004a04f436681ee80f7017401f81870bcd017601f81c8809f03140294033807e179c21085e50012176c15f8323052e0ecc2e4812904fe00cc223841304da0f241e8811a807f0c6c01ac0350282157400084f3026e004c2ce82bf00ba057c2a284d10b7e0c8c03d80090142176c231847d0b0e00e430c811f06a20264151805302320e8c1768087058602cc03e403580ba157400084f3026e00d40b681f1007e1af40cc804f065d00d616881590282157400084f3026e004c2ce82bf00ba054418085c9082e12f401a815b02ae014a0adc0cd0ae60f3c01b41598282157400084f3026e004c2ce82bf069611940ab803900a505462ce805d0282157400084f3026e004c34d80cd02a1055e2ae86a30ae105462b8814f8d46014a02ec15f00ba15120a6c001013105060af85450e1a01762f386950002157202cc1b9030500b6136848f067212441a0827d0059014e02e850300b2014c27b407d855e118202ec07d09aa13ec02c84f7029a01742878225028214241e584ff01460544244407d89f601f402e850f042a053a0a8c6330bf21a2c37f8686829f0cc427c414d8a1a1074288414781221ca20a0c6a70c4e1c141f7407d80b213dc199851100fa1074286407d80ba143c288818d0646016427b838d0912028439e84fa80b3017402c850e80a70ccc029402b81be0c9c015807d062d04de14384210d2d02be16f837e80eb02bc194807509fd04ce2548001096504c606481308187030c3094131809607d200fc09504f5000e001801e80bf066c02f401d803a007a097c159003d049e0b8801e824b0e4400f412185c2007a08ec147003d046e1eb801e801f003c00f411188aa007a02dc05b003d043e37b801e821b069c00f410b890a007a082c423003d010e021801e81eb066c1f04045808a007a079c1cd003d03960d2801e808f011c00f40dd8346007a06ac1a9003d034e0a7801e8193053400f40c58466007a025c22f003d004e2b686cb0bc6004c277804b0662193a009c0c500261502025c6cb0bc6032427780d300961502069c0c909de004e2b682250025032636585e3019206442eb856d042e150430f813d029a007c19d8636819315b436585e3042e0cdc2a040c782aa10ca009c2bd0025006e00d801e818b1b2c2f1804b8002012a009c6310025030e115801e80ab015409284828183063c00f40b98342007a05bc0d500d2035a059c3fb035a0fd2057c3230b1d02ae0a8801e814f0eb405186b90bd9029620d854481330a140b682e4810f0f241e881d1003d01f61e0819280db0f2c2f64065844e007a031c26506fd017e02f8195036a067a029c63100a5017620d851080b3085c10984d5000213e2029c6110e86) (q (ReplayFast.packedGroup 6 0xc8c35a853300660104022c1030b2a004a020c0650a5d00ce29980070a6e006424580890206004c0518491091e119c19c8033007f03cc055810b0292062a00cc11f003100d6094811b04be0d84058812f01d500ce29983230a5e046c081801307a20eb415f83f501420d42015c00700f20234047802502d6059c023848b04ca051c048808b00760c141b080b1019d00860b3805a8023001c04480ab01e6027c008818500420a4c0404011800e0224079809f011609e2003c02b06f6001c008401982d6021a008c15b009a00cc00c81ed002200d403c8089009600ac01f8041023e011401b848b01360c7c134813900de05dc0678071081100fe044802b00f2064c0cf83e9027205ac04d40118022013201ac02b00f2046414180990326067c09c8303058a15f4082805f03d6020c16682e7026e0274352803f078d004604280790112012c039804102b20114134840900ce07a4008828f01ea00d2042c119050601ce03c819300960fa40398138806700cc07b80188067013408d8103003200ac00980330dbe127c30780a300a100ce044802b00f204a40af803304be04e4037819302ea0102039c2670af9013601580790112012c05580f3009a062c0c282c7007a05ac0b384090282015c245829900e601c4031c1570225001e003802b816e007c015402d805a004a020c08900f2021402383c1008203d2026c04700c60042015c04d0033006405281f10d7a009401540098a3a002204cc0990011030e19b8008815f02bc004402b8056002205dc0c7001102ae0558008816b0cac004409f8242002201bc71d0011009e0138036800b0014004409d856a0022047c2510011023615c8008811711040044089845a0022043c3af0011021607f800880f3037c004406f86c60022034c2dd0011003e007800880c704440044061854e0022008c0110011016e1b48008802f005c00440558c360022029c4510011012e3348008808f0dfc0044045828a0022020c275001100fe1bb8008806b0de4004402d87720022012c1550011006600c801f829a002200cc0250032007c004809501be08b4334815504a201e4031401f8012037c116866902aa15ec0b3801f089d009600c84d9005a056c03e8533004a0ca408185950a8100960048533045a01f406f80330272064c08c854107a20eb4012403380120c0c019812900aa03442418361015a05ac1b4402d82b6002403e805b0a66150401680a28033002405f80df003201f4116866902aa137c0fc808f0af5006601f803502b606bc00c83d1019a08542a5401980960062016c0090a66049c09283ad057e00b201fc00901be004c116803f00fa19a40aa814b09be1d3c0fc403f801208b400980bf01be1ad410a866902aa052c2618089089500d610a82f8804f0d9c00440198c221d0408e81f503f6007c04e8170801b084c099400982b6018400c806902b6003400c80090096018408185e900260f2c05d8027006a18443a340278096043c0428097023a10da00cc009001a012c061815b00c200642de81030bc6030c064400d82b60034194802700fa018408180f90a81007609680f300ca153c0f083310cda097c0838101063a01bc073400d80120034013804707e6013c05280bf01e61ba4096814f0116042c091812b00ae0a940b480b50cfe112402280d3007e035400e83c305d201041ef86770556014a023c1030a81009e0068217001a02dc043400d82b601840138329008e0032034c329008f03e4076400d804e03b4004815b065201841e584130946119c2508339016e1334023859b01de0afc059800d06a5011e1f9816e804f00240ad80690206011c27380f309ba013c08d802704bd011e094804f011a04a40278046811b159408d810a808f042c0198141008e0a04021809e804f046c02781230256009a034c06102b60c8c04680e9020601a400940e9820617a2046c06102b602dc074408b825a19ea035c21505b10026004808b02b6040c00985e903621b7a004c00900d605cc030808b03da056c08180130bd20f34046816305f10236030806b0206004c1e6808b0bd20ccc046813d0c6d022e0358103002602dc04585bd02a20062045c15b01920182035c15b01f6018404581030bd201aa045c0fb027601841e9840b020615042f4802502b901760a7852e804b04a4000840d091e0ce4297811b02be01ec12f81bd03a60fdc070815307c605b4012808b00b904ee030813f01f6040c2f4817f002503ee03e80fb016e018409f815b07a6040c00986df093e11bc0b7836a81f702dc072806107a6056c09480fb0b7a00cc081859b02de004c15f82d70236057c12f81bd06c2162c06d832101f903ee0ad806101d3040c0648012801303ec030839d02b601ac0ad80fb00c20024074810300260f341ce813b027a05e419981ed03f602ec17c8035029e15920bcc061073a056c0b1c215066602ec27380350c221cea07dc0e90012056c081801301f602dc27886df093e10c416b8225095a00642de40fb866602dc11040e98012056c03080e908160e7407d806b02bb14bc0a786b481f704fc09d40e9801202dc072c00b0d6901b6199808c8013056c0048103002601841e6839d00da01ac0748060801301840ad806d0206004c07d80b7001216f40728151844a0b5a07dc0b70b3501b60ad806100da0e7407683cd01f6) (ReplayFast.packedGroup 4 0xae00180a309220d0413184670912180424385fd057e0e84194860705820d4c1a882b1022e117c15982c303560f9200fc0ed0d6a14cc051849108ce122430082bf003e0f4436f8143014d00860de80f0803f006c19483530a5e045408d80650215006e00180f3015604a4027810b028200f40218183039e02e200cc6df0025005e06281350261004610c8003816e007c001400f812e04d2001c15b002e000c003c0c305ad000e00380170b7a01f408185e30d6a000c084849f0862125400b81030bc6001c2de86b50006042425184670b360c8c15f8351067a003c12d801100fe008405e40118112022c00c848b002e001c0088139060a01bc01780d102ce015c054844c802300642458483003600dc056819d0021006e00c848b0112062c034808b007a032c0b3844d0023050402b80d90225003e00b81030bc61ad400c848b0006001c2de8109093e10c4191800f02720c1416a806f005e01dc0a082bb01ad003e01a82d680070064245808901e602ac01f818b00d2000c0328257007a059c226801100ae003c05480e300c5005e00d8089018600ac2a3808900f200940238017066609b400383290596129c03580ec802f014c02a863103be005c132401b800e00cc2a883230a5a001c2a880190d6a122c00d80450a9500ce00382130a6e))) (q (q (ReplayFast.packedGroup 3 0x119c0018329017e0afc1d184cd06a60d4416081170036125420b84bd002a009c01483cf086a02cc024401b867a171c30684950b79002e00583d1003a0b5a005c00b0035007e07980ab02360194085810d0916059406081e901ba087c22680b500760c7402c401d800604a42cd82bf0746046c0af807b04be06f41b081d30b16036c0a980e106420c8c07e81e7089a024c2de400d81ca0006001800d01da0fcc000838d0912180400f80210dbe00743354021803e0034000814f0cd5007e00180ed001a00041c6849108ce14cc26c82bf00720172006c0ed003e1ad405f8051001a00ac094801b04260f442a38021014d) (ReplayFast.packedGroup 2 0x36076815b00d605842448491057e18042338001001600e436f873e801700041998055001e014a004c017000100160018001011e0094009802d000a0024023806104ca025405d81dd015d000605b815b0006003407680010b3601f4018800b0036005436f401b803e0b5a00ac49f0942128c1a584310672)) (q (ReplayFast.packedGroup 1 0x103424486010032002a003c001000a0764098807500221662002c005000e0002002c15b001a0014000802500da0ca40088008801b003400080c30a8d) (ReplayFast.packedGroup 0 0x2b602dc00281fd0046040c0018001000a07640988007074a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446112 : (runProg 5 (evenMask 217) (s2446112,get4 s2446112 0) p2446112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h61 h62 h64 h84 h92 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446112 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1379,(R u128 Z2902 128),(R u65 Z19 65)⟩,⟨Z469,(R Z1813 u100 100),Z3829,Z469⟩,⟨Z703,Z2252,Z3969,Z703⟩,⟨(R u84 Z1012 84),(R Z2592 u122 122),Z4093,(R u84 Z1012 84)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1498 u125 125),(R u128 (R u96 Z3308 96) 128),(R u65 Z68 65)⟩,⟨Z490,(R u101 Z1933 101),Z3877,Z490⟩,⟨Z785,Z2329,Z4010,Z785⟩,⟨Z1123,Z2652,Z4116,Z1123⟩⟩,⟨⟨Z285,(R u96 Z1584 96),Z3569,Z285⟩,⟨Z573,Z2031,Z3922,Z573⟩,⟨(R u84 Z891 84),(R (R Z2406 u45 45) u63 63),Z4030,(R u84 Z891 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u101 Z2729 101),Z4140,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1666 1) 37),Z3757,(R u71 Z366 71)⟩,⟨Z637,Z2161,(R Z3948 u100 100),Z637⟩,⟨Z915,(R u121 Z2525 121),(R (R Z4053 u29 29) u100 100),Z915⟩,⟨(R u121 Z1274 121),(R Z2803 u126 126),(R Z4161 u63 63),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1389 u92 92) u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z25 65)⟩,⟨Z476,(R Z1843 u44 44),Z3859,Z476⟩,⟨(R u71 Z739 71),Z2262,Z3974,(R u71 Z739 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2616 u49 49) u59 59),(R Z4101 u63 63),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1529 96),Z3328,(R u7 (R u1 Z89 1) 7)⟩,⟨Z520,(R u101 Z1938 101),Z3895,Z520⟩,⟨(R u96 Z796 96),(R u62 Z2345 62),Z4014,(R u96 Z796 96)⟩,⟨Z1128,Z2659,Z4124,Z1128⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1589 96),Z3654,(R u7 (R Z317 u5 5) 7)⟩,⟨Z579,(R u121 Z2100 121),Z3930,Z579⟩,⟨Z897,Z2427,Z4037,Z897⟩,⟨(R u84 Z1215 84),Z2753,(R Z4146 u63 63),(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u65 Z1703 65) 101),Z3763,(R u65 Z415 65)⟩,⟨(R Z651 u69 69),(R Z2168 u122 122),Z3953,(R Z651 u69 69)⟩,⟨(R u84 Z948 84),(R (R Z2562 u49 49) u58 58),(R Z4059 u29 29),(R u84 Z948 84)⟩,⟨(R u121 Z1280 121),Z2837,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1397 28),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u65 Z33 65)⟩,⟨Z480,(R u101 Z1891 101),Z3863,Z480⟩,⟨(R u71 Z749 71),(R Z2271 u100 100),(R Z3979 u63 63),(R u71 Z749 71)⟩,⟨Z1054,(R Z2642 u123 123),(R Z4106 u100 100),Z1054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1538 96),Z3337,(R u71 (R u65 Z127 65) 71)⟩,⟨Z526,(R u37 (R u7 Z1971 7) 37),Z3904,Z526⟩,⟨(R u96 Z803 96),Z2368,Z4021,(R u96 Z803 96)⟩,⟨(R u71 Z1163 71),Z2675,(R Z4131 u63 63),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1597,Z3665,(R u71 Z327 71)⟩,⟨(R Z595 u92 92),Z2117,(R Z3937 u63 63),(R Z595 u92 92)⟩,⟨(R u84 Z903 84),(R (R Z2456 u44 44) u64 64),Z4041,(R u84 Z903 84)⟩,⟨(R u96 Z1222 96),(R u62 Z2768 62),Z4150,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z427 65),Z1728,Z3780,(R u65 Z427 65)⟩,⟨Z682,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3957,Z682⟩,⟨Z961,Z2568,(R (R Z4064 u29 29) u63 63),Z961⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z2856,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1487,(R (R Z3263 u123 123) u125 125),(R u65 Z64 65)⟩,⟨Z484,(R u101 Z1898 101),Z3873,Z484⟩,⟨Z765,(R u101 Z2311 101),Z4004,Z765⟩,⟨(R Z1075 u69 69),Z2647,(R Z4110 u100 100),(R Z1075 u69 69)⟩⟩,⟨⟨(R u84 Z179 84),(R u96 Z1580 96),Z3384,(R u84 Z179 84)⟩,⟨Z538,(R u101 (R u71 Z1997 71) 101),Z3914,Z538⟩,⟨(R u65 Z849 65),(R Z2378 u126 126),Z4026,(R u65 Z849 65)⟩,⟨(R u71 Z1174 71),(R u84 Z2686 84),Z4135,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u128 (R u96 Z1641 96) 128),Z3713,(R u7 Z340 7)⟩,⟨Z626,(R (R Z2142 u41 41) u58 58),Z3942,Z626⟩,⟨Z907,(R u128 Z2478 128),Z4046,Z907⟩,⟨(R u121 Z1265 121),Z2791,Z4155,(R u121 Z1265 121)⟩⟩,⟨⟨Z453,(R Z1760 u100 100),Z3820,Z453⟩,⟨Z693,(R Z2219 u123 123),Z3963,Z693⟩,⟨(R u84 Z1000 84),(R Z2588 u122 122),Z4086,(R u84 Z1000 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2884 u64 64),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1381,(R u121 Z2942 121),(R u65 Z21 65)⟩,⟨Z470,(R Z1814 u100 100),Z3830,Z470⟩,⟨Z704,Z2253,Z3971,Z704⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2593 u122 122),Z4094,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1499 u125 125),(R u128 (R u96 Z3309 96) 128),(R u65 Z69 65)⟩,⟨Z491,(R u101 Z1934 101),Z3878,Z491⟩,⟨(R u96 Z787 96),(R u62 Z2341 62),Z4011,(R u96 Z787 96)⟩,⟨Z1124,Z2653,Z4119,Z1124⟩⟩,⟨⟨Z287,(R u96 Z1585 96),Z3570,Z287⟩,⟨Z574,(R Z2058 u100 100),Z3924,Z574⟩,⟨(R u84 Z892 84),(R (R Z2408 u45 45) u63 63),Z4031,(R u84 Z892 84)⟩,⟨(R u84 Z1209 84),(R u101 Z2736 101),Z4141,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u1 Z1672 1) 37),Z3759,(R u71 Z367 71)⟩,⟨Z638,(R Z2164 u122 122),Z3949,Z638⟩,⟨Z917,(R u121 Z2529 121),(R Z4055 u29 29),Z917⟩,⟨(R u121 Z1276 121),Z2806,Z4162,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1390 u92 92) u123 123),Z3052,(R u65 Z26 65)⟩,⟨Z477,(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3860,Z477⟩,⟨(R u71 Z742 71),Z2265,Z3975,(R u71 Z742 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2618 u49 49) u59 59),(R Z4102 u63 63),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1531,Z3331,(R u71 (R u65 Z115 65) 71)⟩,⟨Z522,(R u101 Z1939 101),Z3896,Z522⟩,⟨(R u96 Z798 96),(R u62 Z2346 62),(R Z4016 u63 63),(R u96 Z798 96)⟩,⟨(R u7 Z1135 7),Z2661,Z4126,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z319 71),Z1590,Z3656,(R u71 Z319 71)⟩,⟨Z581,(R u121 Z2102 121),Z3932,Z581⟩,⟨Z899,Z2430,(R Z4038 u100 100),Z899⟩,⟨(R u96 Z1217 96),(R u62 Z2764 62),Z4147,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z418 65),(R u101 (R u65 Z1704 65) 101),Z3775,(R u65 Z418 65)⟩,⟨Z652,(R Z2169 u122 122),Z3954,Z652⟩,⟨(R u84 Z950 84),(R (R Z2563 u49 49) u58 58),(R Z4060 u29 29),(R u84 Z950 84)⟩,⟨Z1282,Z2843,Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1398 28),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R (R u65 Z34 65) u69 69)⟩,⟨Z481,(R u101 Z1892 101),Z3864,Z481⟩,⟨Z754,(R Z2274 u100 100),Z3999,Z754⟩,⟨Z1058,(R Z2644 u123 123),(R Z4107 u100 100),Z1058⟩⟩,⟨⟨Z141,(R u96 Z1540 96),Z3339,Z141⟩,⟨Z529,(R u37 (R u7 Z1973 7) 37),Z3905,Z529⟩,⟨(R u65 Z840 65),Z2370,(R Z4022 u100 100),(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),(R u84 Z2677 84),Z4132,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1598,Z3708,(R u71 Z328 71)⟩,⟨(R Z596 u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3938 u63 63),(R Z596 u92 92)⟩,⟨(R u84 Z904 84),(R (R Z2461 u44 44) u64 64),Z4043,(R u84 Z904 84)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R u62 Z2771 62),(R Z4152 u63 63),(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R u65 Z430 65),Z1737,Z3782,(R u65 Z430 65)⟩,⟨Z687,(R (R Z2195 u44 44) u59 59),(R Z3959 u63 63),Z687⟩,⟨Z969,Z2573,(R Z4079 u100 100),Z969⟩,⟨Z1331,Z2859,Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1495 u125 125),(R u128 (R u96 Z3297 96) 128),(R u65 Z65 65)⟩,⟨Z485,(R u101 Z1899 101),Z3874,Z485⟩,⟨Z771,(R u101 Z2313 101),(R Z4005 u100 100),Z771⟩,⟨Z1076,Z2648,(R Z4111 u100 100),Z1076⟩⟩,⟨⟨(R u84 Z181 84),(R u96 Z1581 96),Z3390,(R u84 Z181 84)⟩,⟨Z541,(R u101 (R u71 Z1999 71) 101),(R Z3916 u100 100),Z541⟩,⟨(R u65 Z851 65),(R Z2381 u126 126),Z4027,(R u65 Z851 65)⟩,⟨(R u71 Z1175 71),(R u84 Z2688 84),Z4136,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u128 (R u96 Z1647 96) 128),Z3716,(R u7 Z341 7)⟩,⟨Z628,(R (R Z2143 u44 44) u58 58),Z3943,Z628⟩,⟨Z908,(R u121 Z2516 121),Z4047,Z908⟩,⟨(R u121 Z1268 121),Z2792,(R Z4157 u63 63),(R u121 Z1268 121)⟩⟩,⟨⟨Z456,(R Z1761 u100 100),Z3826,Z456⟩,⟨Z699,(R Z2220 u123 123),(R Z3964 u29 29),Z699⟩,⟨(R u84 Z1002 84),(R Z2589 u122 122),Z4088,(R u84 Z1002 84)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2885 u64 64),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1384,(R u121 Z2943 121),(R u65 Z22 65)⟩,⟨Z472,(R Z1839 u44 44),Z3854,Z472⟩,⟨(R u7 Z723 7),Z2256,Z3972,(R u7 Z723 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2594,Z4096,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1527 96),(R u128 (R u96 Z3310 96) 128),(R u65 Z70 65)⟩,⟨Z493,(R u101 Z1936 101),Z3879,Z493⟩,⟨(R u96 Z790 96),Z2342,Z4012,(R u96 Z790 96)⟩,⟨Z1125,Z2655,Z4120,Z1125⟩⟩,⟨⟨Z290,(R u96 Z1586 96),Z3635,Z290⟩,⟨Z576,(R u121 Z2093 121),Z3926,Z576⟩,⟨(R u84 Z894 84),Z2420,(R Z4033 u63 63),(R u84 Z894 84)⟩,⟨(R u96 Z1210 96),(R u101 Z2742 101),Z4143,(R u96 Z1210 96)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u65 Z1692 65) 101),Z3760,(R u71 Z368 71)⟩,⟨Z644,(R Z2166 u122 122),Z3950,Z644⟩,⟨(R u84 Z945 84),Z2537,(R Z4056 u29 29),(R u84 Z945 84)⟩,⟨(R u121 Z1277 121),Z2813,(R Z4164 u63 63),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1391 u92 92) u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z31 65)⟩,⟨Z478,(R u101 Z1889 101),Z3861,Z478⟩,⟨(R u71 Z745 71),Z2268,Z3976,(R u71 Z745 71)⟩,⟨Z1050,Z2627,(R Z4103 u100 100),Z1050⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1534,Z3333,(R u71 (R u65 Z125 65) 71)⟩,⟨Z523,(R u101 Z1940 101),Z3898,Z523⟩,⟨(R u96 Z800 96),(R u62 Z2348 62),Z4017,(R u96 Z800 96)⟩,⟨(R u7 Z1139 7),Z2664,Z4127,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1592,Z3658,(R u71 Z320 71)⟩,⟨Z583,(R u121 Z2106 121),Z3933,Z583⟩,⟨(R u84 Z901 84),Z2432,Z4039,(R u84 Z901 84)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z2766,Z4148,(R u96 (R u84 Z1219 84) 96)⟩⟩,⟨⟨(R u65 Z422 65),Z1712,Z3776,(R u65 Z422 65)⟩,⟨Z679,Z2170,Z3955,Z679⟩,⟨(R u84 Z952 84),(R (R Z2565 u49 49) u58 58),(R Z4061 u29 29),(R u84 Z952 84)⟩,⟨Z1288,Z2850,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u28 Z1404 28),(R u128 Z3245 128),(R u1 Z39 1)⟩,⟨Z482,(R u101 Z1895 101),Z3866,Z482⟩,⟨Z758,(R u101 Z2304 101),Z4000,Z758⟩,⟨(R Z1070 u69 69),(R Z2645 u123 123),(R Z4108 u100 100),(R Z1070 u69 69)⟩⟩,⟨⟨Z156,Z1543,Z3351,Z156⟩,⟨Z531,(R u37 (R u7 Z1974 7) 37),Z3906,Z531⟩,⟨(R u65 Z843 65),Z2373,Z4023,(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),(R u84 Z2680 84),Z4133,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1634 96),Z3710,(R u71 Z330 71)⟩,⟨(R Z597 u92 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3939,(R Z597 u92 92)⟩,⟨(R u84 Z905 84),(R u128 Z2473 128),Z4044,(R u84 Z905 84)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2780,Z4153,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨(R u65 Z431 65),Z1755,Z3784,(R u65 Z431 65)⟩,⟨Z689,Z2203,Z3961,Z689⟩,⟨(R u84 Z997 84),Z2579,(R Z4080 u100 100),(R u84 Z997 84)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2880 u64 64),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1496 u125 125),(R u128 (R u96 Z3299 96) 128),(R u65 Z66 65)⟩,⟨Z486,(R u101 Z1901 101),Z3875,Z486⟩,⟨Z773,(R u101 Z2317 101),Z4007,Z773⟩,⟨Z1105,Z2649,(R (R Z4113 u63 63) u100 100),Z1105⟩⟩,⟨⟨(R u84 Z184 84),(R u96 Z1582 96),Z3545,(R u84 Z184 84)⟩,⟨Z545,(R u101 (R u71 Z2000 71) 101),Z3919,Z545⟩,⟨Z864,Z2382,Z4028,Z864⟩,⟨Z1182,(R u84 Z2691 84),Z4137,Z1182⟩⟩,⟨⟨(R u71 Z361 71),(R u128 (R u96 Z1652 96) 128),Z3722,(R u71 Z361 71)⟩,⟨Z631,Z2154,(R Z3944 u29 29),Z631⟩,⟨Z909,(R u121 Z2519 121),(R Z4049 u63 63),Z909⟩,⟨(R u121 Z1270 121),Z2798,Z4158,(R u121 Z1270 121)⟩⟩,⟨⟨Z459,Z1765,Z3827,Z459⟩,⟨Z701,(R Z2221 u123 123),Z3967,Z701⟩,⟨(R u84 Z1003 84),Z2590,Z4090,(R u84 Z1003 84)⟩,⟨Z1341,(R u128 Z2896 128),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1388 u92 92),(R u121 Z2944 121),(R u65 Z23 65)⟩,⟨Z473,(R Z1842 u44 44),Z3858,Z473⟩,⟨(R u71 Z736 71),Z2259,Z3973,(R u71 Z736 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z2615 u49 49) u59 59),Z4098,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1528 96),(R u128 (R Z3311 u126 126) 128),(R u65 Z71 65)⟩,⟨Z512,(R u101 Z1937 101),Z3881,Z512⟩,⟨Z795,(R u62 Z2343 62),Z4013,Z795⟩,⟨Z1126,Z2658,Z4122,Z1126⟩⟩,⟨⟨Z293,(R u96 Z1588 96),Z3653,Z293⟩,⟨Z577,(R u121 Z2096 121),Z3928,Z577⟩,⟨Z895,Z2424,(R Z4034 u29 29),Z895⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z2748 u125 125),Z4144,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1698 65) 101),Z3762,Z386⟩,⟨(R Z647 u69 69),(R Z2167 u122 122),Z3951,(R Z647 u69 69)⟩,⟨(R u84 Z947 84),Z2541,(R Z4058 u29 29),(R u84 Z947 84)⟩,⟨(R u121 Z1279 121),(R (R Z2832 u53 53) u63 63),(R Z4166 u63 63),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u92 92) u123 123),(R u128 Z3095 128),(R u65 Z32 65)⟩,⟨Z479,(R u101 Z1890 101),Z3862,Z479⟩,⟨(R u71 Z746 71),(R Z2270 u100 100),Z3977,(R u71 Z746 71)⟩,⟨Z1051,(R Z2641 u123 123),(R Z4105 u100 100),Z1051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1537 96),Z3335,(R u71 (R u65 Z126 65) 71)⟩,⟨Z525,(R u37 (R u7 Z1962 7) 37),Z3902,Z525⟩,⟨(R u96 Z801 96),Z2359,(R Z4018 u29 29),(R u96 Z801 96)⟩,⟨(R u71 Z1161 71),Z2674,(R Z4130 u63 63),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1594,Z3663,(R u71 Z321 71)⟩,⟨(R Z593 u92 92),Z2112,Z3934,(R Z593 u92 92)⟩,⟨(R u84 Z902 84),Z2435,Z4040,(R u84 Z902 84)⟩,⟨(R u84 Z1220 84),(R u62 Z2767 62),Z4149,(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z424 65),Z1726,Z3778,(R u65 Z424 65)⟩,⟨Z680,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3956,Z680⟩,⟨Z958,(R Z2567 u58 58),(R Z4062 u29 29),Z958⟩,⟨(R u28 Z1302 28),Z2855,(R u28 Z1302 28),(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1410 28),(R u128 Z3247 128),(R u65 Z63 65)⟩,⟨Z483,(R u101 Z1896 101),Z3868,Z483⟩,⟨Z762,(R u101 Z2307 101),(R Z4001 u29 29),Z762⟩,⟨(R Z1072 u69 69),(R Z2646 u123 123),(R Z4109 u100 100),(R Z1072 u69 69)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1551 u126 126),Z3382,(R Z162 u20 20)⟩,⟨Z535,(R u101 (R u71 Z1988 71) 101),(R Z3908 u29 29),Z535⟩,⟨(R u65 Z845 65),(R Z2376 u126 126),Z4025,(R u65 Z845 65)⟩,⟨(R u71 Z1171 71),(R u84 Z2682 84),Z4134,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u128 (R u96 Z1636 96) 128),Z3712,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z598 u92 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3941,(R Z598 u92 92)⟩,⟨(R u84 Z906 84),(R u128 Z2475 128),Z4045,(R u84 Z906 84)⟩,⟨(R u96 Z1228 96),Z2786,Z4154,(R u96 Z1228 96)⟩⟩,⟨⟨Z440,Z1758,Z3791,Z440⟩,⟨Z691,(R Z2217 u123 123),Z3962,Z691⟩,⟨(R u84 Z999 84),Z2586,Z4083,(R u84 Z999 84)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2881 u64 64),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1497 u125 125),(R u128 (R u96 Z3300 96) 128),(R u65 Z67 65)⟩,⟨Z487,(R u101 (R Z1904 u69 69) 101),Z3876,Z487⟩,⟨Z776,(R u101 Z2320 101),Z4008,Z776⟩,⟨Z1119,Z2650,Z4114,Z1119⟩⟩,⟨⟨(R Z189 u100 100),(R u96 Z1583 96),Z3568,(R Z189 u100 100)⟩,⟨Z546,Z2028,Z3920,Z546⟩,⟨Z882,Z2389,Z4029,Z882⟩,⟨Z1186,(R Z2694 u100 100),(R Z4139 u63 63),Z1186⟩⟩,⟨⟨(R u71 Z365 71),(R u96 (R Z1653 u92 92) 96),Z3752,(R u71 Z365 71)⟩,⟨Z635,Z2158,Z3947,Z635⟩,⟨Z910,(R u121 Z2523 121),(R Z4052 u29 29),Z910⟩,⟨(R u121 Z1271 121),(R Z2800 u126 126),Z4159,(R u121 Z1271 121)⟩⟩,⟨⟨Z467,Z1773,Z3828,Z467⟩,⟨Z702,(R Z2222 u123 123),(R Z3968 u100 100),Z702⟩,⟨(R u84 Z1006 84),(R Z2591 u122 122),Z4092,(R u84 Z1006 84)⟩,⟨Z1378,(R u128 Z2899 128),Z1378,Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2446112 ok2446112)
