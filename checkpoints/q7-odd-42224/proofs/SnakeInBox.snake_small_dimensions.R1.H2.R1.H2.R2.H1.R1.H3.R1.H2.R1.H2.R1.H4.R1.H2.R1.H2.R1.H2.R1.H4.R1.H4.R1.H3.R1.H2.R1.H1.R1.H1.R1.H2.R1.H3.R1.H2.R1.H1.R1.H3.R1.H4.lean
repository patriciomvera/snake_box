import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2479355 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 1335331) (lf 8560262142083443769480) (lf 15638257833)) (node (node (lf 95118293049477) (lf 100067101294636) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123428) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 86321931657363) (lf 15033172047) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 8255168603) (lf 17114783959)) (node (lf 86322065875085) (lf 2089143) (lf 436900846807679008) (lf 3211535))) (node (node (node (lf 2483101701) (lf 16107233392) (lf 2483101701) (lf 2483101701)) (lf 2751766533) (lf 1925339) (lf 15906726059)) (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 95119232770189) (lf 50583441129492) (lf 132507192107217)) (node (node (lf 10256777044239291965458) (lf 131956428636256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405347) (lf 6510321693) (lf 68727664902236)) (node (lf 6375596055) (lf 1153027619828400288) (lf 13060772241828601151522) (lf 3227941))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 14832738445) (lf 16980484331)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 9076770979996205891734) (lf 974899)) (node (lf 101715094462613) (lf 64874877337622) (lf 1008927827197264028) (lf 1153061708850118878)) (node (lf 35736342749209) (lf 13490495621) (lf 1099005867595432100) (lf 3342663))) (node (node (node (lf 110510650499205) (lf 138548935098396) (lf 110510650499205) (lf 110510650499205)) (lf 127005875364007) (lf 53331750363153) (lf 69826572574827)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 62125695672361) (lf 729161) (lf 1859763)) (node (lf 7969822190145161576584) (lf 105565532782744) (lf 140202833862875) (lf 3187075)) (node (lf 106113677910173) (lf 57729796874309) (lf 9076843046387410583718) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 11275395112) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 745551) (lf 16175145161)) (node (node (lf 918828892453707908) (lf 109962706092076) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034107016) (lf 712787) (lf 9372026984762365821102)) (node (node (lf 85771907383428) (lf 16107044943) (lf 85771907383428) (lf 85771907383428)) (lf 132504104607917) (lf 14832853147) (lf 16577650871)) (node (lf 121506572181645) (lf 17114259615) (lf 123709890961617) (lf 3326223))) (node (node (node (lf 4630814725) (lf 92369177608216) (lf 4630814725) (lf 4630814725)) (lf 11342749859) (lf 6241787981) (lf 68727060930667)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 130304007577741) (lf 1761367) (lf 141303419347121)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 6241755165) (lf 140754468896988)) (node (lf 1319071) (lf 680003) (lf 15772475619) (lf 3227943))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (lf 10846928735012546469922) (lf 647239) (lf 16175177933)) (node (node (lf 11879456905) (lf 13422362691) (lf 11879456905) (lf 11879456905)) (lf 1433771) (lf 6510288983) (lf 811091)) (node (lf 119307280507017) (lf 12282388647) (lf 1826911) (lf 141304358904033)) (node (lf 53328528777241) (lf 56630687899719) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 53332287234073) (lf 2023543)) (node (lf 10671595675) (lf 11946770586) (lf 140202833862815) (lf 3252619)) (node (lf 123708011454623) (lf 3837319128084159971336) (lf 7584161895) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 15235080355) (lf 1695949) (lf 1080992019110232232)) (node (node (lf 385055) (lf 123156845821996) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 14698602707) (lf 62129856946257)) (node (node (lf 30238650343447) (lf 17046683727) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 1810525) (lf 8389615707)) (node (lf 990879889489084556) (lf 532512) (lf 8302034753247350751392) (lf 3326231))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 11342749829) (lf 7315628109) (lf 68727060930605)) (node (node (lf 5435957261) (lf 139650191573046) (lf 5435957261) (lf 5435957261)) (lf 8707655931444491223180) (lf 4353854988144777773078) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 409620) (lf 139103322218715) (lf 69827243663455)) (node (lf 14966579355) (lf 1728707) (lf 15235326117) (lf 3260721))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 1695943) (lf 132507057627309)) (node (node (lf 14027202705) (lf 1597519) (lf 14027202705) (lf 14027202705)) (lf 1958063) (lf 53332287348809) (lf 2023669)) (node (lf 119307280490633) (lf 9076626847213796245654) (lf 53332690001951) (lf 141304224686273)) (node (lf 35736342700049) (lf 127008023060679) (lf 4353927054535982596134) (lf 3211601))) (node (node (node (lf 6198790635083801870468) (lf 11274936360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372964) (lf 132506252353741) (lf 110620845065368920025317422)) (node (node (lf 172051) (lf 117661166649416) (lf 172051) (lf 172051)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 974903)) (node (lf 14698127515) (lf 2089153) (lf 9371954918371161129118) (lf 3326211)) (node (lf 106113677893777) (lf 110514274869385) (lf 7047274537) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 1695879) (lf 1597603) (lf 1597603)) (lf 2751766563) (lf 1794255) (lf 7449960547)) (node (node (lf 1187975) (lf 139649520484396) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 6241804309) (lf 508967238012370992)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 6241869853) (lf 68727732019293)) (node (lf 2214846487) (lf 17248559289) (lf 9445746396616225063072) (lf 3244321))) (node (node (node (lf 11074183301) (lf 13892780056) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 3288604689) (lf 12885549120) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 122609976533143) (lf 9445818463007429755056)) (node (lf 13745439023113) (lf 30239925518358) (lf 123709890863261) (lf 69827176546398)) (node (lf 1318945) (lf 4899512325) (lf 16443285669) (lf 3342661))) (node (node (node (lf 9740205143287027277828) (lf 117658213859356) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875314855) (lf 53331750395977) (lf 139104127393965)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 5973401625) (lf 2023651)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 105784551419033653416149022) (lf 1157564759124345024)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 131407277777095) (lf 3195229))) (node (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 101716168335497) (lf 123709085524113) (lf 140203907735787)) (node (node (lf 204821) (lf 138551887888456) (lf 204821) (lf 204821)) (lf 132503030849709) (lf 119311374549144) (lf 7986798679)) (node (lf 1286173) (lf 17114341551) (lf 53332690051105) (lf 3227913)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 62129453998121) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 2617548835) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 112711552966797) (lf 105564659515436) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 8855378520966094717072) (lf 131407411994799)) (node (node (lf 86321931657349) (lf 15034081376) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 4501428942933745877018) (lf 17114783927)) (node (lf 121506572230805) (lf 2089135) (lf 436899747296051232) (lf 3244303))) (node (node (node (lf 4630585349) (lf 16912539772) (lf 4630585349) (lf 4630585349)) (lf 3020201989) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 1433735) (lf 12214460470) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 48384015106068) (lf 132507192107185)) (node (node (lf 87421443301523) (lf 138553498501216) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 68725987057741) (lf 8389492828)) (node (lf 423355959239458838) (lf 1597507) (lf 1892579) (lf 3260709))) (node (node (node (lf 1237127) (lf 138548666662936) (lf 1237127) (lf 1237127)) (lf 30239724199971) (lf 8707854109071898083468) (lf 15906726061)) (node (node (lf 11879456909) (lf 131954281152576) (lf 11879456909) (lf 11879456909)) (lf 1450159) (lf 9076798002144061472918) (lf 1007715)) (node (lf 119307280507029) (lf 12416639143) (lf 1135030266232520860) (lf 141304359002353)) (node (lf 53328528793625) (lf 13758931077) (lf 1099008066618687652) (lf 3162443))) (node (node (node (lf 92919001325701) (lf 139648446742556) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 62127843385361) (lf 62129856929839)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 5973286937) (lf 1728691)) (node (lf 7969822190145161560200) (lf 1466523) (lf 123710025195679) (lf 3195139)) (node (lf 123705863954589) (lf 44535120437257) (lf 9076870068535266164902) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 876623) (lf 16175145129)) (node (node (lf 253969) (lf 11543371820) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 745555) (lf 9372026984762097385646)) (node (node (lf 85772108734596) (lf 16107823216) (lf 85772108734596) (lf 85772108734596)) (lf 132503030833297) (lf 14967070931) (lf 1144050110474928310)) (node (lf 720662262378037388) (lf 1144019870683611294) (lf 141302345474265) (lf 3211543))) (node (node (node (lf 9463472261) (lf 94568200896536) (lf 9463472261) (lf 9463472261)) (lf 11611185315) (lf 7315529805) (lf 62129722712109)) (node (node (lf 927837191354318982) (lf 126456051843126) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 52232641470487) (lf 141303419314385)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 1466531) (lf 8389369885) (lf 140754468831452)) (node (lf 14966595743) (lf 811075) (lf 15504007331) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 100066027552796) (lf 22541666164741) (lf 22541666164741)) (lf 10847144907794660253730) (lf 778319) (lf 16175177901)) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 5973401673) (lf 811059)) (node (lf 101715631349909) (lf 12282290327) (lf 53332690034775) (lf 141304358904001)) (node (lf 35736342732817) (lf 12027664488512367419458) (lf 56631493189671) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663461) (lf 123709085556937) (lf 69826438324327)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 6510288921) (lf 1040503)) (node (lf 120407194837147) (lf 1581239) (lf 140202699612375) (lf 3260675)) (node (lf 88521223381137) (lf 3837319128084159954952) (lf 62129454243913) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 8338730055520019054755) (lf 1679555) (lf 1925227)) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (lf 15772000427) (lf 14430134419) (lf 62129856946225)) (node (node (lf 47830836387863) (lf 17047347326) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 6510321755) (lf 8523833451)) (node (lf 990878240020267148) (lf 4362469408) (lf 9445746397716005191840) (lf 3244315))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 14027432133) (lf 62129722466349)) (node (node (lf 2214731785) (lf 12885450816) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907596) (lf 4353827965996922093590) (lf 8892402629997261095088)) (node (lf 118209782210711) (lf 3355738132) (lf 123709890977949) (lf 572024230805094494)) (node (lf 1302679) (lf 1859779) (lf 15906709701) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 1827023) (lf 16980484301)) (node (node (lf 7674638256168252833928) (lf 1695939) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 6510288983) (lf 2007267)) (node (lf 119309428007061) (lf 106115288719529) (lf 69825498701855) (lf 141304224555201)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 4353900032388126785574) (lf 3260753))) (node (node (node (lf 7379382255801213173892) (lf 13892911144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468396903785332744) (lf 123709085556881) (lf 110621361578709332567638062)) (node (node (lf 1946361877) (lf 123158724870216) (lf 1946361877) (lf 1946361877)) (lf 91882494582086001678942224) (lf 119311441666201) (lf 8523800679)) (node (lf 120407194820755) (lf 12953510063) (lf 9371954918370892693662) (lf 3350935)) (node (lf 123705863938193) (lf 128107132035269) (lf 57731273269289) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 14362402902) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020202019) (lf 1925327) (lf 8255299691)) (node (node (lf 1302673) (lf 105565330604086) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 6241853461) (lf 508966138500743216)) (node (node (lf 10256632915856673923090) (lf 138552827412566) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 450611) (lf 68725718605853) (lf 68727664902236)) (node (lf 6375612447) (lf 17248559281) (lf 1859683) (lf 3277089))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 15906480325) (lf 16175177963)) (node (node (lf 5436088337) (lf 13893107776) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 9076798002144061571270) (lf 1007735)) (node (lf 396334361072549908) (lf 64874877435942) (lf 139103322218653) (lf 69826908110942)) (node (lf 18144022470681) (lf 11953832472922519257092) (lf 1099008067021586628) (lf 3211591))) (node (node (node (lf 9740205152083120300036) (lf 123155772080156) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100617059360931) (lf 62128917192781) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 6510288969) (lf 2023635)) (node (lf 7969714099905612644488) (lf 105565532897448) (lf 105785658228184424664121374) (lf 1157564759124213952)) (node (lf 87046200935750735069642768) (lf 44535120453701) (lf 9076870068535266394310) (lf 3244381))) (node (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (lf 128105521160357) (lf 132505178546321) (lf 140203907735783)) (node (node (lf 1946329093) (lf 139651399532616) (lf 1946329093) (lf 1946329093)) (lf 106114751783081) (lf 123159866572952) (lf 7986798647)) (node (lf 144131132739452940) (lf 17114341535) (lf 53332689952801) (lf 3293449)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 7047028777) (lf 3309935))))) (node (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (lf 3422855203) (lf 647245) (lf 132506789404841)) (node (node (lf 918820095555379332) (lf 11543273516) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118005452542083208) (lf 8855446076609906966672) (lf 140203773452463)) (node (node (lf 85772108734610) (lf 15435874383) (lf 85772108734610) (lf 85772108734610)) (lf 132503030833321) (lf 14967087323) (lf 16577781975)) (node (lf 121506572230797) (lf 2089119) (lf 123710025212121) (lf 3260687))) (node (node (node (lf 2483200005) (lf 17046757502) (lf 2483200005) (lf 2483200005)) (lf 10773096719422698307588) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 1433759) (lf 13893025846) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 50583038361620) (lf 141303419363561)) (node (node (lf 100615582834835) (lf 139653010145376) (lf 100615582834835) (lf 100615582834835)) (lf 1499315) (lf 68725987057693) (lf 1153060609204256988)) (node (lf 10805829787) (lf 565315) (lf 1925347) (lf 3309861))) (node (node (node (lf 1368199) (lf 139648178307096) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 1695823) (lf 139104127639725)) (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 9076798001593970114710) (lf 1007699)) (node (lf 119307817394327) (lf 12416639127) (lf 1135028616763637916) (lf 141304359002337)) (node (lf 53330676293663) (lf 918844288368394372) (lf 1099008067021340836) (lf 3195211))) (node (node (node (lf 110511187370117) (lf 94569274638376) (lf 110511187370117) (lf 110511187370117)) (lf 8486285992611741450374) (lf 62128917192721) (lf 69826572574823)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 729113) (lf 1108019663920054450)) (node (lf 1269787) (lf 1400987) (lf 140202833862871) (lf 3219847)) (node (lf 106113677910169) (lf 3837319128084159971396) (lf 9076870067985174806694) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 876611) (lf 15638012073)) (node (node (lf 385041) (lf 13892943916) (lf 385041) (lf 385041)) (lf 11745468587) (lf 679955) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 14967070875) (lf 8523849851)) (node (lf 8117288054694580748428) (lf 1581121) (lf 141302345474257) (lf 3227927))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 6241755205) (lf 68726792478765)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 52232641372183) (lf 141303419314353)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 1466515) (lf 68725718491165) (lf 139104597410012)) (node (lf 10671579287) (lf 1614019) (lf 15772442787) (lf 3326247))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (lf 10847144912193109418018) (lf 909391) (lf 139104396091597)) (node (node (lf 11879587985) (lf 647235) (lf 11879587985) (lf 11879587985)) (lf 1433767) (lf 729175) (lf 679987)) (node (lf 119307817394325) (lf 16577388711) (lf 69825498701915) (lf 141304358772929)) (node (lf 53328528777233) (lf 12027736546106405347394) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 22542605918217) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 1677893651) (lf 13422420040) (lf 1677893651) (lf 1677893651)) (lf 62125695639569) (lf 5973286937) (lf 974951)) (node (lf 10537361555) (lf 1581231) (lf 122610245099679) (lf 3285391)) (node (lf 106113677893785) (lf 114912455614661) (lf 62129454243881) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 1794253) (lf 7449976939)) (node (node (lf 647215) (lf 131952938975276) (lf 647215) (lf 647215)) (lf 11745452195) (lf 14698569875) (lf 508967238281003088)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320592) (lf 68725987057755) (lf 8523833435)) (node (lf 990879889489035404) (lf 4362469408) (lf 9445746397716005126304) (lf 3178785))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 774711505958748292) (lf 14832771277) (lf 68726792233005)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 1062944631225090188) (lf 4353854988144777674774) (lf 9445818464107209818288)) (node (lf 6715326495144419672198) (lf 294932) (lf 139103053766813) (lf 69827176611950)) (node (lf 14966579351) (lf 1613893) (lf 16443580581) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 10469629980) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 1958095) (lf 16980484269)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 35737416622125) (lf 53332287348761) (lf 2007251)) (node (lf 119309428072601) (lf 106115288719513) (lf 69825364451415) (lf 141303419248833)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 4353927054535982366758) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 117659019165736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277372936) (lf 132505178579089) (lf 110621361574202983892762670)) (node (node (lf 1946361877) (lf 126457259802696) (lf 1946361877) (lf 1946361877)) (lf 97318524526761) (lf 123709622395033) (lf 8523800663)) (node (lf 14698111123) (lf 12953510047) (lf 1843297) (lf 3178761)) (node (lf 123708011454621) (lf 128107668906181) (lf 7584161865) (lf 3244399)))) (node (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (lf 3020234789) (lf 1794243) (lf 16040960235)) (node (node (lf 1433745) (lf 12214362166) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 6241689621) (lf 132507192107241)) (node (node (lf 10256777031044749778962) (lf 139652339056726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 417827) (lf 6510321741) (lf 8389607532)) (node (lf 2080595991) (lf 141300197695665) (lf 7181492323) (lf 3326241))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 13758931085) (lf 139104396091627)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 8191327264458147414166) (lf 974947)) (node (lf 396330512580509704) (lf 64874877435926) (lf 139103053652125) (lf 141304358887647)) (node (lf 35736342749213) (lf 13758963909) (lf 1099008067021586596) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 126454307012636) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427555) (lf 53331750395921) (lf 1957999)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 794713) (lf 2023603)) (node (lf 7969822190145161576596) (lf 105565532897432) (lf 105785658223678075989245982) (lf 1157564758318907584)) (node (lf 87046201075363972919820304) (lf 40136939708425) (lf 9076870068535266394278) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 132506252353681) (lf 132507192058031)) (node (node (lf 237589) (lf 14362001487) (lf 237589) (lf 237589)) (lf 132503030849705) (lf 1794139) (lf 7986667575)) (node (lf 3394345040695296950284) (lf 1499311) (lf 436900847076180048) (lf 3326217)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 16175145191) (lf 3342703))))) (node (node (node (node (node (lf 1161964990027153412) (lf 10470088732) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 6644080675) (lf 745549) (lf 128108608430249)) (node (node (lf 918828891648401540) (lf 13087637548) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123400) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 83572884127876) (lf 15436734566) (lf 83572884127876) (lf 83572884127876)) (lf 106114751766673) (lf 14832853203) (lf 16577781943)) (node (lf 121506840682637) (lf 17114259631) (lf 123710025212113) (lf 3293455))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 5436448837) (lf 1941613)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 97318390243469) (lf 50583441014804) (lf 141303419347153)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 8389369933) (lf 140754468897004)) (node (lf 10805829783) (lf 581699) (lf 1859747) (lf 3211559))) (node (node (node (lf 1630343) (lf 92369446043676) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 663631) (lf 16980517101)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 1777753) (lf 1007667)) (node (lf 101715094462601) (lf 16577405111) (lf 1135030266232406172) (lf 141304359002305)) (node (lf 35736342732825) (lf 1630279) (lf 1892455) (lf 3244363))) (node (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707295297670) (lf 101553310987325458780586000) (lf 62129856897071)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 62125695672337) (lf 6510288969) (lf 2072821)) (node (lf 1270064574955216914) (lf 12013887643) (lf 123710025162911) (lf 3227907)) (node (lf 123705863954585) (lf 3837319124235667931144) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 11476983971) (lf 12175328519692063703106) (lf 132506789159081)) (node (node (lf 647185) (lf 117659287601196) (lf 647185) (lf 647185)) (lf 11611234467) (lf 6107619411) (lf 1974385)) (node (node (lf 30238247673875) (lf 16913129596) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607913) (lf 999920078253867162) (lf 8389615723)) (node (lf 990879889489084564) (lf 532528) (lf 9445746397716005191888) (lf 3277079))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 11611218085) (lf 7315497029) (lf 68727060930637)) (node (node (lf 3288473613) (lf 138550679928886) (lf 3288473613) (lf 3288473613)) (lf 1062946280693907620) (lf 4353854988144777773126) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 139654083887216) (lf 118208171532435) (lf 118208171532435)) (lf 409636) (lf 105181121531399715726917660) (lf 2089087)) (node (lf 1302683) (lf 1630403) (lf 15906660549) (lf 3178801))) (node (node (node (lf 40134925950981) (lf 10469531676) (lf 40134925950981) (lf 40134925950981)) (lf 96218610196643) (lf 1712335) (lf 139104396091565)) (node (node (lf 14027071633) (lf 1695811) (lf 14027071633) (lf 14027071633)) (lf 16040452263) (lf 5973401625) (lf 549504032302579762)) (node (lf 101715094446217) (lf 135801968320663) (lf 69825498701911) (lf 141304224686305)) (node (lf 53330676293661) (lf 12027736550504854511682) (lf 4353927054535982596166) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 114912724066449) (lf 69826438291503)) (node (node (lf 1946329107) (lf 13893173320) (lf 1946329107) (lf 1946329107)) (lf 62126769446929) (lf 123709622509769) (lf 974935)) (node (lf 120407060603027) (lf 1581215) (lf 140202699579551) (lf 3293443)) (node (lf 123705863938201) (lf 128106595147973) (lf 7047274569) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 1105999) (lf 1597587) (lf 1597587)) (lf 24741763391523) (lf 1925325) (lf 7315742819)) (node (node (lf 1216014783430770704) (lf 138550008840236) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 15771984035) (lf 981902380672499858) (lf 508967238281003056)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497287824) (lf 8389369947) (lf 2072701)) (node (lf 1302559) (lf 12953526449) (lf 9445746397715736690848) (lf 3211553))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 1062946280693858444) (lf 119311441748167) (lf 9445818464106941382832)) (node (lf 1253401) (lf 1499191) (lf 139103322218701) (lf 69827176611934)) (node (lf 1826975) (lf 5167980613) (lf 15906414757) (lf 3227973))) (node (node (node (lf 9740061028098951421956) (lf 13892812828) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005338443943) (lf 1712209) (lf 15906480301)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 62125695688749) (lf 5973401673) (lf 2007219)) (node (lf 119309428007049) (lf 101717107875993) (lf 69825364418591) (lf 1157564759124345056)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 4353927053985891008550) (lf 3178845))) (node (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468400752277356552) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 1677893637) (lf 131954818023496) (lf 1677893637) (lf 1677893637)) (lf 106114751783085) (lf 123159866687688) (lf 8523800631)) (node (lf 981871590655615122) (lf 17114341559) (lf 53332690051153) (lf 3211529)) (node (lf 106113677861009) (lf 128107668906121) (lf 7584161833) (lf 3260783)))) (node (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 1925315) (lf 15906726115)) (node (node (lf 1695889) (lf 13087719478) (lf 1695889) (lf 1695889)) (lf 97318390292621) (lf 50583441129540) (lf 141303419363565)) (node (node (lf 10256777044238889312274) (lf 126458870415456) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 417811) (lf 8389402717) (lf 8389607516)) (node (lf 6375596059) (lf 141300197630113) (lf 6913024035) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 15906611405) (lf 132507057873069)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 9076798002144061571222) (lf 974931)) (node (lf 396334361072533512) (lf 531454995955236886) (lf 1135030266232520908) (lf 17249067247)) (node (lf 53328528793629) (lf 112713432342661) (lf 1062977070576468132) (lf 3260743))) (node (node (node (lf 92918464454789) (lf 131951865233436) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 6510288921) (lf 1859795)) (node (lf 7969822186296669536392) (lf 101717040758936) (lf 123710025195735) (lf 3162371)) (node (lf 88521357631641) (lf 44535120453641) (lf 8781695141208057757862) (lf 3162463))) (node (node (node (lf 112710479126669) (lf 139649252048936) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 8855446076609906966728) (lf 140203907735727)) (node (node (lf 172037) (lf 14362992726) (lf 172037) (lf 172037)) (lf 132504104607919) (lf 6376104027) (lf 17114783975)) (node (lf 88521223397517) (lf 1499295) (lf 436900847076180000) (lf 3162383)) (node (lf 8264866511433774596240) (lf 8560262138234951729288) (lf 15638257865) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2479355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c24d833096131b9c11885bc960f01f4582801b00be08b406982ad08e60a4c2114b05844e0a3c1564b03851e084a580c215044e08b44b0801b01d605b40c74aff862201b41434a598da21b4c52c4afd891e152c25747218e420cea57dc70d0e6d2bde03e8af695f328945198af783d6065257ac7110e1e103a579c8010ebe001a3dbc7ff0f6d2bc615d869695df1b1c1984aed80de0a1a575c3b5093d1de63ff877895d31bfc33d85da95cf063c0c58507088214fa572c4c1098612442b849b19362025a571c0fd15772aec1984ae18a4a1c7a56fc7cd081d2b76313872295b7189c3964ad988c20fa24ebc351059a275a56bc6df0bc92b56388870f12b92b4e07c813e95a304fc1998049042a09fa390c6c70e412b3e03783fe959b17ac1dc8acb0ba6173c122865f12b92b2e2ce859f12b92b2628f84a0958f0f4453585db0b52108a55fcabf158b1b142504ac386360cba560c111021e25aa55fc4a70e360ed431385c2957b0ccc55dc6cd09412ae611b8274956f045437e833c85ef0c1c17b80aa956b12b41f447af85e21ebc04b4ab38392160a558c65d0d692abe2748aa0955b0b941ca4aab8f02025a554c2df07292a9e24484a0954b0b7c13b4aa38bfa16f2549c0f515252a8622f8582953f04c41a84a9d8de222c254dc7c7081d2a660e38390952f04b42604a958af204ea549c1c91525138e2718a9380aa04fa548c6ed12552a3e30085bc951b03e42514a8b929a218a3e4c0f90665087e10f82768edb103c3b687c89513020c15b4a8780aa13b409e495f8dce16944af8724950b0f042e04a838d320f9432e83c70bc92a0614982b494c3168c3008a6094ff08c414285bd0b8210ec01883c4932b079c4ca49a9825a0d440ae8161005a26a253ec5f908be0fa253dc12d06a129e62d1870507a217fc2f0497b8df625ea53bc601050129d607c833494e70374284817694e308c41424a6f846608ac00d4a6d86f6295a535c55f14d3124425d4a678eaa07ec2cc4a6583720e42531c31b0679298611485bc85fb0bf40554a5f8e1a1c6a52ec0eb12c5296e2d285ba94b309642f04a5786260bfc0554a5588f602aa162c0cd058a02aa529c71b0d8a1c4438784a1093e103c07f8a5187761f0c40087b48ec31d843e1840e949f04b41e884c0949b1994525c54f0e71292619e833b022e091c122896a948f200c3b14a4588ca1a6a521c3d70c0e0f4a520c70d0e3928fe30e82d10d1128f622784550d6506c60d8850d0ae128ee24484b094730f9c05b83e4946f0cc439dc6cd094500ae140828306ae00ac05f80728e731cec35d8738946b1b043638736946701f45124a318cfe0bf435b417f83da05fc4414a2f83da07bc45f4a1986022862509c4f5142528b624384be94570c6c4334a298d8e1c7a513c567015528961be837f01550bee17d8a23859a0a1a510c6650d29287e3a38726943b0a340554a1b8f8a103a506c607118105fe4fe81df13f602ac17a828d02fd25c61c1897093530c9c4d4417f82da05fc5064a19844e09fa50bc51f094d28561478368941b283400d4a1383de056a508c40f0ee71dcc3e649db86da276a507c54f0e6d27ee1b481a913f5283611382ac941714ec0f78a0988ee13d42cc4a078c1e280a502c37906f602aa501c28704120a22500c51f0b0527fe182822f051127f6196832b003527ee16480aa93f308a414249f78caa16f24fac6470b7927ce31385110e4927c621d84390e4927be12c828493db143c21149eb803e0cd24f0c4c709ea13cc4f047bf8f1e1fe43df49e987a21c1426049e7849e0a0a4f2c251064e0d424f1c01b075a0ebc1ff49e193a224524efc6f113bb0c6c19d49db86de02aa4ecc2c313af06a405549d585f602aa4e9c64f0e4d274624484a2939f192c18489cd88ee1d5435c49cb8e0212fa4e4c9c906020c1446149c991060c3c44a49c78dce195439349c5845e183414149c3845e09fa4e0c52109ba129a4dfc359060209fa4dec477080126ee24489b9899a128a4dbc745117d26d627a81fb02c126ce04b840f13631e0440187c4935f14840e7857e935b168c30085dc9357152439949a98652006a4d3c5a30bb926960d7850e9347189c39349a1848217424cfc64b06160adc06286b8933b14e429984229337136447849998a561c7a4cbc32f042a0a224cac1f90155264e2f888f493231bec2e886cb067d263e03e82b6931b1f043c4c0970ee61e224c5c215065d262610e832e930f01f40694985824603a24c1c20f04cd26060f481fd015525fe313872092fb147c38f497b84820cea4bcc3b50945250637d894092ef0c44034828692eb07541c8497388fa16524b8c385015525be0e7839092db1254372496b800e025c3b188030f011da600387690ecd25a64a6885292cf1244262496585a60a0a4b1c31b0661258618d833292bf14c429b842292bb001c207895b8ece1ffc3e3495980d205644abc0eb06612556210854492a70b4c1c7495188fa0c4435b494f800e1dcc3b8494d81fa0cc24a5c0b91293025c17987af8efe20043d7494786ca0aca4a2c1f303c602aa4a1c60504b20a1a20fc41f00351d963c087830eca1da43b1878d000e08e408d49418482174449fc6cb067524f612386670ba124ee08c8551127312c4366833c926b24d449bc4d309ce23c249ac91509ae23ca499c2e5071d) (ReplayFast.packedGroup 6 0x20740b0815909ba13cc0758aa71035286604c8b890082026438b854316922e0c5c48043103a203426e86f1172e056c279881b06e220942a78b4c81331c5c2a18b491652026404e830700d601f406984350a7e14240c581010206006c50c80eb0e2e150c5cb84dd170a22a443b831b12c20854156897b041e29e448f4a1986b2089c5018a19055a181c4c145878a222dc42c38b95166e010438b8b8313b614445b88587172a1c5c2a18309164607c45cec07d172e062c2848b8d128d2e565918881105603e44b082150942129c36283b50e36189c30485c4966f2dc42c387171706150c2888b3717292e6e38d82150c4e0ada5ccc21515792e5e28880eb03122af425082150d8a25fc15b4b959646276c406880501f2258410a84a70c9618245aa4b93842a258259bc30903e2261a54ec6eb15392c8e26e84e51079161e5b88587008201ac5c4458796e22c8c2c38881112221943788b371722223a59bc31b0e2e2cdc4bd889297230dc444c8b8f8a9e2bea2c3cb710e2e2d242a183090b0e2e3c021880d02b603ac0c48961042a192c15b4b8f8e2e2d241848543130e2e225c6c43f0a7d2e2e10a82b697131c5c5c189da966f180c59b4b87863625ea5c2c4dd099a24522c3c71716e2150c5a48309130e04dc5c184f30b0d2e0e20884190a7d2dfe37786f1114d161e1b887170b0e2d344ed8825103a153c40d498788f6261a591c511061e183c1ac8289042a2c8a5bec07d03152dc638b875508ee0dc45bc8b7116fe2df409b8b4909ea2e0c2c3859700d615245a64b7d8a220d7c5c281f516fa2c325c2c3090eaa0e825c1c30908ee1d5438b8137169213d42c385970a9214145c08b4d95f620944ed4add95ba2d325c0c0d3088201f42a24b7f8c1e273a5bec0fd16f703e44134b7986e226a444c4b77808601044038a1310092dd6301867b0d6d2dce2668ae296e3104420c8b7102f215125b8c4770612114c59888570c1e07d41d0859709ea0d7a5b7c6790c7e1ad25b6c0fd12c52cf62778b3c96d707f45024b6986b20e825b3c0f9154d2d9610a8ac296a71224266849e94a72d4c434889b06b6258c07c882f01fa21340758a5309ea07bc5b1c15d16c304345aec31b0de20cf2529c96301fa2134075834b1106203c45d88b911660f642888717117e13745ae8a530e361094362870d0a7e127c4638509084e160c0dc8b5f831601f44b84b5d89ba258c45983d90a222c8c07880ff04322cbc003842f0ee20eec3d987b896a7183444d851116a62d3a5aac3b50b892d4e3788b5312c603e4417806f16a92d6e040822d05692d66040818516af27f41b44b55863603ac07e884d1426043419e4b538a222c441a588830e2e22fc26e822f0b8a2d4c1da882f01f2129a5a9c511045e17141da8439093e14fc24385090a0a203c45a822f0b8a0ed41e0849f13fa12241b488bd051e13cc380801b16a3049c25f4b47846e0cea588c6270a221c8a4cbc6270b8916fe11785a30b7d0d2e2888b1106962d1c4cb8b4f962e231a4cbc511162e265a4d4c511162d265e4cb851111f626a4513c36b116126a6270831b165e0ed43918989065e189c43f82150c1617122c3c6e90dd61bbc3788a91122623ac4128845123a22c43018b4909e62cdc1e8812d0b0e0d544d484c300d6098451349978a2228a438f870d108a18244c4887f06b201bc1878996969b1adc35c843f0c3a108a5a5c125020205625a4c1ed03f6150a5a3c34b0a222d1c58b892e968f144458d4b458bd217d447a4b43836602aa59bc4f30e0a0f445a1853f158f141c28284ba95231bac5484683821a12c22c3c4f50e0a0f445358b4308022b1c211858708f21a0c59b84c2968710e421a83f893571c141e885a30bb6130c32e89aa967f0dd41b980aa967b1d342b2859708f228121a5c37106952ce64bd8906945703f419a8331043a28aa596c86d133a211a4c9c9930bf617bc43c4add875a0ebc1fc4993932621ba56ac8090bf620521a5c381069621a444d89d5843a2b0a1a5cad516222b7459c834b06ee20ba2c2c30d13a90d2e1bb8b3d101e22ec14d8511165a0d2c0fc8b40869722d445d880f16860d5c3818511167e16242c28b4106222c7c22087410cf2108c2998089006600d40ac834b04fd2d0e0348b41870e0e240554b3f82c60584075812d154e22f259ec80f11760d5c38184c709c2133445b88bd00de15940968161097e07e437189d6967314443a48b38967704b40b04b398e9a2cb259bc12b01552b7656e851106e22cb259aca5d02b12b761b88adc963f01a40694add91360c6c56e894d1099255620b895495bb2b5445d88b50a7214cc21186790e922b0c10a860b0c76169435785bd0b0e1b443a04ad58a222c7c26e8b2115aa0dc4434860b16462cbc10a83b515ba1712599c04102b12cc622a844f0d6d2cb658d88c295ab1444596821b04461c7c3918b0d0c6a18c4078890911c22b52597c71f0d8a127a2e2c5c50da616fa596c51116452cae24484b29653104c20e853e964f117c34d4b2584ae1a142ee4b2394520cba590ca2913112c7e1b888be963b2b0c45449a78bfa269a2a3c30d0741150e2a384150a8529c60338a70963718c43914b198d820cc258bc70d0e3d2c56366833095d3168c5744b138a222aea588c51109ca2c3e07c8aba961b28a41984b0b918e0e0444d449b8636)) (q (ReplayFast.packedGroup 6 0xdbc52b49a78696224428889fd11321c3438d871711062d2409b854311120c6c378880b111622140bc8b83030e21944d3889508be2a84317862913b615f40cd80ad0a9a07643b9c40f0ee61e724d3c34b11221bc4441831b134d2cde2448b530a9e1f0a3e6c5fb0c4e1bc4445888512c22b24253821504420864364848d09160ed41db80070b8a1dc42fe87b311261f3412085d10c2a103a4d3c70d17220cec4bd8735111e08dc449865d0e0a269a0c3c35907421d5c4ed860b067601a411b8286825f061c54e8371025d2cce3a5867b0d611e563ca80968f8715f41ed84ae830f0264097818706121f0c5c44a1d9036152425e47c386020c2416989fd0a221c5c5a487c3008a011c40e8815101a208456a88090636117c34c865d143a2bd44bd881e95eb168c38285e4943b010402189fd103613dc55380eb02b5061e04c89fd025e1c5c5c1818709f61f0c02180470142207440280f91592121c244881b097a130428287010ae1061e097809913fa1f0c0c3880c93fb138426e88f2830f1f0c0c3870d13930dc441241878f86061c1ac87171692150c5cb80430082056c27b88090636011c022837112f6209440f87350b461c1432e85e493632a241e285c48f871c5c5c18b3713b5061e38b8543172e0c6c5a48b8306de0db459b833d01560434599412f81320d2c28888b31172203c44d88b7117e13840c3882f01f2258456484a7042a121c36286c90912122c1da83b707721c6c45e86270b8a179c09782d30f8621a402a8a8704322b4c13a81d3047a2b023e1c5e70de222e445989c90c022a8431488c10386074c207893d136104be38b854317062ca45cb82b7055e01f40c28081051a0a3c4fe801b015604bc0744187917e144427086f106361c5c2a18179170604dc0c388c30bea117c550857d0372066c3e182d30d32287443488b905860cec18b823d015a294604b81d90f2b1dfc4008794943b197440782f5060602ac1c288c70676153c3328237117a23044c2c70513591f0e38b8543101e2e5c4c28b650f85261638b8543101e2e0c2888627087e1c6c29f870d0a122d7c46347c38a862e0c5948a89056e0abc29f807d030a0204146828f0a0e27f400d89850155061e38b88bf0de20c6c4078b8306961a3c0c389c906160be443480ab070a25ec19d88c7118208dc3868afb0a9e1cd42d185fd117a1974390c7050bb9061e34787170a8622fc28884e10de20c6c40788b911662e0c1a58b97143a21a4325818714a21b143878ac9093e03fc07883b715ea1f1c3e187ff10021d9c3f780070c6e08e43904a518a862e0c3258a5112f617f44604a1d8e2e150c28884e10de22e5c3058a1d0d8a127c1da8a538c9608bc2e24a1d8e2e150c4078b830a221c6c3138a53030f061c0f581df143a0aca529c543170629464078587070a0e0c0558a1180fa26d64a3818a8b0f231c3ad81898e6a19743584099869614441ec8a530b0e02640c48b3d136a22144458887111a225441584e501f228444ce8613157a128425386c5091600a4528871a967b1b043788b3d129a07d442549b58a2226d45088ba989ca20b418d8bac94232b8c5d4882710be213c42a884701f22af4250822104321b14246848b000e1c6c3b886290c5e28425d6c4e5129a209a5d4cae3104e03e455e84a1094e085436283b50e36189c5d449b58a2226d45c0cbab105926d62888b81175a14441808baf107226d427280f909de2a9c47f4baf860e276a5c0c51117022eb64028bab81f22c324bfcabd0526128410a82af0d8a25fa5c0c1f50a222e041af83a10e9a162c5d589b5863620e443984e516ce26d447f4bab83ea14444ed807d1756139442288330e1a2674149897f05652eae2888b9703160d944a382ad0c4e085438d8abd0e1a2e9e07c88449703144438b8ba717012ea630685c4974f113c228883909ca03e425084a709120ed447f84ef0c1a0fe25c0c53303ea276c23c806d170106260c48b78974b0dc444c41898e2e2d240c48b3d8de22dfc54e880d114a2cf24dac45108a612f4086833f046e090453c89068313062418389b4973b04ac2b384bc936b13d438b8b4907360e5c4da89db1717114c2278596936b010c02089b489872c5c48944bd897a1b6c261418989ea1c5c5a48b9d03121884008804300120104084815a8c431c5c2a289da831304dc0bc85390a662e2c4098819101a2ddc21180eb0312258410a82b70c420ab25d1c70507a2130a5c5c717173a13d45a4851106e2276c48988a50e1a0c6c5d0871b01d606243138b8b0665151620884190a892e86229844f114a165c18d833d07322e7e086815c973b13d45a4847900d6034c5c0807d00f614142cb8399136a058c06d810881330d2c529858707b2144404c8b23173a22144458881112a20ac07c89610942129c362848b00521c6c3148a518c5e29442074b9d964614445c486bf0de220b45cac0f909412e2659187171706144459b89db06e2205c408881d10422034402882506360cec19e80f9157a129c38687350052080c38d86910cd228040e98ac0966f1c5c2a181f1060e2e7204cc34b14a6161c04c888111222254378831b166d2dc6024815a943308dc1208a18966f2e441b8833b111e226411b870d0e6a199450cca791125026604c8a528f0b1fe43c240998e2e2d24288809914320e5c5c480430082) (ReplayFast.packedGroup 6 0x21a44bd88c10d22186436784890b4617f439088bc8d23103c33887c510061fca2e4c4f508ee16422c3c65d046e203c45d88b50b0e13c425e859107aa1aac38284bf0dbe17722c3c65d046e203c45d88b5117a0f4c24486cf0b36172446086050bbd05fe4da817f10d20c6c378880f117628440dc8a2f03de07ac26e8971118e1c3438d897b0e6a160c46086910b0e230a508c9b5101e22ec04c85cb12e22d3a2c3c8c70e1a1c6c31386f10e2e17f42c349b58de2026428f88bf145e26d426384cd0b2622f42a4856515f6231a4dac51f145e22fc0bf886906361bc440788bb01320cec19e85cb12e2231c57d85490b26165427a84f108ae22dc45e85fb095a26d41f2826d136312744b045cb80fa2bdc178848381d62e4a0bfc09902fe172c2ba84828b972a2c378880f117622fc26e85cb037207ac0d4858312e202ac22b88c705a21c3439a871b0c4e1a4435a88c28b971bc418d88bf067608dc545817f101e22ec45a809916020bc4041807d0102172c4618971118e1c3457d87350a9e1c6c33288bd0c4e23043008a791361172e378831b067608dc40788bb0132182c141814f00de063c24081690d6e0b4405542f183220d94156417f951628440bc831b0de2203c45d88b50536026419d82f1045a2c040f5817e85e308dc26e8269026e1bc413f8281009201bc2f3860b116e230c22f8aa114ee15f41f4819b1182172c49e85cd0d3202e417881d90f631ec43fc879a9517026428f8a11090728bc45f86f1101e22ec45a8b01090615240db8afb118e0e0c2b080ab160e040457b44838b26165427a815315ee063c0ca817106ca020c15784230c7e120a508ca2f117e203c45d88b50132284426384e1099a164c2cc88b7117a06dc23c806f015605840b182cd024e040c13f82270035284651788bf06361bc440788bb116a0cec19e8b01046e09fc140804900d201bc2f388b7136a2bec4b888c6936b15242c9859509e2115c55a88bc933b1334272883a888310fc22082b28f0313943c04981825a12f2261c445119e242c489883910e6139407c84c314bd25fe037816292d303e4198495595921b1438d84c38c5e18a43b2409989860dac04c478181f22af22a2c06302b1130e04c83811352231a1a5c64b0b8902661a5809916f2220a1eec75513b61cd423e8ab0825f0c6c54540998a22130c5c0851109860264097878107ba1c5c2a2831b175a2b8c4138853100e03e455e84a1094e085436283b50e36189c2e2895510be0c244b482af051a26024aac51101f22af410a84a7076a189c2e283b70942122c246802910aa213c38b854512aa0c6c37886290eca103c59687c70c021ffc42e8767000e091419d49698eaa182c310c35f07410f7628883dd11de20d440a88cb09ca03e45d7899d05262d645cc82ac87bb1444270862108a6114441c80f9157a12842538215090e1b14244848d09160ed438d88ff0c4e17141ee810d098a1b643688abe87bb0edc467844509c21bc4543813d10e60f74305860112162b34483462189c214443108301175e20244098817102220144ce80f90c26129c1db87648c4313842888621102620144ce80f912fd18862708b9703ea1444310883301f21284362871b0c4e26d2310ca1106e218823c0c4c30a222eac41744c3825e1e04261851112d2212c4e4c0fd161925a6452880d175e229444f899d101a2722261c781025e026426184e1063625a4270881511de2ebc2708b3689871e0409780990a222b8c26188ef102a214c5d78b3791de232c4ce88151393190c50844c38f0204bc28884c3162e2722261c51115c6130c4d48b2986e2218a3b2cabd0942088410c848d091625722c4c5570aaa26ca261c3710b1214442618bae8b171d9404b458986e21bc45cb85890e2e2d242888b291216244c2c5835910e61bc4386871b0bea233c222831b026e2e8419e833b0e6a2bec278823d0d22068447f8b53022e12b41dc83e90eca014c04b458b8742162c5d04b29972e1c5c5a48621136928464ce829316b20aca4daca1113b5188628886270e361c34475864313391626378851115c60c6c38b8b4906121d541b8833d021a188440988190082201c412899d172e1c3439a863f02b619742c486b48c430c243aa83710de2144457189b50c42218c23e870d0e6a1c6c32e86270d6926d638b8b4906121d545cb864b061226d403e89db08aa113c35a4781825e026428888b51176203c45b84e115c621344ce81ef05262d643c087cd8c860ad23c0c4e1101e22d410a8abd01d6062c0b68a6e825f02641a585110e2e2ca45c189fd025e220c440889111121e0427d882b01f2258456484a7042a121c3628489076a1c6c44786270b8a2cdc3808b3d10ca015454387cd021a22542608b5f878e29f259ec8891016182c300889507aa117c25d85490af92cde4fe8891110220ac07c84a7076a1bc44b0821511122b24362871b0c4e1714244888f09f6226459b886500aa2a1c3e6810d112a184453e870506de0f1c5724b378c16180444a8893134f199439a47818f020d2c1b888828f0327f41a588910a22222418d86f11116221444188990e1a1c6c59b888f134e0b4c59e88950bea117c550862f0c5215f434c819b0a9a19743328669081e224c19d87c50b461c1411b88030bca17743c083c70c02025c1f4805310c92cf638b880b1706))) (q (q (ReplayFast.packedGroup 6 0x291e3078afe94871bfc59245bf8c0216fa4ffc645150127b61d78a42939f182c4ff49998c12273a2d0c3ab0b4119ce226867288d3111c23443bb874a0eea338c44d0ce119d622686748abb112c2ae4559889615622adc44b0ab5119e2238466858b115416243c5875a0f1203ac04100e901c6020807080e701040394481889e1202242c44f090911fe227847e826b010c09a4983858e260a132c04504c91a1e22a868684c701141314267808a099a2b8c4530ae1125e1d884968d131154344468b88aa1a2a2b9c4530ae50f5e1d783d687a70ebc1e9468d88aa1a321eac3af07a901de0208076930f060c53941b188a606c24adc47901551d9e35d871e85e32b1438f417f8e9a15942c9412f85e204bc14f8856825f05fc1b5812f05e22ea417889b5109626d4178812f0b17209c24dc31b12d10f7638283d10bb5061e2448115096104be0bf836b05e205fc097870d030e0f744cc884a89070f4456743dd8e1a126a0c3c9ed136a212c0c3885f07ba211c4b18b1701e203fc18d8855109e0cbc52082190c52001c4ad876687bb0c6c1ac89db06760cf40348237021a09fc2418158830f0c6c4c389b510aa213c3978137030e211c1ee80ff01e2162a51ec78f0f0b1e1404b4765800e291c3c5458b93b60cec19e80ad047a162a1eec9b510aa213c3868961042a192c1ee885b0a3e172c56484a70d920ed421785c50eca179c2fe8615134221720c3c31b0e2e0d641d08755030d27b636086f1129a212a097c17f05e204ba4aac51f12a904be1b8812f116126d62958ae28ee30c7c18e82210ed11d9e28b8a6e898703e458c42f185e20dac0bf42f185e205fc04c877108a6113c22288cf114a20e4378831b09ca03e44b089ed120616543a6875512261c344c389b509862adc19d833d15f61cd40878766936b1dc445286f106360bc441c84e502fe026407c88cf088a25844f6890308a6113c2ca874d1226261c3aa890b04d226d24f6c21508a2234c229851f1592129c24386c509120ed42e588ff0c4e0abc15b828f0102006c0b6818f01b613144e4c6d90da2170a4dac0f90e1a0c6c19d833d0e6a2bec55b8203021e0afc332824b0ece1e9c253880300521d8e3b180068ee30bc40bf80990ee11fae38685ca8ee327244ed42f182fe026417887710f8f0dac4524771889e114c4f685950b221d343aa84c709e2244c47f8a3d10e6122418d86f10e1a1b3c48588cf088a0cec19e897b15f61cd411c85550cc216843f687eb0f661ffc3b887c7136a29be293840e947b1bc4229844f13da16543aa890b0e9a244c386831b11a60d64580833b0e6a08dc33282810c02241a4f6c31b0de21c5c48189ed147a0d64439845108aa0dc419d897b122608dc4838afb15ea153c47f4a3d87420dc43ab49ed863627b4439864b147a17f459c49ed8de20c6c469835916020cec11b860b05010bc60bf836b05e127661d586ce930f0cf40d08afa8f8b0a4415745cb8a3e1c6a178c09902fe276c57b810100fa0bc42e5889f14dd101e28f84dd1579033606689d882ff261c20380cd02fe203c45d8a24880f101c3e247218b4e084a203c987058605fc40788bb01321c5c1c0837f118e1fcc05586eb0e421d6406180d1032a03ac57d85490b2a22fc28f8b99080d261e4f681a9130e20bc545884d02fe203c45d838106fa231c05589450e1a030445f851f17361e024f6c987105e2a2c4f6884c951703e4508c52b161927b64c3817f101e22ec04c837d06fe02ac4e4c07d05e206540c8803902da041a3afc007044a1d7c400879e930f261c0bf87c5101e22ec0f58a24930f261c3e2472189ba22fc40788bb07020df41bf87590e4202aa4c3c17f101e22ec45a809906fa0dfc055807d15ee0bc40808a6e8f8b213414fc52b139105fe44d817f16da21320bfc89b02fe0d7414f44079176203c3f988c3117222cc28f8ac90d8a1c6c31386290c5e0ad43b2828d10d20c0c055429f901e22ec45a80990f8a0b0c14f80ab00fa03340ca819102e20d940b681070072101a3e2c82f0f8a06e407c84e506361bc419d8ad312c208dc1368ad110d11f1641780f909ca0c6c378880f117622e445988b501322adc19d833d12c20444087821505e2020c03e8971118e1c3439a8afb0a921f1428f87668f8b1c6c2508627090e0abc1b2829313d91d9e15f82030a2e149c2ac87e30fc21ffc40187670f521f14003840f044219ac12547f78a3e2c5a3f9c30b05f202aa3adc10d046e0cfa390c4c709c2166423c88b68d57048c24a80e88b9301ac4c3417f82fe226c04c82c3101e22ec45a829f015601f40668af7032203ac0b8836512c20854203c2b50cae190c211429f835206bc0c8829f01022d5a0bfc89b02fe203c45d8717080e07bc0f589710eb5101e355889b02fe203c45d80990fe61c8444d86f101321c5c46387590e1a101c27088b70b92161e2a48736880f1c5c3ac868f118e1c342ba813706361bc445c88b301320cec19e8afb0e6a1c6c086854903420afc30a85c90b0e21a44bd82390ce21fd43fb87ff0ff21d9c3c687e5136a156408e840701e21d924dacaa7022e03fc00347f3901e22ec04c87170eb61c862e589708d57226c28f8a2f117e149c28b817f06361bc440788bb117222cc04c871706760cf42e58237021a25c446387590e1a2bec39a868f0a92197415f85c90b0e) (ReplayFast.packedGroup 6 0x29e41e8825f0bb6100453583f90cee00c41d683bd002d31562958b1698a723cc1e8891498a312342514c4f833206842bf4c4d857e0af41384c4b857a1a42624ca870332138a623c6c90ba53116184812e98870b641c747f18e0e16ac12f85dc8c6f08643b1440f8c6e103c3f847d18fa211a2336c66d0e69310647489b2840f081c3674c3f8cc21cd261ec05507d130ee293862f0e3530e6223844b0af904e609c8272986f0ea41d2849e986b111c22686949867168c2ff85bc92f32fbc4d9421f81d625e2025c04b043d085e10b823904e12c9619d8b25067930c60e8876a985f18241e24c2d810200fa615c2df112d30a60e4813a984f020c2214c25842a09da611c90f0032003c00b8850984303cc1984c1f8a92131c22b8590983b1b9c3238724983711c42ca4c198c9e196460a4c178c8e194c60ac90b0032003c00b801a98271bbc51d4c1188ee1652607c64711293036323885e98170b8417588829813239c54d4c07839a160a5d9c69b176611945554c0585d60e3a3b6c7dd0ed9300e138802104e93006289857e97ff1d1c3a98924936f26dc4634bfd97f624bc3a7892497f71d143a1892097f3111c22686988ff710a421384a68ceb1fec33a4bf785d60e4a1d9c3b107661b925fac447089616025f9c9110e8e22e23f2c45b0a3a15f23eec4a1085a128a3b6c76d0fba14ba3ebcbe30ede1e143eb87e50ab212244dd84a1085a14ba5f8c7530ea224825f7c3a9074a128a5ddc7050bfe2eea5f6cbed118e1d0c4614bed8e8e1d444974beb91322fa632a8be78dce1cb25f2c1c1034204ea5f1c48b09fe1282281c48b0a26153428141218eca04825f0c76f15561ed43b1848d0942128c21683ba97bf066c39b41dd8f2a07725eec44d08961cca4ecc3a913b12f6e330873297671a6c34b845b17652f66334873487eb0fd42de4bd7876a00fa5eac873001e006400b87e6820f00340834bcb979611a25e9c6650de61cca5e8c0dd020d2f3e2458513094115ee34c857b0e712f361de85ff0b752f2e3c887d4979319043964bc787420dd417b4b8391762e0a596c00f16592f1610e83348f9f11a43b087ce978707540e3885a9783229400c800f002e201a5dfc2cd04c92ef62ed85e1059e1a225ddc3d10b4629e42ed82cf0d12098c30e82090b792ee607f895c976f144c28e8ade976b118422c8b9a976719843c34bb1878e0f92507c6f5141d269e37989a6975b1dac3de83cc975306bc0db850e9743193c3954b9b8a9a154c4d941d380a2074c09f4b9980aa17e413b4ad795ae13125cbc5210afd2e4e44688950c9a2d5e0078b5697230bb413b4b8f891a12825c1c019002e003c401473d897a130439e8b829713025c3fd867097071b7c2ed4b8188b626ca5bcc4bd097e011c248849300320ec25acc549078e12f25abc01700321f7a5a7c6df09752cf6313869a966f0b7c1c74b2d8032005c3fc4a2d8a9228b253ec05509d229f2592c23d04722b0258cc449131a0f3a21dc5c10b7a10ec1e24b078dfe1a042ed4b0180fa0ab257fc283029e0a0256ec8d9120225aa569c2dd0c5226ca568c47d0e921ae2567c237067e04340ad827902b92b363868afb07220e3c38f819b09fe156405c87890fd12b2e1d187b312d52afe192828f044e094410986d906a204a41be80ab00d20c0c13f4ab59206134c47f4a1b82ea157c287499b9436266c41a4a1b89ae13b441d49ed897a12fc38283d493070cb4195841c91d701ac23d80d285470a94151803e91cf0c7418f876891c7017c06948df8e461c7428d852d0e1e2a6a46dc32b06d1178e19683688bbf177c36c85e291af05d420e48d386e22e3c48948d1851a0a3c3e980aa919700dc04248b591760a4c00788bb051e0a4c00b8802910f139c55041878dfa061a00dc821003521b640e888690a3208c4364833900a20ca403c80d10a1200e40788029003206c40047ff903e1ffa3fcc8070ff11fb641287ec8fcf20243f347df90161f7a3ecc8150fb1227e22889ec8847206421147b3902e1eca1d7c047075d0e8e40883a28d3f0b4434f4813808a260a1ebc45107ad0f4e22883d287ab11441ea47d390321f4a1e7c449079d0f3622483cc879711241e543cf874e0f3a1e6c3a707990f2e1d383ca8847204c21140198032108a007c00f0845005e00b84228037238c00d488791b6006a436c8e7003520ce419801a90a3227c00d4803916a006a400c8d700351ffe46f801a8ff3214400d47ed91d6006a3f3c86d00351f7e443801a8fb3232c00d47d391a6006a3d9c8d10035107620e801a875f0ebc00d43a38746006a1d8c3b10035104e209801a875b0eb400d43b38766006a3d6c7b30f591e763d9879c8f231ecc3c8477d8f661df2207c7e7081d025e3f38096800f1f9c003477b8fce1dea39fc7f90e7d1f2e3fc87d28f471fe43d147a98ffe1ea23d0c7ff0f411e363ff878c8f7b1ffc3de47879006286a3b1c8030ec51e0e40187d88edf20043b7477f90021f7a2d0c7ed0b41103e3e5840e812f1e1c04b476f8efe025a3b5c783012d001e3b780068e7f1dac003469f8e7e187434f868894931be452447c389a21f0a4d5c5ff13552a4e5988adc94ff003c53f493b8dfa24ea348c44d0d212a2e1d58aca9503136c5494a73899a2a9a51fc455147d061e267818694df1394569495f8766257a49ec6fb1279)) (q (ReplayFast.packedGroup 6 0x56263ac3a718e933b61828cec98831b9c6204a7f802629fa527c709149d31b62d68c6c9b3b011402385de9a6b114422a85de9947153c6514cbf85de32fa5f0cbef17c1319669a8c648faf112c3eb4d9b86361f225dac44b17691bd637a8d709977113465d4b81888e2e0249cc6fd1271135637e84d49b33136c3f24c678dfa319a2c4c44b0b11256e5c5895a9737112c5cd4c938df2324a6adc2311ab535061a98d4098eb112c63a4cab80222cfa620c00d19551cf637f873c94ab1d0c52a4abf9222310253fc357157d275e6b189d694e329c453f4a4f89e6293a690c6011a4132be16d8cae951319445444cef8bfe33ba65bc4df196d31863888c608f8b190c3e24d538c1a354a675c70119d52a5e3848a969547168c55149f58dce27d2636c32b18d9140e38a8502979b168c5e64c13899a304a50dc49314352e4e60c8b92953f1c2454f4d778e1235da679c60319e533e63238cf897931b9c5e44c198c8a30625ffc641182d26de5ff89b6981f19546074ba18ea22e82583c5a9160d2d5e4468b56919710f4465489f808e227a1ebc04707ad0f5602383d48f8b08ac3e24d97832a063c040816d0fd93616489800f1b09365627a8c709b27083c1324d918a22127a6c7c2c90715363614983689b1719143934d8988be17ac1f24d8788be0f926c2c9130032005c3f6450b836e142c2b84d4386da0da4105829882eb05d419680150842350c1b44c93992612ca6c1c6d90da216f26adc60d0782356c21b85c49b0309643838c829a670c346994d7f8caa0ada6a0cd091a8131d62a7854d18e929c63068a709a8309643038d4094b7183452d4c838c02320a6bec6410e4d35ee1da83e487a7011c1e94d1f8bd6199468f4d798b56094c2ee4d77892604c42624d7588c2075c2c14d7388c20faa6b8c54f141e1b142574d6f83660d426b6c1b7098935ae01d83c49ad31c343994d67821a2caa6b2c3a106f233c26b1c043008a0d426b0c281005e0a1a6afc22d0511311e62384b29abb11ec1fe4d5b80ce0f041fe4d5984361da26abc631148135066a0828700da2cfa6aac6f30cde1cd26a9c0671aa308c41444437886e12126a7c70d134d353632e85de9a9722f4172888e9a93230417288929a8f0c9c19488029a8b0f441ff4d4385920a626a0c041008a0a1a69fc6f7155634f62a987369a77115422987409a73133c45e4d3780de0a2269ac3a9074a1292699c06d051134c62d486770bc934be193825f06a134b603a81609a57057401681609a5321dc26488749a4f14ac5534d25864e0eba691c28101920a12570c70d15c12a7e1948a9e9a43168c1188229075e1782596c8571659347e1e486f50a9e173c36187329a3b1bac39b4d1b85920b341094d198caa287a68bc423002e00641d883af1002159438084c5097613c409a4d15892a03742874d139102344610e88668e372b1438d4d0f91ce0cba686c23704fd342e22f857c9a130c3459f4d078a4a34160798b0c99a7146c6694d03865e1b1c38e4a5599d2295c1bc8a549a03137467fc52115c527be1ab89ee99fb0d5c0948160834f058c0d3815e99f70af415d85d081df03bc1984cf98bfa33de2d18cf58dce16ea326c53d0c9a1cb2678c1f119e133ce33b85a907b92a261828a888247048c0ac4cf183c202aa677c5a314f2318c1ee4ced8c9608bc2df82b7190f00dc21e83c496eb1b9c6434a5596ea33a452a4ae98bfa2ba2675c5650e921d02674c67b0dfe06dc3a04ce7816e02cc2c04c2186363082672c203065d18b6387862d0e39338e18d8ab699c3148c4d94ad385de18bc5694cdf8fc2156a66ec23d047225aa66dc43307891cf61e8873c99b30ed4243849e99af1bdc4ee426b863609ac1c74cd58a2a334e388871e99a31c7c38e84310a2a2a6a135c33b04d60cba667c4ff0d2133361748ccb83ae0e52664c1b902b1331e0798334998b2aac3b5876311ce03b41984cc3842a0cd2660c0eb066932be2f68cae997b18a465e4cbf85ba2b4c4d98cbd8e1e1c7265dc6690cc226ca65cc3350ee20cc265bc48901f22b2265ac02d00720a12659c45f0bd62882658c3b707c932be3338698995b035c08d461b8c361b3a655c5a70b8216f432983c49953117c2c04ca781b604d2652c9a70d86173a651c3930e72283c0e281d70cd2198438a89b317662e04218857c9943087413b4c9f897a06dc5724c8d991a16ea64bc713192d327624484ae993728d419d4c998cca269c39c87131735325e38a89b2992b043425e4c938d92173a648c5a90dc9323e38a8732970311945c044d5822a135455b86cd0961323601e83c499170f242e745f98776253c3dc410b88be17e434c4105820a002c085454783e2151a5ccc2e11731322649e8ac0990f191c3934c85845608cc20f4c838b4617824fac60b13e932060e2839098ff05840af8c7d83d6042263cc2c718f131ee37b8a6298f3083c14c42fd86220bf263bc3b507f531d61e58c738f7a2a6a4c6c5d10b9e08fc4c683ca98e311dc201495b8b2616642b4895a98df1b1c39a4c6d852e084a635c32706520eb2634c32106461d8a633c1150681319626d84a7179e0edc4d94c63859e098a630c5170e3d317e318871c98bb04c424989e893a3133c4e84aa7899e2a9a62dc51f1755316636a85ba98af1ba437586ef15222a74412891311f624742d1847709de) (q (ReplayFast.packedGroup 6 0x83e10782628ecf37dc55b88fe8e971dc453a411388aa113c3a5890b02261abc35982d30ece1d5460b47678ece243c22a844f0e96242c08986b31a76254c45d830f10e622344818e038a3e2c826fdc4dd120534ee48581130e96113c22a86b305a60c2460bc38f11752f2e0928350971703ac6de476782261d9a468c8d106d11d9e4858455089e1d2c35787511176254c35941139bf61d9c4878113089e1d2c22a890b0e9e1ad41698419083610442da8b2d179614441ca81b915c6131c5c54bcb889e1d2c22a890b0e9e381435a45b58a761caa089c767121e1d2c6178dfb12161d9c4878c1702260e3405480a70e860e2a089c90f08a2114c08985b51aee1f4e119822b0fa516d6089890b120634ec489833711fe2ad42a785b50afe07545e545b58e9614442da872c9797240c47f854f156a08542bf81d7038a2f2c6f9c6cd065d2f2e2be8215121637cc2588abd16a632b421387c31795044e4858df3120634ec48983250e96381c47f8ab502261ab4617c6e70e4d044e3a5809f08220adc08980850016380a089c74b055e0a3c15b854f121602043e9816d141e1ce436287130e2a12c408681131072040407486df0daa30bc3964113919e11140ea8113072615fc2c082bd085202f44d94dff855e37fc15b4e0788a611446bb874b1c07206420c80a7013e106c208838f07220b4c0e782af056e2cb46ffc08111a134ee3818d3a982f305c6fd4de98a9a1cda665c2e319951d9e6fd8767182f2234485860b166e21ca3b3cdfb12160a6c3b38c171bd2380c6ff80ff066937fe1108dfe9c07380c4898a4108621c344678e070662239c70584ff0e6d38366bb88fe9c171c34467844519c1381e7018913148210c4288829b1216233c22284190836113c229841101fa03e428b8b2d107207bc2c884f111fe381c2074ce19536185439a4c178536240c28f87678ece242c586871f162e28a46708913065e229401288cf13ba298c60b820301ae1d7a5a7cb4f0bc938260b6834501d137a63758de90e92244a703c5e70c2e185430485fd11de322c4834e05889e114c16986ad072a06e42ca4e038e96242c22784550e92254c35a4e0183ae1e2260bc45112f6305a6fdc90b1bf637fe30588729bf737ec6fa89df114937f622884530da21b542624dfb921637d445282410bfa241a6fcc21d04e137de228845308aa25ec19d833d120e08dc0868ad69beb0dac45d4df1843a22323a5c90b0832189c6f8874a9bd31bac37889131bd222926f9c6e90dd634ec4894df18c962ffc446890f1bc7378c59b88ba9bdf0dc44894ded83f62e2a670c70d0702244a3a5c90b0c961d2c4394c1795d2241a598c2e313651d2e4858c17111a243c3a588bb0c4e33823a5c6270e962cc26f5c38f0f0e0b541718aaa982f106420d8c169a771d0c69d4de98e0634ea6f3c72f071537961c088a499c32cdc439860b119e11142278455071e0b4c16a82e30d6e2904391871d0c5a244c3888749120632046704b318c160c3c598474b8e96376a6f1c3711bb53786191810f067d377e11b89de95af1c1456b4ddd8dbe13126edca411225376629e85350031375e3a981f50a7616526eac5111729374e394851109ca2e522a3c54713b537466b7837d0155373e28f872286830cd407f88e686730d0436083389b9b1e640ed4dcb8912045425946bd8d961af419d4a15986e03c43b1457b8af60e4a155c013001a285414782ab1a351d9607f80f10eca32b26e4c6f104d5089e12982269b8f30144604dc3980a231a68dc22b0b5a0ad246dc87705d624822d6c6431b850aae1478013001a2854195808300fa00644ed89710b5a236c0d78a250716346c16882ab0c49370e32b80189b7f1c9c21f87289b731aec38e4ad980a62b626dbc18f032603040434db381f6239a5d0c6550e5928560b88983142929b65e4872d0ca62f021b1c487094100b6452802d03e220344ed41e18fee22ba06ec60918b100b66d9838d005a0c245d088af101a04ba016c02d06e222c2016cdb91b6600b40ca807f031e0374457875114da36da06ec72f1b7236cc6e48a9d06c500b66dc8313110220344528dc3115e00b40f083a111621d54454870d01d6228c44e80dc86c71d544b9854915f500b66e188af01d62204451889d06e222c4386802d0eaa22a406ec331066a18b46e3402d9b8622bc1b888b11b7236cc6df819101ba0d941b1802d08fa37263fb88a89b8f334413cc22311cd00b618980d3029e00b4403835f0b4e08a413c82129b7f0dc46dc83131162370c457809d030203146df8dc58c4e29026dfc6b50d7217f4305868d1b7e0a5c46d4dc39b661d4460e4dc1810e05ac0c84dbf9b7e201c081835e9b7f04041af4dbd8a3e2c326ddc171032136e640688a513b536de0b88bc09acb05a40c74a6d8c7a1caa0f0c74b1aca29b40f08a5694db29b41d04db39b6e22bc37387511b661c9a617c5c30b7a10e46174db3887e36ca6dbc38d013136d614682ac9b6714d431e8bc0968701041d082c301922d0a5a8c49316a136c629187229b5f088410c87689b5b1bfc2ef85db0b560ddc1bc82629b57192431d8c229b531df43e04da78aca13c42c947958f2a076a113c32b0b56089c5814da586361bec120833e9b1f0da40db8d8e9b4719fc358463f852618fc33b86249b4305c42874c598dbe31626cfc35900d2) (ReplayFast.packedGroup 6 0x1aba5bcc0190fb12dae2fd85f711ed2d363a18c1c9687010c02384c0968319fc0554b3f924a14ec4314b15842a2c52552c21d15492ce633d85dc962b189c2de4af98c4e36e2039c0731bb1151e039854695cb01cc6e84ad780e62d0a55ac0731a81161603985848b5b01cc2d64a7f80e6346a155c073055529de0398d0894b301cc68b4a5780e632aa52ac073193d29260398cf0946701cc52a42fd80e60bf2512c073178d003e039800e802f01cc00b42f780e60bda510c07314fd28160398b7893f701cc5d7401980e600624edc073167d033603980cc93af01cc5a0497180e625c24cac07316d525ae0398b4c8fe701cc3f9495f80e6275a4a2c07315c9244e0398af8921f01cc52b490780e628ca481c07312bd23fe039899491df01cc4fd48df80e62812469c0731449234603989da815701cc05548cf80e625121dfc067077e351245dc28d071522960d884be88df020c156844100720652030c061077e11bc201488d88460eca42bcd2114ed20e630383d114b1032e06580d1050d18fe2d4863e8fa7144439647c78a6612446d0462f818e01c22d0c3c707cd14061e083ac88ab303c44b864b1259114e3ae872a88a3011c4f1444f8caa223a214c57f08521602222c4931c1110660868411864a0d42039cad700e5044e031803e814f0f246c44073814e23fc0398411114a0e044898113117624cc4468455120e11144d388570d8e2532208c11300e622ec1c782dd05de1682053c41900e622ec089890f09121334053849f0a2224cc5f4888c814f104407e885701fe01cc45d8113093a0e3c172888d088a0e04452831b014d111620c890f02261a3c5f489c70a761d72053c3b5099a01cc45d8419121e029c4678445067a04641178be90caa14ec2e285bf1206183448388ef1aea2922208c4cd0912128c03988bb0226233c222896306620cd41c78391114a1b1c102831f00520bbc16e83810ed21dac5ef891287ef02dc34c426383ae043e177839480e701cc6f7409f88ca301a039c44f11fe044c1b588a514c62774086823704c637f448385e90cca269c12382450e721b0c36285010e26068431787c700e608544b08b1501ae233c09b811d0f1603fc3b140738226043413189070cca114c22884bd098e37f405388cf082209fc14083f700e613c40318903078a2e0451086270b8627246ee407391de012408988cf088a027c41c8073021e0074644894f08c62b7c34a842f07d51f1e20c890f014e0d641cc8dd3107118be20c890f02260b4c1cd89a30d2d113e3e3862f089e20e408a8a62889f10644878453089e375c42b87531c1e1f4a317c113014e240c526890706d618bc45246dd88be1a6220cc6dd122610641b888ba88ab029c22884550e0a168c30085da90e70c04097481981f2349a3e9c44f08a607ec2ca40a7814e21ca3b3c3c9095d106620c89130dbb1c3408980a710e6269c48386dd114a1bdc317c9dd046e18ba36ec0a710e611446c0462f8c0234d220cc113070222941c782dd05de10642d0cac312c6009446784450722298c4ee80d7033212ae101896a88330e0437888a4842f18bc6d840a98c5e1c8a053c1130ece37d4452831b042e044c37884190152206422880a7013e11543e9888d06e225ec19d8df714c6244c48388ff0e1a1cdc39a811709561984367859b0b4208dc2f2801d0dba23422d0cdf5114a08e4467894f0b41106610b81130832305c45d837112262c5c38688d30c5e32f406a85f7119e111439b873509fe1a4c54d8daf065e0cd413b801f11cd234e10b81131482244c1b88767980a22ea20dc62f0a5a1c8a20cc45108a61bc445286ef1c1902a605480a7083205dc06a841108362cb40898217119e111465e8cd30ece244c1c088a506360cbc6d788df0c5e2a6a3b3cc55042d02a656b87670226085c40c844f08a602a4452831b0fa622346028df7117623fc0f688d312060264097839b0b291f4e10b81130c622ad2054c16d0702244c1b58217022609a434788190152029c04f83171482189c318888d0fa637fa56bc6eb0de237944894767842e20e43b38ad71bb51d9e41c876715ae244a3b3c72f0ece085c089870d134e241a58ac0f910712b6e07c8b1515191d9e41c89130dd62b6c383876711492b6e10b81130b4617dc489870d0dd61a3c228841b08aa17945de82370bfe23bc02a82750d261cd256bc381114a1bc43b3c31b0ecd2ad66f1821684c71144229845515ad085e60b88bb121e085c3a98dfb1bea229418d8b39121e2ad44468be90a2219543738c171176085c3a989031bea2294089837112260c6c378826904c623bc22f857d0a9e37dc47f4263815230cc2ff822b04c634d255ac90f0dce305c45d82170ea6240c6fa88a5022617dc22a837112261144170821d04e208dc120890715ea34d447f8ab50bfe153c477845f0afa1a6c2888ada842f37d4452831b0de2085c3b38838842f37d4452890f0dce085c39389610caa37c210bc90f01e203fc6f68903026e37d445281130bee233c37387270c4e195444682e1043a016610b869b04ee2bcc22f84650eea01626f6cc171176243c20c841b089e114c2088dd71bda07ec59684f10b2a23fc707c51116e5382e2888ae29c0f03f42504df5982e37d2702c54f147536ce6d983349a7703c41984c17980a044a485c081020606523b8cdaf1535))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c13486f10d820cbc4e38d128c6f16841bb83ec8adf003c00c8e1c87db168426183ed0ade18dc278882f182e301442046378d7e22fc31b8e15118918de35f856f07da130c41784f3116e131c2fd88bf11661bbc37686eb0d82168c373832f131218dc5f6821511061eec22f8655079e35ec2e146bf8d7e1bc454e8c5c8d7f1b9c2d1871707da131c35f86c11b2116b62888be88adf0fb42d086ef0dda130c45e883b1c5e13d46028bc687e315946ed868113950fb637486f10b42315c502856f07da09a437786ed0d761b0454e889d06b622bc6788d13044208641f888a10bf62534270884b066207bc07580f102c6253c38f80490f8212741e783e687e30f4467783f114d616b21f8c56507a217fc53584bb160e31641de8bc087db1bbc48d86ef0d761b044a6885911aa23f42d086ed19e2085410e82210432223c1f68bc7066203c43b48dfe87db2dfc37783f107da14cc29c8d3487db2dfc1f885ff0b4607bc37786e915f230cc2e286d5077a0f0469a85610b220fb42f0825f0a1e05bc40043f18bfe1a0458386430fe217141e083f1075e04940808a12940b15bc62b85a10de21ba43a28d9d0aca1d0434086851396010c09688ff1b4e14c429b8bc0939715943a289cb097a124402388ff1b4e14dc0078a049b3b15bc2d087450dde33c410e89c7111d317662e88a896bf040c718456f8d7615bc45f8b5f12fa23125afce2f0ade22fc2d08c570de2226c03088b70de2226c09686eb16be2fb64618bed16e92d7e26e86e70bf61afc22f8aeb0e5a144425088870afa03ac0dc854902b612f40248b5e95d7189c32a8c0b0d3515be378856f11522bac62ece15115d2bae26e85a304d21bc435f86c10dce0cbc10a8d130caa2fa42e1851115d515be71785a318ae168435d86c10dd204b471a806118ba27f44798923180a17ec49083310cf617f45748b151b3a0f1c36a89890e3e1c7425f8891093a189c2b787f31c5931762d08e35025a1b043748c0518ba1b545a184bf0ade0cc407e832f1312385410a8455112e24b443087f3131e234a62ec6c1065e262470a821508aa2a8c4964061825a0f445278c5d0bfe29e45d18b0709220114130825f0ade0ec40558061001d38d62d086e71c6a30144908bfb0cf6034271ac6e70e2e168c35f86c109ba3646602832f1312085422a8aa30b8622541da8d9117d138ce081805d1c6307ac0ad4e2f8dde22f448a8e2f1c2a246a717c5a10dde301448c8baf8e862eba716c6b31c4f115c1f240d18c8e034262bc4c30de220b454ec3810b431bbc37584c30dd22a744228825123a04b42d081b91c52231c713887f06ae096462b8a9f06a2033449783270fda018c556827f045a2262713ca9d0dd6130c42288250b42389c714c3730901389e37584c3108a168471381ef10c61b044a64e278dd624942d081b91c4e24bc3758bf7118d168654e836b0b41388e37386550b8608ac11987ed1b130ca46c44dc3813224c22d0c6eb0dde24742618845153a1ba46e1892f0b4213c44928e291bc7168c2fe86e71c460c9c12f86e5096e178262bc12d104a0d5c12c86051bc638b22d0c6eb1b8624bc26188450dde247454e812d104a1ba42d185fd1c5621fc713892518ae0f642fd8e2f12621bac26188450dde247454e812d0d761b042708331162a03ac36a815b0e3e2a5c024849d0b4138be3a78cf90dce388c4f8800d078938ae1ab82591bc638aa713c6eb0dde247454e86c10dd238a432386e71c462a8c1158e269c47168c412864719f21b9c551803d0fda31ac6c44dc38dd6231c377891d098621143478dc309e21d7449289331c521bac7114e2d953e0d4419387ec9b871bac26188450dde247454e812d0dd2370c43f835704b234ac715ce2b1905370e3758dc29c5734941a84e298dd638544984e2793122262712cb1907d1388e4e388989c4336bc1db8a9a9c3f0f140418439032930b621c853e890307dc0f280aa81a3168c2fe8cf907ba1abc35889f101a212024fbc10318591cf6373822f13ed140630084f307a201bc53c873d07fe094c09385009bff1c7c28b8dfe9c3b005c4194e1b82ba058c09580690155386616e838e9c2f07ac0554a59801e296270ac6bb12f9250e17e89428b930c2c0f585c89c271abc06886b0975f2ba43238cf907a60fb45d74e118caa170a706c2330b7937fe35d8cbd18762a6a6fec10307651dce3b981da9bf7097c2f04df79ac6275a4fcc25113f137d61188079007d18de3608331065e009407886369be301ac6f64def80d602aa6f6c1eb02c53796175810a9bc7018c1ab825906a2358465a80cd02b129c63008a708073018c695815f019a00e413f4c4b8c2a312a6a6c237078e35326eec1011005376e3a287409bb308541698280913f179444f85dc9baf17d41f24dd38d0216a42f24dd1931609fa6dcc5350a7a2f025acc10d16b136c632085c2962b1aec360832f162a1c726b0c6e104b217846b08d249b5b09646928c829b13124c3724d25865234926a2c3cf07c935062778596993f1b9c29b8c9e9a6b003c00b80191001349e00b800f003221b2540ca8111f1346e0b482f7025d2e6610e8b989a2f003c11a4d09802e00643ff4cf18d820cba655c0170032003c3ff4c9f8ca61c92644c3d10cf6180c6d64c178cf633aa603caa5111d2f1e1e9891715d224625d7c67b0c06) (ReplayFast.packedGroup 6 0x170c29a853d0b4a108a6f1c3d5001202ac03c818b007e06c40b883650786131400786df0c8216f439386250d4a18426d9cdad046a0ecc70f8be90a6a14f421185a50526369a6d6c035007a062c0ca81b102e20d9429e84c5001e1b7c6d34da98fe61d726d3c6410e4e16ec31286a50eb936762a78c129ac3381448d4d138722073c5e34cc9871e0e4416f81cf10912be639a87390e1a153c48d4637917a153c222c2590e0e106650786c5083212c208fc445117e231c08f8637117a153c1ab82590e0e104454ec10d182518de1ab82590e0e04b431b8350888b047c1ab82590e0e111448088d9103a2be442d879119920f4c54e892106ae10440a48391071e0b4c16e827f039608545904cc9825a104257cc445023e1e4427b835704b204b454f8bd710da0e4408180631991111608f879109ee3204222479186ae0964037860712a60a1a222c4c706ae096438385c7095204b42798a9f06a22f5c18c838f07220cc416981b903ae03ac6b081590c0a0124031801b15f21f6208fc4c7023e22fc22284c399fe2132222c11f117e231c26388b31172171c19b8137088a22dc27988bd0a9e35c460983cd0f761f043c880d903322292222c11f117e231c3fb88c507b2111427b44b78eba1ca2222c707025a0c9436085a3098e1b9c3728493096e130c022825f0762040c22244c38dce168c57a84c30bc1047e08f8d129b23216c0778d2f1af70e440e5c1bd03961daa697cdaf164103be18f80ee9a27249426388771a26216c57180fd0a2214ac19a8923043a2fa44484d1390ee0e440bc8c4311b224042e381371a261e54174838e97730c7418f8bb89a27310c0cd8bdf180a1ce451a871306620cbc33880f11b5e1fd21a0c57f0852144c3c3411f823e13cc1ec85c7098e0cdc09b834113961efe6408d010f7e2162678c0f1085e1dc41974341823e0d0443f8b371132209446985c9180a24ba1a0c4c7190213cc1ec85c7066e04dc1a088750f7f153c6b88c13079a1efc06cccad023603641984341898e13cc2e3839118860f640e281d7175a35c41a08c0519210d0646a8340975b11245d6434191fa223c3b5821d06822622648c2ab12321724639c8d3002200244004c5d874e1bd446a4c578a9e283c37a8b530afa1c4c38a83cd084e31ca452c57f0852144c3c38713141d047e08f88a5185730244b78862981334045e3c7f710c12c866d9832e914b047c383832511491fc65f487f115d710e458a49cb9a02218a452cd0109ee211c2d186e70dca12444528b37109122963f88be90872150208fc4f7098e047c474891110fe23ec2fd88a5126225f428f8b2f0e461c3c3888b21076e301420748a58e0e1b9c6f1875d125e1c9c22f8aea823f13dc09688a5023e054c5eb8bec823f229438384f7025a047c36b86c1178e055c4e548a58dce047e27b812d023e054c080810311492fb63fb8a6897af1c1c69748a58e0e0c942088d6304be0eca08fc8a502aa055c08f89cb93960aac3fb838f185621f24e5c70713961fdc411885111a601e40ca818b0a1214fc21a895301a52b2e32782b2823f22940aa84f709521c1c263832502ca047c2d5825f0dca12dc57a85a1098717f43ae84c28fe333e4281c75d138d1116192800911a601e40ca85110a6a14f400785a90fe200f467c86410eba1c9a0b2c3250889047e19b81370a06310c5eb86c7063a0c7c5ee8acb0012007446980ad00f206540c5851102ca30dc3b1878b1556047c2a981c503452b2e36687d9071e0e4451a80b9038a15e456583b9093d2f5e1928989065e08545eb800911a601e40ca85a30a221fc25ebc7df1c3e168c7084503864a1c1c438886b10de1f9c004801d11a601e40ca818b0a2214d429e816517aa140c30985a919221fc42438215093e0cbc1db8c08978f13dc09687071ac61afc1a8815904c2097c1bf89cb015601745bfc7f710a1229627b812d064a229258accf90c8e0f1401e8aa2914b1c1c6b186bf06a20564130825f06fe02ac02e80bf114a0eca57cc5f508be0b747124a9d86ae096438386050bc21b841a88d6f0292250a35fc1450d7d2a4619287070556234c54881011bf92a4603e81eb05562bdc0c585350a7a05b424b83b31922003a534c1010206214251cc101020620024e5c325024a05b407486c115cd22960b6818a8fe31c1c37288d3090e017403c8bd7093d1ba6039818e8d83055435fc1eb12bd04c6249813101d206c46bb46bb8652124c09888a501d116862d58dfa898728fc393417f82fe1bb437888ab07022a420bfc6f10b421fc454e8b7f182e22b43788a9d0dd216845bf84c3105a05fc43386bf114217d43f884f10aca203435d86c10b46180452188ff139622bc2708331162a1b5438f84bb0a2212741e38e270b21272e2b287451bb6327c6d386811395284e0b680e88fe31bc454e87f118b928161f38a3900ad1fc63788a9d0b42130c416817f10ce20343f8889b0e8e0de41ac848106f616141d047f1953a1bc42d08b7f02fe219c2d186010e7a220449988ad0cf61d0c06846bf89e60f44037860709062c1c2008433178215ac53446378dae1b8412c8a711b590186279806087db0f941f583cf1b52015a0bfc6370d7e0fb42d087f1071a1bc42618b7f105a22bc27881fb013205fa4e5c53117811fc635f86f10c6e3172068c6e701a11afe31b85a107da)) (q (ReplayFast.packedGroup 6 0x1b142c384c49b230c946c84db38e6a35543358b9a8e631b0c39885d09b2301e41ab84f7025a1c241a88251023e0f540988d911ada37fa6d6cd0110b9364627b812d07aa0d5c6c88da98202040c19287091ac60d4412883b1083a13141bf85709b2313dc1ea832519e135b60318cff94ca0562678c12d0e120d5c6b183510d7e04c412882cd02b2018c03483b11ada02aa66cc3c91ae130ae2bc8390977f14d46934b8d8c961fcc15b4b7d977e10420b2c7f7125101e603c8165118e22fc573c7f71189116605d8a5082cb01e408f8165124a247c48088d910ee248c3868d551b22249443b891f026e116448a890102f21c346aa8afb0aae1b024e5c0ad11a51b061c7839105d21e5222cc91f124a1c346aa890109522b320b2c079185601e40b2887f030b1fdc43e416580f2047c0b2818483b30e9c1d488d50a9e12ba0c2c18511d22444498891d12fa147c58686c70e1e1c445a98cf10e4506162638337026e1fdc494891b1ac210a46b8416589e601e4263816511d2244449888fb12fa147c58686c70e1e1c4459780f11c420cba0b2c0790fee047c0b284c7121a13cc47c892907aa04b4384832505561b04534813110a202040ca8511186e07642a484c509222b9c5c6818512a6251a0eccd750afe15f439b8739038a11643378c9682cb1fdc59b889680f301e40b281d88f331e3c08d46a78a422dca0ecc84d117e131c67f416580f2131c08f813702ca22f445f88c70a9e05e419b8c1303b20a5e28880dc83b329cc2bf857d189e32b405d878d0f3207620b2c29702ca220a132c1df03150596279812d0e12131c192837f05560df43608be904ca14d41a8857102a6059214bc4f3025a1c2443484c7043a0c941bf86c101ba144455e80eb02ca14d42b8416581ba14f428883250dce0f5438484c51aee1b7c2438491093e2e0c1da86410b86369c14b8db281bb1b9c39687290c8e1d7203cc079008604940a180dd1202236443b8b7d10ee2cdc44888d3055601f457b886d0a6a14f40a8c00f046627fa06ec0dd139601e409680dd021a367435640dd80f204b402180dd10fe2cdc0b2889881bb01e4096810d01ba367443a40dd80f204b40868151023e13dc6ce80dc82a3131c19b813709ee0f643534079823e01e448088d910ee05445bec85b0dd303bc6978c431af5054643b881d02a22cdc448816591a62df427b4151864a05940a8889082cb1c2436084f306fa0aac132835102a6055c0b286e910d9054659b887680f301e44e5807902a221fc66c84f69b2714f46c24cd9966e226441288d316fb17242814151898e01e419286e70e12054444c8beb0a2214d429e8d850b4a1b9466c8e2282a32cdc43f4079864a01e40a8811f026e2df2651c85d0792214a648c96f10b12df626383370f9d10a622483a70912153c5268a0f0e721c4c38a866f16fa10a23e7c6ad0a9e35c460984491a021f3c42e46ad9a022162214c449072610a435682d907921a425bec1c503ae31b203cc15109ee0f6408f84c7066e04dc03c82ab16fa1a9e62e820b141e1bd42a784890e261c542248c130d4e1ab40e281d7188631b664b87850fba1e3c656407982a2047c2638337026e01e45bec879130f21c443a89678912153c446c4b10f9f320406c878f19021ce41c8866f03ae1e1203cc37f02a213dc1ec811f098e01e41be86a918ba1f3c06e854f141e1bd439c86c50e261c5422486a70d5a06e40e281d702b203ac08081030fba1ffc33789b28f9f082c3e7854f141e1bd40ac87130e2a11240dc86a70d591f3e0808103166e1f7a356c3930852160417487ce8d5301046f7420b966e223a03cc4c7023e054427b815302aa055c03c86e704151a9e17585f71945084662e86f50892328a105c37f06fa0d0c1a380dd0422082a1a1c01102da2df405540dd922e17c406e420b8a9e082a108c3650526063c0c585350a7a0204446420b87ae0da432a872d0e4e14440c2875d16a615f415983b508ae1ab41fe40dd922e324417586650af501e60aa8153023e0dfc0a884f701ba1b54704837d00f103760aa8153023e13dc1bf837d01ba382403ccb37111e224c3ef8a4d00122254055807912a623aa06ec6df166e223c4498a4d112a03740c0c6470c1216f206ec2350782191c06e4151864a082c08f84f307aa1c241a882cd04ca05440c0820d9a02211a0c0c01506850546384820b06a2047c16682651b261c2435f835104220b346b184f307aa0dfc1b480ab0362131436a820d02a206044c387290e5a1d7435486a701a508360ac80bf1bf60652105c32502aa054c279820d1a02211c105820d09e634044238153023e0f54098815702aa1f9c374c00907aa1c241bf837d015601e40c581b1098a1b546d68de2841b054c08f84f307aa04c46d4820d06871c241bf8cc9051e259c1b4420d9b5205540a984f304171b9c03fc37f00261c241a1837d0156082c63686e900e605c403f81948417083410586e5092237ec0ca8bc900ff01fc00c4dfb801a14f403983c51b4d36a60a9811f09e60f540988dfb1b5237fa4b3c1b112ce05da6d4c37f06fa36a26ffcd010ff136a66648009015601ec6ff8655138e36a415b4dff846633226fdc153023e13cc1ea815702aa1c246fd837f0daa13140d885711bfb14d40c74dfb87aa04c4384837f06fa36cc6f183b3166e1f7c32a8be91c3e) (ReplayFast.packedGroup 6 0x28e41558bc5111d30ae1928709025a29546b18b7d08220f5400a800d04b60dfc05586a918fd301e0328d24889f01e403a844e8af7057c0ae837d018e02aa227c3250a2a1374227887506fe153c6b88c1307920434437857b02bd113e26e83250a2a0cdc09b85f104761ab4227815d02c6010c0928049180e300646982ab00ba200228ac709025a057c0ae80c712bd12de386854f09a62c5c29185151aaa35a4640866b1366075c25b4b71817a1602554c1b902b5050616f821d155209dc0dc8b70823f0dfc384811f128a011c1a0407580ea050443484dd0986293607581030202200c1558bc51105050626e807501d605043fb887d02971a0c39b8c2b1575050626e80750296053c0a08079066e04dc680823b149a21646808bc70e1217c426e80eb0b8e0dfc1be8cc91bde25141e38047028602ac42f87f308f6034c019810901be12fc2b8850517d1293609b833709ba08ec3fb8075028203ac03c8c01149a31ce51c82ab041530060758a6915bb0aac5e28896949b1c2426e8bef06fe0df44a28047015602b434187370a9236cc25f84870fb91a0e3628347852e128203ac075068e04340968d9d11790d1e03a84dd00f20d1c341884d01fa148435384a1117a121c3628587097d1a0e40785c700f20d0408f88b719b222f203ac4dd00e90d061bf837d01561aa4718407580ea153c244868300ea35c41e484490a9e304c25481d9091201e419b813715ba21bc1bf837d0d52283c526873902b619bc0dc8341096f12dc2c04add826e0cdc11dcd710a9e10a4609417b8f1608ec3b140758b8e05ec43a85f1068a21d4356837f00ea113e0dc81eb1552223c1558c7280eb1cc4356887500f2056c56e857b00ea300414d844f0b8a00c470f407580821ab43088c01171a02fc04080749803082c43a4add80920854017827705be223c1be834305562002523c54d1801281e3718d25152d278637385c082f701e42e3811f02f60dfc2bdc37d0d5105ee0968a6502b5050e3328ca482631b0c4d3411f825a0f5454b850b097902be10185d280f302bc4638925098e047c03c8131123a0f5c41283570912340427b886302f603ac0a181030202128456487ed0a2224c412889e506fa0dfc36880ab0e52291c3ae434d860602aa0bdc8c700de05ec0928357069a1fb4510889912660e3c49782d3140d0d36094806f104a0d5c703417b86ae33fa098c4f307aa249409683571a02218c6d483570e1204b44f281311ada1fb20a4c25504fd02be1a688bf11b2240408f891f00f20d5c2bd810d025a04940948149122a374460985550aae378c42d80fd01de0cc419a89e10d8e0c740148d550ed22b743c981cb02ce0e54057817a9bc705e445f890106ae04dc6f1886d14422244708c391071e02e416a87949c0f0f046fa8d5b05fa354a6f1c38f05a6354a6e8c915098e207447985ef079212cc64986cd0d9219942e98921046e0bf46e8457b898e23642bd89151bc603ac27b83d913c212243ee8dff1bf6216c0778331066a0c7401485f89bf7040c6fd4dff86ae0df440e825114420dfc44880ab1266291c4904de386ae13dc0378cfe99f71afc7034c6d8ec61e9c124457b898e2074480891f06ae1c2427989e507aa23cc2f78c6d01d60c941be837f015602b46f184a109461f741dc857b10b603bc28c8391071e0cc454581bd19f60c7456e457b8af637ee080886c98db0d5c38489e5026235b4436434d80f20d5c08f84c7069a203c63685490a9e22f4384812d09e627941ea84c51aee1b8c24383b10af637fa636c34d18da04340968c13117936466c884ae98db0d3408f88c100f237ec45e84f70fa3203c39c8a4d15f6197446188c506fa183c1bf82fd015611ec32386b286831c4c6368c4f033214741a087d10b01382603181030d7e0564703c1df015537ee08f84f307aa1c2403c84c71bc637ec6ffc84d0a42381a6fdc3570e120c946b1837d06fe02ac4f286bf0af637726c8c6c50e6d33c651a8330953b0f241f346bf80d207ac0ac434d869a047c0b2834d1b2213cc60487310a9e2a7435f47318fee246a35fc07909e61afc037835706fa1cc45f6815915f3077c70b473186fa09441bf80ab148e2be457d866512591afe3fb88228af7040c6784131865204c21a6c0791b220d3402181250252047c279810d0d7e05142bd46bf9b3a245a2bdcdfb0a9e01bc1ab837d01561afc48c85e90cca153c1ab89a70af61cc41698d4b046e09fc510822d100137ee1ab8dfb06fa02aa6fdcc130d7e24644b3c6650e711afe037860f05fa23ac5018289006a20021a6cd9109e6047c2638337026e0d343e744b7817a0e4a1a6cd9109e60f6408f84c7069a23744828917052e315a1a6c07906ae3644037896702b2040c08080eb0d7e13cc263837d06fe0d3425b854f1002004c51080ab111e291c6aec933123112de3688a350e6e0ccc362821509420a14288860f096d259e6c884f3098e04dc0f581df111b0cdc1be80ab00220024009881712ce200235fcd9100f2047c19284f307ae01bc1ab84c7026e358c1a88251059a1afc3568dad0a9e22340ac80eb135e0dfc0558a4d1376217c1da860f1ab922362a78489066e06e42bf85210a9e215444646bf9ac61afc0ac810102061b9c1d94d91823e364407584f7025a1c242638def87aa378c2508331072215e451a4de3890e))) (q (q (ReplayFast.packedGroup 6 0x1fb4081811e8867040435d434f9a020aac4314347878201fe11989f680eb17443618bd280e701d403c807300fe20743e782590e0e22fc3c880d987a6320a065c933112101fe03988bf00ea01e403f885b01960d5c5c289fd025a01bc1a340cb923e22fc46c890101fa0cc419a86c70d9a3554251802911ce35ea03fc07500f2060c5c2807900ea060c1eb8073122a247c40e835700fe01bc229812908a218341a7828708020ffc17e84330196121203fc07900ea01cc45f807f0aae12240bc8337026e23cc2f783c909660434229804907d20e4406c80bb0f1a3732229c81d06ae24da03fc3570a0628ec479810d00de057c6ff8dfa80e701cc03f8ae6883328b42bf41838e121b7203fc07300ea0d5c03c807f0e0e1ab43e78b850e62060c0868e0483070964383835717ae0d4401c832916fd01fe0398c0900e601fc5c28075130e01cc03f8731030604342a7816503b210620c1c07300ea0d5c03c8183002624da20ccd61096a112425b418397da057a03fc07500f21c2436e8c0880e701d41ab807900e6203c03f87cf117a134c31b407f80ea230403f88bd0a9e134c28187d1116d01fe1ab80790e1204b451c807f0dba0f54426806f02c206e40c186d5097e152426e8b9683071c2403c87be80e7060c20c8072888b096438386011a4227ba20cc07900ea0d5c38386ad0f9e3244269854f00ea0d5c222418380f201d403983570e0e1ab43e7841906ae1c1c35687cf04b21b4c36b889f1ade0b44055806903d6250c0b18a3f0d12114c311818306d110665c282590e0e0d5c3f8854f08311fc612c870706ae0c945728d6f152201a444789431ab91f3e12c870706ae04b403f8a9f13ca00e41d740738dce01ca36ec3571472040436e407380e61c245c287f1066e04dc3e7488d8082057a3f8c0730e120f5c03a835700f225bc0378683135e01e403a835700de1a0c38486d9111a1fc24d7c60d07fe27e41e087fe911b1c245c2854f00ea01bc446496f80e61c244b78917149a23d24b7c07512de261e034804111a525be38489350db201d41ab80790d061fc42a7888d9826043403a835700f205840f58709026e0dfc446493786fe05841be8e168fe3037429a853d1a6a1904393875d0c162c244fc8800868f29940b0407380ea0d5c356807900e60d1c3f883d7114b01bc1ab860d13f210041ff83c113c631ac0928161019e257a3f8c35700f228e43dfc3570d5a18341ab806f025a0584192895f019a033c6a98289080604242d880df0dc90d1e03c83d500fe324449a896f068d01ce03a83570d5a01e422880728dbb0d5c0968a3900fe279408183ae88a30d5c03786830c1a27e44f1845102060f5c0d38e068d5b010c02284108d070494080815e88a328e403f810302021142281c3c91b2101ce03a835700e6140c108c22f0c16273c544834b00c60f12039c07900ea0f5403f86830eba01cc39487270a6a2d145ff4073926e1ab403989271a920842039c75d01ba36fc39385350c822ffc039800f002e347c3ec46ad923223c448b8d4b0cca1b72341c60b06ae0c941be8d6306fe02ac17e806903d6280c1448161046204941d9447b8b4a18921a3cca31ae1052e23d840080ff04b452a407580ea01e44c3407582962b9c0a584dd0986052c26e880f00ea230403c807f117a153c469834701d61a0c507434783d6304c086815b00d602fc45b81950a221f0a03fc37f09ba21a4383812d00fe2514075810302020ebc1558883043a03742888abc84171fc4281414b868e061410580eb09ba052a1a3c20b068e25bc5e380eb0fee2b745f64347914a082c0758075066e04dc1a38dad170a1ab42a781d9179e12244dd89af0fba0ed467c885f0f7e320466685f719760bac36e434798e62e140758489068d22960968709041603ac03c84dd0d061cdc2a484bf090e0d1a2bdcb371125082e105857b10ea153c4528afb10f92296105857b10ea134c2a7886b10e201d403c8d71147604341bf837d149a21bc1e686a90f76056c0dc88a4949b153c14b87c389121f0c5a9457b8416061403c807f0419082e680820a80ff0c9403f85148417082c269854f066e04dc6b88a3b0892320462180d90f1e33343c2420b80ea01e4105885d10b22cdc4248bc7068a04b4285ca4f0a162e8a1a2c9c70dce1fc43ae420b864a01d403c8a4d068a0dfc28a89170e0e358c2bd812504160c9428a88d3180237b2526c73100f21c2409686bb166e1fdc1be8823112e0aac42880811c6602ac132c16904c90d1603f820b068a0df4155837f149a2004008834303d6234a526c00b0012234c6008b5e80ff0c941bf8709025a1aec08f894506fa011c1e880ab03d6056c05f805d03160ebc0d884bf0daa01fa03ac07900ea261e45f898710ee236448086e910b62cdc6fd82ab1121261e43b881d11b22404374885b166e2244155898711a60df41bf81eb0686058c02e886c930f2074469837d06fe07ac1a1886d00ba0d145af444f81de34ba03ac44f10d2261c03a88bd149a1a9c4264075930e113c03a85c700f21c240968a5507aa04b4384880f0b8e10445be8015001a096c1bf80ab0d5231f40b04a398e1204b452a851502be301c1ea4987889e01e403a83250a2a22f42a783250a2a22f44078c13021a0dfc2bd444f80f2171c03a8c2b170a113c19b8137130e03ac09b823b1922) (ReplayFast.packedGroup 6 0x26441e38c948163148407e84b709421e4c3b5848d039a059c2c180b102f9035e0bc84dd098501e6000886901ae01e20a0c5110a3e116203cc07309ba226c09b826b15ce01cc44d81370a9e22f42a484dd170e230403c814084d722e457d8a35118a0cec19e823d01ba14446278450830b0aec15e811f98de0cea000cd010002047c42341838e72113439b8a350e721b1438987150676037415f85110afa15fc24f8427096a2b7a03cc3d117460434135400180f201cc000811f10e221ac43a8d290a9e060c1918d1d0e261c544ee87c30e720afc28e8bb70d2212d465440018002047c0c2400180f204dc08f8c7b13ba08dc26e84a90dce03740008a790a2214f429a8879189e2f5412285a50c821c9c3ae8181042a258407880ff142a1e2c08e420d8dce0832135c70506720cf411b86c7146a1cd42a4865d169d047e135807881b301941a3407980e6212c08f84a9026e01cc26e886701b20e2c03c411f80e60784039884b00e6047c453420d87a21c142ff85a3177608240c0411f80e6219c40680d706b62cdc44082ab00f201fc4038065020602040d38df102c602ac0dc828d17ee0e4c45682d3159501fe080807e80f3219c08f807881af083445f887701ae216c46c89010dd1083606b820d090912de07e8abd094212346d74485898e130a106c0d7090a083225ac1c51c01121606b826b00e6340442540d781ae118645f8073115209ac43b40d781ae061403980d708c2131c1ec84f310ea060c191446180e6219c53189dd098e04dc27b84a9000321bc43488710dce0374288853d0a6a2f5432087270eba2c5443c8245048e000222cc0dd118911462bf84590af90ffe0818ddc80ff0cb403f434581fe082e6d78d0e80ff049c03f40d7898e01cc09b80d7117222cc44d8b8704160f6427988bd1ae20f343dd87bd0fea0ffa105c4c713ba08f411b8b871182298c45988b902f213dc45b84a90bf60504462870d0a3e172c57d8735189e185432e8bb515ea160c1e38ad914a105063738b871182277411c8a630282082c4414141916608744b080f101fe1d8c06e878b0689035e06b814109e6131c1c5c3d90b8e01cc191826b114d0d162888c4f023908ee3868c3b197505960d4838a828301cc06b826b023f1fdc59b88af068a220206bc4c700e604dc06b83d909e6047c0a08322823f047c48b40d9914e08ec45540d7932601cc263807909ee12a409b80d701b2059206bc13701b2241447a857b14c627745f4823d04721444000cd75189e2aac3b580d70f1a000408e4079915622843fb8079115e22b459b86470dce037444089c70c9a36e42d282931b4e18941e286a51c1910ce0b88dfc841317842ed820918c510a605d8794883302e45b843ff8a9e283c51a87390e261c5419d8787047a1f94338434f86760cf408b8cdc8683197411b85de864712a462e8d71141e11241e687130e2a315c3dd851d0f0d0ba668e87390e2611345c4425f810206540c5803f0a1230b206bcc370ec631a4246833d01ae12820c1c54f10ce05ee68e86c7067635c40a7c5cd0e7105062a78a0f0dea28d4362897b085212c208fc137023e13cc45388750be2036208fc8a110de264c06cc24112f636944a086bd0ba60c8c51a844d0cde0e9c2a9811d0f161e3c634878505d2300a03fc493142501e63328de480e701fc039882500f2047c38382590f9e050403780d8828301cc03c807f023e2494680886306ae1a0c222411f80e6249426e8d0110c601fc1ab8825122201e419b81371256060c48e8489023e012403788fb0bde0f242578b2b07d21544086857708c212840758cad02ba1e3c67d82b90f09047e039807900fe24946808863030624741ab811f0a22147c06e8930823f122426e8b53094203ac1da815f02c604340dc84b30b060f1c1ed845707f623ea03fc073118e249443f80791a02218c08f814100fe053c03580730909053e024891d118e23ec1e985fb154a13742448d0110c62264228814f094203ac242809d013607ac02e83430fd901fe48e807f166e122426e84510bfe2d4c25083b501d60ffc20183c708ae2cac2c1810d155101fe48e8d0110c623ec1e98b370b461c1c26e8825113211445398b5301d60ed403f814f0fda04940ad81b903be07ac55080ab125e09842fe85e0829f168c383832704be08ac2d082130bca17f414582910d1105063838925025a10cc285812d118e21fc47d85fb028222640bd814f104a01744694141843a33040a0417b825a1c1c26e889908a2053c081807f02b60ed40dc8419093d047e039892510fe209403c8337026e24ac08f8709123a0d3c0bd88fb00d6234a08fc073066e231c43f892512562cdc44c8d0110c601e409b811f096a24741a7817b11f6019444c892508a229cc0758341055604943f644b5947210cc081814f85561fb208fc33700e6231c43f8925125634044318079026e047c48e817b11f60d3c0a78147068320941a04485904a234a1a7c137066e21fc495891d02f623ec24483d7118e137459b88991a02218c1a78899068e1fb4092810102b606e42288583093e115c63b44518a22147c5f5893082f7122448884dd0be223a41e48afd095e2cac2a88451076e0ee40bd8453863e34ea0bdca8b023605ec2e9445189ba2d4c2bb83e4823f24946808863086621fc4928d0110c62cdc44c812d069e)) (q (ReplayFast.packedGroup 6 0x6540b6808100352766349838e937b233c0c849af82da25bc0c7427580aa09d23a5c74b12d1261e01488e692df14cc29c80d692db06640f0496598860e440cd86c08ff71d3c3fd494382c2095447f49418da21b643a7860b0c8e24ec4f8818292771b9c3a7860b0c8e240c2dd49378c1e26f244fc4f113010eae1d383ab0b9d20e624484cb89961d9a3fdc647120627d23f8c2bd12911f6e397838d02391f5601484a68fa308cc5c647cf8c961ae23e1c8391069050629e81408edb1db456247a38c121aca26fc52115790506329872c823b047445f8141000220bc45f846989be2c3a02dc4df094e160c09f80b70ff60f8c234805b0efa1f523c9c62d16611e2e469830b131d1cc660e8aeb19f109e64b4827914e91aee155881d1a4e035c4ff8081083d19163228293055d1ab629a8dba8c9b147422d85828bc716942de45798a7a196439642a585561cb432c86450ade05c40c88081054a178c419429785562fa403c853d0a6a035c419411d823a000414b883d1202236449180f916460cc43868bab0d9a145c2938335151a290401488e719c10a5e4ba87f71085082e383825913590476000811d107a236407c8b2306620cd455d86cd0fba2a3401488e704162f0c1c8420b8fb61c5c0bc852f09fe28d208ec29700022c8c08e8d0116f62aea08ec0011646130c61c8abb068e03ac07c80ff041620a42bc882b0c9a0474416464d8c9a0aac1bf837d14ca1a92105cc81199a310c105876a8d4b0d0c0ca808110651936155853d0a6a035c2b788330c8a0a4c5ad46378e2a37a2261c3a9074a2a344184451990237aa191c6170e3901ce0298cdc80030004463892500e622c418d891111d20ba61988c8104bf2b0c0f0c0ff01e20782121c21b0c6d07861c7839113ba02e415d84aa82f72f7c3ca400180e60004454831b117e240409b8a6302f6335a0c1cb09078905f62d28db082f70e3c1c88331057602e40cc814f81fa1e520a2ca5d1135037630089e080030374000807315ce051426e81e102f631740a7873082f707841748d130fee31ec4118243021a018c0818081045a38cc0be825e828b05145b681e0828b2b9c0f084c7178e0ba40bd82430012018c0818081045a05140c1417b898e13dc1ec817b0e61060e5e382e90306090a174c7f711ca24342bc8896848701fc1558b7e830708b412f417d8372077c1c980ab05a636d206ec0dd0c9a137400089dd0306153c6b8873902fa173430088c08307137453189dd116622e400081370306090c174852101fa0d1c4b089c100521e8a174c8830f262132121c31b19c9060e45e84dd0d59047608e814f074a2d4a08ec31b066203fc08e414f8a9e053c64d40dd8c9a000409b84dd19ae1b7406e8c5d0af2053c35d888e829f137436e854f098605ec49d8d710e72075c1e482bf08a20ba206ec64d18f604340a7807301ba1b5c36886d5097e06c46c740dd8952193400081370d76037208ec4dd0dba335c63d8c37068e313c08e87a30f1e090c3c281d7072602f42c140dd89521934000813701ba01bc0c140dd852e137436e8c370af203720bdc54f02f60c8a0a7c14f0c9a1e2c18d8001065e085435247bf81e231423d1c94f0e7e1d8c3c7811d0122022c6278d3f0e262eda352c6e70caa1e4c42680fd13820ed439386a50b891e4e32a822f17ce14d429e8b830b4a1e4c4e3478b80021e2c27b806f0c9a060e30681828f2727d43ae478b895219340a78001026e1aea36ec44d08961ce235dccd718f60a6c18d82691586080c1988c8101fe03c408e82250f461e3a352c60b0eb9053e32684c70002053c35286bb09ee22f46b8854f13ba1ce40be85cd141905f62a789dd0e7205f42e688c08d77131c356c31b14c612a4459813706620cbc07f80f104361cfc3c7811d0282313a352c4c70d4a13dc037818318ba183c2bc893312111a9625481370d4a1e2c35686dd0d751e2e352860b0d77335c1c78ac3046e3762352c13702ae1aec35281830dbb180435ec933124d1aee25486a50d5b0c6c1c88331038a075c0788c7b19ae24cc08e8247121228f2352c60b03072b0c10a8cd7071e08dc4b2414f8c9a04dc66b814f09e61b9c66b814f0952131c06ec88911063404424888b110a335c63d818301ba154c28885350a7a0d1c6ba8b57023a19043c787270f0a1d741238b151125053e26384f7111e0f642a78d71029e0c8a311c2310c451a461178d828c9b01cc40680011a021934425888105560594403822d020602044ff8db9032a2bdc0ef81558cde02aa0a2c14502aa33ec337c2f51b69193626e889b114622742bc46378ec6332c55546238452201a2bccc81071e0e4416a82e30ed62aac311851d0af2325c39b4623957603fc50a858191ce118610d832e80030004230457b91ca1c344ec417782ee0da2285cbc916ad130e269854f1a3a1b1c36287130e2a0cec49d84af0e72160415f85cd08bb2e0433886910ffa11743c444b58782171203ac66500e91216119880282fb13240be44599976325c39a44518e721cdc3348d99192d0e2e244848d02390d1e0788b8e82ef06bc0bb426b825612f20e6c32d12d905f64ee8d711a9a1ce20b2c101065a05b41b48293051a05940c5818f010614d400b41518c7a2e4a06bc32d02da363400b407997d214d429e808102a1000600080d700f1059e12085f10baa) (q (ReplayFast.packedGroup 6 0x35c3ff478991020aac06b88068f07043c47b44ff94822c5c21884ff18951dce04189bc8e7f01f44fa8b008d171854328c59d0b9d17ae2f585ed10dd193e0bf811c891f13fc24784ae868311c43288c2685df04541778341067116860f38cfc8a5f1d3c60e44ad8b4617f455185bb0b4200f601e83ac88cf182403283c11b2910a639f879880e7193c2da404f809e01ca0b2c4f10a29043e073816501f2043a0b2ca9901cd043e07384e517de039c37584e5021e1b743ed857502ca1c5c3eb42ef8dee31bc55b429789de0f52105c00f00320eca0b2c68f029f1bac4ec40e78dd60a5c39787db0d1e27640738c05071a082c0f7853b029e179c2f485f5126605945f488931112142c0a0806f08661ab40ba81030fbe08a4129808701860a0a0a7c68f13b2082c3ed853b052e07bc345872f01ce30142ba838d1266053c17782dd19ae05945f4823716ba10a40d081190e72223c32e8665130a224a214c6dd012e1e243d587e90a1612b4219824b01d60e4e101896082cb21940b282ab12161f9a0a7c68f13b21f6c2ba814f0d16082c36e87170726067c214808d0cd2076c39a86970d321e5c3cd879d0e261c5421587830f962b7c297846709c230da214c68f0fb615d40a789d90d1614ec21486458c4e2f9a105c68f13b2053c60288471266212410585e90ee5082e3ed868f13b2053c60288471266212410582d3154a14dc298822f0c8a2cb2105c7db0d1e27640a78c05108e24cc42485750726082c3b9c2a510b90a5e0a788270d1e276449982968853067c214869a8d171cbc3ed868f13b2039c0a7838d109620b40f7853b126622040b282ab1511067e0cc8bdf0d8e0cf208fc669047a047a0cec19f033a28d419e414f9266301407e80e70d1e27640a789631102219c15288aa895b199425689a6854b1804554420b8dba19944d386990d2e0eac39c87130e2a10ac05d819b0ee5039e34789d9041624cc3ed82a50d160c942ba872f0dba053c073838f05ba0bbc1c88357071a224c38382590f261e541a88199025a304c6a5414f8dba053a345c68f0d15082e347820a8f270e441c780b913e10a9634789d90fb61cbc10582a50bd228fc54842a58d1e276410588270fb614ec2ba8acd054a0b94415837d05562baa121c22304851bee16a879282cf1bec0b34a1581fe28521f8c70507e12b963838b4e8deb0c9457244c989921bd257ec70315f9120e303848295df1b9c5774b5b8dce346222cc6dd08b112de61b84b6869f1bf41a7476d8e1a1db253dc3a514f51176226845c87e313c41f84429888e10a203ac6f300e9050e37981428073002401c4b4f8c0238aa572cd6315c929b63738a6c96630aac6cb47d180121f4258ac0091c112bf61ab8df680bf017c6fa448389e6120a538c5a314e10efe30383be81bb168c06e48398df220e20c0c6e703012bbe29a8ba0939707dc6cf47c389e22e72369c575164505f6373817c8d4b1d1464f45e58dfe374a2d0c7070b410b1e3238daa841f0b1c10742a5904e1c5c499882b05560df43ed853b106e20c42ba839303720a9435286d30da203ac577883f04b217943b684e10f8626722f2c73517be197433485e50f2a011c4e54aef8aea19944d386990e72307c3b64aeb926620ac4138837071e0e4417782dd03721e543528bdf01d62bba345c20b15d62762073cadd06fa0c9455285370a621b9c32a8b2d052616941b481770c4a039c34587070dc92bae3ed838f05d60b94423886515bb14ec5f44acd904e20a459b8297852e20aa554c5a30e792a462fb882884172764554838d0dba0e3c07e83310d8e269c39a865d1522082a565c06904fd2a4607e8331063a1b3419a8391037a0e3c16e82ef05ca09a404b87a5044a00a4548420b84163522554c9d912661b741c7839105d60b744358865039603f453d83310d9a2a42544c90b100d28fe4138a890a7628fc5f3450b8a1605063738140954b2fa44244aa1863e0cc2548c5ad094929ee5908987066127663ed857513b22394486892d0ab2139407c810f15321f5e3b6873717ca1f5a51ec0f909ca0cc453a86cd147a00a4251496d838e03d409d455993b224b453d890d11ca1564457879198f60e444b1896d15851566486814f1252210c3ed835704b20e443c881b90ab20f4c6c0455989e204b454f8bd71a5621420a7c7db0aea199439a8739071e0e44363819b05de0b740a78330895b1ce40a186c70e2a0cf4256855893b32764470890914f609a42ab494b85a608541ab82888aaf1c3439a87db0aea155c1c782bd1599155e58b85170a4e1c3457d8735071e0e442ab82bd0f26252a544c20b107d28f618e8a3c821f074408749d98e1a1cd44ec871c8d4b35943524a7b94f62a24496476d8e261c543b647d78e6a1cdc33487d69513301443e476d8d8a1db253dca7b10f62424470874b15112a362ba8a62951329ec48488e110f61ba442f87db108207bc420885f166e2c5c44a8511055627740818101003529ee602886b10e21c3458b8c3b0a2e0e3c1c88bdf197d277615589dc94c7259439b4a558e1229ea527c65512061cf2526c5331b4128f64738cc513de043a51cc65316ad1cae00b800f16f1196629b86590e5528b62988b2c942714ec394474b8722310c3a589ee941b017406949f782da06424fac365031527c60cd879493df070461849dd831e) (ReplayFast.packedGroup 6 0x74444c88b1129229d438e82b906fe0854313898f01550a5e0c181b311d224441c881c10f0506ce1c082dd0366338c14b87a2836706cc3ca434185760e3a14bca99068106ce0d982dd0a5e1b9c48688e50df506ce4ba81b305ba14bc3738922836712a416e8565182e33ac14b81b3021a010c1c0867f01561d24272852912da13e23d1c6e7115d14be54c852e852f1b54368829709890b7654c82dc852f0a5c25f42dd8f461fa43a287f112ea236448082dc8fe325d45fd47e981f21e8c2728abb0fcf144439447d992c622b2350c67f0d42233c2ca47b18dfa372a3d1c52f070219aa37dc92d05bb0e3c16e8391038228f2297c3810681133e3a484770aca35021a0c52f0df60d0426746fb872207043d1434189f211dc3a484e507220e3c0dc81c105a6126c44e88a301f22eac51b86fb0a220ed44408c1106822dbc2b08bc08f470e3c24d889d114622b43c9c2dd1479133e3a4879307a62ba426747938f2613e624d884a899f04dc27c8795072206e43d184cf19c62282267c4cf09120f2416c85491baa164a3d1cce311551e5624d88a68f271d242b2839103721e542b284a90f8e33ac1c287928f3b06842ad479b8c921824357478b87220e3c0e0878a8f2b14e460d4529919e25cc29985290f2719e452c478b8152318465f4783871e1bee0e38c610df51ba62f485d08d83126c454466b893622ba2d6c4650b05082e211820a8b43122c250420b802e082a2c6c8610a72248a0eac1d517e9146622585188ab331844ae452f8936316c454421391fa084a294c8cf0a7225ca28cc44908cf327447e42d98dde3272109c8d51365071e29386350e4502a629380a883071bac2728213054e1f6c2ba810f071e0e4405c81c703821464472846701f20b6416a876d0305146637584e5072207041c780b904260a9c3868b1714821cd428b8527057a185428c44678dd6139410982a711ca03e453a8969146e0c740148467198a27bc1ca80b514dd146607c897888cf261c53a42a797ba1c3448642138dd61f6c1098a990dba0e3c1c880b903820a9c08788e1112a09e416a876a854f1b9c3a787270e5236fc50987b0849f087453a421389ca03e42d68aba83071bac39a81830e6d076e127821283072f943f8417b81020ad20a8c4770f4501ce15382f91379001e0878073000e054447089090dd1059664685bc800f01cc0bd816503061e0c37584e1021e21ec48488e101fa2b8c0778b6d0fae1e5451b83310a52146410a8a9b076a0ee436386cb063a037400389270f5617bc6aa866b049217420c1c16500e605ec3cc852f0a2214dc0c1886f0397138457141838c8e1d3c481818282cb155c087879902f601cc0b2887b00de183427a86e70396303c44a8a4f0e7a08bc396858d0b4e16942e285370a62100400b83c1075d072e08780730aae242447086eb0f221fa4456894b071d059637386470e9e182448185bd042a1f5a039c07302f61b9c087879902a2217c29d8b37181e1cb20a8c17b0f321d3c5ba407382f6155c3cc8151098e1334270807311e21e0c43788530ff625040f782150b422b0c450407382f6155c08787990396303c039816510be14ec5f341658c1a1d3c3cd8a4f109105460bd810f0f3205940a881db08cd05460b2817b0aae043c3cc815108cf217c56e889482cb1bac0bd8557021e1e642ba81cb071e0e443f386dd05aa119c470887b115a1e4c70883570e6e06643b68c1301d62464192816488cf1e640edc74f0c8e240c3738a13183a211c29b81839276182c0c141cb82f6155c08787990aea13d41c787e705a6076c0e5885f10f61834037835713f21a0c6a9801a83b722b43cd884a83971e6c233884682f7072c0bd890d11ca21f4374817b03b6225c08784551046072c43e890d0dd615643cc857510c21b044b288af146a262c3c541db839605ec59b887c82f731543ce817b03b51e76386879d0fb124de15588808fb31c343758a8d0f31084615587fe83971bac2ac85570f32072c3ec8897126e1bac47c84e10c1608bc1a583b511ca24343c88a37115e03f41ab821110c124de182806f08ce2714457823719ad1f660e5826903b71e642ba81da8b430d5c09689e502ba34ac08087d883b71c340878c5503b5072e0bd81cb115e1bac0bd88e5121a1e420e5c17b121a1bac2ac85570f320c941ab846711f213841c7839105c60b542d081cb0f2b03f453d8a368b431bac1c888e5121a15d43ca879303322f7c609876d123603ac0b2417b8e1a1bac5ee87990aea1c343758c55071e0e4417182d502f5119e1ab860b09ea119c03789370b4227e402382fd13c60a1c09289428f3b1bac5ee4557821e21043cc855713e21e7441449f18aae043c42087990ff608543eb87990e9e1b9c509882693b316044c2c0ff1217088c19a45818b021da20edc6eb03b51fa61c7839116420b540e5407390f61d3c4328073108d1f9e36e86eb0722067c70846c18dba1bac6218391033e1b023ebc0fd06691ec631e8a2c82a311dc27a874f071e0e4416981b91412165c29885490e7219740a886b48f3b1d3c41b88310dd22cdc413807310550bce30786b683b71cd41c78391057a02e45ef82f30f62076a2abc7990aea20c441b88430f3a1c34375810f14c6155a3e5c011001220ca3cecc5510851e6e3a78a0a8f331bac3ed44d58a9e13523cbc8930556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265605b892708be13740bf8bcf120a237434d869505ae0b9c4ca855319520dac0cf88aa932b1984632851d1975037e05b892701be03ac4c8c33112eb0c6c1b588aa92831b9c3944105912603ac4858105178a21e2485c0b7124e224c49988c0820b03ac40f890b107e04142a38353093622aa485c4dd103e0d642a3885d0a422aea45dc2e7176522362798b3a8ffb27ec1d042118202040c10842db85b6042a3dcc7b907411f1e1b5835e8f730dbc487479786b225923c1c52f051208c45a587fe8eff018c6a8452f84a214ba08ec07d11a102de08e88c1127624a43fb80b68efb03dc485425f89ba2b8a08ec38d0aea05fc12f872f0239097e495825f070222aa385c893103e01f44b8425f99020c6c0bf890511ba097c19846df8efa1ff2025c2e1009500be01780d28cdb189c52f41bb822206ec09d45a7932a133a242c53119550f8e38680b786e224aa011c52109ca1bc407a813f027627045e78ac50afe12141f180b70222008c21383bb0f6a1dfc3b787610cda15720dfc1bf0afd12162908ab288e729dc1d0446b86ae049419486bf15f9110e0b88796887b258c45543ff92060642071c68f0bce17dc43c857500be038c06f843d00de207c1ac81ed028232ac29a83ff0ffe08a45018d331b8216121ffc10102de36da071c6e70bee21e403785e7103e19042d28a5b0b7a08a401e80df02020d640f68a1f02c60564279812501c2038c38586e481bf17dc43c85e71182037c1ff85a50e7a10de499889287ff23040c1883f1a02217406f83ff0d1e179c5a285f710f215d402f87ff0202050421e8893155a06e42198caa80bf01bc1e081030462017c25a84371ab6100c27983d6887b1b9c577857901b2342206fc5f5120a23744948cbd12fa02a406f43ff8bee21e411485a7001a2d142f388c11a02217426e86e70e7a27842de8893076a0ef43208aad1a1228dc0dc83c381d610ca178c63b0c92003a0d9c44f153505ee3a28a1281bf147c26e87110ec22cbc3da82f1004e0eea039c073117e137406f88c500e622fc45c88b30c9e026428f82ab068e10f40bd80eb07fe101c5e7871b094e2b24539882f044208646d78627076a10bc24388bd129e2a6c2e289c90f7218a41dd88c307b22a1c2fe84fb021a0f54260417b8556203c4c881b90b06115c0d988030102064c0b8894102f60f0c22141b3865a06ca21ec80f042a2af43c080eb105e2bdc4b841b382da1e0a0a8c6170d9d037e03988bf118a380c4414073918a09a404c815101f201cc45b84e30372037c127888281bf203c15589910366037c4018081046606440b8816912822e340bd82b5056e110c1468473062d037e196816d01be0644041807d01ae14a468a836911a6158c45d41b393220aac01d83c5100610f44fb407382a203e4462809900e626f444182ab03660ed41de83c113a2200c45e8a1b01ad06ce0a888c500e626f444181b30bfe230444685ff118223140398d4f118d06ce0bf82ab013206cc463848512821714119880301ae11ac613448585562bec2a48da10dbe1b5424a84850b8106ce155880f12ea15943e38941036612142e24975917a0e04671889a80e7054446284e51186182403983b515b501ce039834b12e9274e10c831d065d26f610e89d281db03b45504151918a02642ba882f145e054410e89bd11051566229855893df133416c49d38c62340a0a8c575145e231404c8151137b0aac1ff8991855606540c7808102da200a4c3c06f0c0e0a120bdc2ab01ae22d40bd880292f3168c5474975910622e4459845302a2088c4674151910622e4459815092e7114c07f88cf8b02071e31681c718c22a6a039c8b911660854467807311060546197862d066a071c6308bb880e70264407822b0466200c0b6815100e622dc09781b903de20bc4b7c05514dd233e3eb884c82a3192c04c816d00e604bc0a882d1119d15ae0bf8491097629ac2b58000896b183425a496d8926049c2604965874207dc468494b9a5634b2483c41b120d2526198831b1101251e36583309287199c11f85d49283195c3218b828d27121c26045f3996e22f213ac5f304e9193e32788c689ff1c343758afb0e6a0e3c520869309fd1a2e38e871f08621a2c207493b8ea22dd2291c62d0e46148c54d46518cbe1942483ccd3071e0e440de8cbe85670a4c4fd82b292070db4524488d87022e1c44d47fb8dfe2ce23f8c4b1095e04645d647e98cca09042f687e900ea2d642ea47e98cca17b412089908f9f182c3e747a3808622322d8c5b10dc91e560d08b5c829718240a5479383f21204000478b8dde0f242f785d28f07030447743a9874e0ea4259477385aa0e3a3a5c6490d711cfe37186df16051bee08a891a8bc7190c2f142b9845a0ae231ec22f02f914be11482808a53158452642dd8a7214cc21142b98156233c181873e8183064c060818e852f121c37241d198322e4c31e889483831d0c4e941b382da25bc06b83830ee5060e0e086e7030606cc4748911126207443c5892e83a306cc0c189311532218c4128bab12d20e3c14b83910a220c6c1698899037222c43258907128e06420e0c183036625d449281d1126223a44888a99071e0e4443181c114261e4c5fe41d1830606cc474891103a21d2c43f41d18366060c54c886311d22094488826912d20e3c1c882970d8e0c6c169878b0382) (ReplayFast.packedGroup 6 0x61e050804700861b6c4a287470e5104560c381151529057608e8041008605741f1ca5d02b50f8600980090022202410e8be90fbd057606f811d00260044004831b10da1bc419b80470082204440b804303720d343d183e3068e05742bf858301fe03f42a484570ff212f40f6881b100600041ad848916a6152c1da842707f6205444383e107b620843058ae914a6017c4058a8b0b9e186c22843e38372004c008800910da14843fc81ed0722200a1a6ca5d0239057606f8047008629cc50e857e81bf037c41184c7023a1bc40238043099a137440d881d097a15242b28afb1049037e2638047008200240218011099a1374272881b103a201425e8565104a001c40781fb02b6042437380de82ab159444f411d901a0e041b58825002600440048803000f060c00340df8ea6284a05bc7050e02017c4b3882480bf057402f891f01be230408e875302aa07ec40f80b71156289444983e3069a21e21f1c05f123e037c460811d0ea6055440f83ec816f297405b415d816e03ac06f88c102ba055205bc11d01be23040aa805f123e0f8c29d885d01fa02dc0aec355087902de06f88c1023a017c48f875302aa07ec05b816315ae05721f1c05f123e037c460811d067f1d4c4a0411d9252037c4608099067e249c1f1889306d604744558b6d10b90f8e31880df11820f8c38e433f81be026405b805f123e0554460881f14ce11f446840b782aa017c48f80df1182207c19f89290ea602dc449834d10f20fb61ac8965061a23421a6c0df118225d44c440b7867e24a406f88c10dce02da19fc4c702aa017c48f857709e2245c06f890511ba0264151885d04220474449421188a6233a08ec05f123e055406f88c103f6084408e8194857325cc19840df82aa04dc06f80071255037e19f805f123e037c40f82b90c160fb41c2834c87db017c48f8749103e18ec3248cab0a5214cc2b086db0d421d021a6c74905fa2b445a086b0857321e459b82b911250cfe49384370573037c02f891f02aa07bc10882ab135e1ffc0408137000e24ac1c088ab04ca207c1c18dc9057221e2151c52b16e5038e6698cbd01c5037e42e80df053e24a206fc155026e001c49580df1126017c48f8745138d037e35e805f123e055409b800712561d14151885d0702037a151c05f123e191c2da41b385f2368a094c21d198d02de02f891f0ea602da071c41b036502de02f891f1b161964242872880bf02dc49380e310f2371c02f838d02520264494412981c621e41b588ab0636258c4c4832f1126085432a89c707360adc08e80fd10b9038e15189290dce017c28884dd15c6217429a853d195619042d280e311ea183452d85bd076a08546f9849e81c7017c15189290a2202dc49384dd15c6217429a853d19561694320833f107e038c55d80ff0dce09a41ec845f110e05941a683b502fa09ec094434d87d62d4c05983ec82530a8c494805f0a221374571885d0a6a14f465586410dce16940b2833f107e2aec0758575042a08bc13e8ac3121604a445542a380be144405b892705462c6c44942a38e2e0cfc41f805f0aea05fc2558001045e0d342a1805f087e0a6c05b8575103e0aac108870b070219bc132826715f202ac0c5830300d22c7c5808443050611fc1f982a2869b12ac117817f067e20fc2ba800111820a6c40f864504221c2c3378265069a0ada322c0b7124e241446e890710b912ae19f883f095608bc1808359103e0abc1b5881315962342255cb1100bd11ae05983e881c702dc49380e3168911a611985c2867f017c2888468823b207c08e41bf83da0d6403784f302c50236292872280bf017c43c808d118202dc6028926811b02dc493817f00be21e42fb8d0110ba023448288dd037e24a43738bc917d205043968941112632ac313874705c2087427e843306d605c4495869b0d2e09c40dc81ed115636dc232845b0cd2198465d8239107e00745608b9b033a068a0dfc38d016e249c046890511ba207c7018893037e03e441f81ed1a36063a0dfc4dd12a9017e02f8155907e060c46080f91321017e05b892702fe0234680885d0aea241446e881f037e2304000805f1156114c5618c811c32090c10a889315ee1c2c132815480bf06fc680885d011a05fc2ba8001067e1374229857700bd0cfe40f806913ad017e1ab817f0aea000446080b7124e207c02f81b915f20e5412a82d31386352202fc0b7124e15d448288dd02b2058c086833f115611ac09684f70c1a017c4fc87fe867f098c0bf831b1586320470c84ab067d15de07f8a3700520cd20dfc08d1a0221742ba81ed06b206fc0ac8129021a2d7445541bf9a0221740f680b7124e023426e804900de018c03488f5168a117c1f583b9032a06fc494814117d2021a0dfc38d09ba241446e881f0a3e21cc1a388cf112504a60df81ed103e05640b1812909ee16143068782837f207c384812d139627941b9848114ae056403187fe820b01bc1ac828881bf2db4455408d811a2e2c5f48928812314840df408d89ba02dc49380eb02fe241446e8893020a037c5e7890b1b7a24a43a3892b0c8a02342a987e501221e1c3898bda812302443d3836b1156258410e821b0496277a046c8dd120a02dc493899509ba2f3c04688bb06d622ac4b085770436088c3348be08aef1a542bb8aba91771f944e8408d811a22ea4e8ccbb0e71)) (q (ReplayFast.packedGroup 6 0x4c609885d08bbb01a43fd41e191e6131c2668b850bba0fd424184ab12da0f04129886c819705fc49187db17fa078406582a5180a21da0f0c9230dce078246bc2ab1bf62bdc40741e183c2248a469c381115107860bf87db17fa032c0bf87db124a234c43b822f070222a45b688d681bf037c0f048d391a623765c388a891af216c35dc57915de1aea469c17f0fb60e044924295970e21ea0f2c7fd113e079417b41db86560a540ed48d1861a2c7a0bbc015051e0aac0bb48cf86560cb400d48c181d61f62004c009188911ce004847287db00241f648bb801238a23fec0090ff91ee600487b88f2f00243cb45a78012169a1ffc00907fd1e4e00487928567002415948ab8012240a452c00915f100f6004803c913f00244b24873801221ca256c0090959224e00488a48a03002428048798012244a240c009090121760048e1a8d0b002434245478012151a33bc0090ced1616004858490af002452445e18012178241fc00918d520960048c84904700244ad42fd80120bf21d9c009076520860048a24903f002446b481d8012260a17bc00905ed0eb600483ac883b002420e481b8012278a20fc009083d0ec600483b0902f00244fd44138012104a40ac00913d904be004812e902700244ed40cd80120332408c00913ad203e00489708fe700243f942c580120b12406c009121d00ae004802a9017002447f4809801223ba402c00911bd1ffe00488d28ff7002446840ab801202aa3fcc52b0e451f7e5b6885e8f9724dc425402d9136212c01688ac8f47154c5ef857e8f2303cc6144783879217bc0a1405f92f2017a398c98700bd1c2e3fd805e85df0bbc02f44ad895a017a383cd7900bd1c166c0805e854b0a9402f40dd81ba017a37fc73100bd1116222805e8413082402f420d841a017a280c50100bd0186030805e8d7b26b402f40d181a2017a1f8c3f100bd1a865d7805e8d1b322402f4687982e017a241c48300bd1a16572805e8d0329c402f43bf877e017a33ecba300bd19ee42b805e8cef2ad402f463f8c7e017a113c22700bd1966641805e8c8b34c402f461b9a42017a308cced00bd0f761ee805e8c0f2ef402f460599ee017a301ccef00bd1806679805e8bff2a8c02f45fd99f2017a2f2cce900bd1786519805e8bbf2ba402f45dd98a6017a2edcbcd00bd1766619805e8b8f2ccc02f45bf960e017a2dacbbb00bd16ae2e389928b53290c02f45a38b7e017a2d0c9ab00bd152e530805e8a532a0c02f44ab94f2017a242c9e900bd097612e805e84c3098402f425784ae017a129c25300bd0f461e8805e88ff19f402f44518d0a017a221c68100bd10f633b805e886f16ac02f425984b2017a213c5d900bd108e37f805e87eb1c1402f43f38c0a017a1f0c60100bd0f5e303805e87ab1c1c02f434d8bfe017a174c60300bd0b762e3881284e3171c34342678b8e099a0d8c5df00bd061e2ee805e82f7178402f415d8bb6017a0a9c67b00bd04762d4805e8143168c02f40478b8e0f5a022c5c70d19010e2e383d4808317f402f40138b8e1842008c63b0d5d002608e86f11022205c00980090022028418d804102a6010c16e8331065e1e4407580250fda01140ae80470dce05ea023c80b1022205c1088822808b29940204043808204743788811102e010c3c888248087047405080470086011440d8565097a126c2788804808b011c02285e500be061c08e831b066203ac378832f02a605e402080a11022205c24d8b77102a20e40cd81e0830f0e440204153823a004c004801116da1fe208ac5170b410106407811d06360284020881100260024021801106620cbc075821501fa1fe40fa849b08a620145bb815906b220244c48daf0fbe387c08a834b0bfa054a08ac0091022205c41083e11046318465e80a91535037e0cc83908143004c008800910da340405040a381fa2702050c0df002600440048115014621b405088230a3e04741a3831b1022205c2bb897d165e3184391832f04221c3c21782150fbe2a6c1a68daf1011028605080a3823a1bc40098009002221b44018811102e0c6c17440a18012004400987f9022a061c40d81b106b22024050823501461d444e340a3823a028c0a9cb8700bd028e5ad86e70146011c0228af50d120e646c540a1822a0284279881500260044004811d10da06c41ac880915aa054c0f68047008a24ec41083e11016087417082710216090432e8af5103d0f863738e1f0caa17142e185a30c2106c608a811d03da01040218b34830f047418d898b0362028425484f70012004400981870ff10d360228041137d061e57781868363047405084a909ee04540228041036203ac0a98a7312c2144410a83e10c1a0a120d8c0a1095213dc004801100261fe408a81ed0082010c0ac8359046a10cc0c3c6e70282108c0be85a50c820fd20aec195031e020c0b88422822b047418d801312d21f2a05bc02707cd02861a680b701be004c0ae87cb0012004443680a1008e010c08a881b097a15242bf81b903921fe40d88701030d06c602380430982121c5ca4187836215c4282818e822b004c0ae87cb016e03e455340b7802605743e580b700120044436881b01be03e408a40b7808e010c05b86d10daa130205bc047008612f42a4851100260024008886d0306147c4078823030e2d0c3948751016e208208ac1150239) (ReplayFast.packedGroup 6 0x11240aa883709c20fa41f283b50a3206cc06580010896113415385fd17ba15f448486c7093a042c137833283670004226844703661b9c2fe89090422043c45c86950ea6268a108c00107ea24442b28ddb05a20fc4086812d16ba228a0d9c00102fe0a9c488837111721a1c13c890882ab17ec1a240018896111c108891102aa032c00088ed09ce133c486857d0a222d340d98908899f139c136c44b088e09b2000c1550196112c22384dd00022434136c51f0af9000600081b312121b2c2cd898b030106ce0aa80cb09ba084422684470bd230e434c86950a22147c313890d0dce2fa4392888b05ca2fca0aac001042224440aa890904da06cc44586cb12d220dc267898910e106ce0d989990bbe20da136c0010b3e1b2c466808f089a1124223817f11da17bc270832f0baa0cc44b4845307d200943b1826d0eee015a0aac0010b3e1b2c22684470bd213b445c81550d320b94466832f06620094112879f01e22bca276c4ed106e000436589688b4f258c1978025044913b62f4844d089205fc27688a30b4e0d642e445a789da228c0fd85a68b9321c412085d48b4f2d84108891100021b2c402897b12b221c2276c21106ee2442108c17f00021b0c5ee400182fe000448485e90421000627688710c161134224817f0422175c2f7823711da169c39782a70e16133c2e480008e1720dc49d85df830622e22d3c17f1222177c26788370306139428c85a71171177e06585df106e075445c864f86e224420eac4eb03a9177e30585c91172254c0378283050e08541ab8ac311451726187890a899f182c27a806f08ee31c42008047099e244400388b9061e27342db8104899f11dc3a48a311016133a276c17f0be208420aac5f102fe08440aa8183106d0d162768c3c82ab0d1448486cb1312222c2f8844902fe11342ea824111461b0c225873312221b242e480cb0366010c47684cb02aa23f20d9c7490c9611dc27a86090d7206cc3f9880b0ad2165a2e4c4dd1872144428f8b4d12190d162f88279889a111c17586988423112422685ce824303b4275817f0f2203cc0e48331027e0cd44b186c7063a008469e8a0f0241081e0bf80010c9e081c3cc8844840f060c32741e188a62b0c63080a9197a1dc20a3c3451971032e06588bf028e078446d838e81971fa40f08921021e22fc0658211040e09e442d88170b9207b409745c9828e1f1a103c0cb03c2248439787170eae084408788bf03ca2c8c48788ab0ff907860f0885b040e1c2c38c88bf0f32249410882ab1bf6177c2e483d300fe21b404082650fa1172610885c9101d1c660bf83710e311c2e0a38877040e2374376870a8e33081c0f0885b0422032c49280010f3207b4004470b8702244a103c83d030608440f088bf10b6032c455800883c303f450880ca82af0c0c17a80aa828f051c45f836b1152240c0a388bf1156032c1088873117d03060608809031d051e0bf838d030620f400080cb028e2484134890111b232f463080a915361e840ab82070a56078442d420791b2032c0a3892108a6240465e8c61015205fc1c68183107a00045868a2901fe0cbc4ae82030676234a0f0c211055637ec0bf80cb0536144438c887911520c6c4b18ac301fe1264103822482af084406587230ff2144446b885a828f08441828183107a0e340bf8001045e192c0a381e1122e0d5c4548b6d02ae216a0f0c21111e617bc3084157931e203a0a3c211045e060c41e8305120223640a3891706ae037c4544147828e0844325822f02fe0e340c1883d00020c144798157001607841c082dd055d0786325860b045e0d2c182815319b61aca0abc17f042208bc0a3860b06960ed4325838d030620f4000830502ae273c1ab870b05ba054c2ef86b3078e0784713470b855e08420abc21100c601a443682ab051e232c1584147842208bc305864b1b060d2c1da817f071a060c41e8001060a0a0438582830092018c0378157028e010c48a84c112da1cfc1d8491591e617bc48a89351539037e18d817f15860cc406f833c922f183c69b48ef86522f2a1aec35d05111f3614987cc91231834542427998aa032a108c21104f22244477491386d60002477c17f11de0002487c9b510b5224610888d284f320f406588911202236413c81c683c313840f08b2284232244065890111b22b0c111821092170d64576470b8082028438548bb81421b923edc3d112d903463a180d08bff191c2ff46c182a61d0235dc22902f916d657889de864f10dc1ea83270dc9032e35d80cb02fe22fc3ed892506620c6c46940cb9246032c61780fd10b6248c06586410b691a86709880e81a3054c06886a08d771aec1b586c08d77032c41e86bb07da21da189c8bb06aa0e8418988128d77032c49186bb043a271c44847e986e224922e8c6e71af916d63738141177e1ca2065c923019626dc2e888bf17e21d443a385b5117e1aee1b58b1c8b6b09a40bf8215043a2244373836b17d2195435d88a90a22216c5b980fd122a242c26389fd0fd216d2485c31b02fe129c1da89058b860cec12080a091ff0b846fc45d1819622fc2e888ef86d622a22e8c8770ba2126c41e45d1819622fc2e888a911fe23d445f85dd11dd240e5b6885a91ff05fc454831b168d23d618687fa91df22fc1ac827f042a258407580fd10b628bc46fcb6102b11746065836b117d))) (q (q (ReplayFast.packedGroup 6 0x7a40fe80aa8ebb11dc200475788fa032a3aac47d102509be307826e80db01b414147538ffa07f43fd435187aa0d423a7c4310c2a103a060c171018112f637384670dfd034606884ad89ea04b425583d1097a0984256460183f2257a12ec12d06aa07ec0b0806b1025034617484f508ee18041fa83d1011e12ac3018401077a097400c86a9158e079c068443d8a1a15c2008c43d00211b0621186c08e9b02fc13f4297876a127c37382968e9319740ae40e381660772000c00101c5078600081e081bf000406f42b980020ae23a2c001120d008e00080228ab300042ac45238002148a0e3c001038d1a2e000868a8e8700044ae404f8002013a39fc0010ed9090e00082428e67000470847198002325a1a7c001069d1c2e0008a508163000405846dd80021eba361c00119311a960008cd08d1b000466e468780022632333c0011765077600081dc8c9f0004592460780022f822f0c0011365103e000840e8b7f00043b0456b80021e1a226c00115bd112e00087848893000455540978002025a223c0010edd102e0008a9a881300043b5440580022b4a1fdc00115150fc60008ac0877f002c00a823486a3096435e43458bea21ba16bc45f07ca0fac0298b18854f23fc17082370a5109b622f85288427001c5c141b38032345a05bc01f016d04fe23c83fa81a315842c8405180a204f409f810d01722ae41a840958ada143a030c66705ae1a62000c00100c1024e27784ba811f0f4427783f880c303440308871089620dc0c188b9069a102c2048405012a024c047844904260fd41e884ab0cee094c451834509de06cc48885bf0a7212ec248849307620efc1f841b38de20a9a030c06104da06cc488426d8816023c04a8093080a102422588370892084c1e883f504d2060c45c84e5069a0184486844d088e1a342df89090bee09b434a84ef0a72189c25d8c5909220ef41f8444b8896112447e444b869a0f4425580a107ba0b3c2258345095b13cc2b280ab0d5211e4200444b89e60f44030890d0896111c33e812b01561aa420084790a3e13742be434580c2243428f834488ff203454942a7854e0186000806084df11dc35c406180c2034606888ec80c3102c2048405012a024c047826f117201840c18449106e084c1fa83d109e616a42b5847f0e5e043c373820d12122ffc256447f84de22e40c188370816023c04a8093080a1024224821309e60fd41e8856b12220d340ea85bf07e11126225844913dd09be1c6844b089a09bc39c8bf284df178413741ab8ad2159c0d581fd0156203423f86b68bcb13d40fd85668bc30184438844d088e17dc34c82e1138e222a011c1c90045140e37985028bbf1bf43f84009871a00222edc38d10e5175e402896a89971be4265411f8dee047a0cec6f70339175637c87668b9317b44a145a989e61f6a0fbc1f711a111ce1a9847288db11b43cd4599813a1e4a2cbc60b14a5081e3a882068aeb15d43ab44f78aea13da27dc57509f507fe2ba81fe8a8315d42a0453f8aea14fa2cac5750eb915c62ba85708ae715d42b945438aea150a065c597019516462c880ca8b271654065458f8b26032a2b4c58f0195159e2cc80ca83f307e406541fd83fa032a0f1c1e30195079e0f380ca83d307a4065455f8abe032a299c533019514c629880ca83f707ec06544f189e2032a277c4ef019513d627a80ca88fb11f4065447988f2032a23bc477019515962b380ca8ac715a406545618ac6032a29dc561019514e62b280ca88e311c406545378a72032a28cc537019514063a480ca83df07bc06541f383e6032a276c53b0195133e3aa80ca88cf1d3c065433f8e8a032a16cc74d019507d60fa80ca84231d4c06542078e861d3c103406180c2000406888ed04222f2437380a107ae0b6419f80ca85b3112c22484dd05b223f41fa83d10e521d1c3a886068423000406888ed03aa01843738511099e0fc432085d9042a1e0441b821108cd133e288853108cf0d1406541d58dce194c2ed40619172018406581d50a220d1626e8c3883ab034447688b900c2032c0ea8837040e0004373844b0892137416c88fd0a021ca2030c0610e8a0d12030c061068b001c488406180020d1405080d111da0f5c35285a9030620dc40588230a2214c429d885515c6133447e83d100c21f0c2df8a5887e3006400b800f0f650d1606888ed089611240bf84c709de119a13cc751061e1e5a137c9090bc21b7448842118ea60fb20aac3f507a205ea068c15510e2034448684e104de17d40008449088e084431383e107ca0ed430240d184f222e406880cb068a20dc0fd826f02aa21c410888730c62222a1a2c279117205fc1a282a70c9d0d1600084e1088e112413785f507ca0ed407c815510e2330c06e4211842209ba13cc26f0bea05544388001186a2fe431382e51116112422384e107ca0ed42d1426f81a2032c0aa887107b2000448483f30dba24440a9874912a21a1c1e981b104ae179405541b382fe0a9a068c6dd09ce112422381b3076a03446eb890881a324442ba800101a2133c48642118bea30d20d9c15510e200041f084cf121a028422684470bfa33d448486270bea1a520aac0010892111c0bf85fb02aa20dc27083e5076a14640d980cb042209bc136890c84df17ec225844d088e1b9c2fe89091bca1a542be8bf313e508462fd817f088e) (ReplayFast.packedGroup 6 0x4b44f280cf1006033445b80fb0206213403180eb02c200e40d4825504b202ac02181f9152e136c2908362819b018c1ab888d019a354a067c03f0e1204b41ab832909260524037888d09e6257c06680cf0c1a0a2420185b90b6105261b5803f01f604044268357153e096411b870909260ca4075817f025a22dc0218a97098a131c27885490a421e646de88c50dce1b942cd85d307b6270207dc3570e1204b44f2836b01f6200c1948a9f0a2a09642798043016d03ee192812d06ae018c0ac817f0e12257c1c08598816f0d5c28a84f1025a124c0748d77035e0e0421e403f87020dac45e80071239009e1c086ed066e09a4474803f029224741e484d701de1afc3f68027021a12cc30086cd01f60cc2013c2510402135c07783c911d20d5c09b833704d2279405b8391071e08540de82d304fe01241f380270852180235fc4d701de0f2437688e906ae0cdc134801d00c62994300810d02b203ac19886cb063a1afa300c6ed188e324c25982bf18da1b34672414986ae04b438489e501fa34043f6833109e20c643008d2a807f0d5c431803f123a04b438489e50fda1dc46b6403f90c61bb419b8269079200fc0a486ed11d203ac3b88331066a0804365831f04461afe3b6878b057e31b20a4c4d70ffe0d5c6b386be807f135c1e4886306ae226451087ed0ee2018c1168081007e052413283b5114a02ac0ab83e508ae238a17ac7ff024a1bb41ab806905ea0e0437688990b3205640b08101098e218c4998d010ede24ba17ac069024a03541ab826905360e04474859902b205840758101098e218c3eb83310aee0c743af414985ea05223cdc0631abd1e662f7877786d622dc003838111f514be1ab852f06fe0bf2399c6ed0e6517861db85e08e6717a4098c66502611c6603784f502c119f60348d0c8ce30f240a1466d866a18b411187428bbf07e40f380aa89ff011c22240d791c2035c49681c709fd15e626e851f0e3d13fe06b814f09fe24ba06bc579000e2ff449780d7130a114c3368ac30bbd19b6470821b0ed232042fec2d5071d035e2bc800717fa340442f80d7112915e600385791a02217c37387270e5214d45ff44ff89fe177a2bcc92f0306210447089410a2213b442f8ae3098e1334270891911ee15e406f88ac8bbf0e0445645cd8a3214c460a45798a722044171c1f908f2032a16ac2e305aa102227fcb6d10be060c420889511c20aac06b892d029e24bc4b1834301d6006c06c88f70eee144428f81ef13b9035e15586e700f215e457780d700350d0e080880f07060e140f58342897b08dc19c4437886e094c0aa44af82aa19f411b810d06710d3e23b856681cf039c671882684f313d44bf40e7909e000c1a7884701ce218413c80df109909e60fd8b17148210c413c85db109109e618d8331065e0094427821b0c5a1562073c34f108e04dc073885f04f2000c4268c7b023212bc42f8207138d12be399884881cf0d3c42381370006039c426839784220fb21a7c31b026e213c00186f1072e13345ae8119095e217c0738735109a1cfc07f834f015a1fea257cb87095e218425e84d5840e250225ec489099a144424f83b50bf912be1cb86f108bb1c3439a4397863625ec32e8137109e000c22e8861072e13fc4264397800604dc32e845d10c2213c18d82b910920e5c1c681fb073604ba1cbc003026e1174430884f06360ae442484a9095e053c42681fb03ca0e5c09744af8142010432586af08ee11c41e981650da2057222ec45d181a217c1038041097a11ce23b86ae88bb1b9c073884d088f08444a085190a6235f4596442d902e2252039c073109910663de840a87b70f6c2be43938a2219b20d8c2530839022e118889080af10642bf400389aa153c26984a90de2076449c8a0f0e7228d408c81170d8a1c54389865d067612bc11b82bf078e17340d8845d0bce15f40458447012e177c38c87750f5610b41f5804f00ae000c125408b8a9e1bc42698a0f0e2a12a40ec87390e2624e408c8a3506760afc36284af0b9a11742be82370cba0f1c0d885e7022e022c67383eb085a102c24e83b907261da220cc0bb0af9022e045854f09a612a40ec8a0f0e72106436287150e2612bc22e83cd0afa1eec3de856b0fea10c434d86708833153c20c413d899e11ca071c13b01c604f2110c471078903de11080f712c1031606280bf07f90ffe183807b056d0ace15583ff082e108406b87ed0102190c15943ff871a0ffa3cbc20716e91e4e29a8d928d5b081c2ca446f830621121ffc2ab118e1fec03e836d10ae0dbc17b83ff06ca05b40b887ed08de36121ffc8c707fe1ab46c2853d1b851ab63568dc2816f05fc13488e9066e0f5438485ef123a135c1e4832f0d960c7419a876d0ba60afc05b8c6c8f0f1c3c38e86178c2e18543b642c18582099a3c2c60f08ee100a013c029004e0cd23bbc4e10e3d071e0e3845313b101fe03f87ec8edf060c422868f11d21dbc49884530aee1c7c288852b10c607bc3bb80eb0f0a16040e34785966222623bbc57703062114474833111ce071c44c82ab16621dc608181010fd91c7e630871f165e1c8c514870f085e0ae4207476f840e30742888ae3167d1116342812508891db62f78c8a8ed707cc05546c18a761b023b3c70d0dd60cec39a8afb047a333a3b0c5190e4911ce40981fd08e51ad63f986b483d3)) (q (ReplayFast.packedGroup 6 0xc1403a4307860e01d2060c535018118d63d883c705dd009631a85810049101e06b88c306d622b420387de8bb70c7433640238006008a138c2d104e1101e3c7878b108203e41b587d880b7176c0e38074804303e4203851f14de008402d478b8f160d643c7c0d711851e2e3c580d711860dac460478b81ae230c1b588ad03da17762ee88de8eef0ae43b5c5db00e91d764e38074851b0a3403a42bf857e277a156c2ad00e91d6e44d802710d115362a687151a3918e62df87ef0c71112e3898c3e871713745398bcf09420e2c3c7878d08961f8c2ae805681b7058406d81628e9b084439343f785da0fda3a4c4770c121ae22e6c9410ba2173239bc6270caa1cdc34b427585a609d239bc2e100e9068e22f8ad905da068c34d40b38b061c2c0598b908e370bb4385446b8c6611aa325c64b067e084442287118aae20ba325c6e70c951bd61b5882f0aae0e0442246e385ce06f2325c7291afa192a348cb6d1059192e298864a8d0f138455d464b8a3215ba2f6cbe900e9172632580748b67267c03a42bd8d360af434a459d88ee16ca117c60b0d210416306822f0209119633287390bda199422f846508b6153c2a986870b3a2e6c63a85c88693205c455812e83470f3c58c87bb00a60d242b5419d8aa6313c0ce819f03451636299858c8d9b1b9c37f46bf88ee1792350caef00e908ae11580748d0b00640078017075d18060c1883a8bcf08bc03a45d79406099a209c413083a14fa2c6c5d70a3216322ebcc2309da2cb22dcc6310d2d11ae5c08694817702ec23545b38bbe032a1a5c34b00e911a623480748b63208403a45af8a92115c2c94309861201d22d6c919110e23c22d0c3790901134e269859b8912127a047c47705d2023a2ccc76902321022291c54d191d075e0e281d70891144e289849e891b127c246848b0e85142e0a986a088c713b45f441cf89ba147c20382150e36073c50b442b8a461c742c086c704460cba191c1e30ed5088623b822085eb0b9c522421f800620ea0e1c24111fd06f6231869a836f17a433286f1134e1b1c0a1833d16b21ce203ac2f5110201d44b1409d84ae242a03ac1b7112e0bd44408b6d10920274266888f09ca20ac2638323111210ac04c8883038601d443241b785ea22042158883036e13741088b6d037a21220dbc59905ea220418d842b11061bc43738b6d12c60cbc24d884901d6085441581bd028224ec0f68211112a000c44784330a1606dc5ab85110b4a05f42de83b50bce127c36286c90f46087c444888708be0fac0598bd90e15087e39782f511021834106821f10c916662158ba51105070e215888301d603f407c8849037e20aa088c1c30221145e27a81fb02c5087e332821e8a2b00a44dd44db8f7631a419d44b3868e1d8c50a87d512c11266627833c88cf075c2d64111822206742a981a282cf1fec056864e80eb0bd444086f102ce119c267821105b2225444b88990bee027438684cd111e286419c810d00ea1682233c16703da0bd444086f10ace163c23c8549037a175c44b416789ba027444b81670e8e06f20b3c4dd013a225c1ec8167113106f637381bc82cf0bd4440826911121cbc001888f09e6083450c893b0be2225403ac66500ea15240b3443d814217042e180410cb510de31385b30b5e1d2434a442b85ea220444280de8647138404ec2f511020c6c04e8429065d02762158885013a149c38f409d813a03c444280ff0ed20bd444086f106360094191842b110a1c7a191c4990a2e1b3c191840a88570bd4440809d06360cbc07880ff05ea22044428c61015232f43a184298406277a139c2030675009638787110815007e00f802504e502f634b80bd0d290f6e306806f0e321d6c142421f8de217c44d040fb88ee13d4065409d85ea2522035c48909ea027403580fb043e058a17ac36b05e90d8e267826e869310bc21583ea817b02f436e4311840e1c9a124c5cf0ba60afc12442f585ea0e0444c42f5800e220a161c35707aa0f8412c88ef0dea186c691427f87ae10da128c6e71175073e1da8996837b1c9c3948535036f190451c41af839e221a0d6c22f0e9a35fa0d4c1ad0a1d047608e8624829b183c01f413f8ca6190400b40fb81561aa40fc813f02c20f1c6b340cf8f5a1132066c7dd17c602de2b58cde807f01bc27a875c8067119c5ba402786ae00fc096870913ca00cc06684f3004e010c12c8a9f14aa0ebc18c8063066203ac67f4027807e033c1948357153e02dc0758259025a1c2401384c50a9200cc67882f4819f00fc0968709004e13140db803906ae2794067841d070215c2067c03f025a00e4019835701f62c5406781cf0293001c1c0886281f7018c1ab8255058608c413f4027807e0334371849306ae295412c84f300661ddc3cc8007004d033606681b9019f0e4401940cd807e04b41ab81611a5601bc0348a0714aa095412c80cf015500e601f8709025a0d5c2788039140e295412a8259019a257c0558719019f06dc0218980819b01a40fc8160807300fc2788709025a0d5c695803903f20d244af4033807e04b4342836b007e03ec1ab8709025a27940678803020621340a484f10a42053426380cd116e00cc03180eb02fe010c0d484c50a922b1439b857d118e115c22f881111860c4406941a986d613c407d80eb109a1484263836282930dac01f83570e12) (q (ReplayFast.packedGroup 6 0x60443f8039099a12242f48137016e05fc47483c909962cac32881a1019a03f43b2805b063a118423140b7816e033e4228a27085502de0c0887f016e01bc27a88b100720d5c498860d03fa27e436c86d10546022c02d86830fd902de05b88b1030221fc01c893102fe23a447d84d706622c3436386cb063a1c7421882c30f320f243c38249091e033a05bc17f1162060443f836b118e24c401c828b11f6135c47482c307921e1c41c80d9165602a463080b6851703ac458818110fe0d5c13c81ef01fa016a0fec039095213d403784ff112506060fe818108dd096e3ae86ad08c5083612d828b0e410606106818103fa301402d892f0f2e24c403fc07f04bf23ec06cc92f11d215e4270876e80ff24bc3cb893111d203642bc876f099a0aac03f891c841b2cdc0fec1fd116107d647481c70262002449740a789a2029a0c0c29f1262083449784d50a2207d428c85311b0a03f457184e10b4a0cd447d8215030107d614f8931041a24bc0fa84d4841b0834458424789ba03f45e7420d980a07f61b588c683eb144412f41cf88c6016a0d1c1f500b5052665d8a4a828f0afc2da410b876a2ec421b410585221f6a076c4cf03f90096076877d0049039e22f84e707d5026e1808104812f0f5c037827f0b52206a02dc09710c2039c347884f0136218c0a7884d028e0524085805b104d042e04b80e70136218c347814f021621320a4c09710c2039c4278131108d051e04b886101361fdc431409b8136209c0c183711099026e04d884d028e211c1b5884b0636025c430884f0b421dda0a3c09710c2039c427813188a631840548cbd028e102a04dc0e7180a025c43080e7109e318465e80a908161e840e3809b108e0b0c425831b158610a42d340e7812e218404d884f10be039c42383f3026221340038579038e218c280830502a61ff435b41319652039c423809710c2213c08588270262016e0fd805a8263025c5e34021804206e4097410b86d613e2073c85f012e218404d804101ce085410e834b0b92042c413818301f221340e78309099e16cc46582b68217217c2e4809b0082025c430884f02162134003857910c61404285410b812e21842e4809b071a0c242c088630fee07ec09740e7865e0c6c425836b048d025e04b884b01ce0dac42640e7812e05244254097812e04c413483370136218c0738859041a1b9c085885f040e1bfa085c097026209a419b809b10c6039c42c820d10a61b9c427810f109a111c2fd86e708be042c28885ed0e5a0b8459e410b823e043c2fd84e10de215340ce888703820bb40d186610215070658c8a7d0e15025e373809b014204c4378872f08460dcc32a875d154a1f640e0833f0a22213442f84dd08ce0c6c24c844b012e214c0ea834d0a82181440e8296812f0bac2fb8de5164e0afc30a80970ce9112e1b9875d067e137437887d9109a0c6c24c83470dce070442f84670262213c00e839b8d1a277a1b9c9d50263026c423813106361b9c152832f042a017c4998c0c8263211c42687fb16ba04344b180eb01f2272c413409b826221341b9884f01bd01ae04d806a816f068405b4373909604c4123c149109906b626786be826304c4430884f038e18b4134813110c21dac0dc81ad104e1394594870d048e07a428f80210afe2abc2e585e90c9a050c3148c74848f18b409888610ed606b4413837309f106b61b68480826318b4376884f06d6212c49d885f0bd2162c3a3821107360e643fd88630262112c31b80ad0cca08dc1238739035a1b0c2a9846a8c5b211c1b5862c8b170dac42583ed0b1518b65c3884a8b8f0b442ef45818082171a215c183118d0096215862d0b020094352474b88e21d2a408c2b310c51ee61c6831b005907f63fd81fd0f71046608c833c901b009c453447588ea14fa405c1831085175e0c18834850f175c1434805880e21ea3cdc0190f351ff623e880e8ec31b9c32987608ff3226c3fac18310591e6e00b800f045f060c4194075845e01d2082c10500e90d261a48074887b1e6c03a41ad835a01d214dc29b08791fce6bf807488c7118c03a42b3856601d235ac6b500e90d0e1a180748ea71d4c03a43ff87fe01d23e6c7cd00e91fc640b807483cb079403a417782ee01d20abc15700e906ce14d81b2877f0a6c1df45a38b4601d2113c22700e918fe31f80748013002403a47ef8ffa01d2308c61100e91f3e3e780748cdf19bc03a463d8c7a01d20e0c1c100e9178e2f180748b2f165c03a47e99b1a01d2152c2a500e91f463e8807481b3036403a407980f201d239ec73d00e90aae15580748f8b1f1403a47df8536350a3edca7f00e905d614d81748fb32d6c03a47d5853631e23e1c82500e91ece14d8c0a8f6322d403a42f785ee01d2220c44100e91ebe4c78074825f04bc03a47ad960a01d23d5c7f300e91e8e57b80748f3f27fc03a478b939e01d2336c9c500e901f603e807480f701ec03a42a1854201d2145c28b00e90aa6154807486170c2c03a42f985f201d2044c29b01110a4e149807485230a4403a465b8536196a321c64300e902060408074851f0a3c03a4301860201d211ac29b0469021e14d8086862b0a6c18a429985360a6215ac2b500e90ac615880748107020c03a46578cae01d2157c2af00e90ade15b80748cab195403a422d845a01d2119c23300e90c0e1818074860b) (ReplayFast.packedGroup 6 0x1d62e4807485570fd42d442978dce17fa12dc2310969075e320847a838b0c8c02d41958a7600e2099c7090266159425f4181830601e43254141867e00e2060c98508a63564197407980ba01e41c6879712661e3a03cc0c1080a01740a08d010302065403c84dd0afe277c26e820309660d040eb419582e201720c0c2971a02016c26e8183066d0306202805d028234040608ac300f105c628885ec8183340402d84dd130a0cbc19a8ac3063203ac44e80c102e207142bf851114d905c619788e70bf901761c888e500ba2614003845300720f0c64082d480bb01741c88183108634040b8805a80bb0e440c188431a02016c1c6878f029e00e402e88e508a606041e141419a02016c1c88183071a050442181950f1e053c01c893300bb0aac1a1838314d22144407838507022294040805d115e062c46f836504b60d6a0cac1831086340402d838f02e3001c1558a6900720d0c1c18851114a02040b88194871f23944c2800708a6067c457879505ab2b0c16a838e82830504202c381052d050614b8d0100b613740c1838d02821e5c3c7893300f2101419bc83117de0cdc61b44058f2a13742f6851108ce12cc70c844880f301e402d42658b3e1ba20a0c31d02fe340402d832f0436080c19d80798d42050403c878882e322940408265031602ac3d5817108ea28321c8c51f09ba33546e78b2f074a0e441c781c5080a15e229cc2dd05610b566ac82d48a6b0c6c0bf8a5d159d0476149811c8a03140401c4525853a0cba28cc539007110de18784cf086d12de20484b70e1510061c68ae106930d2402d437f832a016a163c4ef0abe032a068cbff058e24b2047c8c304d200cc23b82630a320dfc1e884ef01a2023c20083bd078218bc5c1855f0b210dfe4618033118a22cc45e8291099a1224151871f00b6230c2e48033118a1c3423b86eb0a4e0dfc367870d1166230c37587350cba1864359876706161ffc44d437f8066231418d889b06fa0dfc19187ab025d146646288c3052218fa285c2110b9910b6216812e89ff29cc48d44f99236000c45744d18a6a016a172c2e500b5126601988f8891f05c402d426184c2061a057c59f015d11a61e084688907202c462446f914e2064416446b8ac22692231c96310cd11862ef84f110b9112e10e8960888f03f45e2443783f62da2219c4e10e5510c62988519170510ae2eb88b68853180445e43f38a62146469a43c3870222ba1cac84306e720c40e342919166071a06bc0d705210cf619880ff158602a465e82730ab10cde07585110f46203a175c7f1025d0b7e34c85b905bd0b960bc858c85bf117c47c42bf8af6071a159c86b05710ab645981c711890a5e003803885230264496428b994221f2137c2df0f66230a131c0991189097e52f88c484b7055c11682ac8487095c35e421980e621a20fac80f007107be116866e83cf226c08788ac833f0e0401c413983320cf206cc6c10071033e0018874819b0dac45740b782fe1e540cf8ca8807f07bc02d403980720c6c198803f174d01fe10c823912c204e419c403f80720c6c0bf803f10fe01fc49880b7019e1b9c32a80cd01fa028c19983b5042a2412066c0cf019a01fc49886ad016e2042067c039016e01fc4988b6d167e17b2066c0b700fe1d7449840b7807e21fc10e8ac3007101fe01f887f0072275447481310af22db402d81ef03ea01fc463403f816e1a3c01f80cf0eb2079c4988039063623a43bb40b78072033401c80cf1262258c075831b016e00fc1348805099e231c0bf88e903de1dbc06c81c7098e23ec1828acf00de19b201fc0cf126200fc134880503ce00e418d88e90eee037c46341fd8782120a0f3c0cf126202dc47481ef03f6016c3a288c6807f033c49880b70d1e00fc0fd81e70bbe231c17e81fd04bd085e11489e683fb182c03784f508ee1e1413786b70b6e0b3c141403f816e07f4037860f09ea00fc23b87850196159c21c85051526361417e8565008e00420fec0cf126202dc01c831b11d207f4263876f0eee231a0fec8fb0d1e033c49881fd01b2231a0fec3590072258c0758b62837f0aac02d40cf816e09a43cb8805019e06fc32a86410ca6361401c831b03fa0b94198839501d603f40dc843300b507f64db8940837f033c5f3409789e60fd404b40cf816e00e45b68b3e816f09a405b893103fa02dc49880cf076a028c02d81bf0566096a0dfc0b7126200e406783b50146016c26e87bf11d20604463835903da098c0a08bc90a22129c5a980eb123a06fc5b085450789060618d8243065d033e01c80b712620c6c474818100b6085c06788c7065e114c121cc811c32090a067c0b7126200e40f682630c821aec3b880ce84c702dc498814103da36141e183590072258410a8ddf0ff623d456542178bda18f43c9418196da00e2067c5a506b21b9c0be85bb04fa237a066cb6d00b502de47485790e2e1a3c2ba80b7118e0d6406685250a8e016a066c7230c62079205bccd504c638646408cbd042e2afa01cc8e91162060443f8039016e24c46e78d01038e189c02d87ff0bce0c0c3d740b7807222c41b586ad0dce340402d87290ba21e4a01cc0cf1162060443f80b70dce033401c81fd8f2e2012066c35707aa028412c83e10d0207f4477861b087500e6458818110fe0dac46380b7007223ec30681fd0db224cc39e40399162))))) (q (q (q (ReplayFast.packedGroup 6 0x154073407b82ba16041e9402f80f610fc21a802f056d0b6e4c4887c858f0204081837e8583113c20442578cc60b6a0d7c8f902f60dac0d788c482f72db44574161801a32d4160877e824721f447c860d014205840aa891b0dde05ec0378445115e133409184f5058e23140878b6d0846258c01f865901d60f1c6b3815a82471834091417b814221f447c860d02aa246c377884309b2120c33b817b115d058643e88f9046e096445782ef12360e4c1fc8259115e095c11b806f067204340b085df0a69058603c86a7118a07b41ac816087f30964457825304ae08dc246806f09ea01e446286a706b2120419c810d07f20562246c259115e08dc1c9cc6710850bbe04b839283fb1b54249808b0761025e0fe8096858f01bc22288af09ea0d640fd85170e32036c08684bd0e6232d4114885082f7372c1e3817b05de108a091c0a102aa246c0378445115e01e41638003118a108c1ac848112161a9c39885850c36040409143f982060404428439390860bfc1bcc18311890bfe42182d181f625a2163c0a104ae055448d80030846114435e409d813a120212fc36b03ef338c45741e980fa1fea0e5c1f10ff503ee18d80cc81eb275445740cb8d1e032c06883930031023604688688197006401980070196133c13140cb8032189c2888a5f0196006400385050066231407a81fb01f503d600c86270a22297c299803311f21384705408981121fec23e81f6819714cc28880cb0afe2b8a065c0190192189c288803304be032c04c8842819711dc29980190c4e144401980f514be072c30486b705fe032a0e5c2d10032189c2888a5f006614cc07a8477019707a416384fe8193060c2ab4019806614040e58019091a0de4282836301922c4440540c98a02006424681cb06f214141b1803308ee098c06482c70196131c288809912362d9c421437980321a8c30e869d039611dc280843f0066308c54984f50f36026200cc5010b0200642998e0f0c4e14440198723123503261bc81e88033072c23b8501087e18ec30482f10d0a006400b86b7075a0fe41fe84f5019206d42bd41cb80661a3c58888f9039603422c0c51908ea00e20e5c511039614ca2bfc4e509c220d212fc7110306097a1bdc87d170e22ba0dac37b06f202aa06cc50101b2108c0da42998a020a622bdc79b17050a662338038836b1a140ae41a9836a06a20b9c01702e61aaa083c421091e05d43fd836903e20a64083818e87430d640f683a08aeb230c01988c48ae713cc023455f80fa0642239c73b06650ba635c859303c61eaa126c2e908e50236459824d0abe23142bc824d0abe231404688c30a0205fc4598041011e071c52088b709c21c7c2b1cc61059b1d3c22e408d849a157c46288c3011a158c020857318aa108c0a9803901b212b428c82cd0d5d15ce4598578859b11dc23e847107a602ac5c182cd0c89158e126855f00e50236313824d0abe231446186490c762e0c2b1808d00e5158e461855f118a290406c455f8f2e230a126c8b30abe03f407f80f10ac604c446284ed0499159626384cd0b1e146445e424d8aca17dc459832f063a0c6c3b187a70499158e2af80f101fe17dc45984dd0ac6274c4a787c10ae6085410e85ed0caa028437385d90a22170c45b83b508be134c6a245739166157c07880ff0bee274c3b187a70ac603f43478ac311360934268852f170617442b8c513033d0936373872d0bda1cdc47f8c4d0499159610e85ec8ac722cc2b0455f866a22cc2af8561826223122afc21d042a1b9c32a85d9116e17b4288868684e3065413844d7851e05dc2478368898313040da84d68a8f05b440145438a5e150a164c16d0fd107fe247818e83e70cd419780ff063a1d0a032c0650206058a041c6d50dae07cc1b482c908d61ec4041853703fe0642235c5330a1e11ac6f3819483e705a40b6848f02ae05dc4018067010207bc05581f308f2034a2a2c0ab02ae01b2138c2710071150e2688b828a830f4469c83c707a2372c45e453d8a92146441c88bc8a77040c080880285e70bf417941ff83e620220bcc17903fd04260bc8108831705e42a1408982f20222042c1790109016e0c5805a8323064402d418d831a016a0c9c19300b5063e0c7805a83c7078c02d41f383e6016a276c4ed00b514de29b805a8a6714cc02d41df83be016a03ec07d00b50206040805a8207040c02d41f183e2016a0f5c1eb00b507b60f6805a8203040402d40838106016a297c53d00b505ae0b5805a82d305a402d416f82de016a0b6c16d00b5144e39785948a171cbc2ba45038e5e1d6226bc72f0ae112d63978572808b1cbc02244b38e5e1a2201cc741007112b62b1803885b30b6401c4443888600e21c1c38300710e161c2803886f70dec01c437986f200e21c3c38700710e261c4803888a3114401c437186e200e21bbc3770071123633f8038891719e401c415382a600e223dc7470071108e211803888eb1c0401c44678e0600e20e0c1c103b9067637b819c88cb30dc24643c38636169a1c8c6f308c90e3e26b850287031bbc30b43658df21db2073c5f501cd046637e811886c713d42ce43438916144a0d7c521035d0d061a684ac852b101c14a433f8066142a082c42102090836115820c82ef0cac0bb43378c1614ba191c30f06c5097627a825c85c713d417140118082004216ac3050f9d) (ReplayFast.packedGroup 6 0x22bc43e80a381f2074c1eb404f8bce0c0415b85a2802f05dc30185e70602168c12d82af077a0eb41498016807b1054210803d009e189c051865b06960fd43fb88e5115e137468081ed02ea123c058887d043a258407880eb01fe063c288819d0ff602b41cd40b186b20c3c0b340a3809e189c01e85c90a160d2c2e4829b0b92189c09b84fd071a1bac0f28359068a371447288af08aa23e443e84dd016e117c08f81bd01621a5409c80958c9a32ea027c03d012a052c210849101461fdc47288af11f2137418d8d0103da05d4247818b0a220d1c0ce81a510fa08742fd896101d6016c64381a90082035c17088ff009e0a2a0d4c421082a02840b285c50dae1f7a0d2c3f506b223d40b3418b891e17740c78c8701d60ccc10a821d0b8a0f8443e417989222ea20b3c3e10efe06c433d4095812a052e3fb84f8812b00f404a8b49031614240df81e900b60404081841c805f010418482cb042a1fec19980eb005d028e05084f3069a0f741e884ab090a0b3c09584b30d52052c055409587ea13f42108095034a028c21a8ae111ca22bc43e88f9125a138408f8090814710841fa8095034a010418482cb02f210d201ec03d0a22028c3138a5f026b19ac42140a38da6059c0d4803d0a0a141c0ba80a3039613ec40a836f0269072e12d827f0825059e01e818b0a0a141c37586d3071a072c17f821f03b2092c1af80cf0fde142c347802d0f7203dc0b3424b8bce0c0412542ff839610841fa809506be06943f784fb102a142c18487fb06de329c017403d807a189c52082fe8697290427c429b81420d340aa42098b9202841f085e702aa10ea051c6d30986071c42188af10fa03e4225403d8da600f40d480a30dae169c083c36d020d06a6375821f03b2009427c40a389220fd401e80a10dca082430b84fb03520c6424883f50142073440e8135097e143421084150146262c14d40a3876a321c01d80a3032508261fa80a109221b9402f8231103900f6369803d043e10d457087910df622ba01ec209007906a62b681a9097d0b2e1a582b7990e0ada0d2c0a1069a0f7425582cf0349082604a86d108420db421a81a515c2210c540887c834b02841a683dd07a212ac2598209041e0c241574095884202841f085e70602168c15b82af190e0f7416584b30bce1fec2d983991a6500f620a80a1031a025410f80cf034a11a42ec803d04561b6c40f850f06de12d20d2c18d06be02840b280410a16175c5708a80807b02841a685d90b7608ac0e6803c812b06341af841501420fd424886e50c2e0594020850b012905e610a84de812b12443f785d7103a08cc1ff8179034a025230bc3f501420d341e882090bb106362f3805e817f0394070818d02b202fc04346158ca6190410940cf819e219a307c2070d99182e32b86431845181e5cc88f88bfb0e941d388c909ca17f2300c45f0bea2b0c10a810a8bff11ec3ae410b87c20284085421f843e20b22fec5fb00aa0f9a2fcc60b080d009666a80248bcb275443e45c1948218c44ea8804868b2dac1a288048217017c08585c08bbb123c0c8434596d60d122ebc1cb0fdd13a640288ad11ee210402a83d709d235ca2e9c0a10399169e57085a68643189c15b431f84720c8419d40f1863e03c41994459815a116211ec23d13bd038e27286eb0e7e038a2e6c53b0981171e26c85b9827a19aa2dbc65d0d6916d61ac83010ff619f44ef42a396da0a8c3ad459992d2151e36389a6837b0bb40de4117822e166224cc49911ed139e3e58806845f063c1bf816d010208ba260c37f031e02042a344498cba11721f4cac7098212ea125c1e9056d01161658044809b20a427386eb0006044458c824b009a0fa2125c44908121d8c3d4824b1bc116c627286348903030c1bf415587ba12040aa82cf096516a64ea88ac81eb03d443e45a791ca048442145a194ea13621ebc6eb063603dc32743a186020e820b1cb871059027603783d7013a058a0d3c96101fe03c402c409d834e161404e459f88f606d41d04573880615cc1fe459d94460a1a116c1bf045a165620f82c9865a0b22116c081045a1e7a2c6cc4f0aa228ea0efc1eb03be02aa2c5c2b700fa07d209cc31b028e04e4385457b852a22b20e8c7270e5213440e8411d8886047226fc4dd01fa137a177c57b05dd160668382188af707ac0fa455f80fa23aa1c5cc4f0715155e02e85359a020862293c55f17a20dfa28ec4790bc9145e184862083e30d540f842f38a020bca0fcc1f90ead0e0e01f83850706055c055807d08f22c7a179c47702a6029417944ff807e14ec0c742e388ce00e41718451071202aa1b1c48b0b010296052836289d7050428c85810b8e163a1a7c4f5069d136e4348183105113663258842898f149c387855885df0e141c182ef06fd12f64d481ac895f11442ef42f985f21eac1b1c4ad06c5110627089b4805f01f41bf805b091e05b429f8441005e0a3c209448d89d603e43e4878108e60c7418f851d0bf1120630f861d07b9113e198844d81d60d640f685dc888b253c3158633089910d60e58434887f13bc28c84ae80b30b8402c409181621e540484435891e157c3fd43f98c0e0fc4543413b84721d0a071c0e317be04ea1c9c5e90cca16e20f8c5b103e2204a0dac30d03690bbe03e80aa803f17c4120801f09b60f2c49f85d284d713c4256826a81cf)) (q (ReplayFast.packedGroup 6 0x108c05081530082061a00bc053002e0164680803480b7270410a83b50b8500d603c808d0dce01e444d84dd084600d430788b70c021e3a01ac01b00f205fc21186e70142022c0ea83e11136016c41781df012e22f401a8a7316a603ac1da8cf501ba190411485431706200c0b7818e806b077c152851117922e0c01a83e10dce02840e6848f103a0ecc0c8818f0452094c0618afe80b715046ef865880b3014c03c889b063622cc00b88c50a6a0ae41f085e7053e07d4181812f03d6031c1ae4057877a1712029c01706e100c628f8c37038d006e21184510485005e00d801700f2226c018808c809b17442a1403b89ba028a018c003117a0fd46808031045208c4058880280631b9c14b805f0a2619042a18728805f0a6c30b401b802e24ec1c684dd0036189c32986410caa00bc09b8031113a22b45e08d0109fa07b402688a7053622842fa845f0d360b8443383590075013626e854f099236743f2804d0bea117c65482f5057a0664385404d94960f3433084188077134437383f5012e124445082510bea117c08582310c46040405f4031826e195431386eb09ba24ec05080311a0207b401d804d069a05540ec80cf0bee08740d3404d8caa340400186270dd6137449d838d068a0bd40a38139148e1934026845f016e1a5458c8cbb074a0f92026c65510de232439b821d11fe19840788961047203fc3a1403b8caa2ffc40284d1043a258407581fe8063000c09b86550c82194c31386eb09ba24ec1c686e701420f842038d010062076469a84fd09a200ec47885f508be02dc17a81470d2a1c2c04a403b83da0d64045806f05f600d4699822902ea200201ac087015605ac0c840319a0224ec2038003026e13741c686e707ea00c42fa845f016e0bd40a3810b0e162c6410a858313620f92018c3f5012e0d64373872b0ba613440bc858502cd00be00b801b0caa1904329802f105a2f0407c8d0109a2123c0838319103a0ccc10a8d1100620372017c017003619543208653000600bc10f8d351a0203e42688961042a087443a848f020e037440e8031807600dc0c9402f802e006c32a862709ba24ec14d802f068a130c18d803105ea051c01a821d01e21f244b080ff00b100d618d84dd098620a443787c908be086c02640319082201410e87c8805f005c49d801b0536000c32a862709ba101c261802f0bea117c05b854d028e0bd434a8b19196232ea017c49b1069006e375801709ba24ec37380d700fe006c44e8867115a153401788a70a9e1f9439685110b1a015c0a4402f89ba24ec456889d0bee153437380a107ea00bc450845f0062085426f81ed0e5a1444268852f1a162af45e081650a92154c075803511fe0b8411b82770d361a642948053085e32ea01ac3f50f86124c09380348063117c1fa85f709ba1b9c05085c3076a0a9c018401b826e035c37584dd12760e3437380a10006006c06781d9123217dc08f854d0e5a14440ce805b11e216b416b809f03820ed402982ed184a170a02dc5110bee137437381d50bb2085426f84d11a6a184c5c080b28037035c37584dd12761b9c1fa802f068a006c02d8d0103da1cb42888c37068e067431b8091023e087447f82e112c208e433380ff0889024637584dd0dce1cb4680852f09a202845ea809116ca170a048c6e70e5a14bc6b580e080b72d94018403584a21314072842700b60a840eb401b87ea1bac26e893b0dce0284470880511ee1cb428883470036340410e81ed0c6e13442978961182a03ac07f861301c2170c01a83b7063e1d0a01ac6e70e5a14bc2688c150a22028424f84870d8a094446780350122016a070c6e70e5a144405083b5190e127c02d84870d8a0944048c3670c4a197439a401b92760fd4018822b0466006c24988cf04a100c637387270e5a02842e18c8708720f146b587f300620e741cf809105ed01fe00b80d712761b9c38b807f105a22b407c854d01c2229c3e98a7281c3219c26e80f903a617dc44e84a90c2e228422f8b9914fa039c6248b19076e0af412b863880ff005c06b86eb09ba24ec00180e1019e087c0ec891901ee17dc08f807f01f204440e983f881c3005c06b86eb09ba24ec37380a107ea185c27d834509860c6c0708d010e5a1444268852f068e04ac1da85c3042a06cc3e489610c2620d442088290c6e03fc1db813b11fd04ae26e8511093e129c274848701f20fa441a83c71b0d038649d86e70c2e0fd426e85ed0a2204ac10a822b04661f2441a88331082342c249854904a2038425f412b89ba17b428884c312760d1437380a10b860ed464384a709d21fcc15a80f905a6083c136883481af1b9c05083e11612017c2a58605075a08541da80d702561cb4288843909a6059404b88a682571b9c5b2805e81af137406b882d01f211ca06bc0d71b36087a06bc3f50163124c1968250813f027c1604017802e02b602e8ae6812304ac0ac402f812e185a00bc02f002e1fdc457831b05b60f841ac803d0a1623d444f403d86b21fec4ef823712ed00be3fb8134802f00f4058814b015a00f400b804f08022394457887d09ba00bc123823d012100be47c804f10fa137447286eb03da07a4017892d0a9a02dc08f80d7084a11643fd40d78a7e308c163819102ee05b420f402f863600ba056c03d015a02c631387eb0c1502b6369803d002e013c200884311ca) (q (ReplayFast.packedGroup 6 0x25416180110dce195405680dd00b6042c307807a80b703f4050805b09bd037632a82c30dce0f54050834d0bb211a4302822b076a20fc1d682510556121c07e80dd01c60446003810b82821d72071c9b91179037603c808c815b004432a8039000a1b9c0e78727040e15c204ac011000a0f540c086f50072139407c832504a2121c25183b5011a29d410a80dc81271b9c1ea8329077e09442ec8495027d024611a83ad13c10046008819f0009023e59b808b90d6071a041c9ef0f3a2caa008c00500220b0c01c809280a726f4015c8e1038d006e18388128023014c241829f00a6120c0158005010615fc04580110f1e130c00d813109b5006e2bf8483085600443c784c30bea09a4382801b078e07140478395015232f42298c610aee07cc2058743040a1de41988a05093a0ed404a8722811f060c0e380908117014c241807918b620ba041c053090600ac002808b00221e3c04184db011a060c418813081070d3402a82590106267426181c70bce0e242a2408b80a6120c0028079043220bc12c84ab0be5012e025821d091901561ea80a108a20982029c37100570324015803918aa2312015c08b019200141ea8039118a098c38888b301f2071c04788b7005621a41b085fb00aa0394543812f021a0b4c55c8410805709641a883e100a6179c0f181c5058a00ac337408f800a032438880f9064a139445983d5069a02b44348361011e17dc02884e50dd6045422e8afb0cd208ec0d080e2815b0014375844906a102761e082330b89022e056803986d60012017c1950a66163a00bc141084614c40ca858f095e00e2002c017000a00bc045809d02821d7451580d8813b0a94019878f013a24cc44d409d82822db406c408b805e0dc2041c27f010500be00b800500660274017878f021e022c04640fb83fe1852045c03303ce1e3c08783e1011622dc0858b6d0bea043c45986e70e2e13b439686270c2a1b8c0a3848f01f613fc26c410b8452310207dc31b01f21f24071822304360fc2045c03303ce0c6c4a686e70142022c0ea83e109da2f24394872d042605d4247841d0452076c34f846b0db61c1a017c017000a03ec017810981ce084437387270e5236fc084402f80661b9c01782110dce1ca407885d1099a0fca078c0e704221b9c07840fb802e001410883ed01f5042632085110a6210cc571410781b6042207dc017000a03de073864b04221b9c27280f18fce2b8a073c21101b31b9c2768728813b00cc152804100f71e3c087808c808308443ae40118142054c020850100f611dc236801101b1025631385a2800b001414f817a811318e43898150809f1724165401986b2133c187874b0efe0222002c017000a039c027835b013a02340c18395007e03c40468183072a00643c780f5137a025200cc1530a020d3c00c824c813b0274078c0f70f1e03c4602808c81e321a4058c86b01be219a04ec0b101e21e3c0bf809d01f6227409840fb869a028421f80fb007e13d418d81e10662235407584cd173e0ea207dc99d098604c204ec0f10f1e05fc435809d10cd0256435809510cd03de020807a81e3054c28085c90499039e002804f012503960dc803f12de1c42027c005009e03d4070c08706362624159404f802e068c1c6804f05d622ba027c017018e068c0f4849b1086013c17287cd01af0b243e140c78346030e1c682ea817f0ee407f89ba8167124c0df83b08147133c28b4093800e023203fc7b900bd013e0f482c70bba0dfc0808851051e1f6a01ac4cf08ee0c242e486b8800b005c1f08035009e01fc0498005014602c647288af01be2312051c07b0f1e24cc04fc89b1166025203dc4230142054c280807a800b0014457831b066203ac177853305ca182c08e4005803607140bf80910c221e3c09b842307c209a4050809f09c217d404b8331065e03ac07f80a918c232f4002840b0f7a1de406f80a307a6057422182ef0a6614dc5e040a38bce04dc2118269095213c428c83cf16a2281427383b50102044a002c3a7000a0e941128a050ef61e9204fc8a11192027618d833c812f179c363838503ea1c740ab807d0641024e03f80350ff215fc261831b12d2037c417407f86e2013e01a8017009e01fc01f8093000e226c45988c5012b0c6c15c40938c22053c462809184c6014a03fc04f00b31c4424d87f880a704bc0ab81690322321c15485a2809f005c01a804f00a610dc2038d57115e03ec2274053802e00d4027817f00a60b4426c40539aae1ee415f404f83460e34180804f00a604bc3054035802e016403f83d904d200d41c182f30f1e048c4998290810f22740e340358ff20c6c01a8969072900d60df8083133a1fe418d8483003607141ec84c3093620bc41d833118c215dc01a80eb0f1e08bc0548cbd0a2216fc5a987b50775020e21180a10a320f440fe809280ff01641b8405f92d220c415c4059802e016400388c504c6017c01f8291044e173202fc3e10142032438887f9090622cc18d82b90b62020c45e808b0412063202cc01707b2016402f889d038e22ba02fc01700fe0c6c04384f512ae017a043c0870c4e0f6413484071482048a043c62707c2133c0658477035613bc520891b04be136203fc01707b201641348323080e355c091405f86b2027202cc1a3071a09a412583010b92101c097812280a714cc21a40359bbe) (ReplayFast.packedGroup 6 0x1fec2c381f880770dac01d405b800615fc02d4049800a2014019800311f221f42f7804880b7001402b8011100a00cc02d85ef0092110443e4049800a0c242e484cf0bf2165c16a85e70d621d2c1da845708fa0fac024878b05060d4c16e82cf04ce0ac4006808480b7133c001883510de03cc16a896308fa204c4504057900a00440d1806d007b0dac051402f90863084457401180220dc200fc6e702ca10e467a4011800a00bc379801f0cca17a41d58011007a016c1b580050de619942f483ab000622846808963089a019201ec137071a17b4288805706d600f202bc00509ba17a4332845f1a161a642c185530172015c25b86dc80af001415d8732807b001400188a1170e21bc011c5e70b69004600f800300220dac00286f30cca148c2f483ab0046117c65986990c6618ac229829d03e5008e41a849b114100461b58005005e17b4288801f0de619942f484dd07560e34011845f110e1a6405c803d105a0724008403d81260012011c4dd000620d445080230021007e017836b000a0e34680801f005a1d4414a402f800a1bcc001803d0cca17a41d5802f00ae016c47c40578e1a18c42e5402f800a00f4347850b005e01ac029800300ae0e82035c02f071a2b840f682ea807b00bc1b580050fee24b4457837b0bf200f201dc00500060d6420385f9061e179c2cb85c90502321c29c402f86d6001426e8003071a00ec33285e9005e01ac22f869901220254049cb870125025620088ae8127001437980b7030a1b72048c4dd017202d45008a6f108500ee26e84c30076071c680884300f71ee44b4403b80da100445784dd0986210c01d887c80db000c203830f009d01ae001840111f1019e0b780e880cb00142f58b8710de016e002866508be32cc34c80610c660b9c361404f8bce101c2fc804e80af2b840d7402f800a17a43328d5705be23e44578cb306361492001c371000a00bc00180e7067e03f4018c5470661000e1b58031005e000c02b8d01000a17a42ff847b0dce167c39485d11b7e13445e081c317a9015e017800308f6340400fc6e70e521c9c2688bfe8007001400f80030cca17a4376805b07560194002866500ad019600280cf00f6219a02dc00506b201bc306802f05f60a1c169801f000619942f486ed0dce0f641d585230d2e1a64313862b0c66115c396856b0ae614443dd83b509ba129c5a987bf01fe0f2c1fd85ce803f000c09b802f071a026c2f684dd1a02001437686650bd20eac28886550dce14bc268801f072232bc2c1857d0d32066c38d401f97aa169423481bf0b29000e02d8d01000a1bb41ec838d005a0194001880511c2087400f896080b70014017875d0ea215ea018c02f01ee00bc0188d0108f61b9c6df87290ba21b4c28884d1161e15ba02bc39105c21a62025c7090dce3622018c36b00ce001433286f30bd20eac01880050bd21bcc33283ab0da6015c02581631051012e01783d901f200440258462802303e437386550bda1444268852f0f02129c10a83b50b8627240084057805e1b4c373860d00ae01ac416805b00da14bc2b785a50c822d942de406d8dce1cb45e486530add01ae02b802f01f2258c02d8b1314d9015e306802f0dce1cf42f680570db21344008406780ca201442088ad11c200ea032c93b005d00c60908690805f0014018806500a60dac017403186e201944218031125a16640024035828e02f2018c065108600c401a8067049e21f2033c0310b8d00be002803103f613d4017860d06b201bc13c8161020d019614f802e807303bc2ed833080633404017c005006200e401786ed0346019443e8b87115e0d5412e891b099a01ac3fd4065800a00bc3768031007213d40d1836b0c1a0d6403788af00ca036c18d881b04520f6a029c87d170e0332017c031007213d40d1838d00ce01b402982d9005e02444de80990a3a163c25680ab070e16a2048c2d909ea06b423b8609014a11fa029c067097a014a046c2e1072501b601880c680cf019c40280c70c6229041b84067871a02640d64039807200c4036892d00ce01fc1bb800500bf210c37680f909ca239402f407f86f60012036c06710fa00d410e85a080cf001442188e50dda16e449684e501f2126c457837700bf199439f8734807300c401c80c7043a29d41b94039806200e4063808b06ee1c3409e8c5f100900d630480348073031c02f80391009017e318871d0d8e017a01cc68f00fd00c61b5806d006222bc2f28005007201b4018860d06b201bc033808d06da06d4143408d800a24b4457803909f201ee27981b680db001401c809b00f601b41bd407b807207c403d850b06ed01ee0f683090abe204a036c1ed0185019e002860906b201bc187859c80730dac01c404b800a17c40254039807204d4018c4dd0061016e0ba805b045208c420e405b800a05d4306805b06de10742c2806705060db4133405b891e1084306832b0ff60c3403687d506d100e61b5800500b607a41bd80050c1a0c042f387ad0cde00e202dc38d069100e601c87fa80af179c306865700ad01565c380048073099c03640178db2004637085a50415001600b805b0072001404a82c30022183c3c789330119005e02d8039000a025416180110dce02841a68093011a01e400384f50682050402a801705c6125c25683270d5202ac04884790782100a02dc039000a)))) (q (q (ReplayFast.packedGroup 6 0xc142cb8035006e0eb411082d50d66140401c806f09ea053410b80470bbe056c25c800704c6164201cc005190e0f141588417008900de00b80050bce018c01b8539050500d60008079006322cc2bc88c4805b001444e88a707921a2a00dc01907ce281411189ea803304dc00bc01b0306060402e84d9053e001400d818100ba060c26c839510621bb400b801908a6318465e80a9081607cc01884e10aee15644738203067600b2018c0050dda20c426c85e9026232f4054802f18c2102c3de8031099a0f2a017c00518c2102c3d487a108a607cc0578559078603fc017403189b2006c0548c61106232f420587b70aee156447383bb04020cc459780eb0a22299411740198002001400d818100ba060c1ca80170f1e00640188829170e00b2018c305009d006600b85010b9211dc00c86090d5e14cc29b848b0add00be4a38248805b067c3fa401188ce0042015c0011b7a2312012c48b0531006e0008017105e03e44b18b0a803314042e4860908ee1d2417484ad0f55005e00080190e22005c000878f0062001200bc001004a006c00c871103060014000878f1aae005c37385e90cca21a439b872d0e4e144c27640258002001400c840700361c446ab80170dce032427288b301f22c3c28887290a260192011c3310a8e001200dc001000a0064010801b0905008600081cf0a261d7200dcd4f0f1d006600080050d1e1c4406484e5116603e400c80330aea098c62a81c70042136c2f8801b0852011c4dd83b5004a10ac27183c90176008a012c5c908ee182404e83fd00e218bc06285268037001400080c90e220064347857518aa22cc0e380f909ca008426d85f106c2006c19285c90e120144011842b0c12027427780b302661eac1be81c5025d008e00080051166071c62a80f909c6312407281dd025e08fc13a40218002172434785750bce0c1409782af051a071200cc0f909ca006400b801f9626135200cc0010d1e1c5c62a801f004201cc00c402180021c5c2c0401f800222cc012401b8002016200cc3050041005e000837880230014210827080132014019887c8007004c0b2400186e2001400880090be2000400b866500360b8410e82770d321a5c313800307be050a001c00311f21b9c3a640178036005c19f892c802f00cc4ea80cc8003001400080090022005c04681fb0185005e00b821d065e00ac14f84cf06261ee200bc0050dda005c5208cd3162e006447082cc8033290431380050612133c37687fb08fa2ac422e4017800a1c340fd86ed071a10b4002838d005e1ee44bd802c8003001400485f104d20044001800109b2006434786650026006c17086970c4e181c37382110e4a007c3b08531002d006e00282690082014a00cc01109b20064094801104d2039c49687c701d90066001849904d2010449683090032068c0518375102611f403e80d30fa201da00cc4d904d203cc27181b90079000600180090046004400c8d570002031a00cc0030012008c0e380190022315400d803a805f1724267837510261cd423e85b6804717f44184019801209a4008835f003201544564019899e1d4a004c0050022000c011802f003217a400480350ce221ba01ac019000a17a4001839700920012004c011004600bc00c8d570011006600280090dda2014019803510fa17e4187836b06b2006445787b9065e08545a38280806b00144028033099e00240fd8003007221bc58b8511006a219c1c785490eaa164a01cc4cf00710026020800900be0212004c04100da21f440281fb001100be011801100ae00bc00184a9133603c400280030f0623e2017c0571aae00ba02bc02f00460044402803300d60044019813d00ae07dc26c40578066021c01ac0050dda0c6c15f402f800a1bb40088041005e199401a845d10f900d60028003004600bc00880410bd200d4024c67111f100d60028023005e000c37680110bd219941d5870d17a6155402d8cbd0836102c3d0803506d6001441688a101e6251c1b24035800a1bb41e1824504c900be00280110006008c254899b100a015c024802f10de21ac58b8a410702146c296840e805f004409e8b6d08dd008e008802f0d1e00d403d8875101a008c2e08397123501ee03d836b1aae02240018b6d021222ba044c0e710fa0dac1ac88af12c60db40758460810b0dac43e8023115d01ee002804109e2017c1b581b7115d017e6a78004806b00140178011006a017c6ab84d9006303cc018405f8006039c00285e90cca1bb42bf83ab1aae01ec4214035800a017c0088041005e17a433286ed00060e3407e857f07563154421836b115e0c6c0dd8035010a1b1438a87dd011102164d3800480bf0044020802f071a068c02f82eb10f9017e002804100b6017a03dc0f900cb1cfc4d3405b860200ee0d1838d025d00be00888050066133c01d802f00ca016a00cc5f90031019627881fb100a133c0198003071a10dc43e809901c2159c1aa812d08fa252a02dc91b10ea00e62fc830f00b500be01d8011100a00cc032802f10fa21ac4148d0501e6146c2968038805f004409e801100663154017406580760044402803300ca01ae045887c80cb0c3c2fc84cf0066016c421813d00f5016e00286ed0e1a29043138188807700444028033071a0c2402d81fb007604bc48d403b800a201426780330dda13c401d887d0e1a) (ReplayFast.packedGroup 6 0x16940018017000217b42a185a50d1e195445e86e710d213cc23480551136012c503841f041a1f14082807d062d0026000800b00121b9c003868f0032006c5b980150a22050439287610c822db45c180111135006e000801701fa09a400d40198032050406c4019800a005c0008269004200fc276801911360d5c3c188b70c1a01bc13c89f90a7500860008017007e13b445e875b09e213ac00cc0010dce258c39680eb01f5002e00580090032001a00ec0010039006600080171a0213743738269003214442a18abb0b4a190407580210952166c1da817d14b61aec67a8215046213dc13e827b1586107c0af81251135008600080170c2613742bb801f11661d6c18d8ac30182085410d87e302fa0ed41a184650fca1e542ae40198002001400c84891a021b9c45985e90d1e1bb43968bc90c4e194c5c182f509fa008444d8023116e0f24265845f014e19442a880610bc1008e000801706ae183403789f90a76008c118841d1a8e049424a80668047005c0008357050a0a2412a81df09020c52010c0050bd2137417a84890aee1bb418d8ac3028e030410d811708121e542584019802e000400284dd08a615dc6808269116617a4376875b06362b0c060821504361d8c3dd833b046e008445b80010032001422f86e711661cb45e486270ca62e0c371869509fa04e432f864d0815008600b80050bd21bb41ec860d00de0f2c141865105a6000437388b30e5a2f24313865317061a6c27e845b0815007e0008d01003b1a3c2898001009a2502005c009000e002c00b8001039e03f432a86e704d200740a087250a2229cc5b6875a803b00540e7401b92c61d6a00ac0fd0045002e0008017000a006400384dd001209a445985e90d1e002c00a80fd0a421a9c4e084a1157a0d1c3ad80290d921d7c49e824507160ce200ac00100121954373872d045a150a005cd010041002600088b3118a071c0008007118a002400580050002006400b8269116617a4376829f08a632f40548c61007e00bc205856b025e0f1c3c687e102ae065c135855b117a20e460988b7021a046c27a806f07c5002e0008009000e231413182690d1e140c0008017000a1c3433285e9054600fc09782d317a616bc34c40098002005c462826300120a7c005800d82020bba005c001002e231414f802b037e03ac40184c1010207bc0ef400980022b9a003c001000e1b9c023878e800f001c202800c800f003403c8009001601140008005000e03543c786ed04d217e400e80430092007c47288af0932246c18d85ef09c20f2419782150436088c57987630eea1f8400d8083076a13f406885c48017000400680790012002c3c780070a02005403f8001000a00240068079000e1e3c01b8043003e002c28080150b561bb463080b100aa227445088a709c200b405f89d3098e1c7a00fc01709e211d44b640158b2e088416a400d8002002413188c5001a00e400f804f000a000400b8329002a1e3c0188501006e22dc220853d007e14ec01283870066164a018c005000222cc3768a410ac62c5a00fc001118a013c0068009002a014c01d400d8002005c46280090f1e003401881250652013c00f403180021e3c04f8030806711f42388173015500c6000801704d20c1409782a3007d007e00b8357060a01d43c5812f00d2257a006c00100610026000878f001203ac006803309ba007a006c035080a00d403c800901d600f4006808f115e112c43e403d800200243c7803d00fe005c0758963053e040c273403d8bf2014201ac0010012231401a8057009e000407583250f1e0cd410a8041006e00f422088b68083005c000829f008214ea02bc00900a700040a24051802e00142e485e7060a2bfc16e82ae801300043c787970011011e32383108013011c2028001055a0022027c0010521011e004804700f20034022c08f01e900360008005000e1e3c13485f9001a0804114801d009223944578499063617bc2708b6d1586013c111891b0182114c24483c9023217543f18af30ab61dd427e801b01a22d5200ec0170a02029402282fd01961d22006c001000a17e413480070f1e1bb400680490932239445788510bde13845b6831b003a08c4561821b0182114c3f18af30eea013c48d83c90036020c1da84fd05e21712027c017007e1404278851906c60b942c74049800a09a400386ed038e0e9c1d2840d119217bc27083ab0ee6006c36f8672801b005c27a806f001a206a023c001118a000404f8008808b005c002850108ee13d40a685690a32011a006c01700c613d41e08784801300043c7800d001100de00b85010b920be43a44009806e1014004403d8b92162c18581f4806f005c000878f001200dc01c82630aea00f44018d47041a177c02085010aca26d41774041962e14ac26b403d802e000402088b7088200fc1634037802e17e4182859706ae0cdc21e83ac801300043c78009001b1b9c01984dd09aa081c2888ae303a1002601b8009001a00f402a88af053e139a01ec86716da06fa004c001002e00dc01c878f007a01040048055115e227445084e1136a0112004c001002e1e3c02080390012219c435886f16da1384022c03f0e3e144416340418b92182404e403d8002200c1d180df100d00ee00b80010072098c44d8b6d007e130201cc0010aad00de002801700021e3c2e485f90bce)) (q (ReplayFast.packedGroup 4 0xc7400785150ebd000e2f38269000201e400184cd037e002428885370a66166c61b800b000a0b941648850800b001c002817f099a15dc0548c61197a102c01787b7001a0eea007c027002d00162f48004801b0f240024009802e000403c803f000e043c0df82c7001200344284009802e0004003810f012e0cc407582ee8007001400b80070dda114c001880d1236235418d8ac312c602a46308cbd081603fc13987688007005c0008079007e179c003810f09e2146423a8b51037e002429b85330006002e04087cd001d002600b847516a206fc163800381660ebc25d40018002001400385e90d1e22cc00488690006002c00888bd002609bc10e88ff04ee08fc00a8141088e036200ac001000a1a3c13785e90cca0fdc34b86330c56162439c4013839e05c45b940118002002c001800910d2001c00880fd178a005c000800510d2004407e84f10dce1a3c5c3889b025a1c242f685110862169402587c302fa178c1da801307de1a4c2524011802e13c427684eb000a1b9c2f486650e6e1cb2005c001001221a44598561000d000e004800700723404000800510d217a4001801d0022002c47f4011800213742f685110a86166c1da80d702f9000e002800110d217a400188ff003e002e1208b0a8007000400286e70d1e19542f685430a5e) (q (ReplayFast.packedGroup 1 0x1c4998003000201e408840038002001c49980030002301400340038002001c001810f033e02c2001c45304d2000c07e829f16da1f5c19888e5115e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479355 : (runProg 6 (evenMask 217) (s2479355,get4 s2479355 0) p2479355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h42 h58 h60 h64 h90 h93 h94 h95 h106 h114 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479355 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1869,(R u114 Z2677 114)⟩,⟨⟨Z290,Z4000,Z290,Z290⟩,Z1018,Z2059,Z2843⟩,⟨⟨Z467,Z4118,Z467,Z467⟩,Z1219,(R u37 Z2290 37),(R u121 Z3037 121)⟩,⟨Z683,(R u95 (R u93 Z1592 93) 95),(R (R Z2460 u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z878 26),(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1108,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2888⟩,⟨⟨(R Z519 u3 3),Z4149,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1250 57),(R u42 Z2342 42),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z723 7),(R Z1658 u94 94),(R Z2511 u50 50),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,(R u101 Z1940 101),(R u114 Z2784 114)⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),Z2220,(R u57 Z2922 57)⟩,⟨Z575,(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2377 u106 106),(R Z3258 u125 125)⟩,⟨Z764,(R u114 Z1754 114),(R u114 Z2591 114),Z3651⟩⟩,⟨⟨⟨Z180,Z3978,Z180,Z180⟩,Z961,Z2029,Z2808⟩,⟨⟨(R u65 Z427 65),Z4095,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1195,(R u60 (R u42 Z2237 42) 60),(R u121 Z2943 121)⟩,⟨Z597,(R (R Z1446 u90 90) u124 124),Z2411,Z3318⟩,⟨Z787,Z1830,Z2644,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),(R u37 Z1879 37),(R u114 Z2685 114)⟩,⟨⟨(R Z298 u69 69),Z4005,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1022,(R u57 (R u42 Z2067 42) 57),Z2856⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4124,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1223,(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨Z696,(R u95 Z1598 95),Z2472,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z894 114),(R u37 Z1907 37),Z2755⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1118,Z2170,Z2900⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,(R u121 Z1277 121),(R u42 Z2347 42),(R (R Z3207 u94 94) u125 125)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u37 (R u1 Z1677 1) 37),(R u121 Z2525 121),Z3501⟩⟩,⟨⟨⟨Z141,Z3961,Z141,Z141⟩,(R Z938 u3 3),(R u37 (R u7 Z1971 7) 37),(R u114 Z2791 114)⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u95 (R u71 Z1169 71) 95),(R u42 Z2224 42),(R u57 Z2926 57)⟩,⟨Z581,(R u95 Z1378 95),Z2382,Z3298⟩,⟨Z771,Z1773,Z2607,Z3666⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,Z970,Z2034,Z2815⟩,⟨⟨Z436,Z4101,Z436,Z436⟩,Z1199,Z2241,Z2999⟩,⟨(R u93 Z628 93),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2418,Z3322⟩,⟨Z794,(R Z1843 u164 164),(R u60 Z2652 60),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z853 65),(R u101 Z1889 101),(R Z2698 u124 124)⟩,⟨⟨(R u7 Z314 7),Z4010,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1056,(R u121 Z2102 121),Z2862⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,Z1227,Z2329,(R u57 Z3111 57)⟩,⟨(R Z702 u94 94),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2483,Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z906 114),(R u37 Z1913 37),Z2768⟩,⟨⟨(R u7 Z338 7),Z4049,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1125,(R Z2193 u171 171),Z2907⟩,⟨⟨Z535,Z4167,Z535,Z535⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2358,Z3225⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1703 65) 101),(R u114 Z2577 114),Z3548⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z945,(R u101 (R u71 Z1997 71) 101),Z2795⟩,⟨⟨(R u71 Z370 71),Z4083,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u95 (R u71 Z1175 71) 95),Z2228,(R u121 Z2930 121)⟩,⟨Z587,Z1391,Z2389,Z3305⟩,⟨Z775,Z1799,(R Z2616 u179 179),Z3690⟩⟩,⟨⟨⟨Z188,Z3988,Z188,Z188⟩,(R (R Z992 u28 28) u148 148),Z2051,Z2829⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4106,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1203,Z2256,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u93 Z635 93),(R u95 (R u93 Z1583 93) 95),Z2432,Z3327⟩,⟨Z798,Z1848,(R u60 Z2656 60),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3920,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z866 26),(R u101 Z1895 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),Z4016,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),(R u42 Z2124 42),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1235,(R u42 Z2336 42),Z3166⟩,⟨(R u7 Z710 7),(R u95 Z1639 95),Z2487,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R u101 Z1936 101),(R Z2778 u50 50)⟩,⟨⟨(R u7 Z342 7),Z4068,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,Z2214,Z2911⟩,⟨Z548,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2370,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z758,(R u42 Z1727 42),(R u114 Z2587 114),Z3641⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3972,(R Z163 u3 3),(R Z163 u3 3)⟩,Z952,Z2022,Z2799⟩,⟨⟨(R u1 Z401 1),Z4089,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1187,(R u60 Z2233 60),(R u121 Z2936 121)⟩,⟨Z593,Z1437,Z2404,(R Z3312 u124 124)⟩,⟨Z779,Z1818,Z2626,Z3743⟩⟩,⟨⟨⟨Z284,Z3994,Z284,Z284⟩,Z1004,Z2055,Z2834⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4112,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1212,(R (R Z2273 u106 106) u124 124),(R u57 Z3013 57)⟩,⟨Z652,(R u95 Z1588 95),Z2439,Z3353⟩,⟨Z802,Z1865,Z2666,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),Z1870,Z2679⟩,⟨⟨Z293,Z4002,Z293,Z293⟩,Z1019,Z2060,Z2845⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,Z1220,(R Z2299 u173 173),(R u121 Z3038 121)⟩,⟨Z685,(R u95 (R u93 Z1594 93) 95),(R (R Z2461 u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z881 26),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z328 71),Z4039,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2889⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,(R u57 Z1251 57),Z2343,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z728 u31 31) u143 143),Z1659,(R u121 (R u114 Z2516 114) 121),Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,Z1957,(R u114 Z2786 114)⟩,⟨⟨(R u71 Z363 71),Z4075,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2221,(R u57 Z2923 57)⟩,⟨Z576,(R u95 Z1372 95),(R Z2378 u106 106),Z3292⟩,⟨Z765,(R u114 Z1757 114),(R u114 Z2592 114),Z3661⟩⟩,⟨⟨⟨Z181,Z3979,Z181,Z181⟩,Z964,Z2030,Z2810⟩,⟨⟨(R u65 Z428 65),Z4096,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1196,(R u42 Z2238 42),(R u121 Z2944 121)⟩,⟨Z598,(R u95 (R u93 Z1485 93) 95),Z2412,Z3319⟩,⟨Z788,Z1831,Z2645,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),(R u37 Z1880 37),(R u114 Z2686 114)⟩,⟨⟨(R u7 Z304 7),Z4006,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,(R u57 (R u42 Z2070 42) 57),Z2857⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4125,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1224,(R u101 Z2313 101),(R Z3050 u124 124)⟩,⟨(R Z699 u94 94),(R u95 Z1604 95),Z2473,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3941,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z897 114),(R u37 Z1908 37),Z2757⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4045,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,Z2183,Z2902⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,(R u121 (R u93 Z1279 93) 121),(R u42 Z2348 42),(R (R Z3208 u94 94) u125 125)⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1678 1) 37),(R u121 Z2529 121),Z3505⟩⟩,⟨⟨⟨Z155,Z3963,Z155,Z155⟩,(R Z940 u3 3),(R u37 (R u7 Z1973 7) 37),(R u114 Z2792 114)⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),(R u42 Z2225 42),(R u57 Z2927 57)⟩,⟨Z584,(R u95 Z1384 95),Z2383,Z3299⟩,⟨Z772,(R Z1787 u3 3),Z2610,Z3668⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,Z971,Z2048,Z2817⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,Z1200,(R u60 Z2242 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z629,(R u95 (R u93 Z1580 93) 95),Z2420,Z3323⟩,⟨Z795,(R Z1844 u164 164),Z2653,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z859,(R u101 Z1890 101),Z2700⟩,⟨⟨(R u7 Z315 7),Z4012,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1058 93),(R u121 Z2106 121),Z2863⟩,⟨⟨Z500,Z4131,Z500,Z500⟩,Z1228,(R u42 Z2330 42),(R u57 Z3116 57)⟩,⟨(R Z703 u94 94),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2484,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z909 114),(R u101 Z1932 101),Z2769⟩,⟨⟨(R u7 Z339 7),Z4065,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1126 u94 94),(R Z2194 u171 171),Z2908⟩,⟨Z538,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2359,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 (R u65 Z1704 65) 101),(R u114 Z2579 114),Z3613⟩⟩,⟨⟨⟨Z160,Z3968,Z160,Z160⟩,Z947,(R u101 (R u71 Z1999 71) 101),(R u114 Z2796 114)⟩,⟨⟨Z386,Z4084,Z386,Z386⟩,Z1182,(R u60 Z2229 60),(R u121 Z2932 121)⟩,⟨Z588,Z1425,Z2392,Z3306⟩,⟨Z776,Z1813,(R Z2618 u179 179),Z3692⟩⟩,⟨⟨⟨Z189,Z3989,Z189,Z189⟩,(R (R Z994 u28 28) u148 148),Z2052,Z2830⟩,⟨⟨(R u26 Z452 26),Z4107,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1205,Z2258,(R u57 Z3010 57)⟩,⟨Z638,(R u95 Z1584 95),Z2433,Z3328⟩,⟨Z799,Z1856,Z2657,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z869 26),(R u101 Z1896 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z320 71),Z4035,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u42 Z2130 42),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z514 u3 3),Z4145,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 (R u26 Z1239 26) 57),Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),(R u95 Z1641 95),Z2488,Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R u101 Z1937 101),(R u114 Z2780 114)⟩,⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),Z2217,(R u57 Z2919 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2371,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z759,(R Z1735 u50 50),(R u114 Z2588 114),Z3644⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3973,(R Z164 u3 3),(R Z164 u3 3)⟩,Z954,Z2025,Z2803⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1189,(R u42 Z2234 42),(R u121 Z2937 121)⟩,⟨Z594,(R (R Z1442 u90 90) u124 124),Z2406,(R Z3313 u124 124)⟩,⟨Z780,Z1819,Z2641,Z3745⟩⟩,⟨⟨⟨Z285,Z3995,Z285,Z285⟩,Z1011,Z2056,Z2837⟩,⟨⟨(R u26 Z457 26),Z4113,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1213,(R (R Z2275 u106 106) u124 124),(R u57 Z3014 57)⟩,⟨(R (R Z673 u30 30) u142 142),(R u95 Z1589 95),Z2444,Z3357⟩,⟨Z803,Z1866,(R u60 Z2667 60),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3896,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z819 1),(R u37 Z1873 37),Z2680⟩,⟨⟨(R Z295 u69 69),Z4003,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1020,Z2061,Z2850⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4122,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1221,(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨Z687,(R u95 (R u93 Z1595 93) 95),Z2462,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3938,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u50 50),Z1905,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z330 71),Z4040,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2890⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R u121 (R u93 Z1274 93) 121),Z2345,(R Z3205 u125 125)⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),(R u121 (R u114 Z2519 114) 121),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,Z1958,Z2788⟩,⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),Z2222,(R u57 Z2924 57)⟩,⟨Z579,(R u95 Z1373 95),(R Z2380 u106 106),Z3293⟩,⟨Z768,(R Z1760 u106 106),(R u114 Z2593 114),Z3663⟩⟩,⟨⟨⟨Z182,Z3980,Z182,Z182⟩,Z966,Z2031,Z2811⟩,⟨⟨(R u65 Z430 65),Z4099,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1197,(R u60 (R u42 Z2239 42) 60),(R (R u121 Z2945 121) u125 125)⟩,⟨Z599,(R u95 (R u93 Z1487 93) 95),Z2414,Z3320⟩,⟨Z790,(R Z1839 u164 164),Z2646,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),(R u37 Z1883 37),(R u114 Z2689 114)⟩,⟨⟨(R u7 Z305 7),Z4007,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1051 93),(R u57 (R u42 Z2074 42) 57),Z2858⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1225,(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨Z700,Z1606,Z2475,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,(R u37 Z1910 37),Z2762⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,(R Z1123 u94 94),Z2188,Z2903⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,(R u121 (R u93 Z1280 93) 121),Z2349,(R (R Z3209 u94 94) u125 125)⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z2532 121),Z3506⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,(R Z943 u3 3),(R u37 (R u7 Z1974 7) 37),Z2793⟩,⟨⟨(R u71 Z368 71),Z4081,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 (R u71 Z1172 71) 95),(R u60 (R u42 Z2226 42) 60),(R u57 Z2928 57)⟩,⟨Z585,(R u95 Z1385 95),Z2385,Z3300⟩,⟨Z773,(R Z1788 u3 3),Z2613,Z3670⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,Z973,Z2049,Z2821⟩,⟨⟨(R u26 Z443 26),Z4103,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1201,(R u60 Z2243 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u93 Z631 93),(R u95 (R u93 Z1581 93) 95),Z2421,Z3324⟩,⟨Z796,Z1845,Z2654,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z316 7),Z4013,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1060 93),(R u121 Z2109 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1232,Z2332,(R u57 Z3117 57)⟩,⟨(R Z704 u94 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2485,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z911 u90 90),(R u101 Z1933 101),Z2773⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1127 u94 94),(R Z2195 u171 171),Z2909⟩,⟨Z540,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2365,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1712,(R u114 Z2582 114),Z3632⟩⟩,⟨⟨⟨Z161,Z3969,Z161,Z161⟩,Z948,(R u101 (R u71 Z2000 71) 101),(R u114 Z2797 114)⟩,⟨⟨Z387,Z4087,Z387,Z387⟩,Z1184,Z2230,(R u121 Z2933 121)⟩,⟨Z591,Z1426,Z2394,Z3310⟩,⟨Z777,Z1814,(R Z2619 u179 179),Z3696⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,(R (R Z995 u28 28) u148 148),Z2053,Z2832⟩,⟨⟨(R u42 Z453 42),Z4109,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1209,Z2267,(R u57 Z3011 57)⟩,⟨(R u93 Z644 93),(R u95 Z1585 95),Z2435,Z3351⟩,⟨Z800,Z1858,(R u60 Z2664 60),Z3821⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,(R u26 Z875 26),(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4036,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,(R u42 Z2135 42),Z2886⟩,⟨⟨(R Z515 u3 3),Z4146,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 (R u26 Z1244 26) 57),(R u42 Z2340 42),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z716 7),Z1650,(R u57 Z2499 57),Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R u101 Z1938 101),Z2781⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),Z2218,(R u57 Z2920 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2375,Z3245⟩,⟨Z761,(R u114 Z1750 114),(R u114 Z2589 114),Z3645⟩⟩,⟨⟨⟨Z178,Z3975,Z178,Z178⟩,Z956,Z2026,Z2806⟩,⟨⟨(R u65 Z418 65),Z4093,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,(R u60 (R u42 Z2235 42) 60),(R u121 Z2938 121)⟩,⟨Z595,(R (R Z1443 u90 90) u124 124),Z2408,(R Z3315 u124 124)⟩,⟨Z782,Z1822,Z2642,Z3746⟩⟩,⟨⟨⟨Z287,Z3997,Z287,Z287⟩,Z1012,Z2057,Z2839⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4116,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1215,Z2276,(R u57 Z3015 57)⟩,⟨(R Z674 u142 142),(R u95 (R u93 Z1590 93) 95),(R (R Z2456 u64 64) u176 176),Z3359⟩,⟨Z804,Z1867,(R u114 Z2674 114),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3898,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u1 Z821 1),(R u37 Z1875 37),Z2683⟩,⟨⟨(R Z296 u69 69),Z4004,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1021,Z2064,Z2855⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4123,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1222,(R u101 Z2307 101),(R u121 Z3040 121)⟩,⟨Z693,(R u95 Z1597 95),Z2463,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,(R u37 Z1906 37),Z2753⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1114,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2899⟩,⟨⟨Z523,Z4158,Z523,Z523⟩,(R u121 Z1276 121),(R u42 Z2346 42),(R (R Z3206 u94 94) u125 125)⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2523 114) 121),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,(R u37 (R u7 Z1962 7) 37),(R u114 Z2790 114)⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),Z2223,(R u57 Z2925 57)⟩,⟨Z580,(R u95 Z1374 95),(R Z2381 u106 106),Z3294⟩,⟨Z770,Z1765,Z2594,Z3665⟩⟩,⟨⟨⟨Z183,Z3982,Z183,Z183⟩,Z969,Z2033,Z2813⟩,⟨⟨(R u65 Z431 65),Z4100,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1198,(R u60 Z2240 60),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1490 93),Z2415,Z3321⟩,⟨Z791,(R Z1842 u164 164),Z2647,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2692⟩,⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1054 93),(R u57 Z2076 57),Z2859⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,Z1226,(R Z2325 u125 125),(R u57 Z3110 57)⟩,⟨(R Z701 u94 94),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2482,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z903 114),(R u37 Z1911 37),Z2767⟩,⟨⟨(R u7 Z337 7),Z4048,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1124 u94 94),(R Z2191 u171 171),Z2906⟩,⟨⟨Z532,Z4164,Z532,Z532⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2353,Z3211⟩,⟨(R u95 (R u71 Z745 71) 95),(R u101 (R u65 Z1698 65) 101),(R u114 Z2573 114),Z3545⟩⟩,⟨⟨⟨Z157,Z3966,Z157,Z157⟩,Z944,(R u101 (R u71 Z1988 71) 101),Z2794⟩,⟨⟨(R u71 Z369 71),Z4082,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1174 71),(R u42 Z2227 42),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z586,Z1387,Z2388,Z3304⟩,⟨Z774,(R Z1791 u3 3),(R Z2615 u179 179),Z3689⟩⟩,⟨⟨⟨Z187,Z3987,Z187,Z187⟩,Z982,Z2050,Z2824⟩,⟨⟨(R u26 Z446 26),Z4104,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1202,Z2254,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z632,(R u95 (R u93 Z1582 93) 95),Z2427,Z3325⟩,⟨Z797,Z1847,(R u60 Z2655 60),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z865,(R u101 Z1892 101),(R u37 Z2706 37)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4015,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u93 Z1067 93),(R Z2112 u106 106),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,Z1233,(R u42 Z2335 42),Z3158⟩,⟨Z705,(R u95 Z1637 95),Z2486,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u101 Z1934 101),(R Z2776 u50 50)⟩,⟨⟨(R u7 Z341 7),Z4067,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1128 u94 94),Z2198,Z2910⟩,⟨Z546,Z1341,Z2369,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u42 Z1723 42),(R u114 Z2586 114),Z3635⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3970,(R Z162 u3 3),(R Z162 u3 3)⟩,Z950,Z2011,(R u114 Z2798 114)⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1186,(R u60 Z2231 60),(R u121 Z2934 121)⟩,⟨Z592,Z1428,Z2401,(R Z3311 u124 124)⟩,⟨Z778,Z1817,(R Z2620 u179 179),Z3742⟩⟩,⟨⟨⟨Z191,Z3992,Z191,Z191⟩,(R (R Z996 u28 28) u148 148),Z2054,Z2833⟩,⟨⟨(R u26 Z454 26),Z4110,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1210,(R (R Z2270 u106 106) u124 124),(R u57 Z3012 57)⟩,⟨(R Z647 u69 69),(R u95 Z1586 95),Z2437,Z3352⟩,⟨Z801,Z1864,(R u60 Z2665 60),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z876,(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z322 71),Z4037,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1105,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2887⟩,⟨⟨(R Z517 u3 3),Z4148,(R Z517 u3 3),(R Z517 u3 3)⟩,(R u57 (R u26 Z1245 26) 57),(R u42 Z2341 42),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),Z1652,(R u57 Z2503 57),Z3488⟩⟩,⟨⟨⟨Z87,Z3955,Z87,Z87⟩,Z924,(R u101 Z1939 101),Z2783⟩,⟨⟨(R u71 Z361 71),Z4072,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),Z2219,(R u57 Z2921 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),(R Z2376 u106 106),(R u95 Z3246 95)⟩,⟨Z762,Z1751,(R u114 Z2590 114),Z3647⟩⟩,⟨⟨⟨Z179,Z3976,Z179,Z179⟩,Z958,Z2028,Z2807⟩,⟨⟨(R u65 Z422 65),Z4094,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1193,(R u42 Z2236 42),(R u121 Z2942 121)⟩,⟨Z596,(R (R Z1444 u90 90) u124 124),Z2409,Z3317⟩,⟨Z785,Z1825,Z2643,Z3750⟩⟩,⟨⟨⟨Z288,Z3998,Z288,Z288⟩,Z1017,Z2058,Z2841⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4117,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1217,(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨Z680,(R u95 (R u93 Z1591 93) 95),(R (R Z2458 u64 64) u176 176),Z3382⟩,⟨Z806,Z1868,(R u114 Z2676 114),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479355 ok2479355)
