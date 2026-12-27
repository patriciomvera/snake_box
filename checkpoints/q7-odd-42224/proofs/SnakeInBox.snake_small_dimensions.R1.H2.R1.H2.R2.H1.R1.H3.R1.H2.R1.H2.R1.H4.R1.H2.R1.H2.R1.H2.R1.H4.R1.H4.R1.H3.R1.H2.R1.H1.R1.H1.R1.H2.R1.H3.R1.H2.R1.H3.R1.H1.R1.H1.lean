import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2449752 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138552827412566) (lf 286725) (lf 286725)) (lf 6778298373) (lf 14362935495) (lf 1067481769849749676)) (node (lf 11678236816) (lf 15771984035) (lf 134154513055892) (lf 8523833451)) (node (lf 963870386419851410) (lf 12282388643) (lf 123710025195735) (lf 3326223)) (node (lf 14966579355) (lf 69823216672815) (lf 4353927054535982366758) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 8560262142083443769480) (lf 1007715)) (node (lf 7674638256168252833928) (lf 8707709976289488486564) (lf 9076798001593970114710) (lf 8389492828)) (node (lf 101715631349911) (lf 531458844581576726) (lf 436899747296051232) (lf 3195179)) (node (lf 35736342700049) (lf 17114325175) (lf 7047274597) (lf 94569274638376))) (node (node (lf 9740061028098951421956) (lf 26940786663461) (lf 15906513101) (lf 2056419)) (node (lf 1677893637) (lf 12819226795) (lf 15101272265) (lf 140204578824383)) (node (lf 10537361555) (lf 106115288604825) (lf 15369789603) (lf 3162443)) (node (lf 123705863938193) (lf 141300197744801) (lf 128108407095464) (lf 125355869110316))) (node (node (lf 9887797121270329483268) (lf 8560118009301034123428) (lf 6107619411) (lf 8523800663)) (node (lf 47832447000599) (lf 97318524526761) (lf 68725718605853) (lf 3195139)) (node (lf 846764701413228684) (lf 12953559197) (lf 130307766132933) (lf 3244397)) (node (lf 15235080355) (lf 13758963909) (lf 59930565189677) (lf 125357211287616)))) (node (node (node (node (lf 1335443) (lf 1835104) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 44535120453701) (lf 69826438324327)) (node (lf 5435957257) (lf 59926672416805) (lf 47834326425623) (lf 16980599003)) (node (lf 18143619751945) (lf 3422855189) (lf 140202833862815) (lf 3211543)) (node (lf 8191210140627843104918) (lf 11732696719070564040734) (lf 131407277777095) (lf 92369446043676))) (node (node (lf 11074183301) (lf 96218610196643) (lf 1925339) (lf 811059)) (node (lf 3422740499) (lf 3288719399) (lf 53332287348761) (lf 1153060609606975676)) (node (lf 119309428007063) (lf 135802505339063) (lf 1013431976446263456) (lf 3211583)) (node (lf 87045020344130017658339344) (lf 140200551833759) (lf 7047274537) (lf 117659019165736))) (node (node (lf 92919001325701) (lf 468396903785332744) (lf 1062963875027648652) (lf 1859763)) (node (lf 10268876947) (lf 16040583343) (lf 1008925627905540248) (lf 9445881521099197104318)) (node (lf 14698143899) (lf 12819341483) (lf 1053968771944571042) (lf 3293515)) (node (lf 123708011454617) (lf 141300197630113) (lf 7315742763) (lf 139649520484396))) (node (node (lf 112710479126669) (lf 8560118009301034107016) (lf 1794259) (lf 7986667575)) (node (lf 10256777031044749778962) (lf 97318390276241) (lf 68725718491165) (lf 3285391)) (node (lf 2214846487) (lf 16980091037) (lf 8707908163813707907236) (lf 3285391)) (node (lf 24741763391523) (lf 13490495621) (lf 59930162339885) (lf 139650862661696)))) (node (node (node (node (lf 2483101701) (lf 1867876) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 3837319128084159971336) (lf 140203773485287)) (node (lf 9731940489) (lf 97318390292621) (lf 4353827965996922093590) (lf 2089211)) (node (lf 396330512580509704) (lf 3355738132) (lf 1144037465621479582) (lf 3195163)) (node (lf 35736342749209) (lf 17114341567) (lf 131407143297191) (lf 109961632350236))) (node (node (lf 1122313) (lf 127005338443943) (lf 7315529805) (lf 2056437)) (node (lf 12013723795) (lf 4228243495) (lf 53332287234073) (lf 2089087)) (node (lf 7969714099905612644488) (lf 9076653869361651925158) (lf 1859683) (lf 3350935)) (node (lf 123705863954589) (lf 4362584112) (lf 57731139051561) (lf 1376296))) (node (node (lf 110511187435657) (lf 128104447402149) (lf 53331750363153) (lf 2072821)) (node (lf 10268876933) (lf 35737416622125) (lf 14967070931) (lf 141304359002305)) (node (lf 18143888187405) (lf 16845725851) (lf 486445941139456068) (lf 3277139)) (node (lf 2617548835) (lf 9445602264933595480224) (lf 16846266603) (lf 123157516910646))) (node (node (lf 918828891648401540) (lf 96218878664867) (lf 14698569875) (lf 16577781975)) (node (lf 118207768879251) (lf 864788446912544912) (lf 53332690034775) (lf 3211529)) (node (lf 6375596055) (lf 139100905906333) (lf 1892455) (lf 3187075)) (node (lf 3020234789) (lf 15369543813) (lf 130307900350637) (lf 126457259802696)))) (node (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 128107132035269) (lf 139654017663150)) (node (lf 14026940553) (lf 130304007577741) (lf 8191327264458147414166) (lf 68727732019293)) (node (lf 84122774184073) (lf 30239992635415) (lf 53332689952801) (lf 3178789)) (node (lf 53328528777241) (lf 140200686117039) (lf 9076843046387410583718) (lf 126454307012636))) (node (node (lf 22541666230281) (lf 127005875364007) (lf 7315628109) (lf 2056439)) (node (lf 1220629) (lf 11879702695) (lf 14564384969) (lf 572024230805094462)) (node (lf 7969822190145161560200) (lf 9076653868811560468630) (lf 7181492323) (lf 3211591)) (node (lf 88521223381137) (lf 106115691421873) (lf 128108608430249) (lf 105564659515436))) (node (node (lf 900812294115631236) (lf 128104984289445) (lf 123709085556881) (lf 974951)) (node (lf 30238247673875) (lf 35737416605713) (lf 16846119067) (lf 141304291655872)) (node (lf 88521223397525) (lf 1126004373065121946) (lf 486445941139210276) (lf 3277151)) (node (lf 11208532131) (lf 55530505183301) (lf 15772442795) (lf 139650191573046))) (node (node (lf 148437157003280) (lf 129204227498147) (lf 134154915823812) (lf 2056315)) (node (lf 118209782210711) (lf 417827) (lf 69825498701855) (lf 3211535)) (node (lf 12819112095) (lf 35738356211743) (lf 61029808136231) (lf 94568200896536)) (node (lf 6778331173) (lf 179226167279687) (lf 130307497500845) (lf 123159664394326))))) (node (node (node (node (node (lf 141839281831940) (lf 139652339056726) (lf 141839281831940) (lf 141839281831940)) (lf 88255274378863047984037892) (lf 15436677319) (lf 1135037413930401964)) (node (lf 1187857) (lf 1053937981860438178) (lf 134154915709076) (lf 8523833435)) (node (lf 1253401) (lf 12282388627) (lf 140202833862875) (lf 3178773)) (node (lf 12819095703) (lf 69823216672799) (lf 4353927053985891008550) (lf 125354526933016))) (node (node (lf 10000375941) (lf 10846928735012546469922) (lf 181426532859980) (lf 1007699)) (node (lf 1204243) (lf 8707709976289488486540) (lf 1777753) (lf 141304224653501)) (node (lf 119307817394327) (lf 531454995955236886) (lf 141302345490649) (lf 3178801)) (node (lf 53328528744465) (lf 17114325167) (lf 57731273498697) (lf 100066832859176))) (node (node (lf 9740205143287027277828) (lf 22542605918217) (lf 15906480325) (lf 2056403)) (node (lf 1946329093) (lf 16040452267) (lf 15101272217) (lf 9445881521099734106334)) (node (lf 120407060603027) (lf 105565532897432) (lf 15772475619) (lf 3195211)) (node (lf 123708011454621) (lf 141300197728441) (lf 1925227) (lf 126455380754476))) (node (node (lf 86321394720901) (lf 8560081976655523119240) (lf 5839151123) (lf 8523800631)) (node (lf 47832446984211) (lf 106114751783085) (lf 68725987057741) (lf 3227907)) (node (lf 846763051944411276) (lf 16980123837) (lf 128108474179749) (lf 3309933)) (node (lf 15235113123) (lf 125907840344261) (lf 68726792478765) (lf 126456722931776)))) (node (node (node (node (lf 10872832132) (lf 138553498501216) (lf 10872832132) (lf 10872832132)) (lf 95119098552453) (lf 40136939708425) (lf 69826438291503)) (node (lf 3288604689) (lf 216197523944275980) (lf 52232641372183) (lf 2072827)) (node (lf 48930482233365) (lf 3355738132) (lf 140202699612375) (lf 3227927)) (node (lf 1318945) (lf 12953575607) (lf 131407277777063) (lf 94568469331996))) (node (node (lf 13221666949) (lf 100616656707747) (lf 15705260236) (lf 679987)) (node (lf 10134659219) (lf 4228259887) (lf 5973401673) (lf 1153060609606910140)) (node (lf 119309428007061) (lf 105015642742935) (lf 1153045214564909216) (lf 3244351)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 57731273269289) (lf 123156577386536))) (node (node (lf 110511187370117) (lf 468400752277372936) (lf 1712209) (lf 1728691)) (node (lf 10537312403) (lf 8781505959783715651750) (lf 1794139) (lf 9445881518900173848766)) (node (lf 14698111123) (lf 12684976283) (lf 1876069) (lf 3342667)) (node (lf 123708011454609) (lf 7121298999747529801888) (lf 7449960547) (lf 105565330604086))) (node (node (lf 95118293049477) (lf 1400875) (lf 1728659) (lf 17114783975)) (node (lf 10256777044239291965458) (lf 106114751766673) (lf 12839366271999406604316) (lf 3326211)) (node (lf 4228128799) (lf 106115557073053) (lf 9003056068993060733092) (lf 3309935)) (node (lf 2751766563) (lf 125907571875973) (lf 68726792233005) (lf 117661166649416)))) (node (node (node (node (lf 1409392645) (lf 138553766936676) (lf 1409392645) (lf 1409392645)) (lf 774711505958748292) (lf 3837319128084159954952) (lf 140203773452463)) (node (lf 10805715085) (lf 130304007577771) (lf 4353854988144777674774) (lf 2056427)) (node (lf 396334361072549896) (lf 294932) (lf 1144036915530088606) (lf 3277083)) (node (lf 53330676293663) (lf 106115691372719) (lf 9076870068535266394310) (lf 117658213859356))) (node (node (lf 22541666164741) (lf 127005875314855) (lf 5436448781) (lf 2007267)) (node (lf 12013756563) (lf 7449468967) (lf 6510288921) (lf 69827243663423)) (node (lf 7969822190145161576596) (lf 9076653869361651925142) (lf 6913040483) (lf 3178821)) (node (lf 106113677910169) (lf 4362584096) (lf 7047028777) (lf 138549740404776))) (node (node (lf 110512261177481) (lf 97318121824393) (lf 1513254010118275088) (lf 2007269)) (node (lf 10537312389) (lf 35737416622121) (lf 16846151899) (lf 141304358772929)) (node (lf 144131132739452940) (lf 855787295240175770) (lf 486445941139456036) (lf 3195229)) (node (lf 3422855203) (lf 9445602264933327044768) (lf 15906726059) (lf 125356540198966))) (node (node (lf 918828892453707908) (lf 11745468587) (lf 14564352197) (lf 16577781943)) (node (lf 100615985504407) (lf 864788446912512144) (lf 69825498701915) (lf 3227913)) (node (lf 6375858207) (lf 1135012671898615964) (lf 61029942616135) (lf 3219847)) (node (lf 24741763391493) (lf 1026932878649892996) (lf 139104127639725) (lf 1638472)))) (node (node (node (node (lf 4630814725) (lf 139653412798566) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 128107668906181) (lf 1007735)) (node (lf 11879587985) (lf 130304812884133) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 101715094462613) (lf 34638307581975) (lf 436900847076180048) (lf 3211559)) (node (lf 35736342732817) (lf 140200686117023) (lf 9076870068535266164902) (lf 1277980))) (node (node (lf 40133852274697) (lf 819750800968704162) (lf 7315496973) (lf 2023651)) (node (lf 1677893651) (lf 12819243183) (lf 14564384921) (lf 572024230804963390)) (node (lf 1270064574955216914) (lf 106115288719529) (lf 6913024035) (lf 3227975)) (node (lf 106113677893785) (lf 141300197744829) (lf 128108474212521) (lf 109962706092076))) (node (node (lf 1155085) (lf 128104447385737) (lf 123159329734856) (lf 974935)) (node (lf 47830433718291) (lf 35737416572945) (lf 1126021967331868826) (lf 141304157438144)) (node (lf 88521223397517) (lf 1126003272882405530) (lf 130307766132963) (lf 3293535)) (node (lf 11476967587) (lf 55530236715013) (lf 9224444023324234498218) (lf 109964048269376))) (node (node (lf 1302673) (lf 15772000427) (lf 118761350267028) (lf 8523849851)) (node (lf 819742003801809042) (lf 417811) (lf 69825364418591) (lf 3244303)) (node (lf 14966595743) (lf 69823350956087) (lf 4353927054535982596166) (lf 100065759117336)) (node (lf 55528088969221) (lf 179227241021511) (lf 139104127393965) (lf 125358687682646))))) (node (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 15436792007) (lf 1135037413527748780)) (node (lf 2214731785) (lf 1417261) (lf 1761367) (lf 17114833147)) (node (lf 18143619768341) (lf 1466531) (lf 140202833862871) (lf 3227925)) (node (lf 14966579351) (lf 11732417495893667069982) (lf 131407277777123) (lf 1245208))) (node (node (lf 11074117765) (lf 10847144907794660253730) (lf 1794253) (lf 1007667)) (node (lf 1543675923) (lf 8707709974640019669132) (lf 53332287348809) (lf 1153060609606975724)) (node (lf 101715094462601) (lf 531458844581478422) (lf 123710025179297) (lf 3244337)) (node (lf 53330676293657) (lf 17114325151) (lf 57731273498665) (lf 105564391079976))) (node (node (lf 84122371432581) (lf 216195324652584968) (lf 13758931085) (lf 2056371)) (node (lf 10182728842672787832836) (lf 12819226791) (lf 14564270233) (lf 9445881521099734106302)) (node (lf 14698127515) (lf 101717040758936) (lf 15504007331) (lf 3244363)) (node (lf 106113677861009) (lf 141300197728433) (lf 7449976939) (lf 1409068))) (node (node (lf 95117487743109) (lf 8560118005452542083208) (lf 1522266157846519826) (lf 7986798679)) (node (lf 47832447049751) (lf 106114751783081) (lf 53332555702301) (lf 3252619)) (node (lf 846764701413179532) (lf 12684992669) (lf 9003074085041039229124) (lf 3211631)) (node (lf 8338730055520019054755) (lf 112713432342661) (lf 68726792429645) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 3837319128084159971396) (lf 1648378493627318318)) (node (lf 5436088337) (lf 486415151055323172) (lf 4353854988144777773126) (lf 17114816747)) (node (lf 144128933447761928) (lf 409636) (lf 140202699612319) (lf 3277079)) (node (lf 35736342749213) (lf 12953575599) (lf 131407143526567) (lf 100066027552796))) (node (node (lf 13221798021) (lf 127004935774371) (lf 1679437) (lf 549504032302579762)) (node (lf 10403094675) (lf 7449485359) (lf 5973401625) (lf 1139548161054703804)) (node (lf 119309428072601) (lf 135801968320663) (lf 9445746397715736690848) (lf 3277119)) (node (lf 88521357631641) (lf 1581121) (lf 7047258185) (lf 125355600674856))) (node (node (lf 110512261111941) (lf 468400752277356552) (lf 53331750395977) (lf 9224480056518695862450)) (node (lf 86321931657349) (lf 1450033) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 981871590655615122) (lf 16845889691) (lf 59930162520101) (lf 3178833)) (node (lf 8265006124671624773776) (lf 9445602264933595545776) (lf 16040960235) (lf 109963377180726))) (node (node (lf 112710479093893) (lf 1342130966160048171) (lf 14698602707) (lf 17114783959)) (node (lf 87421443301523) (lf 106114751733905) (lf 12839492372788972978204) (lf 3350935)) (node (lf 6375612447) (lf 139101174472877) (lf 9003074083391570215076) (lf 3342703)) (node (lf 3020202019) (lf 15369609413) (lf 13429720636300764741676) (lf 123158724870216)))) (node (node (node (node (lf 2483134469) (lf 139653278580836) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 119310502125765) (lf 139654017663206)) (node (lf 10805715081) (lf 130303739125901) (lf 119311441649815) (lf 2056411)) (node (lf 396334361072533512) (lf 1499191) (lf 1843297) (lf 3178785)) (node (lf 18143888220177) (lf 106115691372703) (lf 9076870068535266394278) (lf 123155772080156))) (node (node (lf 40133852209157) (lf 100617059360931) (lf 6241755205) (lf 2007251)) (node (lf 14161240211) (lf 7449600047) (lf 5973286937) (lf 69826438225983)) (node (lf 7969822186296669536392) (lf 9076626847213796245654) (lf 7181475939) (lf 3227973)) (node (lf 123705863954585) (lf 35738289045536) (lf 128108608659657) (lf 139649252048936))) (node (node (lf 110512261243017) (lf 101716168335497) (lf 1513262256791060496) (lf 2023543)) (node (lf 702645114753925252) (lf 35737416605737) (lf 14967070875) (lf 141304224555201)) (node (lf 414348759850500116) (lf 1126004373065187498) (lf 468429893160960036) (lf 3277149)) (node (lf 6644080675) (lf 9445602263833815416992) (lf 16846282987) (lf 1490998))) (node (node (lf 253969) (lf 129204361732267) (lf 14564352149) (lf 16577650871)) (node (lf 118209782161559) (lf 1466419) (lf 69825498701911) (lf 3178765)) (node (lf 10805829787) (lf 1564735) (lf 61029808365639) (lf 85772107743256)) (node (lf 55528357437477) (lf 1630279) (lf 139104127590605) (lf 138551887888456)))) (node (node (node (node (lf 10000343173) (lf 2064508) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 7969930299079227113608) (lf 974947)) (node (lf 14027071633) (lf 130303739076749) (lf 9076770979996205891734) (lf 8389607532)) (node (lf 119307280507029) (lf 279253416822489110) (lf 436900847076180000) (lf 3227943)) (node (lf 53328528777233) (lf 12819292335) (lf 9076870067985174806694) (lf 138548935098396))) (node (node (lf 40134926016521) (lf 1035923583082487970) (lf 3984911095072614285324) (lf 2023635)) (node (lf 1946329107) (lf 16040468655) (lf 123709622509721) (lf 572024230268092478)) (node (lf 87421711769747) (lf 106115288719513) (lf 15504023779) (lf 3260743)) (node (lf 123705863938201) (lf 141300197744825) (lf 128108541542600) (lf 117659287601196))) (node (node (lf 42334217805837) (lf 128104984289417) (lf 114912656949392) (lf 974903)) (node (lf 30238650343447) (lf 11215841098488869093392) (lf 68725987057755) (lf 3162371)) (node (lf 6936696433977169445004) (lf 1126004372394033306) (lf 130307497681093) (lf 3318163)) (node (lf 15235063971) (lf 1459208065542299652) (lf 1941613) (lf 117660629778496))) (node (node (lf 1433745) (lf 11745452195) (lf 134154915823764) (lf 8389615723)) (node (lf 963857191877664914) (lf 3691405331) (lf 12913153249393756520478) (lf 3260687)) (node (lf 10671579287) (lf 69823350956079) (lf 4353927054535982596134) (lf 109961363914776)) (node (lf 3020201989) (lf 179227241136199) (lf 1135037413930598604) (lf 126458199326806))))) (node (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 1646665) (lf 1957999)) (node (lf 3288473609) (lf 26941055082509) (lf 52232641470487) (lf 16980599019)) (node (lf 13745439023113) (lf 1466515) (lf 123710025162911) (lf 3326229)) (node (lf 14966841503) (lf 11732696719620923834398) (lf 135805726957799) (lf 138548666662936))) (node (node (lf 13221601413) (lf 10847144912193109418018) (lf 1925325) (lf 811091)) (node (lf 5570207763) (lf 8707709976289488437388) (lf 6510288983) (lf 9445872513900345131196)) (node (lf 119307280507017) (lf 105015777091735) (lf 1153045214564909264) (lf 3309873)) (node (lf 53330676293649) (lf 140200551833775) (lf 7047274569) (lf 109962437656616))) (node (node (lf 92918464454789) (lf 468400752277372964) (lf 15906480269) (lf 1859795)) (node (lf 86321931657363) (lf 16040452263) (lf 123709622395033) (lf 9445881521099733975230)) (node (lf 10671579283) (lf 105565532782744) (lf 15772442787) (lf 3260747)) (node (lf 123705863905425) (lf 141300197695649) (lf 7315742819) (lf 138550008840236))) (node (node (lf 95118293082253) (lf 8560118009301034123400) (lf 1761491) (lf 7986798647)) (node (lf 10256632915856673923090) (lf 106114751766697) (lf 68725987057693) (lf 3260675)) (node (lf 1302559) (lf 16980091053) (lf 9003074085041039229092) (lf 3244399)) (node (lf 1351717) (lf 15369576645) (lf 68726792429613) (lf 138551351017536)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 3837319124235667931144) (lf 1648386740300103726)) (node (lf 5436219409) (lf 486415151055273996) (lf 4353854988144777773078) (lf 17114816731)) (node (lf 396334361072549908) (lf 409620) (lf 1008928926708973726) (lf 3326231)) (node (lf 53328528793629) (lf 12953575583) (lf 127008828350631) (lf 105563585773596))) (node (node (lf 7231862348606289805445) (lf 100617059377319) (lf 6241787981) (lf 2023669)) (node (lf 10403111059) (lf 4228243499) (lf 6510288969) (lf 1153060609204256956)) (node (lf 6789122479188201341064) (lf 7010591510958326464662) (lf 1153045214162190496) (lf 3309887)) (node (lf 106113677910173) (lf 35738356162593) (lf 7047258153) (lf 126455112319016))) (node (node (lf 92919001391241) (lf 92919941079177) (lf 53331750395921) (lf 16980549861)) (node (lf 10537345173) (lf 26941189365801) (lf 6241869907) (lf 141304359002337)) (node (lf 1286173) (lf 12013887643) (lf 59930430971941) (lf 3342673)) (node (lf 1335331) (lf 9445602264933595545760) (lf 15906726115) (lf 117659958689846))) (node (node (lf 112711552966797) (lf 1342130966160039970) (lf 14430134419) (lf 17114783927)) (node (lf 100615582834835) (lf 797232803100295312) (lf 1826911) (lf 3178761)) (node (lf 4228112407) (lf 139101174472861) (lf 9003074085041038983332) (lf 3252619)) (node (lf 6778298403) (lf 13758931077) (lf 139104127639781) (lf 125357748158536)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 128107668906183) (lf 131407344877742)) (node (lf 11879456905) (lf 130304007577765) (lf 9076798002144061571270) (lf 2072701)) (node (lf 88520954929301) (lf 34638307680279) (lf 53332690051105) (lf 3244321)) (node (lf 35736342732825) (lf 140200686117047) (lf 8781695141208057757862) (lf 125354795368476))) (node (node (lf 40134925950981) (lf 127005875298467) (lf 7315497029) (lf 2007219)) (node (lf 7748434236364146507923) (lf 11879702699) (lf 15101272279) (lf 572024230805094494)) (node (lf 7969822190145161576584) (lf 9076653869361651826838) (lf 6778806307) (lf 3342661)) (node (lf 123708011454623) (lf 4362469408) (lf 128108608659625) (lf 100067101294636))) (node (node (lf 900803498022609028) (lf 128104447402121) (lf 123709085556937) (lf 1040503)) (node (lf 1237015) (lf 26941055115281) (lf 14698569883) (lf 141304291885280)) (node (lf 414348759850500108) (lf 1126004373065187482) (lf 486444291670442020) (lf 3244383)) (node (lf 3615787041520735256611) (lf 1613893) (lf 16040943787) (lf 138550679928886))) (node (node (lf 385041) (lf 11611234467) (lf 14564237461) (lf 1144050110474928310)) (node (lf 118209782145171) (lf 450611) (lf 53332690001951) (lf 3162383)) (node (lf 10805829783) (lf 35738356211759) (lf 61029808365607) (lf 92369177608216)) (node (lf 2751766533) (lf 56630687899719) (lf 139104127590573) (lf 139651399532616)))) (node (node (node (node (lf 11074084997) (lf 2080894) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 8560262138234951729288) (lf 974899)) (node (lf 14027202705) (lf 6936768500368374268044) (lf 9076798002144061472918) (lf 8389607516)) (node (lf 88520954929289) (lf 531458844581576742) (lf 436900846807679008) (lf 3309863)) (node (lf 53330676293661) (lf 12819292319) (lf 1908841) (lf 139648446742556))) (node (node (lf 40134926082057) (lf 1384489) (lf 14027432133) (lf 2023603)) (node (lf 1946361877) (lf 11745452199) (lf 119311441666201) (lf 572022031244836926)) (node (lf 10671595675) (lf 101717107875993) (lf 15772459235) (lf 3342663)) (node (lf 106113677893777) (lf 141300197744817) (lf 128108541313192) (lf 123156845821996))) (node (node (lf 9887797112474236461060) (lf 6789194545579406164104) (lf 1728595) (lf 8523800679)) (node (lf 47830836387863) (lf 11215908654132681342992) (lf 53332555816989) (lf 3187075)) (node (lf 846764701413228692) (lf 12953559213) (lf 134706081112293) (lf 3342687)) (node (lf 11476983971) (lf 1459221259950268420) (lf 68726792478821) (lf 123158187999296))) (node (node (lf 1433759) (lf 15772016811) (lf 1098997070428668052) (lf 8389615707)) (node (lf 963870386419859607) (lf 1499315) (lf 12913288357382577635358) (lf 3293455)) (node (lf 12819095707) (lf 69823350956063) (lf 4353900032388126785574) (lf 117657945423896)) (node (lf 6778363941) (lf 127008023060679) (lf 1135037413930598572) (lf 1753174))))))
set_option maxRecDepth 524288 in
private def p2449752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126431e849e93af0a9c2e9829e93ab035c09949d3806204c24e8c387125f24bc03c46fd8ed21bf21acc34507950d4e1ac864506a5257632b895c939f07e43e049cd85ee212a4e5c65b0cba1f3a4e4c1e713610576033815c938f0d7c1c883d0938b0d041ea49c385ee21224e0c333066203cc466494f8cae253a4dfc0d7091d26f61ca8393010126ee0ff81f10f5923ee189830f03e223ea42dc85b0b66169c3d7485b90b61e9a4dcc1f112f5225e1768896936f19bc36486c70c8a175419882330c2d0ea61d383a9010126d607a81368a5b14b428480808d97013c05046c98d9618e4364456f85fe0d841ab45698ade18cc2b449b38bce20424d8c8f9061926be47c8850935b187c18749ab8cf61a7a4d4c8f9061d269e277849a934b175c14149a3840a09dc14f49a184ee0792278c46109e212324cfc67b0d752676033899c8d5f18c431b88f70d5e26760dc816493371dc436e80028e6b1dbc39a499984660154133499781ae1242379c76f0de5265633585450c99229619d88a49327127424f846d0a212646328898f890211ec23384c8931b139c34f474b8e96108a4c5c215067126262ee86ac930f0bdc191498588a2104244ec33506660b1444e49838d2624d24c0c64b08fd120e05f811488f711ec31a848292ff035c087497d8a7214ec41e497b85ee0c324bcc0dd01b21b924bbc1f9107d25d60708669064125ce1fb857e92e30bac171808092a712c44a946f98df201e2185c1f9061525be16a83b692db07e405f831092d3190c318896892d7190c3188479025612024b4c52f087e11e24b3c06f0549259622980790e9a1dc437b40f181e202da4b1c233066125860cf83b692bf03dc19a495d8cba1f623a2c7450845256e0cb83b292b303d424e495781ea0cca4aac3750661254e0cc8951807e04524a7c6591035253607a833f0665252e2db8566823f047c12f494984560cc23aac3ed0ad91d1e3aa86e988461ba43a3494780de0a9a4a2c21d0afd250e01f84b50221246e29e85b7123521760da885c928303d419a493f8a7a19c41ff85b50b31212e333884a927b16dc130493b8aa6188434e49398b4a08741234937843a16ac124493585fe0e2c1ab4933838a0bb41a083d2926301e41c4892f8dfa1da4396492d81360202381c003018a1b743b8870292570fb423c492988d21202493c53d07ce16d42b549258ca6083c1f8856a924703cc040492183160eca48fc2f70641247617b884e9237081c2b3491986f61aea48bc37b0765245633d869a922702e4420491181a211fa487c04b07d2107a3a0c09b057a020236fc6df0e82108a486c5330aa5242e3b986e0921310142dc8400920f0d5c26a86cc920b19ec34e49038b9a186416482c306a9172e2e285cb0aa124060c084d50a211afe207808908191af635f861b0d7923fe30f86250d751abe31b863100ce23da355c6ab0c621aba47ec6090d6d23ee17b87a291f3189434f48f791da020447ac13f073e0d5a476c27311d923ce1f3856491e3190435648758da221d243ec14110f923be3a1842291db0e741aa48eb8cde0cca422c3a3108923a634586910dad239e282866d0d8d2396102825e91c709dc1ad48e1819e237e32888dd88ce11f2453c38d114d236e27a86ba919705d40bcc35706b605e446548d985c202022e4c3a106650a3e117839d065d09be145828f0b9209ba46bc64708f923561b786a891a70e641cd808091a3099c0ec8268919f0e2c19948cd845e0202465c2c1010123261038264918f14f42b248c58bee159a461c6590cb61ebc1ff87a89183110c35248bf8466099245ec6850d491cf63b4873c91771a441ae48b987fe19c424e48b78cf6179c34e45918b221b3245ac63906ad22ce32983e70ad522c61158301066922be115825e915b0e5c33786c491571974454c2f7063d229e1c78080914b08bc44dc89b0726228e31f8336914308ac180832e913f0aec44ec1790101226e1c9832e91330b941178266912f0b94040489587220d5a449c3910d8d2246234847c911f1944354488d8ca6191c2a0887f08fd222e336849a8e231dcc38848898f8a0b9c3f248878c9e17dc3534885898a032409a47218ee61c82441c5330b421552440c65307ce1594323847890ff0324005487d88d602da43dc181029921e603c84230df21dcc3a1487786620cd40c180fc88e7191c239856a90eb1a14353487388ce1272438c19f0a3921be235864c90db14f42db859490d705f405780fa90d3065c1db486788ce126a432c21d0af9218e25687ea90c3119c24b485f819211ac23e485d838e020242dc5a90fe1216622f862c90af199c2be862906451c0639f86ed80f21bb4380485589ce1472429c1e7061921460f8830c909f07fc186484d836e072c040484b843a0c7a419c667106521260fc830c908f06941d94845874a0202421c19f076511c6238864c8dcb000c03c86e10ee61be2371c0030dca1b8a420c2f7061d20fe17b8310907b000c21186e30ede1d1241dc0b9061d20e62ee869c8dd7000c37686ea906f07040d88080906b076c0054833843a15f4314831e9063039427b8379105f123c3158320905b137c278851c905720ac25384af0fd520ae3fc84ab0fd920a625188290ff212ac23c83e70fd920a625184a7095e1fac413c3e708f120963e784a70fa1208e40885a1102d) (ReplayFast.packedGroup 6 0x1d1258ac31f04820c32589c18b07952c461d883b7157a0ddc587c1a710f12c3616d8b0b834e0eda584c0bf06252c1e189830d160b030450b4b0381fa0ce2580c6f90dce1b8450b80bb061d27de4fb830c95ff177c3a24afd83f2156257dc1f9048d2be60f3831295ef0f9c493847b15eb079c579c0b9062528161898a05061d2bc600e802904c92bbe0cc885495db113443c4aeb814a039a574c09100b12b9e38580e695cb02e423e4ae389ea13dc4984ae187ae154256fc3010ce608dc19c40fb893a125c0c280ab01f5279e24c849d1326192c0c389e695bb0fdc2c0405f8dee1bd402f4ad78d022b5a56dc3db142d2b66233847895af1a0c43c4ad581a211fc010813495a71a0c35b4ad187d22442254c0e1095225d4567c62b091d2b3605f895294a307e45284acb87ee15ea564c6890d512b1e0df82ed07a925161fb8944958b14f42cc4ac381ae13bc50d4ac18c9611f255fc35d06aa0d840a64abd86f22aee0c983b280070c8c18f800302de1c3407442c7858a0b1c3624ab98dc21ce41fc4ab3857e2aca55bc201062127ae18289ea956b0c1c0a083569563198c5584ab383be0a0a558c2f706f60c82467c2ff119d2abe0e8857c955b05dc07d4aab819e11f2554c02b07e52a9e19e89bd06620ccc11c8922954b19d407a887295470a040f24aa186020c0c00540db81be036c37249458b562514314884a928b199c4a24a9f8ca60f9c2b58a9d8c66191c23f4a9b843a092a54cc66109ea1ada54bc0f708de22e254ac6350ac905c60b481710a392a4e15982ad048d2a46313857e86370c6c1254a8f85a60df41d84a8d8e421be2545c2b510f12a260f586e0950f1c9c16f47638bda108c3b14a8581160452275c74709d523ae1cb88ea950700fc2084a81820e0922236c46d0c9907a60f48217048d29fe0d086e694fb15042b64a7b806607ec1264a7980d600ba53bc199021d29d605f830e94e72044538c5f5085529be0d283b694db0e0c1c086f893e707e44f94a6b82de043a534c1f90625262e1ba898a94cf091c008824a94cb00fc1244a63903e1b3c4044a618bee204252fc6d5101129763f28a5b8da2207a485c5f70c9e1ab2075c90b01d505b60b5816d0d7523c6478856c94b31a1c2f786ac94af085406b8338939f07c44e74a5583e20c4a529c37d06fe1b9a528c5330b4a154a527c4530dbe1d32526c5cd0c2d292e162823c94930f5c2aa4a4788a2113452048db8cc2236a522c6e70e760fea521c667043a1694299857e948313cc27c8878947f00e40d18114947b00cc1244a3b8bf617cc2154a3980f21dac3064a378c8e125a51ac2d507611c0610b81e904910ff638083fc85df01ec1774a338cd618442c94a31900a16bc3d54a2f8c62190c23e4255842a0c8c06b813104aa04ca3afc67b133e0ecc1d8869f02da133427e808b0dda1d7a46bc63311ad28b617f8277040a08ac0f2863b066a0cc4079839d0102013c174825e945703240778147025e0a3c027808094530e2c1af833d144e0f2c171897101e62892513c2e706820f2a2fec3f1005a17f41534a2585fe0cbc19986390ce60d5413b823c944709dc4f4842a93bf0c1c4ef842a944311ac183847b08f202b43188356943f1a5426d4863943e218c3be4a1f895612d43bf4781943a1e0425a87ec943b12cc257877c9437126424d867108052866329853f0c9922ee17f83a111751c661838718904f194c41340f1819203c22b7c1450d2a15ba50bc2f905f61b8a50ac695029224d2509ca11054611142404a1188861202507c6950ea60d5a506c2ff0742282e34883549413011c05048958d22225247bc35f05c60bac3b948b58c7e22d2232c4f309ea1d2c37484650dd614dc31648ef8ca615b20a3c30708d603b40a380b68ee7229c040813f06a51dc6350869d09c213a433e87448edf0c141ad47698c62190c23f475d827204bc25d81008eb718dc32584808b371e240fc87968b2f165c31d859a8ea7052c0054719860a002a101c99b0dc61c643a285e504051d461b288f68e631a24504470f8e621c3a383c7310e0d108e3ae842280f31d7403c47498eba1d6a001c76900051c763b7871c8e171dbc38547058ede1c1239dc76f0e751bfe3b988ee8dc31dcc37046fb8ee61d4a37bc7710ded11963a8846488471d2421140798dfe01e237bc6f700f11b9e37d807880071b9c00146af86ca1aba4e0c33f138123de17f88f6906319a441849078d2a241a2b7c38b0add282623484da921f1314487490d8b422432476c2ff11d90a3e17f828e91330cec44c49278ca6249a494c6511251269616189a4938f1b4c4e34a078a6615f237ec6fd00f1242e001890b0e11281617d82f903ee1b8a497c92f0709280e0708322940318ec317856c8dc31b8400149ff808e097a4fec21d049127ee2d7881084f309e4150489f8136227a090c33102420ce24fcc54103c927de314855293eb03dc19946dd8006080c36e87710e3116462c8833893e7154c4f8c629062127be174808093db177415249eb84ee0d524f4c69306a91d9613c81e48e87108c30687430ee61d924f3c67501f20cca4f2c00d0dc5278e02a813893c30bfc4efc69304f60d523c1c77703f21e0a4eec1f91021276e34985cd0ba61b1431f835493ab2754190449f893e01e24ecc0d712851c5603c81a9093f1bdc3b887148933)) (q (ReplayFast.packedGroup 6 0xcc40ec89ed0d3930461b282bb13d618c4320800711c6288c3aa8277180e02e45344c0b85460a7c2ee81e70aa523a64f5863904ee0c144098c0b10310d6613b836506a604fc4b888e906b1302e0fc823f068e20fc3eb833114a207644f64c0780de190c318836502ca28442408a1303160a941eb82cd11ee079c6038883102d301e1db87e091d309dc1b28353027e001c4718a2300de27ac31c86430c620c144b883d105460a7c474844303b211e419c84b713050aee3b78365053a0aea3b7c651180d0aee605876f02fe304415d89a298230a741b2800711c609dc6008c1113bb27743d84c11853a0d9400388e304ee30041ba8c110bba0a8c16688f707621f92608c811121a205a607c69b0c4219ec2a9881498170d9413b829d113e0a8c14f85dd03ce302c1d08c0d92f61f52605c81d120a207a604c68b111d300610483ab05491d5610485f90ea92db633d88da8edf0d940b043ab8be2300214ec277000e238c1b2830500de019c21588a7108a151c3b7869302fe1d441d58b6d05920a742ed4c07800e238c1b28c058d16300e51d86ac980317e42154b258fa6203c59287e08b6320442d887f297ff186c34e4985807a2612038c15f02c6024c0384bfd876e0ecc189830d05b6294c5fdc0c3142d238e1b281450d2a1c644714bf98dc21c6c1134a0b8722282a5fbc38d06a52fd634586a897e717744824bf183fe0c4a5b0c63116c12fbe03582a697db1aec15a86b697d700e40894be980f21daa13fc38d04fe0d523b7c6930edd2f9e139829e97cb1a540a2835693d3174c4f44063837e018c0b24be383f2080a5f0c4e30d412f7e33d8b69120a1a7c2f284dd10f12c16189830d160a2e7a5eec1f703d61b8a24fc505097a14aa0d5c49f0355212e47f884a93430c142a2820513412f6e17b8667043a0c8a5ecc36506ad2f5e0a2816297ab1a4c2e9835c9757051450f4a958c8e2a525ccc341009e04ba2fec3ef0bf92dfe3198baa9547119c5bf46058a8e2a8a2ffc5ff084e18122fec0270bf919863308b98905f19a441744a98cd212a2515c33f14552eae3238baa8ee70cec3b94a2d867e28b2511c30514452e4e3298b9291e3193c47842798be209e2507c695141d27fe17489fe96ff19445bf4b958cde2e524acc67512b12a8e1828aa281e311bc0784bd394761f12465c07b1195257e33a895e974b19d45d24a598c9e2962538c5ef14e12f4653087c49467150c51941478192051a5b7c69316dd09e61048278979f0d940b2815f00d605040054bcd83be08f25e5c27306a92f2604a8058978f09ec1ad4bc5801e1c0a5e1c3e708fd2a26187830d01862a221edc3db040215525e0c63d0c5e2aaa5dfc01701892e1e21f845c957f0d740be8abe830f061c2688510941f052c1838009000a10a45078b8706b52ef61c68282977718ec3178566977308cc3398ac4976f0e2c5dac2ff066127fe10589fe976719d44c14bb181a62642562c5b715892ebe17f822f175b0e741984bab88f211f401580ab00152ea61e683cf05ca2ce25d3c545045a16525d2c46f01ee12825d1c451034e14825d0c4510a3d25ce1b2814102c5168e2d1853312e52e7e5b48b18973b11442094b9b87b20f6c41e4b9989ea236c311848c83070cd40c18330972f19ec35b4b9387e22e4a178c261012e0bc25cac22f074e0cc200fc261003e099a4a4c30112912e4e49280d31717191c2404a91952212425c1c1ed0dc5260e0578b828ee70bfc1c5836106660cc4117822b17160b9c17680810ee605f44c182829723197c1be860b0d712e3e1078268971b1d342294b8b86c22ce41e54b8987fe107a5c3c2c105052e1627c86ba896306942584b8382fa03f220bc595082e16725c0c0cf098a11ea01ac0c1006a04525bfc4b708f92df6281868f0d8d2dee180823706692de602c813696ef09f40f24b758266007409b49ef800e08f204bc261012e099215dc2bb13dd2dce33d898c92bf0c0c4af48a3841e081c005432f91460cba5b8c3f70cc213d42bd86210d6d246632b8918925b05d449644b1807e12c408a4b6f8d2a10aa5b6c2c1058a079243ac5f710e911b6347866d08d92dae0fc82fb01760c425b4c67d0bbe1a725b3c5e703fe27da5b2ca1706192d8e26f84f30a392d863218480866f0d0417682e5137a0204079833696bf03bc4424b5d81ea19d425d887296b707bc10080bd04052d6627380bf13512c6e2708b1a95ff0c4c18680bd0186189417c88f90dc61a7427084e915fd2d5e0ff85e716ab0c34553c6250d3927c63398aa6933711e423e83d7017227c42aa473393361ccc1ee49b189ce26c2524ca4908f522fe19f88be96a70cfc079813696a304e40bb8134969f10dc1ee4b4d8556148428e808f02e61b9a5a5c71d0dcd2d2632886a4855b0ab4154857c968f18a44244b3d83de080450b8b3c968b02f41874b43861a18a42aa4b3f83f22cfa5a0c1ef0dc52cfe0ff82dc967b0c3c05e86e0967306fc59c4b3b8c46123a59cc1af010127160dd89c4954b0ffc55248f38ca623ca59bc089010a147a59aca9109192cce17b8a7496630b74597c67d0bc61a72596c2f712e92cae1fb84929653086410b86e4964f2b94187431b8636044a592c21d16470dec33188a8962b0bdc58a83b09643033c23d4b1f8c7a11fa58ec4dd163719fc34f4b198d3e1a7421c8b1789ba) (q (ReplayFast.packedGroup 6 0x27ec1854953817e254c3f9430b94ea02fc18589530fdd29d6634879693f70c9432888d50cb227ec4078a750f3127ee192865111aa312423384b9117227ec06b83250ca22354624846709661b44638819918b6266c3cb4c498cb61e4c3fd8a75817e0c2a45ecc6b064a187c62488bd14ea1e7245ec3250da2194c30f88bd0bee0c3c42880bf0f15321e5c487fe9893194c32e865b0cb2195446a87d71032200429e84671892193246ac6d111a93216554800a990715043264c8187da17e42b445c987d2002a1fec2ff0b910c961fe832498ff194c62e43fd8cb6187c3ff8467096e3174186865313b90c9630d861f064a0ff43d987ab18fe1eb4582c30f018202ec5828b41173d31fe32d87a908ce19743d186590f5e31ac32a8c7d8ca614f43e643fd87fa315a63dc849100931e630f8849102531de1f4847a87fb197432d8659064a31ac32a865307fa31d640387d118ea1fe21fec6530cba196c32c8c6b0caa0ff43f187dd0f9631d629e8bb188ce1f363488c3a87fb12cc329865b0cb206945d887cd0fe21ff423383fc8f9b06945d8865b0a7a1ffc23381a50966194c32e865507fa1fd45ac87cd0c9a11b434689ad017231ce2408c4b87da10aa1fec65b0cb2187c2d9803f076e0c3c16d82d3017212041d9811307ae05bc1fe840e8f9b194c3e6879118930c04181800b07e2034c2404bb18cb619645d88b890ff92ec62a585b50a7a23cc4c483b705aa31024c4c61b0b6a14f441c88f2864b1ec419287818cb2205a241c37112150c964048c6b064a120c3c087e491870dc44c44781820618744fd8781096202e440889dd189615523c0c10313f618743f781f90616155405c8c4a8907040c3c0865d0cb6194434286550a7a230c3ef87ed0fa21fe401f84670c9a0c04181800b07e2120c5d88794918714f432e865b0ca21a1432a88c30fba1f2c2338c3b85fe1932461c53d0cb6194434286550ffe119c32681030cba1fcc3ea84b106020c0c05c800b07e2264224ec5b30fe50c9632a83250f4a1eac32d88c3096606943d484670972127406b8c70864b194461d8467097219646398b89064a3122639cc3b0972119c32888b901ae2e2463b8c7318ea201263bc6510fc231d60fc8c4898e712cc0d28c71821e31be05c88de9877187c32c865b0ffa1f743fc81a5187631b642487fa9877152c2da853d11e625bc61d4c6b8cae207a634c61f1091319e1ba83b298cb14f4106856a98c70aac5804c61842a0dd41974c5f93060d5a62dc1f91376166c62d881298bb187c5934c5b8d0a0dc435449bb9376273c3d04c598a42133427f4c578c3e31564ee830c98a72d341d94b8988ce3112437caa110dd0f9602683e51711314606983ef08f5313e2ab83d708f524f6451893c989b2da40f78202803b082c1318021003a11ea625c3d713212aa623c802b08f9230623c847d11822aa2269c4d30c99312630f847d01720c42623c3c707820cca622c4b9104d0c2e30f830a8907065c2414c4388fa00ac5504c4197a2207261fc6d90d5530f61f3847a98771fec2fb87bc98731474217851e986f035c61ac2ff066930ce1b386ac929b19d417f894c98631cec1fc4c2f86c61aa2616c1bb144d30ae19d8bb6985302ec06086ea984f0fdc2464c2583a21b92611c0270901308607186e0983f0dd44f54bb386622ecc1974bfb867a06ec1e54b4b97f60c4a113cb4b044d307636c8c08983711ac00541d78a6e075a11dc1df0475306606b8492982f07e41264c1581de0cd2609c6210af9255e33a895698230dec4214c0f8ca21ab2605c08f10f1010e02186f30dcd301e5298b0b85b22c2a600c037142e1b9a5f7c03704992ea600c8a16946f28dc2ce4b2585aa29ba57dc20b17dd1226244857e95eb0f6c3814ac789762182549c33d0cea03d44674a2383f209224f6c67510c1268e052832293430b6443c492d83fe2432146c2d503e20a32474c2fd01b20c8a471c91302c923661b48c088fb30d8456388a717511dbe0c185c1975e020215cc9fb0f61048649682b902410c960fc880e863b0c9430f831c883719cc11b8adf02360cc215dc6290c3a0c7a14ec365000e238c13b829d18021dbc15d83590f6223a420d88130b5e2d1c605441b86ca001c4718277053a300415d83590f620c14474841b0a8a17040f281e7054617744fd83750ae220443ec86b10cf6195c607899f0d722a4c6058afd099a14d421a87428fb30dd440f87d9141a1f9446c87d48fb3282c1c588a70fb206fc41f80b902c923a618282770576170420d829d06ca227c0b2854515ea07922e0c41b06ea0aec1ac829d0f620d9400388e304ee300410a81d9046e0a7c16688f70b821f843e988d98cba2c522e0c5af15f5106e15d8359053a1ec43b78365000e238c13b8c0113d6288c31886430cf2106c0ec8237054a177450880b90d3a204c4bb87d688370c141b2800711c609dc14e8c01057615140f281e7144627ac321863106b2106c5798a1288370d941a9813f08362bcc0b2441b8c72190c318874102b2165451784810836170214ec00711c60d94037829d14450d6611689a0857709dc00388e306ca0aec511835300de04fc1ac87b11346190617488d886b30c141b282bb13d618c4320800711c6288c3aa876f00de09dc1a98c070172033c11f815906b223a41a386910cf218e46088815164a) (ReplayFast.packedGroup 6 0xe7419c46cf82ca1afe09681b911390ba617487808c3707bc37042e98cba0ba43ea45918ca223022c4c141016d127e20786bf008111b607a84bb15aa002a22bc64908da2a82174cc6b07420ba445e80f508ae27fc3d842e985d21e12034c06902c9115e45e849f0b2222f424f865d05d2162429e84571179164625d823f05d21e0a2c4c4bb0ef5127e30d8a490cba187c24f85890b2221222c4ca49093e28642c446558d1a1a3c21545918caa31ac2c4850501ea222c24c864b0c860e842c845898cb6200432d861f18da196c4e58c6b0caa14f44c48401100a079c0f887bd0b121a3434786ce8b13194c29e85890d9e11a448888c28d9f312c21585f911dd1626329853d0b1217c411b88ef07e221bc005449f8c36292463586550d0a1b3c45e85050d86184c367885d093d186e53c8a490cba187c40a88490c3e31ec11f8c6b0c36187c4648a75131a31e2464c61f019e0c3446489ce902b20544fd484990921f4a40ac61f10292bc6328847c95cb0ffc5ae49fb94f227ea551c0cd008a2a5e0dc813094f3286445e49118ca62442524c23f05d229243c1c78310092926174865b0efe28662338c7e88af115c635489b867a25b411c889a803f0cfc119801f15420cd24ffc33f04660cba488c3f1122126b6329847c931f1a4455a498b87e20844477496d838a06cc0404969819a29e2462c64f041a23124aec4bb11c124265a086e691cb1a3c62548c98d220d9418543a98752270241bc22b1191204e50c8c4a8c6b011409c405180a2125230ec051010112560dc8138803f012419f8233065e0cd400f8af1113e04ba236c5b712490f960248b75026a227c014825e874f0ec44c58244861726743a842e98f020ba432e87d485d3187432986350c6231ac1d3830b046611b430f8655117a141425b83e51116218407b80f9106e24fc40982e908da0c2c30f830f017e1e5c5ff849513661f02409c46d0616187c409830f017e1e74186849503fe1f1a41bc655061631ac11983a70c3a18cc32988bd08da18c430f85950b3e207440882e996ce0c3c3e280bf05d21e6a3b4c59d1212165230ec8bd08da187c1878467096e2b921d3c3a70742196c23686cf0d0a239c3ff45898c22150c2ce43a78cae196c401846d18922a8a174c505096e218423383e50466286c07b80f9092a1b341d383a9064e20dc17489ff0a52002c04c88e4892b184c2c48081106e0ba4294801d0132002c102826288db11b43c044758bde15b2236c65d117a11b423a87d50616187c32a8233072e0cec197833101f2225c187830d0172079c12f875b00422a8200fc233003e2a82236c475061608fc30e861b0c3e195432c865b0cba11b424a87df0fc61f743e5846707ca1f6c63e87e10b5a2d9c1ed830f061a1a7434f8b69017607bc26e8202892b196424a88168d831a3450c44958cba1f54236830b047e186c30f84950ca60c3c06080bb061a1a7434f880913661b0224ac475117a11b4404830b047e186c30f81a5092a0c3c1db80c101760c3434e869f05121b0626e8c4d10211256185823308ce19542db853d158a253c2ca86450d1a1a3c36089ad18960ce405c84950ed10f96119846709722a5c1ff85b9092e1664519850b0a8a002c1f2842a882b11f420a8480929f16dc29e892511872a84326446d8cb222f42368816902b31bc187446d8cba1f5430f846d102a0c3c05c80bf061a207432884750d0a24fc081861d131e0f5c408879b03fe154446187c4927f20442d687f2902b0c2c11984670caa12e41ff85b9117216642a28b7e88db0c2c1198475020619542db853d127e194c4928595154218444d6846d12d917561d082ff067111d64a7895d061611d432a8233185511d632b880d0baa195c23a88150c36187c58245d58cae208434586510cae203423a88150baa22b636c86a88bab195c30f830f061a02fc0ff879f06e21f2223ac657129e14f432a830b12ba08cc2db87e9034a249455084750a4f319c19c44758cae196c40184670caa253c29e865312ba0c2c11985b7124a2a8432685950baa03dc451856b08b31a54625430b86161ec222bc6550ca62ec2192c6850da21944617430b864a0c2c22c86d308ae0e5c1cc89cb0a0a213425b852a88af0c9418584590da619545be88bd0a0a239c364868d0856190c28286d3096e25a422b86131099116622c830b0cae205432b865b100612dc2d781f90c3e0c4430e80b9149111666218691064a0c2c6218459072e315c4e544598cb61964369865511ce1b1c36287fd115a142430983ed0ca6116429289ad017202fc24084750f251166426845888af125c29384570805315e369839111cd11d623a808100d20d840b244598a5e11640404c438616310c32b865b100612dc318864318b9312605c89ac98870c2c32b865b1006253c29e895d0caa194c6214969896e25a2456c6d30cb6196432a89cb0ffa0e5c4568b7d0c2210aa621c467096e19346218ad8861731ac348830a94eb166c18649fb8cb6187c636430b8616315a45ec65b0ffd0c2e1858c6b0cba196c32c86550ca622f463a8b590f3522f61858659117a205a4b6c0b91896263a45ec6530cba196c08186550a7a26243ff84670c9a1f54181830100160fc4069898e861731ac45e830b18f1201630f830c86170c9430f865111aa0c2c3ca896d10090c2e192865111aa)))) (q (q (ReplayFast.packedGroup 6 0x7e416d8abb966e093240acabb0fe21f0c16a81f117de205255dc783151e2aec4d584dd09c62bb43de87bb161f13d45a54abb90021f1c27a826b15752bb65978b0f12dd0a3602d84a3062a040c14687e90f4a1f7c3f185a915da1e3c25d87dd09ea13143ed83f716e21c5c249848d0c16188c23188db02de1bf438680e695db0a343ef87e90f4a128c02d87e30b5212ec3ee84f5098a033c32887db07ee2dc424984f1091a2614304860b08be188c24088db07ae05bc576840c9517193c456428d80b60a3408e8a8b101a1eac5bd87ab100e16a4081814f16ca1efc185c68b06d20c2a545c28d01ea035c02d84a308762a2c3da881b10061e7c4df896105b60b4c26287f713960fdc37384f709252bd62518103098a216c57a47c9853a2f3a146c05b0f9220343d5828d16f71e544fdc9bf13962a3c4fd428d901a1eac40385a90206053c17f8b65051a1efa5b2c2d5146a07c44b78a8f06fe09340d5c08503551f2602d84a315161ed440d87c90f3e067c4df89cb076e0ecc16d82d30976131437388030fee13dc0b78b2a8f932a2c17f83150f6a016c40d8b65051a1f225b2c5a905aa28d40f8896f048e064c0d3821b1261077e0ef8a88951712ec02d84a308762d943d787890f52067c27a84c510b61e9c38b8b710f060ecc4168c390c122a2a5b2c43b0976016c18a84c5139e128c27a8b4506fe040c5b2896105b626225b2c4a309ea040c3cc879116970fdc135848c968b13d446d86610d7a1a043418a4f033e2cee3cc83f70f21273e3c9819f137e25841d989cb139d2bd62dc837f025a2bd416a81f110a22584582c313049a0be417d8bc495eb13d43c587bb15d71c5c4c4412d8f2604b43de428d8ca2033c2628371133a2b5435f816500d60164097828d1159293e1da8c39149e0b4c1fb874295ab18bc31c88ac9577123c3c180a90e1a1c2c60387830d7a0ecc30581a70df9293e1da8c390a3e0b6c527415d8282057404041df8672077c1aa4a8d83f22ff2544c33906aa0afc11e45b987620ecc16a819f0f15016e251805b067e16e43f487df09761f7427a82330ce629e64aa8623186e123a2dcc80900b6207c3398233067e16e4524c19f0b970ecc1ba8bb48b73172c2dc495589ea08cc33988db0d6e0dd430383310c921da22dcc673046616e42008ac5067e040c17f8c350662049c1ba893f07620b3412f81e7061a0c4c312862905f20bec46d87eb15ea1fea2dcc33f046619cc02a85b9117e099c0f382cd061a0ec417a89548b970cfc119867301ea257c4ff833511160dd417a83b3061e062c05c8409825e01de024800a80b719cc25183150206016c3f487a50fbe01dc3c78b73137e1f9c4e584bb098a19443ee87db09ea16cc38b8989031e2d8c61c851f0e8a0bfc34586811532236c0b7848f0926117c204864d0b9614f43f04989937e272c0d48bed0dcd1c5e0ce8ba0835326fc3128623061e2a24247870915d501de02d87df0fd21e942518673062a040c0a784bb098a10043ee87db09ea01dc28e8c390a3e1144135848f0df605bc0d488da8df702a4384870d0df61bf45f6867b0d0613b2135c62b08c60c3c18681f703d61c0a0d4c7e90cf219ec13587e680ef16cc27a81a900ee05a459d816c80ef01dc38a41a9811600f42288a49049a104c30381e703f207c41eb8b970fc231044c4407780ee2fb40d486250c461c5c187830d091e02945ee4a49811600f4126824b03f208543f0853d0b39016e02d880894331e544df89cb13f7066c1db83b3139f0b6c529419b831a066c37349cb97ba21724dfc2fb1689262629e88ee84d70da413548bd86ce242a02dc4c500b51e0e1bf8aba81532bac07380a9061d016e18a805b0f06128c45e87b50fee1e7c410819f10aa139c4b083b302e62e8c4b5c2d3126122f645e88c38f662dcc3c448bd8ae22a3c45e88c196e6207245ec79d097619ec4d589050f262a6426e84e30b8a1d0a3c1cc1d00b6040c1b387830f6121765a5830c8f071f1416a81f110a20edc18982f905f6067c3c885b317de1c0a096c2d512c1016e21d805b06ca04b43da87f710421f242d989af165e0b540f88851049a137427187830e8904b625183650ae212ec09687b30f521e8433d826f93562cbc27a84dd09c621ba096c3650ce615c446182d510a20edc312862b025a26ac59784dd09c6145c437412d951e1fd440088bd09ea26fa02dc43b0ae2016c3da87b3097619ec4d5890511821ea202dc31500b61fdc2d9812d0f920b540f8896f0762091c0c981a7056224c2096c0cf100a0a74005806b133a2f3c0b1812d10b9016e2b88a8f0976033c46488c305aa07c442883b705f2062c0c981a702ca016c546826e9193033c402829d133a1abc3a886430d261a54240800b07de10aa461c7c70f7a19ec4d58905118313d454c887d89ba138c2e2886e88770da460e428d819e0594343868910fa25ac625844507e509ae32888ac80bf1a2c0a78a8f05aa07c41db83b10626064c0d3837506aa09ac146828b0876004c02f48bd85fe0d943e382d503e225bc42883a70326069c600488b8ce62dea43ec6890d0e10ac036c06d02c91a9e34586a690df2fb43a186b690bb04fc33982ff0ea202041a682390661212606380cd001520560f882d5151e0ec41db837f034e2d94373480585fe03bc43e4783806e285a3c0c6730472) (q (ReplayFast.packedGroup 6 0x4940cf83b306260c3c17d896105b62f7452941258d16166c45e878a80cb040c0d680d701ea03bc0798125064e262403288c10f2613d4253826b091d019634589a7094e20ac096879306ce27ac476819f17fa002c04081e700ca274e1f4802e934f035c4e784f5091e188c23084631532182413589cb033e264e61c8744931316a4081814f08761c2c253839d104323243de470b829e16a4081839d119220821cec2d503e22c1442841ad835a0e74460879a8e0b267c1d9819f0f390e760d6805b0b521c2c18a81030e0a24841ce84a70ffd0e761b3868b11da15c402d89cf12b22b541ce495989ea15c41ba839f168a236c33086bd0c3a1a043418a4f031604c2490c12d0f1616e427a84a7033e0dfc4c482db076d1c1634585710cea1c141b388ed073a0dd41cf89930806187449081308e0b1e2c0cf88730ca2119c5fe840308fe0f9c4dd41ad80b616a4385843b0e0a129c0d6882b0f7a201414e800b07d22e020d6c2ff0ae219d402c823d035a0ce44398467042a0fd4413857f0a661f02382c2ff00b62324382487d8c5e18f423e423d86ca0a7417f867500b206b419c823d03bd1c162d4870b0e0a2082385c2d503e225bc385824c90431e0c54785a90f8e1ef433d89ab0d3a13d421c84dd16951c1633a8705074f0b540f8896f074e1c2e0c589d28e0b1e0c54785a90f8e19ec4d5869d08ce10e426e89a716951b3e16d86e6873b1a2c1b381df85fe077a11ec23d0c861a5403f8511093506b61cf839d0102187454b418796de05e202cc0f50cea100c4ac89930932192c03f807b035a061c098833913de016202dc05b103d124623180a5092104ae1fb87f280b7016c404409b8dc21c6c111405b8136016c27a84bb0fb9016e04d805b0fc6128c09580d701ea1f742628b2b0fb504ae04d805b0fc604ac19f84a309761f7426287db0b4e0fdc073c48d0c46189c35d8c610afd026e095823f00b6128c081809b098a039c06b80f505fe0a3c27a88010ffa19ec34e89ab16e610e428b8793076e0ecc5c883750d9e020c16c89c116fa1ef2367c4f900f229043938b30851f24240a7828f1032102633d89ab172e21f4482428f851e123c249862b0c46118c1fb86b70fea182458c830d061e1c145df428f90021fac33d89ab172e2e443c184e309ba182443c81a71741039e04d812b00b6128c25d80a909ea208440080cf1356145c1d98375100a1022054c23f14322424054881916e61e62054c33f051e0c5408180e70f062404054870b0d9e02e418786250c562a64246860907ee2c643fa46cf867e1b3c1ba88a100160124097818b0a3e0edc0478a5294330cfc06787e9051e2014204839f0101102619f87e911421e7c0d68408813704ac19f805b0136035c07a80ef01e6049c262823f09461a2c21d890909ea1ff43f587930b4e067c4df8961059a0ecc35a89e514a6020c16c80810f7a0d9c47649e590ba079c12f8215045615f4005853b13c9242648487f10ffa1e640cf89bf076e123c3c183b30e2e18ac1be8a5300f20c3c186872701862e0c16e49099202123c249862308c22cec35d86b71722067c1bf8609076e147c61c8c0a92031fac3c9819f0e2e1e0c1d9837d02e9026e262809a91fb0df40478ad711fa21e204dc12b00b6026c21d882189ea13cc19f84a309761ff43f587930b4e067c4df83b306ea0df435a832f042a15f43148539061e291c061852109ca25f204dc05b102e04ac21d84bb09460cfc14780e7013602e4068882110370dd440d482191fe0c3a073c3150206028c515814703160204041851f18720ecc1bf837d02ea1bb4529874f0e16114c0738b2a82eb30e43c98ad70dda2d8c35b86090e95026e17f8651067e0c5408186cf06ea0dfc1be88a1066618f4005800d009204bc0c5851f187212041eb83f107de00b4410809b039a05ec0ba8731076e10ac04785c30dfa1bb43a5870d08c22336054848e813708fc041809b0dee09a4377874d0b3e0104406845290431fac3c987fb08a226fc48488828d9f0cfc367833f051e01240278081073e206e450800a901b0fdc20747e9809e06e409747b587f216023cfc8cd065d1b3e490812e8d7f145c1d944a185fe30d45258332851b0bfc1aa8331057e2f32095c05b0946040c146812b0fd21e943ef87e30fce2dcc25d84c50fba2c3c3ed421b97da147428d816d011a1c52095c28d00b6086c40688070f56202c33d8b911432128c40687ab100e16a4081814f16ca1efc17f8365053a04ac3fc826b098a033c3f68805133a0fdc0058751092201ac31c80d70d9d04ae17f8807101a19ec5c884850cea03d425f875f0d7e100c1ba8a890666190c09584a11202057a10dc28d00b60c5410d84a310361ed4410879f1187067c2738961137e272c629481b9036230a573cb730f65206e25184c510b612ec08189cf15ea0a1427a8a8f0f06206c5b989ab120a138c26e8b4b0f31206e27a879d15d61fd240acae714a5086e146805b09460c54081821b0f6a1ebc3d987830cf612ec26287a90f4e13d454c83f70c12124c401cb190e1602a210dc4a3029e016c18a81030976205440d88030b5209ac26287f707ee1234248898509ee02a438686fd05a6086c1d882b50b01205602d828d0976131442d8103062a128c02d814f098a2054464c36511912df631c875096972e5c304876310f2) (ReplayFast.packedGroup 6 0xc2e02c833f00b6100c090826b84d60cfc11f82ff09ea20ac48480d706660dd43308843167509ae19f87eb0ffa1e4c41585a712c2067c4df82cd0766240417f83750d6a27041998083009e03bc4f28a52825b016419f805b025a0bfc5d7868b06d223d404080cf00a104b602c833f00b6100c090812d0ff6203c3f784f5094e086e2d383f701cd04b602d86d9019e2c8423e8a2f08d21a942f78c4a81cf306407341258d160da459085610d59048607a89e680b304943ef8059100e016c096880b0f56040c4fd8795019e04843df8b650b6628c457b87ec825b049402d87df0f56040c4fd8795019e05c451787bf06d22d945458a30824b049402c812d0f4905c632880cf06e228bc456412d8fc604b43c7874d00b60c54081821b0fba13d4253826b0f720c2c3f081f9023605c4186430b86ce1a2c545426b894e13d408d885102e305c4395862b11fe2fb41c2823d82de123a10dc65105fe19cc2338aa50a4e1f6c29e85b30fc207e44cd412d8fc6016c081814f08761f9c33d812d0fba13d4253821b09ba138c46487e70cf61ee4597886e825b033c40282ff0ce60c5407a887308ce2a943c083f509361f6c27784af0b661aec5f6898506ea24bc56f816700162a8c0404125825a01643d78125019e034406487890016067c1808c67083504b60928059047a0bfc46080cf01a203243ce812d001626ac20d83750d7e1c1211ec12500b2033c09686730192034406782ff0016106c2a283750a4e08f42dc412d93f61e62092c12500b204b43d484f504d610243d9426b824a04b43d484a709ea016c18a81030ca210ec3c4819f0a3e1e0c1d983b7011e0df437e847d0e1a117c466412d824a01643d7805b025a1ecc5b9878908ce11f432986af0f5a2d5c3d0412d80b623843c4819f07660dd4096412593f60492096c67305fe03d419c887308ce163c293412585fe016402d83150206049427a84a7025a1e64339826b061606a43ce430b8f162bc411ec4690ca20d9c602412d824a016402d843b02060c5411e867305fe232425384f5062a040c3c1812d04d70e9c42880d7159d04b625384f50f8e19ec482812d172d08f625384f5103206a633d8905172e1e0c096c26b0b8a200c247412580b2016c09287990f2619cc07a88df0f3a1e0c547887308ce0fd41ff847d0f22194c25785b3130a2f7c3cb412580b2016c092812d100224144d58783151e137421c8aed104104b617f805b0cea03d409683a708f621cc23383d707fe11f432986af0f8226ec2d8818f968e1552096c0f5103208f448289ab0f062a3c3e184dd08722bb2092c8e106d21a2c36f85af15161fea02cc0590fbe04943d585a9020627ec3ca8b6510920a743df41258f5616a408189fb0f2a2d943df81210616202a090c36505fe24142ee899d0ea218e43498695085601bc0b1816506a20d3409082a2823726fc4e54059824a1e9408d80590fba0c5408180cf0351016608d812500b215c402d867501ea279c20180f50cea15c417f8c3509420ccc0048007046a0e7c040861d026e06e43c780b9073a23f43f3404b8cea03d44f38095026a012c201411b824a114c08d8125825a033c02c805b024a063c38584150b35063e06782ff0cea03d4233833309360dd42778704824b04b406480d1019e02e402c839d110e063c092812c910f1a2c3d487930016067c52a87bd06ce307c1d9439d85fe19d407a8467186a002c0f08526825b016c02c82ff012a04b41ce87a90b37166c3d9470b90022dcc3c9439d80b60bfc04a839d082b273c460859b0f390e762d4805b05fe0254081814f082a129c4158051073a1ef45178750882b016c17f80950e1504b602d805905fe0254096843b0f52063e4168788825b016417f868b00b602542d4818f094e1b7c096879306ce10540cf8a8d0ff51b7e345865106d22c8454586ad07ae1fec2ee8afc831f016402d843b05fe02544e7882d0b520bfc04a89cf09ea1a2c18a8103073a09ac490848f06ce23b406b89591449012e0258aa0812b19d407a81350266025444e4059820601643d286df019e0344064878f0016063c3a6cb730fcd063e05c83150e9a063c3ee474d860219d423385270a8229a43f0472d89ea123a36fc059110e114e3f38b730fce19ec2b8805b062a040c3c788dd0fba13d42538b6d15322fb410d860909c6137436f86e90e9a1cb41c2807502da05bc28f849307ee114a46ec7e701ea237411e86530f7222dc3f0488780b2046e3d2805b062a040c32888dd0fba046c0d4c78f031f129c27a89bf13961cac0b88bed11b62a641c28609031e2d8c4c94171894e13d431186810d0606a4247874509ca05c220ac6d9110d046e328868b06d21ab454585dd14a21f82032c4370e65016617f806500b202e408d80cf01a203243c4800b033e20b43d4867508ce105429387b311fb139c4d445278d161944326441583c2149a02cc0650ae2016c02c8789105a1ea407a8ae70ca21052416c19f09ea129c1db87830766147c61c882d11f9105633a887308ce1054201405980ca016c21d87b30b361ea407a80588b3719ec27a84a71356138c26e8b91172e1e0c3048879034e0edc0d6c08f0a3d01662b88059047a06b43d043278ca62f0a0d6c467116e31143d6406580ca02e45478783061e0c4c17c82fb03ee1b8458686f8824b033c05c831303e2))) (q (ReplayFast.packedGroup 6 0x5c623388b902e110ee33d837b0876247c4cf8b91090e1d7a054c37b16461ae410a80a888770bdc1bd862d164615dc35c418d825a1f7c02587d108761e5417b837b12f6247c59183b107660c3c05281d10552063404580c30dc9113e17b837b09761fe448f8b2301c6039418783b1076625ec00b84338552022c612441f8a7e11d2096c12d0fc90a1e3288890825b0a1c081837b05ee0c3c5918ab1108625ec052812c850f012c3ea415781a231da0aac6f90dce2cf442e40618a422d34047885d0dfa1bdc38986f5027605540ab80c308660a1c030441d83a2089220ac20b04c50b861708be688131b8458586f887d7285c0f6830c80bf017c20a43b5894a16ac1fb8b34870b151c10c405f80be1f921a4c35508a60d6a10cc3050a4d06a630687430eda113c376417186422b0c4cf412591720ffc10c405f8352012c238805f070a102408187d7092a1f3c4128b0d16e6117c27a841e80bf11c402581a900be1e8c3d4837b09ea129c48c86231646123435e821507ea15e430387af0b2e04941f5817110861e22092c4a70ca204942da8789076a1e9a02fc1a900be0bdc1bd841d0692210c53a4349835211c402f837b146a1074590817107ae1f043de89bb0b5e13d41a4405f8ca2012c4fd878d06d22aac0b8864b00be1eda20ec04b081227ec3c68369019e1072238c04b035211c425087a30f6619ec1bd89ab0d7e2462250c467081212563eb867b16e61e3406789ad0fa616bc0fc8b470d3a177c58c830d06262ea42aa4471809606a447084710f4630443c44471809606a4470840913f61e32229c17f0299112e183847088430c1c0a08bc708550c760a2842a86170874503421981ae19c418e8321042a189447f86b909de181c51b41a9835208643d58b7b0fbd086625d84c50352128c02582190f961e943c787dd0fb613d438b830b07060e0408d86e6861713d438b882f11b623fc35e830b01ca0c7c15984e515ad086626284bb0352012c10c819f0842245c3d143b589ea0dec0cf89190c4a0c7c41883b50e2e30e41548ad68843012c25d84c5035227ec10cc4a30f1a1e243c9879106f613d44a288310cc2236c47f86bd0d021a0c10c831e86171aec42588ff0d7a146c3408683063e113418541a9882a06a43f2439d861e00641ef41a98976012c21d81a9070b1e8c3d487b309ea0e720d4c14f097610240d4421984320e140d38a4e8353128c08187cf0fae13d40d4441f9356138c24787830df510763288a8b14b2190c3448c728837009c1f944158fbe012c3e887ab08130dec58a43eb937625ea1cec67b1231079618381e4835b022c0d6438592321af43408a38869315543108918861708643a1428f8c5a1acc2be41e588de16220e6c1ff168504b600b81d10e05012e025881e824308444b440e7853a002a02dc22b129215041a481e480b303241a6404b80962022028c3670d51012e3f280e700b2016c025812d061619cc19f80cf0242035c07981cd105601442e041cd870a08cc33988011356172c28b88d7172e02a630387688097039c02c805b00960e7405484a70e1502a611f81030e1613d40e680550152035c14741cd8e1613d4382837d06fe0cfc11f83eb01ae03cc484848f080e18ac18780b90272062c0e6851f1872020c4b243eb867e04d406880c910361c121cec05b17820e721f2c2070c090e7602c833f00b60484079839d009e17021cec12101e6033c19f813903721702090c0cf067e04d409987e900922a8444e404b80b20cfc02d867501ea012c09088b1080601541ce40e781ce1f921d3c8b1026a0e76442834d81a2002a09bc6511555039e09b834d01cd0e1627a848f0c4625521a8c5b7114622fa1a6c05b00b204b4185c34d094e0c2a1a6c2330ce60cfc5248792861713d402d8059067e19cc096823314f104de02d805901ce04b409b8673025a08cc31986370c621da41b48903187d04de1198673067e033c55588d70c961da40c18331059202040278494825b08cc339833f01ea257c4ff88b107ca002a073c65101ce04dc09684a709ea0d343cc819f0a3e1e0c1db83b3011e0df452986f710ba1c8c59f412d825a19d43ff417580aa05d2073c137025a19d4202805900b6039c02a838502eb0f9c2dd841e81cf19d44158675047e0c5408180e70ffa1fc43cc84f50e2e067c48489bf0f0620541d940e7867e05d427a882d0f222cec2d380e682eb19d431e863f0c761fec3c98911033e25841d982cd06ea05d4027830b01de03cc196800b0102081c5bb430b867e22843cf826b828e002a0bac63d12220cfc0ba80ef065a002c103825e82eb0cfc09a88a110fd04de096863d00b62aaa096c05b00b204b409b826b0616101402a833f02ea1ff43cc84f5094e067c17f83b30a3e0dd422589490666107407785c882eb101c19f85330b4205d42538793033e0ecc17f83750662270410a80830afe30c452941758b4214cc0ba834d905a1e6a0bac33f0f261e0c0cf896107660ab417f83750662270410a80830afa1ad40ba430b80b20cfc07a813700aa0d32135c059026e015419f805b019e01445a885c0826f016419f805b0806048421d826a825b016402d812d06160d442028137070b203c3cb882d0ff504de02a833f0b7620dc210841f07d6002c55080ef026e027444e435180aa0cfc07a834d916203d4233888508d9) (q (ReplayFast.packedGroup 6 0x48c4524175898a05d24c4c36d121501c60a280708c3720fc30d8a6c930f1fec3a24973897e26d24b4c159115125961ea83cf05d6229a4b1c4c50edd2566328876c92ab034c06580e6929f01245c7480b8456202a4a5cb39115209cc0ad82a2928b119c25d847c9093200c42447af81821eba0c6c3e7098a06324a0c30f05f20c4c0d2810f022a0ecc1db816f010e0044631406189ce26fc58d80608fe3143c3f8449990d612620cac19517d5239e1c886910da6239a490c66d0d8920de1ea83cf072a225a2e4c837108507d62d781f487530cfc180822b0b920ea23c9c06b0f2524661b288a902c113c61f38b8088a729641f8837f925210aa0d5c3ab14f905ae1d88247049a05ac15881aa83eb179c0fa893a86fb065c05f895b061e0edc1bf837d05f20c4c2298114876b1fec58342bb834600e4290808f049900de2d9865b043a0fdc1da882b09e2160427b86290a7614e415d8323056a038c01b4805860e201248bc719001620160a08804922307ac17c830c92130eac47744338ca610ca480c0bb0b8123f6267862c882314f44a543a780aa12ec19f867501ea0e9a01bc98510f21be422686e1006e104247ac3d5079a071445348e596ea2de20c3c14502c6061c035871881d30c8c18f816f01d102ae08b80ab155923861f38af90ad9237e143842a883b284421542438486107219ac64b08be265c19a48dd81a60fc423d48d583ce07fc44482688b1f16ac2c748cd850a222457d44598d261162465c67d0bbe1a6a464c69106aa175c3624779853a1de2460c313061a02e43148c4e8b730bfc2dc47df8cde1f7a2bdc69d0d3e10e42bd8762871b18c431b838d17951a9e1b186a6917b2cbc35084e30e8922b645389e891530d9459c827317ed1ff63378a0d07421acc3fe8906910f2e2c477428185020d52442ca5d181121ee349834890eb18f4317847890df123c24680e51489212e54a848090932cbc58c4837834a12cc2738a6f05562c6c350869f15de1484218867d02e6302a360c4810d822394326482d85aa1ec2025c1c712da012a415c65b07ee169c2bf412588ce12e40924825886a1542410cbe90c1d20163fc81789007200c0fe8b068fdb0ddc16883b08e4712cc0d283b705b20b444238b2f126206940b987d11872147440280c10176137439147cb8cde1a443e588ba85c30d94105806b05c20fbc3f6875b02ca232c040404d80d601322fec36500d600bc4eb85fc903711a421544758be211d240ccb9300150f8e1f1842a902b0c0c4fa480f8d220bfc1d083fd06ca317a026c04d13a5202e10382608e27035c30e44a58d0a0da417f83a1094a296438948078e8a19fc58c4803942e200a402c30d160e18943a284dd0d3d200e18780bb0f591ff62a089a48ff708045a047f982c6024c0af47f187460d5416186cc8fdb011c105802e8fd32cb43ff47e390821f523f0ca7110211f7e1d083308fb70bd418745d78bae0b0c30b47d38302135428747d182d629aa3e6c4d510f51f2e4d286c48f8f19bc4a447c38bae2aca136c5e50d41075e13681d68f830acc35c47bf8d262f1a0c3c16302be01bc0338186884325cc03784208f7b002c3208afa8f7317745e885af13e51ede14e87b68f5f07f418947ad87d61b8a0c7c1f9031d088618f83210442087c4bc44a989ea12a23d5c4790f4b0f8421547a198722e3428f479f860e002a3cecab306711e662f585e30e951e5e34a864c8af7171429c857a8f2b2c1c5ee80bb14091e4e06981648f23106c23d478f88fa2aa4065800a8f172aa406a4781899a1184246476f87ce16ec0c6c8b3031a2a7a3b6c68b18651da634588bc8ebf1814625475587e2034423d474d805a002a391c1ed10791c5e2348c4b08f60344005863b085505c601b81708c6b034431a471397ca10aa385c0cb01a6002a382c67304660ce22ecc5d903c615220f2c0f703c91bee31485508deb0da41b3878a825b07f409644a185a2128202dc20700b5169632985a4803f19cc00f466785fe1dba185c66706150ea633783a88d5f1a14357463b8ca618ea319c64f0c650186155806080b70c0402d43b58cca0ed20aec36502b91696339894e88db119c236401f8b6e007a185c5a506151b7e1748986890f0d9c24346cf8196201235fc4c515a1168e33285a288430d9421044738ca611ca359c66f0f991abe32888d48d4b16dc6324661838a2e6231dc5410ea918ce1b688748c3b0ba448f45558cea155220fc64f083d175633785d487fb19bc1fe44458a96310220dc445083508ee15f823a8b970cfc2cf8823133224fa2e4c04f04bd129632784a48b830bec18740f981f202022dcc673066116c652b81128b3719d44a04191832229fa2c7c03f04950bce13982f288431084349842a8b13013c09c45778ce6258a2aac46f01ee126a293c03f0b66093228bc2b10af912962fa86ac89432cbc4d04495966e044a243c5f304f60a8223ac53f0acd11c62fd86ac88a7021c0088b00889f1a0c27986ba8097012c40f443b96362d6a219c6430d2a1a4c6394409957a2cbc4d08b10824301241f881208153005c48f80a501510636068888c82e300f4594412d83da1022054c3b1076610cc454405f876e046c367404b825a063440587df00961f4402f844f0876201c17b867b06f6247c4cf80d702e21fe4243862d0a6202a4317863d164d) (ReplayFast.packedGroup 6 0x2694141807f05820b1c0a6835705861d6a163c65117ea1b540698c5102ca12040dd86470c7a264449684168077174c328842b08d200ec3cd80d318462f5a01dc5d30ca210ac2348aa909461f545fa86d514be00342ee82c308a61204408860107ae009c1f4827305261fcc49f845b15fa15443d886210a6e0b1c3c280bf00750b1e4b686cb114e289a01dc6630332043c08a80d90076186c4bc87c111550b0e05c87e2816b207c5f9881c815f17743f28691072202bc3ea82c705861b44369881d101202d41a583570c6e192c182830700160d3c4c9879a869f174c0698a110856180c14a8bd68697174c4048391069e0d2c4c78be5027e10ac22384430786002c13e8b3911c50f0e1c88be50d22034c031808104e617fc32984810c7a119c3f8434b8f3620742ee8992816b1b4440e83910d22177450583530c6e18fc3258305060e002c1e186cd0b9a0d2c05a879a869705141a543c394160c1c182800b07220d4c0c087cd01a61d6c06983f1005a00842ff89710bf90b0e3f283910d22276c1618a0b06a618dc31f864b060a0c1c363800b0f9a13541a5c0d308390b0e3f283910d220b0c36486c70bae19aa161c7e5072202bc1e189db09aa060421584430586288423d87cd02b2033c1a542c38fca0e4405783c303020b0c261852506970f3c1a583d08587128c3f2839107861354277834f0d221ac440487d30cda119c49088c9058611744d28885132a194c2ff445d94760a4c40e83d103162ce442a879a87870e4434888b506ae1b1431b830505862fd44d2881d07860a4c14a880907a224644b6879b08932d643c243c3852609cc3c6434b912e0d12163c7e5072202bc3ea82c706c620741b0879b06be1a442ee8b33016a264c3c286c5101217340e484c30c06110429742c78fca0d8c40e8391015e1f541b0879b06be1f142ee862f0c7a2ccc3c280b5132620240e484c3058e26e43d88341126621041e980b905ca284422e852c858f1f941c880af0faa0d8c1b0881d0f362ccc3c285dd1326202431e835f0bfe130c41340fd92f621043b881fd017a1eb205ac6d313262022057c7e505fe112405a8429015e2f5205ac3610f360d8c40e835f0cde1a443018425015e22ec5598bb70baa0f0c19e86c70f961e145ac81850012202447380fc815f0d8433782ff0d220d2c05787cd157e1b1c1e183fc815f0d7c1b185ff0cde0bfc34880b5015e17541fe83c30d8a0b1c503858d0ca61932224c6910fca24d433b8285089220744cf84d517a511263f28a0d0cee0a4c34888ed0f1a1124404478d909a271a224c7e50cee1a444f588ed08921e145ac879b131e2ce43c9800a8cef283417f89e90cde17743e28ab3176e0cec3d881f10cee2d5440e46778d2224d450682ff13d22acc2ea80af0892260c44a889288930bfc19e87df13d2283455982bf133501c632886a9039e112452f8a5b0da21ab43f0889108d22044494855d0c9a0f9c3f98561094610942298a6117a20ba403889030f3602fc3c289450ffe100427a86770f6207c44bd87d50ce60cf410d467786821bc410d86768de308b42cb44498ca21ab43f086a9102229845e887e50892194444884a30fca1094229846900e21e6c4df80bf01861b843c2894509861ffc40486d912c21ff416882d90faa20c437c44498ca21ab43f0889108d22044494855d0c9a128c5e883e70fe60f5c212845314c20c3c3f1831305f619cc3fe867503fa07c403886e10b4e207c3ff879b0de20df41fb849e80e30da4038441f90220f5c1ef8929083e10b421543ef87de112227cc7b70f1905b627c816d0a39289625c8496943302fc53b481796d224045ab88f90d3e1a8418689d30cfe07bc5f145d98cf621222b8c5710bb1175e2b885d68b7316e440b4125824a205a208c411102d23262b888c8940f15c452647058e0a205a502cba7102d15de2bb881693ff2ee440b428d8ae20a321a8c351102d077e2b881de93fb2b9440b488b9116205a436c86d102d115e22b88169137226c40b48c7918e205a2d2c5a5102d1a963528816803f007c40b493d927a205a1acc359102d105e20b881693eb2b1440b49f195be205a45fc8bf102d27be4f8881693cf28cc40b485b8ae2216a4cac995102d246e48d8816924f249c40b48b99172205a11cc239102d08c61188816845b08b440b4237846e205a1ffc3ff102d162e2c588168c27184c40b46118c22205a2a2c545102d08ce11988168cd719ac40b46718ce2205a2dbc5b7102d19ce33988168b6b16d440b46178ae2185a2cec59d102d165e2cb88168b2b165440b45998b32205a2c9c593102d18562b88614904715c441145878b0e205a2c2c585102d16362c688168a9315c42a445438a86205a29ec53d102d10162b884048b7b15c42de44038ae2100a2dfc5710b7d19de2b8867692430e44348892093cb18dc560416982d20eca44ac8950d5e1f32449c68b0cda1b4444949d7807e27f224ac1a30929274e0608ab6939f18bc23e4415814a123a023c0470829272e0f88b08937702fc2ef85e512020c3c18982f9040220f44dac4e1135126b64aa8186934f0d8c5fa49a186da1aa24b9c05501ea25cc452896c933f19bc34283970da21b1a396c4a70e5926761b6868b145223b44b6499b92da28a24ccc38b05fe0d524cbc371181d264e27386a0915f081c457412392da))))) (q (q (q (ReplayFast.packedGroup 6 0x7140294677867a25ca1e1c33b106d01f626083c2809701f40254157898a055a28ac5150dad132628a84c88cc7145436c461b8a2a1b6a22dc51508b5144628a85108a1f145428745298a522022295c52b101114be2978808838f071c40441cb839620220d8c1b1101106d60da8808836f06dc40445018a0220220e4c1c9101112de25b8808897b12f440444c7898e2022283c5071011142628488088a07140c40445058a0a20220dec1bd101107060e088088a47148c40444c389862022307c6d31011070e0e188088983130440443c38c861a1c34483c28b0719c41ff85988a43194c1068410884716cc21144ff83fa026a211c4b515050b762558c2683332d342718b1680eb12cc0d283b7108e01d4350869f0a422d3440b867f0862200c3b14075834a12cc1748941018224041db88470556138c26e88070dd2108c41e897d10062c1c3ac87270ed6074416e860f00ea021c0d685830226122c27f4115889a138c29040eb920212cc1748a19017e066418781150626210431282f90022186c07584f511b62cdc31fcbed125d186e3e88b8487d7069425983b705b2250406083eb1601184e4c3876280e30d7c03845ff8b521964312862911f2285c34e857d0ec210e42e285ec85bf022c392819105bd102e20588828bfb0f9c262888c881724dc2058a428bef07e458445d383f22bfa2e8c62f163d173e33586c68b430d7c47b829e823f25b4117811f114905e63fc817902bd162617f83a10cde2322190c33f0b1102a617b82e912f60c3c05483208b1303bc1fe457786063052152c27b0be20a922b8c0bf061e18944dd869c8adf07142c44559809e09a22a4c1c513dd14de2f381ff0b4224ea296caa710a11496158824488e7244c23f445d87ce194c3b78175040e083c202800b08ce032423f410f8796043c0af44538ca60f9c54f847309010a4647b8971052204fc48c444781e62392221c4b91171105e2f785b7118d0f0e32887aa878319444d3439384661694235893c866f26f44e04091868208ac4a48337072626f4468896d0122026436543bf8a8a19cc180864c871f02e4494434f874e100c5ae434b8d16303a0a4c66b0c9a241c1ab83550b1a184c0a48293008f011c04042c786d2303a141c2af0515088650685710d65078e328805083c3229c1ab41dd937a0f4a0d9c5dd0d4d05ae1a083bf112e05a6079832e824b0f2c1ab810f827e225a078c673176d02d619f8576815b0edc0f8816a815305a405440a1853a252c00580cb0f91010e10e82f705d20c8c4e6816f1272288c1558087008501c64b288f5036625c2029c2ed0d95001e0578007016901160048277053a0d22003c7e5015e001c02287190d16240c40f80710142152c32385310ca2195c5fa810f0d161c642ee80530016152405180ad06b624d41ab87d506ea0a0c3ff80f10f0a049445587f3127e15445de865714760a542658731123213bc3cd80bf0d7620fc0e88681173502b60058753015a1072029c54b03ba07840f1854506aa243445383bf077a2774130825f00a616f2050c81114c21f842a08a0f001501c6057881f0fca194400380450cae043c28a87190d16240c050881114c21f845078469001619340388221062a266450a867504fa1ffc414808109ea0c3c04186250c561aec5f6848f02de24ba110c68b0fc601c605c80708143028432887850cae1a2c38c82c7050a0adc1ba88a70716020c3ea82f7165a274c3ff822100750b1e328810f0f0a12cc2a586570d1617743e2860103fe110c486803b0ffe13d416387d5071624d44cc867313061e72163c83f01c202e4247845f09010b06339833881431944087868b0e32177405087ff05821f541c58999067a267415b8ab303fe24342dc42c18bba0bdc1418375109e0ade38c868b06ae1f145e989eb0ea5028623380a10c990a0e32b84a709ea247c07288ab11b61af410a86210c461a0c34082b3091a0fd42bc859703521d0c2cf88250a3502862a584bb0ce221d4411853315c1011638c881f0bba10a42e885cf0ba626643ea89e9115a0dd404180b50ca21f845e9810f0cc607fc486803b0ffe129c27a88ab11b61af431086230566154c2d6886e8077119c338864c800f1f94003803b0852001402280a110f61d6c05c87da821f194406dca5f17e9028606980a0808b10a40228bd30fc217741eb83e903fe1fcc2d68558808b17444cc87d505ee01141f8802d004e17fc14f82e718a901162e889990faa244c002804501431d6c03188ac808b10a43ad887a8077001c3f280b5000a1a2c3288bf513321f5401d83bd114e0e3c1e082c300c61e6c5998785008a1d7201dc68b13320b0c34583550c960d4c328848114220fc40168027085618040a48971053d001e40f87e50ba602d4345865117ea297c36a803b05fe0e2c49a82b708562854234856f15521e6c251800708a61204300802700420fa41398293133a116c26480810f0a028433a8199017e25fc623400787160bfc2e98657001a001c2ee80b901a21e140cc810f01ae0a0c14285f714c209cc3dc80810f62020c19d85771766233c411890d0a66085433a81ef0afa1ffc30580da85071f141418a55114a1ec215bc5d3000e001421284470bf62acc141807f056e05345fd80d302ca0f1c5d9403b8ba61a2c00380050bba00ec2128447088617ec3f08bd31566) (q (ReplayFast.packedGroup 6 0x15419f88bf16be082c102800a82a31ec44168a3512de07c452a811b02a20a0c0cd415d806205740ea8505103e22dc5c4881083ab0eb434b8031050a0dcc0ea8759103e19ac18b869103c60bdc0f4415d80620eb434b828506e60bdc0ae8759103e075433583170d22078c0f4c84f1021078e26186530dae249c29e864d08d60d240ab883483ab00c43ff87590a6e07a4202881102ea1ec20aec4c308ce07540ae867083ab119c261886107fe057629b8827102105561d08be4828f2fc41b387c482230b6416886e680bf167c3278a710912159c2b485a70a7e0f8c3f9403185ee25ec18781e7017200c43e283ad00be0a741b28147005e1c64088402f86ca0fc4035802f17ae0a9421585f907de259c4a3809905e5051e3e280a90eb20dd4043881e81cb0d9414e865308ea320440c842b060e05e202fc0170062152c3cd80bd00be1ec436e80e503a22c8c40f405f823602a41bb83790336017a072c79b00621f1407281138ed22072072c0310a9608fc36e8b330f0a197404181e712c61fcc2a587c50bba14842018b1b0b4e07540e8882b0afa1ffc36d866d0e022b1a041c6530d421dc427386e30986073c42f8755001500c63e282f7102200c4041881d0eb2210418680a9103e02e40f381ef040227741ba80870f36031e19b8392810f1a4414e8365131e002c03582e117ae10ac13d829f06a604fc32040838f8a020c3cd829d0d160d9c4cb82910e16061a041c031008e1a2c3e2836710220bdc5998841061a02a43c280b903ce0dd41bd837706f21944531815512c20b34043808f090e11c43b6894508560adc3ff892902ae129c1eb84130fe5011e34581e30f8900c601883830ffe24fc15c88230b3e20443e282f706b2044c3c28055008e1e6c420830d017a079c3fd81570016051c3208263042a08c404080830dbe22ac07283770dcd01363488365018e2ad442283a3074a06e40ae4047808e0132089c7c5008e2ccc3cd804d86ca0bdc420830d0172079c0268111801605e421040478c6e192c38c83e908e500c61c187ff127e0ae4411859f0f8a0eb418a84a3098a13043c283430222038459681a5103e0dd436f8a1902261a441ac82150f3600c4132804704161c62023c36517b22ad41aa813f001609cc3208046870724fc25c859f10460ae449f838308ce22e406b8b7f0b06085436f43838a8a08b42c143818ca606341f3820900b211fa18bc6370c961afc38c42d788ba208a148c7e1123a2f4a147c69d086e0f7a053c4c713c5000632e84a709ea00041bd838307020bdc088810305ae2e5c5b9828f09c6137405340c58f360a443e240a7861a0c3c48280170b8a1d2c38380c5014e105216bc4a910390a3e04687150a3904463c289130cba129c27a8111172e181c000848501c20a3c36f848f0926101c1fb821508be0fd426482d684871dd43bc870a8223197425384a900020e041c184f5090a1e1c07084950dbe123c2498079042a117c31183f50e3e2a64303828f0af2101c26482d7017220fc121811085af11f446b862f0b390a3e27a80e1092a124c27a831707020e0c52282d70ae615e414742e585ca25b228dc4c5104d12a6000837b0fca00041bd8363033b1a2c328819c891b057c0118160811b023428e44898a7a159a1fdc4f5094e1d7455d43238b6e1ec218bc62b062e123a147c28f06450b5e27a862705ae1232147c489051d0b5e3108575153106a6328868b0fca0d8c0cec0070d5905c602a84c50271000625484f5094e197441788db0d7a23fc07280e30c461a0c3408607063e123410a82b307ea15e42cb81a90b3e146c0ce86f700f219a456b86ef0e3e10d4209817100820004112419d89ea197425388db0d061af4340882f01ca23fc18f82b30c4612342bc81a90a36147c10a860707ea165c2cf8b6d07f62cdc0ce8413086a0b5a046c08d0a350fee27a84a711b61af43118681091a0fec39d87670c191d7627a81ac8eb30dec054475385b62a6a3a3c93b0bbe0c345a18adb100d03c619d823301e115460fb80c1107d07ee0fd8a3c88af0d8c1a543938d3a1894310867d0cfe0c3c2a886a1017a10d45cd8732866f17942ef8b1b137e184a178c38b126a2fec5d942bd8b7622ca0c1c6730466169419b85b70726115c0c1846b057a190445182f08e8719f434e83518b8e171416a42ed912e0bb409f81e08037006c00c831285a72af458686e705a60ddc1d8401f803e03bc1a842d58b4e2b2a0f4c2d50b5208741db8a350fda092c53381e9165e0de404288210df2308442b473d914e0d52380c4ef0a0a12bc4384497895613d410d41cb8a0a125a0dbc1b703960202276c1ff16110b5e3a384ec83e7087401f85ab0b1e1c040f982cf05ae25e2393c36103860f42392c6910ea11ba617487fb0a9a0bec31680a7061d0cde33983368db710e42e2876282f31a540a28178888f01ec22346d989aa144236bc469104d1b2e39e87588c8b19c423386ca84270f5c1c74009800a00241094337846621b2177c6390c8a0cda03fc07f05dd13660a780d4863318a418c857e89a70f3c1ea839512e1134626884d289af135c26c864c8dab072409946d389a211e2368c5b50a7a23ca365c3ff14491aa603e86a88437197c10d46698cd221ba35dc66505b916ae2d589d6823f0d0408f445d898a1172353c665184d15be1a0856e80a7) (ReplayFast.packedGroup 6 0x1f1425084090e4605bc0b987d50f0a123c4a687fe805f004c3d880110b92067c3c289630fe612bc1db884300c205cc42a4013875a1a5c008861b047e031c05687f3095e06f400987d50f8a024c0f3809d061e02e407286790cf6207c33783a10d8e13bc017879b033e2152017c29d06ca00bc4c7800a81cb027418780b90126079c00880130f8a08fc06383ad131a1e6c21987c9053a0d940178916813b024c0f38011015a1fcc00987c5037a1f54257823f018e0eb43128309131a25043cd8785053a033c367802f0015024e00880130f8a06f43ea823f018e152c186831305ea189447c80b90d3a263426e84e30bba1e6c21987c90ec60a741b287510b8605e4402809d012610ac1f7800a815b08fc06380ad002707c418682fb05f20c4c0de823f105a00440a88b25161a25bc51a87030326004c007828b049a091415785a9044d031e0088811057227740ba893b086e177c186801b142e201a056c3e700621f540088b890ffe129c58680ad11861e6a056c7c5047e0eb45c08785068e211c3ca8a53101e207a008c3ad015a00443cd80e50ca6042411f8347037a1f5406387f309822e241f386d7104e23740a98875187a192c23588770172076452a810d83561f12063c0c7021216a411f80e500221e6c0568785080e12d401f85bf02761f1408681e704120844186831300160bd405c842106ca05e209dc23f02b904363298475190210ac4aa84691122120425b83d7021720343ff410981ca031c008879b015a1e143d8810902161a7448286250cfe19f440f830f061a1a8405c81e709d610bc21a810d0fe6100c25a840d07ee1ffc25b84670cda072a086c5bb08a5042e329859f0b4e2e4c3f984c1104e054c32382070579042607280c70bba04242cf85a70fe6130444041098bba1ec407286530a96031c008879b015a1e141748901021a0c3c18680b90182060c08586dd0bd60422085c1cf0a7607440a9857f098212dc3f983f70ffd042605687850022031c07287b105d22404086830f01820c342a58c290dba1b8c39f87370e9e1e64144839d0cfe0edc1d8869f0342042c0c881050212133c2668455056a0ac424784130f6904362ee86530f360ba417a82f705f223e43ea8439027604343e285e309d6132c0c1818f040e08ac3af8a7c831f002c0a981e5094613043ff812b82561e020c1c653041e0fc4443410d853a0d940bc810c8277177432980b901a6032c189800b03ce08ac14e8a7d0c0a1f141f6842b03fa178c265883c81cb031c008879b015a1e141748811104614dc29987c500621f5448083b516d20a7407285dd0bca1d14265867f0d3e133c266862d05f2060c09d87b083070ba448081f9031e0c4c1eb801b0e6602e416e847b096e1ffa0a9cc1b0f1d031e1d680ad018e0d1c008879b02a6060c3e280310f921f540d881c10ce60bfc04082391759060e3d880ad0f0a057641681f1076e28d452a8795021214940c84153818e1ec4008879b0172034c065800b053a29543e240c780221e6c05687851202031c40883b516d22d5c3e2803106b21f5407285dd0bca1d14265813b8e1604361b287c9084206c43de40e5920a1a7440f86250e4a0c3c0e080b90f91031e3cd86970ca616dc29e8b93002a177448286a10d3a207c31286790cfe19f4186830f09d61c640f380b9085a00ec49380e50c0610044f340158b6e194c48d8411118e002c0f3846b12f61f5422c85a4802302b43c280bf032e031c3d8801512b60edc599890106260c3c1ba87d503a60bd431287050d3a035c4dd8289021a004436e4015815a1e142b88811018e1ec405f831303ce00542d387f309820af43238826802b02fc18786290c4a0c4c0e98901166615c40cb82e9076e1a7414489a90dba0ab44ad8b1b0db6004400a857d021a054c111816f0e361c4409d40c7815a1e140cb80bf047e29540f1854b018e0c3c1db831303ee09042ff40c7815a1e1405f819714aa00c411f81e30626079c49387f3128612d41db83b302de0df416d896a815b040c261815d018e194c0c187b1093a06f43ea80ad0f8a071c3cd89fb02362c6c40f87710cde08a429e81e907da0fc455086550c9a11ac0058717041208dc3b241e982361dc42ee865303d215b2114c2e90fe6100c5ae87ff09560d441fb8745086e10c420641c78ca6130c067875510be11ec46b88910016312c55082090eca11d42df8236815b1ec44168151015906f64dc80308307031c329815d09861d5442f8183001602e4067879b0fc6073c2a587f305d20cfc180822b0b361ffc20089ff135226fc18785a707ee13a427086250af60c4c59781b583fa20f20c1c0c70ca605743f984c3075a0ba43aa885f08f628bc23e8891128a002c62587ff0956060c3ea82f707ca08a412a81c7036a02020c1c63d067e060c11583f70669031e0ae8811127e2d9c3e280c70f3606f406787c882bb130c0ae81bd019e2e0461e83d7102205d4053833f0faa2474018417590221ec415c818e82bb1e6c0ae87d504ca054419f801f102222dc29b881f04660e842dc401f80aa0e9c0ba8405003d09960ae87d50f361f14132819b018e20441068962818f2bfc10081ef018d09963cd84c30f62078c32986d707ce046c3b885dd03d206ac2b68059153907a6104805908f5078e3d885d3102107561c082090422306a0cdc59f05ae))) (q (ReplayFast.packedGroup 6 0x207446c8a630ca21a2c1b48c0f002a0a14212842908d22eac30084ef0a461404369847d0dae2aa43c781370ffe157405c87f310c61c6410c87e317ca19cc194821a802b00c43ea87c500222074328802f0f0a0054345836712b20bfc0208bd305260d6c2518469028a052c3c58286802b00bc3c2801d002a1fcc25a80418f8a004440e80130ca21a2c1b3805112b2298c5e9837d135a1e6a00ac01510221f14008881d00261944260807d06ce256423885dd17a617cc46f8469017211e418783d70df500760178785002a00c43ea87c50026167c15c8823127e08cc260801d002613043e28011103a19441b3895906b20adc0a9837512b61e6a017c01500621f543e2802f0572066c49f402f8026130c00a881100621f543e28011103a1944345836712b211c42ee85f311be27dc02c8a2d13b900563e280110225004e008881d002600d402f8785002a2584020879a802b017c3c28015009a004c01785b70b761fcc008881d00c20cfc1a780770ffe210c24b879b094a207a030c2e900be1e1400a804d002600bc2db85bb0fe612bc03a811105a2100c008881d0faa1f8c4bd80b9025a018405e87ff12ba1e6a03bc2e900be1e1400a804d002600bc2db85bb0fe612bc03a82d905a20c5419f834f0ffe125c4984075957a064c3ea83b3069e05bc0b98b2b0ffd017e008881d00261a2c25981a5076625041db82ab017e1e6c02f84830f8a0fac088402f802a004440e80130d160eb4081802f0f36257427880cf09061ffc20087f30f8a129c026804105a2017c088806112f61f54252866311b1018638e86f30e6a08fc2a581e703da07f43718a17083e0c3c24f80a507ee27fc11286df0fa9017e3c18abd00c1010600a8011103a004c34584830f8a013411f895d0ffe129c27887f30802033c081854b076e0ec40c981a700be01043738a5306ee018640f84a50fa9017e1d8801312f60c3402f87d50c520ac441589fe80831bcc39a82e903ce07b40fe86e3142e107c0208463061e104c0528519091d017e1db8193034e01e439783b1094e004c4bd87d507122b8c19f821b13fd01363d8882d161a25bc4288a3503e22954126824703260be417d800f05621b92017c013002220740178151006b1da43e2402f90860dd44b082cd0026004440e8035005e1f140188445118a1f545dd8649067e15644e0402f805e1fcc0268035137e2584166884305b207b40fe86e30222294c55e881f0faa0c841d4833f00ee09a2026c23f137e210c1ba8961055625ec18683130faa0bd431482f90186253405a809b10561ffa01ac9610026079c106820f040e25ec42e87c500161f5408883210f06207a017c013098a06340f381d512f61f143ea801f02a100560098011103a167c01787f3002a1e1426284f1031a1e6c0ea89610f8a20b416b8034802b004c01787f307ce0054253859f0a96004440e8651128202e449487e1109500d61f3854b0ca2249c20b88c703ce29cc1c78312805f0054242859f0026004440e8651080e16cc2d384010f6214f44ff89250faa1f8c254897b0172207c0f3866b00be1c6423486c0802b167c008881d00261a2c32887ff08ce321c3f9849d0b4e1ec429e86710c9a249438c40139022004440e83ad00260a140ff884f123a0bd431482f905f61f5434580150f360da446c82c70cc617741d089f70aae27a42d6801b0c0210b439940159022004c48e87d5109e0bec17c862905ea2fc40ff819f12c2210c0a880c3017e25bc16682ab06ea1bac3c2809b0e6e172c4a680b5039a154c3ff85a3169d004e008881d0ca20eb43e280310faa004c42183750d160d9c17f835700a2198c33786ad17a60adc23484d7120e2aa411085850b1a05242dc85d502520d1a009c0310faa004440e83ad0f361f141b8865117ea1a2c16382ff17a6055433140118022004c3d88015102200bc5ab86250cf61f14018830d061e207c3ea81e701720e84043879b09ce0cdc350402f8022005440880190fe6004c3d88b57173e1a7c34e87c500621cd427187d5005e00d42a7819b160e1e1201ac6e9168500be00d83dc80331a7c2d684e30d3a177c3a386e91631005600987b10022194c017804d0c4a0be417d80610fe612bc34f84e706261a7405c85dd030600542d380350f0a1c0c4a28019001e042a01ac0610fe6004c3d882e9002212bc02686250d3e1a742ee802f062602e40c180150b4e137417d82f905ee18a42a58847034a00d4537884905561b6c04d857c80c3013417b87d50c4a194c00987b1002216ec1f3801f0f0a12cc4a0869d01721774425404d861a00be02681e700261ec401787f30b760f9c41c8568805f079c017879b0ca6152c00987b100220ba4257869f09ba138c34e85dd0822169c0308785019e25143ff874307ee2c643b187350de607f41ef849e80c30ba434e80110d3e138c26e80131092250448080c10db61b744be8aae809b079c00880610fe612bc02640618cfa19ec00987b10022258c49380750f0901361748625061e005c05c867b103e19fc311867903ce00bc3cd80130f620eb434b80110c3601840d281930f0a01343e281ed01261c0c1d880a506ea02743ff848f092213bc1fb85ce813b194c4a2404d82420134073409385122f84250406185d2189418780b90cf6207c33f862300261ec400883b7076604541ba82ab010e) (q (ReplayFast.packedGroup 6 0x26f41e641498982209a0a3c90b0f8904ee14e81bf167222a44b4811d04e605040ad85a10e9a1d6c24086430e7904de10487c4826b08343e2413184720202097c659182504b60e4860f07a504a627b823c824b2fb404686f880831424020412387a204861af87c4823f211436386c50302175c1ae411d86be0e3208cc2c9058a1652089c74b039e1baa088c36d0f89037e1fb86a70926118406f8878821712dc430401f803e2d743d4410989e62b4a080c7b30f521ddc4ae878881cf0ad428b40e5917a1a743d6862503fa0c3206ac133179204d2063c6510c861a1c34487a5090102d63458007058d018619d806107160bfc09240638902018c23d405f8cea017a031c4670991009e34981c301a6057c0b28063027e009c040875b04fd02b63498305050102a63288a5f0d51029e2148bd2813f0bdc32e809d8cf624142ef85e5061a26ac374854d11fa1d1204dc467096e11f204cc4c10dad025e17b86df115605bc37c86e70e421b843fd81d6812b0ebc05440938e2604ba048c86b1435004e009852e810f2f4c355407d89de1aea00bc67d0cfe1d12007c00f002e092203dc2fd134501de0f3807280eb19742d4886480e716cc53240658392131c1e783d5137a027c297406193320bfc1e48b39057e0bc202fc3011905010644b804080b712dc56c405983ce1222029c33f0ce616dc11985770cce228c04b401b861a2d0c4fb82f905f6006c032404d8d1211a42c8404b89861b52020c60f036e0f4a018c3cb079a14540db402f896e21ca012cbb31169008e2a185da803f007c19f867501ea22c4011834d003e0324011c33f0cea03d4458802500160c0c4af8815012a08cc25f84030045009617f80f5067e012409782e90cea22741fe804a80470cfc04a84bd01ea11bc05b8ba502fe0ff436c401f802a00443ee401d85ea0c3200ac01f003a046400a802304b6024431e8127139d008e00a801f067e007408c812701de093c3a685d1176d007e0188059113225b400a80f1067e0d3c02680410e9a014c1078029004a082c00f805101ae03cc44b808104ce282410a832b065a24cc011845b084a109c287861716c21b32011c7ff005e1eec3f787f7116e008a02cc015067e07644688897072a05a2029c04d00150106078834f080a013444c896d067e13144878b530016225c4684031867e01040ab84c516be00c4005838b067e21d44a44031867e2d7c2628677002a094412c874d154210641f081db040a016401883970f8d00c619f8b5f01e200c40e2896d05de26f445282cb0c2a10a455f4031898a0cfc0b880cf00e6014c4de803107960d8c28a405981e20cfc0e4805116a6033c297852900e6183c2898053085226f40408615059501460e484c30271010600a804d00a2002c107804080a300541038040809b03bc064801e808316f4078401f867e22944b6812e803b005419f824f009e26f419740158082007419f801f002a0f4c11589bd06560164330401f803a01041e1833f112e0ee407988a1003e0cba020c2e5023d00c619f83d316a6225a017c4ab07ee169c015c6591521007600e802b045e00bc4b6822b067e00c45ba887e80630074015822f005e08ac077834c805f25b419f856f124604ca015c2ff067e05ac12f804f137a27041978119003a21f2011c7f3103a125c52f401d8986048c19f801d112e05ac079822b003f094c02c812e803b03c4262801d02460cfc1e589bd072e013c28a825f04d208ac19585bd025e21fc01580231412116c22088f0803b131419f83c501e2007400f81270b7a09a200fc33f0776228402c83bb067e22844528123025e1984024801e803b0f1419f801d04c2202c134894f045e013c00fc26b0101007617f833f0776048c00e801f06660cbc500825708ee04ba00fc01d067e0f140778127023a22bc0c1800a803b0bfc19f83bb12ae0f1407886a30abe156c00e80f3024e047412f822f065a281c2618515003e190c346868f0839007e32686cd08d2143a00ec8eb0a2a130a00ac33f04be047c02781dc802711ec21f8b8707e601ec04c8653027204c442f8945067a0402008c011103a004c3458031005e2d2453187590026004440e868b0062007400a86510faa0bfc00f87ff08ce2b6433a847d155202e402080d50aaa1404409804c80831944233847d0cea2b643458b5d01ea016424d83bf070a14043d28402803f1f5417f8011103a1a2c018802f0ca21ab400e879b002a007c05c80bf08fa11ec3c2863d08d60f5c0a8833f00821d5402d800a80830cfc00a8013102207fc0e68883127e172c05a889f014d007e3ea8011103a19443458031005e1ab400e879b002a010425584ad0fe6007c3c2404d97e2204200fc151028e007c40840418faa004c008881d0d1600c40178b4914c61944356801d0f3600544df837d061e1e14312862905f205444fd8147062620440f381fd0822007c5c887f3013620aa018c01d0f36005400984a309861e1405f837d10d2256c42082d105b21f44498402f802220743458651005e20443f086d708d20a1c3f98479155202e42ae87190c9a1f8c00e879b002a004440e8651062a19cc3598675103e1ffc18786250c520be417d89fb172220ac27f8312805f177400a81ff11810076008881d0d1600540098369181e177400e87e114e207fc46084c1127e27da00ec0130022) (ReplayFast.packedGroup 6 0x1e6c018881d00221f9400a87d516360bdc1868841018626fc11f881100aa24740f78b6904060e4a020c81f00221f9400a87d505ee010202ac59f00221f941a08811127e015446a40418cf60ba4009823f0d3a02742ee88110646194c02c830c8027004c40e8031802206a2009c0310f0a00443f280150faa004c013879b01fa00c43c280110fca00543ea8341004e1e6c00987c500e2010442080bd0186020a020c0110fca009c3cd823f102201d402080498c1e207a009c0310f0a00443f28341004e1e6c11f8041103e0e4400985e700ea2224096401380221f940188785002a1f5417b830f004e1e6c01887850bba00443f28041103e204405c845d00261fcc06180bd072200543ea82f706820c3458d81e70d3e19f402484af002e1f14444876306be2c4c08a40178bd61eb400b404987221a44018878506820124028860f025a1c64027889704ba2eec08f401389ce060c26181c90c1e004a020c0310f0a00443f280150faa0bdc013879b0cb219ec04e8841102202e405e80c30ca62c6c4d58b7309d2130c23e897d10b100c632c80270f3601a440e8031102202fc5f88041013a241457f82fb0bca177c4da8612808300443f280270f3601a440e8031102202fc5f887c506be2d6440f860f0b12009c036879a806301a4008807b0f8a222410680110fca0d7c40e80270f3602fc5ac8007054209cc3f1833b07160bfc020803080f7009c3cd80bf0fb601a440e80270f3602fc5ac808f00f6207a047c0110fca009c3cd80bf00821f8a03dc30f120a0bec17c85eb0bc60c4c58d81b480db02fc3f1406980d2004440f83250fc901a63288011004e1e6c3f280eb06c6036a024c04900a10106307833b072e2e5402089b680c3151c3b240278126009c40e836f075a02d2013c0270fb201a434b807b0f0a009c28a81c300da02e41b080610f92057c3ea87c5027e0bdc427889710220f2c329837501361fa2036c7e306c2018603086390ee501a6049802700f61e14357881d0fb20d841c8869100c2183c04780a50fa9009e0498361075a001c1a5881d06761f5417b807b0f0a009c034806d0f8a2224050406d909e204441d843280d301ec3c2809306761f541d68361000e0d2c40e80270e320bdc03482ed00da1f14052872706ea2cb43ff884f1022194c06e809a80db0eb41b080070141009e1b083ad119a1f1405281c3004e1234036831c80d3024c1b083ad000e0d2c40e833b0faa01ec3c283bd078e2ad407087c500d201b40528027063a1232052c2f7061a2c7418781ed017630a43cc80e480db034c036406981260d841de8ab5078e1c64005835517ca0d5c05280ad04fa10ac09f80b900d20202070c29d119a002a06ec0b9014b024c19d87e2812b26cc482407b80f60d04049c0110fc901ee03d80110fca0054161407b80f6207400887e506de06ec08780150faa0dd4049804f114d01ee00887e5002a1f540dd80950d2e01ec3e2888906d630b44e283750126049c02788d30a2a012a03dc0110fca00543ea82f70cba02542518103029e02943f184c50976213c18687f308021ffc40881fd03da0004381881f00f6124410a83f70cd627d2052c4c3012b00443f281bb026600443f2836100221f9400a87d501ae06ec30e83750796057c0be8896811f0d841d687c5111204ec1e5408989760222045c2730f890226233885f1909021615982b51155003e10e800f12ed01d629b84e715fe232c4d4843b0d4100f614f87c4806f1c54042808b0495000e17b800303d60c32019c0370066040c10e865d00ea14ec001c2f7061a21040fb8002806f16a432e821d15ba0c2c40880370fe60f9c04c803c8087194c32386bf0bf900f603a89b912f614c43e281e71211003e0fc800f008500de10e85a910ae00dc25380750c5219740198103095e16041fc873f0e1e029201bc21d0b52197442b80750b0220cc0b7853b011e0ddc01e803701c6122c04482db075e1bdc3d0408994ce092c3718b370dcd00f62d48833011e01d429d8629043a215c32e85810066040c1bb837b02de08742d4865d011200f437e870d0149022632e809514ce0b4c187807b0dc500f63a98089007a036436583f881b3316428f40a581d20294420408f82aa01d429c853b0c4218a410e85a90cba00cc0818841061a01ec0078bdd0dc22c6432e884100f61c24074800110a21f1440f881d0c661f92019c785011e00cc2598155043a16a432e88e910ae01d42c0883301ba14c429d8107055604bc1fc803f0b5607cc0f380d9088a03845ce83d711dd038615580dd020a12c40ae408f843a16a4070885680671e1407d81550a9608742d4865d11d2215c03a85811066188429d8033096a0fe439c85510dc100ce2d4821d020e0aac06e808f07f21ce439f86e10dda00cc0078a84811f0aac06e821d0b5207cc047810502ba0ebc4a8408f807e022c04789510826003c3758737051d057603c8a8681f705542a58785047e0c54329815d080e16ac20181e7103a1ffc2df8467096e026c07d8bbb0fc2140424c873082d31fd45c4880082bb1ffc5c487f2825f1ce439f86e10dda003c51f41078b1e299c55c4105820e0414007831b055625e206cc785043a16a417b89c317b60c3c06c8107049201d409789b90d3e2f7429c869d08721d842f6415586162042001c07b000505464c487c48297)))) (q (q (ReplayFast.packedGroup 6 0x48a108c1f510210806110821b047a09320a6c2ab034101fe02481c9067a08941e9821700fe037417f88cf052a07b4077814c815712dc0f28211015614aa0a5c33d0295016602c8235047202020f7c26d15fe07bc1008b1b16d220f40f485c0855b2c6c0f442ab93862042136c4e904d90a5610b80dd04ce088c14a835c84cf0374133408f81ba023a14fc23504720a7c0b242a781ba09fa148c2230b7105660db8049044e078c1e7403d8446041a016c1bf035e020406e813b011608e41a9830702b60564005875b005a00f213ac0cb01a6002a057c1b70986033c4f28a2f015e01640af829102c9058612783d10482047a047c305015d01ee047807a81f7051413a8161114e03ec1a941ed83da09fa037c06f02c90a960df83ca83c3078409f808083271974501414b832606bc0df811f02950a8e0df8080852b05ac198423581ba08d4150423981ba08e414a42a180b204fc1ab429f80ce020214ec225042e093202ec44d00b90a6e0f2824e8533088411e821b03ae1672128c53d0442122406d823d0436164c1288400852f0bfc4f740cd80d603340b2429581160d52117c0110fcd009617f822f004a2eba149ca2f02ca057c4f280af052301ac0a0800a851f05941e58067114d0a2e1ea83cd037e229a144c4b7036e097e3c88164808f097c02342878ca2033c37a828702f90a1634380a7181d0a0e203801a84a3079410c82508503079410c810a84cf085c13342338f6600cc3eb422b846608ac040427f842e0894127427d843610aa0c2c2270499025e04b81850c8909ee3288ac880bb17a4272805d07b210f20d9c1b313ed09e60a2893484ef0d040dd83d48423119c25b821903ca084450d427580ce0582139c0cf128909c60698c1a84d7032c23e426784460932057c059015e01140a2835a84a703741118252830b061412d4175828205d203dc06f00f5053e1cf813f031105360a7814c82c305843cd416382c61e6a0afc15f0f3506be0d7879a80cf019c3cd406b80d61e6a066c0cd0f35034e069879a82b305643cd41bf837e1e6a0dcc1b90f3506ee0dd879a84cb0dbc3cd40cb81961e6a037c06f0f3504fe09f879a827b04f43cd415b82b61e6a0a1c1430f3505060a0879a84bf1ac4331425d8d62145212dc6b10a210966358861884af1ac428942538d9a207a128c6c3103d093e363881e849b1b1440f42458d92207a120c509103d08f6308881e8477143440f42398746207a11ac3a5103d08ce1cd881e84570e6440f42298a16207a113c391103d08961cb881e84470e8440f42218cd6207a10fc68f103d086e346881e843319b440f42178cde207a108c4b910cd083e342881e824b05b409241d98ca62382075c30303b1035600880ea800b001406a419f8ca2067a106c65b06a1082e33282d4836304dc0d84065867a0192104c65b0e59081e33d86b8840b187c18c4203896a25420fbc6950895008e3498022839f194c0e740e9826e03a2022c3050089061e090818683b714fc0ed41778a9605da0f9c0130571035606480d480070ba400141ed8a06207a0f5c30f0bba2a9a0cdc651033505fe3cd824302fd07a606180bd1079016602c879a81bb1a4440f402381ba008a0f2c505103d078e1b0879a83bb11a4261847c82cb05943cd41db816a065a0ecc0f708ce135c26880b708ee15520ebc23b0bb505de3f0881c827311a417f879681a319ec54c402181a20cf431a813913de008431b89808123140404884da828b05143cd40ff8ca624aa055c1770156026c07f41d5940a1bc4338840083a714d42f0855283a325ec3eb40d581de03520e7c3e7013203920e6c4031115072e00087a8838f11ec067c0cf0f35054e0a9879a80d301a43cd41c383d6085c41f8a810dbd070605c809a837b17740c141478d16051a074c23501d227e20a8c68b02a106de0e1879a836b297c5a441b18242194c53e80af060a116439e806d010506ae48087af002d04a6374801a821313d435d409788ce110a046c1290df101e617484b302da06ac22784f302120ad4092808d00f21b84497876b012e087c30641ab8e8a285c17484b302da1bfc23281248353043c17f8548821b113c279863e81cb04dc086401781ca2cbc3d680171631069e05c847a834b0bdc3ea41a180261ec20cfc9a10f89066e23887c4832f262c3e2407f850a01fa022c0450f89064e26987c480130a1400441918a421f120c7c6a50f8906364ce87c4830f25943e2418392b21f1208ec11d0f8905fe0c387c482fb300c3e2406180c21f120bcc4750f8905d63df87c482d70a143e1415d87561f120aac2790f8904ee4f587c4825f18ec3e2412d93be1f12093ca270f89047e4b887c4822b284c3e2410f94521f12083c9e10f89041647687c480cf019c3e240fd84ea1f1207dc2950f8903a613887c481c70a643e240e185c61f1206ec27b0f89036e142860281770a5c3e240b58be21f12035c06b0f8902be13b87c4815b0b9c3e240a185461f12037c06f0f8902762fc87c4811f17ec3e2408385421f1203dc2a70f8901d614d87c480e308443e2406d85d61f12034c36b0f8901661b287c480630e2c1464027807e01cc12582890d39004e013879b002600443f280f1006201560368784808325d43ff4031802200c440e8041015e1f9400a87d505ee004c18681e700aa194c2084055804e) (q (ReplayFast.packedGroup 6 0x23e1f3800e8117194c00740898302096a043c447023d01ee03082590b3901ae024821f03d9018e007865300c501760078653013601a40db815f02ca260c0358067137a27c40058303010d011e007865302710106007853d0ca615b414c8c4a8047003c29e81970ca606c401184591836161c326402d801e14f4329856b07da094200fcb89001d006e2a5800f8036011c016800f00822dcc117401b80f6017400d8089031a2a4c202833d008200b4007801b003e125c5b987f5098a0484087896d0222041200fc00f1022007c2e9880081130174066807a800b005419e84bb13fa03d4002888b08d9011e020801b008e00b203dc14d0fa901e65b9812480bb003c020805d0059003e049800f003601e40c185dd03e601ec0444079902206842d7800f003601a432880790426073457e83d7018d02264fb881080f3003c00d81bc801f2074016867b001e010425986571022022418a83ad034216bc0fc8b6b01161a6c465816d057601e42f2810d10f229ec15481fa811720442d781f913ee010427184dd005a19ec40885df044604a43a24089903a02243ea4079902200b4020867b0036245446585e500f1013603483ad018a01340038018809b0d1409f401980d206bc0df811f114e0204045808f0141003e00780a9001e006c098400f803601a400780190d1619440534019812e003e3c28019005a197c00d8069008206ec067800f009a000404482f70f6620041a0812709760dd44ea404d80360104026802c801f0064408800f0fa9006600c80cd0153006c121801b00d20e2c08380a9035e06fc08f8081023a041404586430d2a045421540cd803606a200cc01b00d2006432880970d16029e0cd86ad014e05fc21540978ca2006c03481bb019e059404b841b1252031e240864302f9025e06784c5018e0a1a00cc785005a006c0668041003201360b887a28033006c020802d000200640b88100803300b433d80410002204404b87a9009a00643f54097803606ec03480cf0082025c016417184ba09da066c0cd0f0904fe034828e819b06ec066801b00d2010401682ab0f9e033c04bc4bb012e097a066c041005a006c03480010ef6033c0dd815f019a05040d9407b83ce01a417f838b0d16041c1508279023e01ec21541318376043a08ec0690c6e18c408e81e08083004402041118d2605c2020c7e50036044403480410392130c067829282230a7c00d8072813f06dc034816502be019c09f8345114e047c1e54073903a044403940458d260112043c2c1027a04c2039ca5f04f6021a020c1a1102216bc0fc82831022068404f85d300821e140db801b00d206841c581070fe601cc05c80a980de057c0a2842a808320440d0809f047e174c00d80c5036e01a41a287d5034a0f2c4bb837501721e141448040813f006c04f881d022202a204fc78503421fcc03980b9017e06dc04f881c80e720440fc8311102216bc0fc86290036149c039820307b60aa450b82de839b204400d80b901a6032c4bb81b389f2002a025c0c901de012a0b8c6310c861a543d5409f80361bd4142816500de106c1bf409594be0f02044c02d013e2042032c08101160d4a026c341037605c200dc01b012a204427687848037204401688b7003600b400887e50392004c40e8a5f033a0cf4032865109860134223852b04ae2d7407a81cd0111019652f836300c906760ad81a0824b03543c3405d81aa1e1200dc095102207fc016865703e6068400d84af00ba21444df89110c4a0c4c0e980c303d21b8427984df0249025601680950022024c40e816784ca06720adc1a510a1025e04b80590c89048e065800a80b313540af402d83de00b41078b59024500b60f788110366024c01681f303422dac0fc829b059a047c02c8247182e29ec0b387d500722ca2016c1ef036600b4049408f82b60d4a016c103034208fc1a28059005a00f603480dd011e0bfc49a8219007a050421581f50015016603682ff00b10936034824d00da093c08f41f581a601ba0f7c20f0366024c0918811034207bc0fc89b10f0a01a40dd8227018a0f2a0f7c1a11022083c11f81b3012607d41a281ef00d20bfc02c8067037e090c0b241f590220684049833d03e9003e0fc85af001d0a7e0f78810853701a411383cb005b089c034802c841f083c40e42958442150c11e8594801f102c007420f8366024c0cfca5b041e067a0a5c069029509de03480ad04ed09b60d782a2836706cc40881a10b5e2d9c40e41b3812607cc52d881103fe19440d9425384ca223a0b5c50f02d6094a127c22b035e0f3a126c3cd07aa06fc115423983c6089c06e821706762ebc49a82ff027e078444b82a4830b078c146417b81ba089c0f18185049e0f3c1e6817b0e8105c6067817082eb0c1c0ba41b9819e10ac0a281b902c601ac38c42238d320062109c5af15fa084c4f94219844608620dcc1b9053d08d601f85b100e508660a28356837306e402c41238246024c1b1812301260124107888e8423086414d4123802620740d082110245010602087d482470684049804904720a9c4088093024608e402482250482047c2fb8234847320440fac9c30fa9048e40e8123102208e40fa87768473048c0a6809304721e8c19e807f02b108e6108812382461e1211ac1b700d20f42091c093044e072402484c30a5607240248241023e) (ReplayFast.packedGroup 6 0x7601180090116060c06e8227024204ec00e80350802065c3cf803a803b008411080090116060c06e8227024204ec01a8197004e306c0f3801d0c9900d62ee809d016a1a8427381b8804f08840458183032e01040fb800a80470024262818102fe013409b807108d2002c06481e080430884004808b03060d040cd811d026a02b404c826904c211a410f804f046208b4326822b010225b400580b3016208ec0c4401980a6002200bc0930012006419e867300420a5c0e280170046130c0258635004d008e00480150f66022c0028801067a19cc46780d7041218ac42840218032005c011800909860724010833d009619cc013c00b046e2eda011c67b0cae022c004800504de1ffa00bc019002306a4004c0110fca009c004878514b6067c345888f00ce0992004c78500221f940118035002200240d080071396078a004c017004e01ac1128049040204c404580f10ce6060c06380a703ce002418682f500b60c4c05c84810c8609fc14e82410b162c0a01ac02301062072011c017004e008c04e80b5004e037440d80170ce6022c0c18c3a8047060c0cb867301160bfc0118469183604a411b813700c210aa013c017004e1e1400887e5006a045408286730306027a01ac68b036a0354345808b04ca1ab2013c785002e00d440e8bf30cf60c540ec890101c61fcc0d0802703e224442938313059e03045fc4035806a005c3398183014a028c04580110fce03c43d98673030607643fa805d017e250c09080d705fe011c1c58107067204c410a8077014d02960088035002e1f945f9808b0ce6060c0cb805d017e0c4c0f380a70202011c1c58121036204b4005405d8306065c02e80cb0362002a01ac0350f09028e04e80b5013f011c215403580221f9401a85d9103900d601a881c81130c0c23380a301ee2e9404480b6806b00445ac8069000e00d203dc0cd01a6018a01acb59006a005c0458183032e027c264840100f611ac135407b85fe02943398183001603a411b807a813f060c00b819705fe2d64233809f014a032c07b8141016d029609b800a8147022c00580cb01d6018a04fc08b03060bfc01d8171014d00d600b81d90bba19cc0c18905008e05da00bc017033a00d200bc0171039019e4e581a080af16cc01f840e802f1a5c0338017012500b64dc8776802f015c00b8019005a0d1402a8158805b01240bf819b0059015e00b801901260154024817f0442060c045824d01560d14200819b023a015c2cc822d0015005e00b87d481072c740d5401781260bdc4298016809b04d40c1808b02ba031c098821b047a075c14a40459836022c10f8891001613240a1822909b5008e06e864c802f060c0bf802312f626e405281fd163a1ddc00b819b023a028c005809f03a9008e17b883b0026015402640198126006404187d7017a008c02281e703a101163eb89130fae01140cd89b90f65011604581dd05d205fc0e484c305ee060c0de8111019a04c42e688510f660d0412a81d50266098400580ed112d008e3eb82f710a6244c05e81830116077409080ff0306026404580b503b6029c022800b016a0c1c01140bd80022004489808b1289027e0cd81830116063408885cd0202036a041c7d500320bdc04f8853010626e40d0408389860bdc0c1808b015e020c06688410172030c05e81dd13562c6c593813109d2306c2e1811281c712740d0409f803200040458b73019e25143ff40998116044409c813080b306ec06780588033006440e405988d2078c0a28059143d006600c806783ce303200cc019011624142ee81bd02b6074a00cc81d00aa019c09b80711836022c5f9801901ea09d4240401980ce04d409b81830116031c3a680cb0032027a033c67b00aa019c41c81b081072fcc09240678132063c1a2806901c60464066810d0016032c00c81b702be05940a1813d00ce04c408f808101fa020a00cc34504ba00640c3411980d20eb40c180070249038e0348183011604e40de81110262033400581430196057c0b18891036e06bc0df80e309920974040867102320f320c7cbf30321015e065808b031e066c09c8131015a060c08e80690286057c0d781bf00ae02041188262813307640bf809d016a04dc038809883db097414540999836023c045842b001602645b980cb090103fe098842b013a0492007c0ff001d076e0ed800e80bf017c007417782ee003a0d8c1b1001d073e0e7800e81d303a4007407180e2003a09ac135001d07a636b800e8087010c00741918322003a0cbc197001d04de09b800e82d305a40074035806a003a0a4c149001d05460a8800e828f051c00741e1864e003a0c7c18f001d014e029800e83b31b4400741d38646003a04cc099001d006e00d86da839b146c00741bd8912003a0d9c45d001d066e2db800e831b104400741838a7a003a0c0c5b5001d05fe493800e82fb30f400740e581ca003a0bcc433001d05c622c800e82bb0574007416d803615ea0aac1d9001d0536409800e827f29f4007413982f2003a098cc4b001d04be0aa800e825304bc007412780361d8a092c8ef001d0476492800e816b02d400741158bde003a088c56b001d04362b0800e813b027400741058bea003a080c3ed001d03d62b1800e819b0fc400740c78aca003a054c567001d029e2b6800e814315a4007409b8a82003a04bc53f001d))) (q (ReplayFast.packedGroup 6 0x81418f882b06ea189c03e8244800f00640008003009206840048217000e002c3f98785017e080c0c580208017001420189cb10a21df431482670502181c105877e800f000c00482250002068411f804901ba084400340098002000c0d0823f068a056c02480550499001e10b82250069000e0008003012a2072001c003034200040e48103047e006400381f1120a178c2f5830d06260be417d80b9033a0ab4381833d03c600340288ae902c9001e002867b0b52196400c80af120a2c6c4d587f30236006c0b68757040e1adc1fb817309f9000e0d0800300021e1403989cb0002007440e4003800a0064001848510c6068433d86590002001c0f8852d0626178c2f5869f12220ab409584ea800f001400c8003090a218c0d085a90cf6196400389050d3e2c6c21c812702da006c10685c7040e1adc3be80e7023613ec24581950dcd001e00280190006121443181a1047e022c3f987850b7e0fdc01c805707ae0022001c1a10002000c0f883130ffe022c0e04003800a001c0d080010032100c00987ff0cea002c0db800301c201b408f80f90a0e053a005c785017e27640174003803201a40014007800200643ff805500d20314001c0050806022c25b8467001e2aa4016812f0856140408589ed0c720242000c005000e000452d819f0d160064001800b067a089414e81a10fe6181c42882f50c52255c10587fe8017001c000819d033d000e00180078002001c0058015067a004440e81a109ce26bc01d4011800a085c112833d002a03740c2400b800e00040058005075a06843ea884100662f6c4e68911137e030c0b782b50dc61cac1c3400b800a040c00c83ad0faa06843f980e317b600cc10e84af139a0ad40b78037070e2744397898508a21d241fb80d8800f001c40e80830f09001e00384491039001e0028001002200641d68069034208fc3f987850b7e001c0458217003228740138017019a0404550800b1836032c022827d0299005e0458217044a028406381e70c9200f40c582348023006450e83ad0faa20740d0801f0f0900060008011000a00642018b5d067a00fc009c0190fe5004600980038032000c00880290f09004e00b800100260094002801908062d74020801900621fd2020c0050032100c5ae833d007f125c3ff4031800a006442d865f0f4e1fac0f889ab120a034425384dd09c6178c305830d0dfe18ac5b683fb011900960028019067a100c5ae802516e61fd424b8800804b09740a54013806201e400280170cbe006442d8a1d0026009401f87870f6620040f883f709ea2dc41fd84230c16182422680de807f001402085d910a21dfc3158108804b0014000867508ce005c00c885b0026022c012830100be010c3c387b3007e07c4124838b02f2085419c80b913b1010e02081f1062602e40bc40418bb21dda018c005002e00040458019103a16fc3c28b5900720094264803080732fcc013403180f600b60458152804b01ec0918024804f026c09b80a8804b001433a8467080601ec031800b02022a8404480f7174a009c26a80b6802f000400a80790002005401240138fea020c3be4001800206740a840038342254c3c24001802600b400b800502062dcc3eb87b3000208740014017805a004c04581a50062214413980168063033c0dd805902ba01a403781b10856076c0ba800a805b004c016801916e61fd43c38acd0f6500b6002801910b6287401687f50fae1e1c11987b30386154430589cd17b608744bc86b5035a163a016c34503c61f5401681ed01c209b412e8186805b020c01640198072010400c808f098a001419e80150d160d8c43a80308083001401c84c50366010447d808f034d01060a88018807300643c28151005306841d689cb02cd006600c881c8047072400a807f021d006600c80410341006601180190982023c0a4817d0c8e11ac05c84d9005207ac0924023800a00e401181b30f660106262808f011607340ab817d03d2306c05c8a5501c900ee0028225042e0374090828c8073008c00c8043011e139c35085dd13920492011c81d0892006600c81a1007207c426080228073022c04784c1039e11ec13884788033006426280cf02f900961c581e304720cec012826d04ba0f0a00fc0050cb216a42a881c3043a00cc4e68bdb11d202140b789790dc21b8c01c81a30e52092c0cc8609070d00660098019103a010404d808f003e00ec05c81eb02a900d606e80348083023c00f827500770e2c045848102f218f401ac00503c624d44c181de80330014009840700321e1c3eb87b305ee08740c981688033004c00c8083005a1dea00cc08f011601a401a813701ca006409f400984ea002201ac275011e0022013c0970855002604584810c8e11a40048c1a803b297c34582528033051407d81bf035e229c0324005812600141d68363000e115c002401783961e8a008c6f5028d001600280928013076c0cb809d0855001600e8019002e002419e8225000a130c0358049039208041e98131038e01fc004833d0032009c0434005802e0074008822501160024002833d0442060c17f804701ba0a4446780ef01e605ac55f401180220072013c009067a13140ec817f026e01c405d807518360f2c0f08117113500760ce801c80472bcc0be401d903a005c0498221001200740e4802180920374113812102c1) (q (ReplayFast.packedGroup 1 0xcf410b802302f5001600080030faa00140048375139a0682004c019009206843ea8005043a00cc303824503ca1fcc3ff80050b4e19641fb84ab0056) (ReplayFast.packedGroup 0 0x930002000c00380050092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449752 : (runProg 6 (evenMask 217) (s2449752,get4 s2449752 0) p2449752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h56 h58 h60 h64 h90 h93 h106 h110 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449752 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4145,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z884 26),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2802 u120 120)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1067 93),(R (R u106 Z2168 106) u110 110),(R u57 Z3116 57)⟩,⟨(R Z545 u67 67),(R u121 Z1276 121),Z2409,Z3390⟩,⟨(R u71 Z746 71),Z1571,(R Z2619 u179 179),Z3953⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z1869,(R u57 Z2923 57)⟩,⟨Z386,Z1124,Z2222,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z578,(R (R Z1364 u28 28) u155 155),(R (R Z2461 u64 64) u176 176),Z3519⟩,⟨Z775,(R u93 Z1592 93),(R u60 Z2649 60),Z3980⟩⟩,⟨⟨(R Z162 u3 3),Z971,(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨(R u26 Z454 26),(R u71 Z1169 71),(R u106 Z2260 106),Z3252⟩,⟨(R u93 Z631 93),Z1437,(R u121 Z2523 121),Z3661⟩,⟨Z799,Z1642,(R (R Z2699 u120 120) u124 124),Z4011⟩⟩,⟨⟨(R Z270 u5 5),Z1018,(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨Z503,Z1209,Z2339,Z3319⟩,⟨(R Z702 u110 110),(R u93 Z1529 93),Z2579,Z3813⟩,⟨(R u65 Z853 65),(R u106 Z1749 106),Z2760,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4149 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1819,Z2817⟩,⟨(R u7 Z341 7),Z1089,Z2185,(R u121 Z3137 121)⟩,⟨Z557,(R u26 Z1296 26),Z2418,Z3424⟩,⟨Z754,(R Z1579 u29 29),Z2626,Z3960⟩⟩,⟨⟨(R u65 Z69 65),Z944,(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨(R u1 Z401 1),(R u7 Z1135 7),Z2230,(R Z3207 u110 110)⟩,⟨Z582,Z1374,(R Z2483 u110 110),Z3608⟩,⟨Z779,Z1598,(R u60 Z2656 60),Z3991⟩⟩,⟨⟨Z181,(R (R Z994 u28 28) u148 148),(R Z1957 u110 110),(R u121 Z2943 121)⟩,⟨(R u106 Z470 106),(R u71 Z1175 71),(R Z2274 u124 124),Z3261⟩,⟨(R u93 Z641 93),(R u93 Z1475 93),(R Z2537 u97 97),Z3668⟩,⟨Z803,Z1652,(R u37 Z2710 37),Z4016⟩⟩,⟨⟨Z288,Z1022,(R u121 (R u106 Z2096 106) 121),(R u57 Z3015 57)⟩,⟨(R Z515 u3 3),Z1220,Z2349,Z3324⟩,⟨(R u7 Z710 7),(R u93 Z1536 93),Z2590,Z3823⟩,⟨Z865,(R u106 Z1753 106),Z2772,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4154 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R Z1843 u164 164),Z2843⟩,⟨(R u71 Z361 71),Z1105,(R Z2194 u171 171),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2432 u103 103),Z3443⟩,⟨Z764,(R u93 Z1583 93),Z2639,Z3968⟩⟩,⟨⟨Z141,Z950,(R u37 Z1908 37),(R u121 Z2931 121)⟩,⟨(R u65 Z427 65),(R u7 Z1146 7),Z2241,Z3211⟩,⟨Z594,Z1389,Z2488,Z3613⟩,⟨Z788,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2663,(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨Z185,Z1000,Z2029,(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u106 Z481 106),Z1184,(R u101 Z2313 101),Z3294⟩,⟨Z663,(R u93 Z1493 93),(R (R Z2562 u58 58) u178 178),Z3703⟩,⟨(R u1 Z814 1),Z1656,(R u101 Z2734 101),Z4043⟩⟩,⟨⟨(R Z296 u69 69),Z1050,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨Z523,(R Z1232 u120 120),Z2383,Z3352⟩,⟨(R u7 Z723 7),Z1546,Z2594,Z3866⟩,⟨(R u26 Z875 26),(R u106 Z1758 106),Z2786,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,Z1856,(R (R Z2856 u103 103) u120 120)⟩,⟨(R u71 Z367 71),Z1118,Z2218,Z3166⟩,⟨Z574,Z1355,Z2444,Z3488⟩,⟨Z771,Z1588,Z2644,Z3975⟩⟩,⟨⟨Z158,Z961,(R u37 Z1913 37),(R u121 Z2935 121)⟩,⟨Z440,(R u71 Z1161 71),(R u106 Z2251 106),(R (R Z3233 u64 64) u191 191)⟩,⟨Z598,Z1393,(R u57 Z2499 57),Z3644⟩,⟨Z795,Z1634,Z2683,Z4002⟩⟩,⟨⟨(R Z190 u67 67),Z1009,Z2052,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z496,Z1196,(R u101 Z2322 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z679,(R u93 Z1497 93),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨(R u65 Z840 65),Z1724,(R u101 Z2745 101),Z4049⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1056,(R (R u106 Z2164 106) u110 110),Z3105⟩,⟨Z538,(R u57 (R u26 Z1244 26) 57),Z2392,Z3384⟩,⟨(R u71 Z739 71),Z1559,Z2613,Z3941⟩,⟨(R u26 Z879 26),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2798,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4146,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z887,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2803 u120 120)⟩,⟨Z334,(R Z1072 u69 69),(R (R u106 Z2169 106) u110 110),(R u57 Z3117 57)⟩,⟨Z546,(R u121 Z1277 121),Z2411,Z3412⟩,⟨(R u71 Z748 71),Z1572,(R Z2620 u179 179),Z3954⟩⟩,⟨⟨(R u65 Z66 65),(R Z938 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2924 57)⟩,⟨Z387,Z1126,Z2223,Z3199⟩,⟨Z579,(R (R Z1365 u28 28) u155 155),Z2467,Z3545⟩,⟨Z776,(R u93 Z1594 93),Z2650,Z3982⟩⟩,⟨⟨(R Z163 u3 3),Z973,(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R u26 Z457 26),(R u71 Z1171 71),(R u106 Z2262 106),Z3258⟩,⟨Z632,(R (R Z1443 u90 90) u124 124),(R u121 Z2525 121),Z3663⟩,⟨Z800,Z1645,Z2700,Z4012⟩⟩,⟨⟨Z284,Z1019,(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨Z509,Z1210,Z2343,Z3321⟩,⟨(R Z703 u110 110),(R u93 Z1530 93),Z2583,Z3816⟩,⟨(R u65 Z856 65),Z1750,Z2762,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4151,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z902,Z1822,Z2824⟩,⟨(R u7 Z342 7),(R (R Z1097 u30 30) u150 150),Z2188,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z559,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2420,Z3425⟩,⟨Z758,(R u93 Z1580 93),Z2627,Z3961⟩⟩,⟨⟨(R u65 Z70 65),Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2928 57)⟩,⟨(R u65 Z415 65),(R u7 Z1137 7),(R u60 Z2231 60),(R Z3208 u110 110)⟩,⟨Z588,Z1384,(R Z2484 u110 110),Z3609⟩,⟨Z780,Z1604,Z2657,Z3992⟩⟩,⟨⟨Z182,(R (R Z995 u28 28) u148 148),Z2011,(R u121 Z2944 121)⟩,⟨(R u106 Z473 106),Z1177,Z2276,Z3262⟩,⟨(R u93 Z644 93),(R u93 Z1481 93),Z2541,Z3670⟩,⟨Z804,Z1653,(R u37 Z2712 37),Z4035⟩⟩,⟨⟨Z290,Z1023,(R u121 (R u106 Z2100 106) 121),(R u121 Z3036 121)⟩,⟨(R Z519 u3 3),Z1222,(R Z2351 u42 42),Z3327⟩,⟨(R u7 Z713 7),Z1540,Z2591,Z3824⟩,⟨(R u26 Z866 26),Z1754,Z2773,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4156,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z911 u90 90),(R Z1844 u164 164),Z2850⟩,⟨(R u71 Z362 71),Z1106,(R Z2195 u171 171),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2434 u103 103),Z3446⟩,⟨Z768,Z1584,Z2641,Z3972⟩⟩,⟨⟨Z155,Z952,(R u37 Z1909 37),(R u121 Z2932 121)⟩,⟨(R u65 Z430 65),(R u7 Z1148 7),(R u60 Z2242 60),Z3226⟩,⟨Z595,Z1390,(R u57 Z2490 57),Z3632⟩,⟨Z790,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2667 60),Z3997⟩⟩,⟨⟨Z186,Z1002,(R (R Z2034 u39 39) u56 56),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u106 Z484 106),Z1187,(R u101 Z2316 101),Z3300⟩,⟨(R (R Z673 u30 30) u142 142),(R u93 Z1494 93),(R (R Z2563 u58 58) u178 178),Z3743⟩,⟨(R u1 Z819 1),Z1657,(R u101 Z2736 101),Z4044⟩⟩,⟨⟨(R Z298 u69 69),(R u93 Z1051 93),(R u106 Z2145 106),(R u121 Z3040 121)⟩,⟨Z525,(R Z1233 u120 120),Z2385,Z3353⟩,⟨(R u7 Z725 7),(R Z1552 u90 90),Z2600,Z3868⟩,⟨Z876,(R Z1761 u97 97),Z2788,(R (R Z4110 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4161,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,Z1858,(R u57 Z2919 57)⟩,⟨(R u71 Z368 71),Z1120,Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z575,Z1358,(R (R Z2456 u64 64) u176 176),Z3500⟩,⟨Z772,Z1589,Z2645,(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨Z159,(R Z964 u67 67),(R u37 Z1915 37),(R u121 Z2936 121)⟩,⟨(R u26 Z443 26),(R u71 Z1163 71),(R u106 Z2253 106),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z625 u5 5) u29 29),Z1425,(R u57 Z2503 57),Z3645⟩,⟨Z796,Z1636,Z2689,Z4005⟩⟩,⟨⟨Z247,Z1012,(R (R Z2058 u103 103) u120 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z497,Z1199,(R Z2325 u110 110),(R (R Z3316 u120 120) u124 124)⟩,⟨Z680,(R u93 Z1498 93),Z2568,Z3755⟩,⟨(R u65 Z843 65),Z1728,Z2748,Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1058 93),(R (R u106 Z2165 106) u110 110),(R u57 Z3106 57)⟩,⟨(R Z540 u67 67),(R u57 (R u26 Z1245 26) 57),Z2401,Z3385⟩,⟨(R u71 Z740 71),Z1560,(R Z2615 u179 179),Z3943⟩,⟨Z880,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2799,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2805 u120 120)⟩,⟨(R u7 Z339 7),Z1076,Z2170,(R u121 Z3132 121)⟩,⟨Z547,(R u121 (R u93 Z1279 93) 121),Z2414,Z3415⟩,⟨(R u71 Z749 71),(R Z1574 u29 29),Z2621,(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z67 65),(R Z940 u3 3),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨(R u1 Z389 1),Z1127,Z2228,(R Z3205 u110 110)⟩,⟨Z580,(R (R Z1366 u28 28) u155 155),Z2468,Z3547⟩,⟨Z777,(R u93 Z1595 93),Z2651,Z3984⟩⟩,⟨⟨Z178,(R (R Z991 u28 28) u148 148),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨(R Z462 u42 42),(R u71 Z1172 71),(R u106 Z2264 106),Z3259⟩,⟨(R u93 Z635 93),(R (R Z1444 u90 90) u124 124),(R u121 Z2529 121),Z3665⟩,⟨Z801,Z1647,(R u37 Z2703 37),(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨Z285,Z1020,(R (R Z2086 u33 33) u42 42),(R u57 Z3013 57)⟩,⟨Z512,Z1213,Z2344,Z3322⟩,⟨(R Z704 u110 110),(R u93 Z1534 93),Z2588,Z3820⟩,⟨Z859,Z1751,Z2770,(R (R Z4075 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z903,(R Z1839 u164 164),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u7 Z343 7),(R (R Z1098 u30 30) u150 150),(R Z2191 u171 171),(R u121 Z3142 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2424,Z3427⟩,⟨Z761,(R u93 Z1581 93),Z2633,Z3963⟩⟩,⟨⟨(R u65 Z71 65),Z947,Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u65 Z418 65),(R u7 Z1139 7),(R u60 Z2233 60),(R Z3209 u110 110)⟩,⟨Z591,Z1387,Z2486,Z3610⟩,⟨Z785,Z1606,(R u60 Z2661 60),Z3993⟩⟩,⟨⟨Z183,(R (R Z996 u28 28) u148 148),Z2022,(R u121 Z2945 121)⟩,⟨Z477,Z1182,(R u37 Z2278 37),Z3263⟩,⟨(R Z647 u69 69),(R u93 Z1489 93),Z2548,Z3689⟩,⟨Z808,Z1654,(R u101 Z2729 101),Z4038⟩⟩,⟨⟨Z291,(R (R Z1047 u5 5) u29 29),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z520,Z1225,(R Z2354 u42 42),Z3328⟩,⟨(R u7 Z714 7),Z1541,Z2592,Z3825⟩,⟨(R u26 Z869 26),(R u106 Z1755 106),(R Z2776 u56 56),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4157,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,Z1846,(R (R Z2853 u103 103) u120 120)⟩,⟨(R u71 Z365 71),Z1112,Z2205,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1341,Z2435,Z3469⟩,⟨Z769,Z1585,Z2642,Z3973⟩⟩,⟨⟨Z156,Z954,(R u37 Z1910 37),(R u121 Z2933 121)⟩,⟨(R u65 Z431 65),(R u7 Z1149 7),(R u60 Z2243 60),Z3231⟩,⟨Z596,Z1391,(R u57 Z2493 57),Z3635⟩,⟨Z791,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2676,Z3998⟩⟩,⟨⟨Z187,Z1004,(R (R Z2035 u39 39) u56 56),Z2999⟩,⟨(R Z487 u90 90),Z1193,(R u101 Z2317 101),Z3306⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1495 93),(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨(R u1 Z821 1),Z1658,(R u101 Z2740 101),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z1053,(R u106 Z2147 106),(R u121 Z3041 121)⟩,⟨Z529,Z1235,Z2388,Z3372⟩,⟨(R u71 Z733 71),Z1553,Z2606,Z3939⟩,⟨Z877,Z1765,Z2796,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4163 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,Z1866,(R u57 Z2920 57)⟩,⟨(R u71 Z369 71),Z1121,Z2220,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z576,(R (R Z1362 u28 28) u155 155),(R (R Z2458 u64 64) u176 176),Z3501⟩,⟨Z773,(R u93 Z1590 93),Z2646,Z3978⟩⟩,⟨⟨Z160,(R Z966 u67 67),(R Z1931 u166 166),(R u121 Z2937 121)⟩,⟨(R u26 Z446 26),(R u71 Z1165 71),Z2256,(R (R Z3235 u64 64) u191 191)⟩,⟨Z626,Z1426,(R u121 Z2516 121),Z3647⟩,⟨Z797,Z1639,(R (R Z2694 u120 120) u124 124),Z4009⟩⟩,⟨⟨Z267,Z1015,(R (R Z2060 u103 103) u120 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z499,(R Z1205 u56 56),Z2332,Z3317⟩,⟨Z699,(R u93 Z1499 93),Z2573,Z3756⟩,⟨(R u65 Z847 65),(R (R Z1734 u33 33) u42 42),Z2753,Z4071⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1060 93),(R (R u106 Z2166 106) u110 110),(R u57 Z3110 57)⟩,⟨(R Z541 u67 67),(R u57 Z1251 57),(R Z2404 u39 39),Z3386⟩,⟨(R u71 Z742 71),Z1562,(R Z2616 u179 179),Z3948⟩,⟨(R u26 Z881 26),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2800 u120 120),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1818,Z2806⟩,⟨(R u7 Z340 7),Z1088,Z2183,(R u121 Z3136 121)⟩,⟨Z548,(R u121 (R u93 Z1280 93) 121),Z2415,Z3420⟩,⟨(R u71 Z751 71),(R Z1577 u29 29),Z2625,Z3958⟩⟩,⟨⟨(R u65 Z68 65),(R Z943 u3 3),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨(R u1 Z396 1),Z1128,(R u60 Z2229 60),Z3206⟩,⟨Z581,Z1373,(R Z2482 u110 110),Z3550⟩,⟨Z778,Z1597,(R u60 Z2655 60),Z3987⟩⟩,⟨⟨Z179,(R (R Z992 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨Z467,(R u71 Z1174 71),Z2267,Z3260⟩,⟨(R u93 Z637 93),(R (R Z1446 u90 90) u124 124),(R u121 Z2532 121),Z3666⟩,⟨Z802,Z1651,(R u37 Z2706 37),Z4015⟩⟩,⟨⟨Z287,Z1021,(R u121 (R u106 Z2093 106) 121),(R u57 Z3014 57)⟩,⟨(R Z514 u3 3),Z1219,Z2345,Z3323⟩,⟨Z705,(R u93 Z1535 93),Z2589,Z3821⟩,⟨Z864,(R u106 Z1752 106),Z2771,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,(R Z1842 u164 164),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u7 Z344 7),(R (R Z1102 u30 30) u150 150),(R Z2193 u171 171),(R u121 Z3143 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2430 u103 103),Z3430⟩,⟨Z762,(R u93 Z1582 93),Z2636,Z3965⟩⟩,⟨⟨Z87,Z948,(R u37 Z1907 37),(R u121 Z2930 121)⟩,⟨(R u65 Z424 65),(R u7 Z1143 7),(R u60 Z2240 60),(R Z3210 u110 110)⟩,⟨Z593,Z1388,(R Z2487 u110 110),Z3611⟩,⟨Z787,Z1614,(R u60 Z2662 60),Z3994⟩⟩,⟨⟨Z184,Z999,Z2026,(R u121 Z2977 121)⟩,⟨(R u106 Z479 106),Z1183,(R u37 Z2281 37),Z3293⟩,⟨Z652,(R u93 Z1490 93),Z2554,Z3696⟩,⟨Z811,Z1655,(R u101 Z2732 101),Z4042⟩⟩,⟨⟨Z293,(R (R Z1049 u5 5) u29 29),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨Z522,(R Z1231 u120 120),Z2382,Z3351⟩,⟨(R u7 Z722 7),Z1542,Z2593,Z3854⟩,⟨(R u26 Z873 26),(R u106 Z1756 106),Z2784,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4158 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,Z1852,(R (R Z2855 u103 103) u120 120)⟩,⟨(R u71 Z366 71),Z1115,Z2217,Z3158⟩,⟨Z573,Z1353,Z2439,Z3471⟩,⟨Z770,Z1586,Z2643,Z3974⟩⟩,⟨⟨Z157,Z958,(R u37 Z1911 37),(R u121 Z2934 121)⟩,⟨Z436,(R u71 Z1158 71),(R u106 Z2250 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z597,Z1392,(R u57 Z2497 57),Z3641⟩,⟨Z794,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2677,Z4000⟩⟩,⟨⟨(R Z189 u67 67),Z1006,Z2048,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z493,Z1194,(R u101 Z2320 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z676 u30 30) u142 142),(R u93 Z1496 93),(R (R Z2566 u58 58) u178 178),Z3753⟩,⟨(R Z833 u145 145),Z1712,(R u101 Z2742 101),Z4048⟩⟩,⟨⟨(R u7 Z305 7),(R u93 Z1054 93),(R u106 Z2158 106),(R Z3050 u124 124)⟩,⟨Z535,(R u57 (R u26 Z1239 26) 57),Z2389,Z3382⟩,⟨(R u71 Z736 71),Z1558,Z2607,Z3940⟩,⟨(R u26 Z878 26),Z1773,Z2797,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4164 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1868,(R u57 Z2922 57)⟩,⟨(R u71 Z370 71),Z1123,Z2221,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z577,(R (R Z1363 u28 28) u155 155),(R (R Z2460 u64 64) u176 176),Z3505⟩,⟨Z774,(R u93 Z1591 93),Z2647,Z3979⟩⟩,⟨⟨Z161,Z970,(R u101 Z1932 101),(R u121 Z2938 121)⟩,⟨(R u26 Z452 26),(R u71 Z1167 71),Z2258,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u93 Z628 93),Z1428,(R u121 Z2519 121),Z3651⟩,⟨Z798,Z1641,(R (R Z2698 u120 120) u124 124),Z4010⟩⟩,⟨⟨(R Z269 u5 5),Z1017,Z2064,(R u57 Z3010 57)⟩,⟨Z500,(R Z1206 u56 56),Z2333,Z3318⟩,⟨(R Z701 u110 110),(R u93 Z1528 93),Z2578,Z3757⟩,⟨(R u65 Z849 65),(R (R Z1737 u33 33) u42 42),Z2758,Z4072⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1064 93),(R u106 Z2167 106),(R u57 Z3111 57)⟩,⟨(R Z544 u67 67),(R u121 (R u93 Z1274 93) 121),(R Z2408 u39 39),Z3388⟩,⟨(R u71 Z745 71),Z1563,(R Z2618 u179 179),Z3952⟩,⟨(R u26 Z882 26),Z1799,(R Z2801 u120 120),(R (R Z4143 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449752 ok2449752)
