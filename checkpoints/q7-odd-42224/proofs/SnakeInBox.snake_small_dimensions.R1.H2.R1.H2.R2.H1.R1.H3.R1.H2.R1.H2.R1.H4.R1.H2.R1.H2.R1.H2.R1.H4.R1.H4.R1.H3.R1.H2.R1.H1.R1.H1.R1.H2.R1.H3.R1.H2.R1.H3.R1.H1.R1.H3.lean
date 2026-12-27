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
private def s2292223 : Store4 := (node (node (node (node (node (lf 155653) (lf 10846928735012546469922) (lf 1777813) (lf 3277077)) (node (lf 1302673) (lf 16040583343) (lf 140202833862815) (lf 1106020)) (node (lf 6715326495144419672198) (lf 12752076954) (lf 7047028777) (lf 12214829110)) (node (lf 53328528793629) (lf 56630687899719) (lf 1040503) (lf 53328528793629))) (node (node (lf 2483200005) (lf 216195324652584968) (lf 1777753) (lf 3326257)) (node (lf 11879456905) (lf 106114751783085) (lf 6913040483) (lf 139648178307096)) (node (lf 119307817394327) (lf 12953575607) (lf 7315742765) (lf 1597540)) (node (lf 88521357631641) (lf 128107668906183) (lf 68727664902236) (lf 88521357631641))) (node (node (lf 22541666164741) (lf 1342097980676988962) (lf 119311441666201) (lf 3227987)) (node (lf 1946329107) (lf 3355738132) (lf 61029808365607) (lf 100066832859176)) (node (lf 10671579283) (lf 9371810785588483047582) (lf 15906472108) (lf 1695868)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 140754603065566) (lf 8264866511433774596240))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 68725718491165) (lf 3342703)) (node (lf 30238650343447) (lf 855785096552431766) (lf 57731273498665) (lf 11543371820)) (node (lf 6375596059) (lf 9445602264933595545760) (lf 7449747505) (lf 139653412798566)) (node (lf 2751766533) (lf 1958095) (lf 3293443) (lf 2751766533)))) (node (node (node (lf 1106053) (lf 127004935774371) (lf 52232641470487) (lf 3277079)) (node (lf 1695903) (lf 3288719401) (lf 9371954918371161129118) (lf 85772107743256)) (node (lf 18143619768341) (lf 106115557073053) (lf 7449976939) (lf 12885549120)) (node (lf 18143888220177) (lf 127008023060679) (lf 8523800679) (lf 18143888220177))) (node (node (lf 13221568645) (lf 468400752277356552) (lf 5973401673) (lf 3178821)) (node (lf 14027202705) (lf 106114751766673) (lf 6913024035) (lf 105563585773596)) (node (lf 119309428072601) (lf 106115691372719) (lf 8389501029) (lf 117661166649416)) (node (lf 123705863954585) (lf 1486246157188972620) (lf 8389492828) (lf 123705863954585))) (node (node (lf 40133852274697) (lf 15772000427) (lf 123709622395033) (lf 3244381)) (node (lf 1946329093) (lf 34638307581975) (lf 4353900032388126785574) (lf 11274936360)) (node (lf 88521223397517) (lf 4362584096) (lf 8523735143) (lf 14362116182)) (node (lf 2617548835) (lf 14027432133) (lf 140203706269886) (lf 2617548835))) (node (node (lf 1155085) (lf 4228259887) (lf 53332690034775) (lf 10201653272)) (node (lf 47832447049751) (lf 101717107875993) (lf 7047274569) (lf 11543543852)) (node (lf 3468267126628559306774) (lf 1614019) (lf 60480119504944) (lf 3468267126628559306774)) (node (lf 6778363941) (lf 53331750363153) (lf 3211529) (lf 6778363941)))) (node (node (node (lf 1335443) (lf 127005875298467) (lf 4353854988144777773078) (lf 3195173)) (node (lf 3288473609) (lf 35737416605713) (lf 436900847076180048) (lf 105563317338136)) (node (lf 18143619751945) (lf 69823350956087) (lf 4501501009324950700074) (lf 12885721152)) (node (lf 53328528777233) (lf 1646665) (lf 7986798647) (lf 53328528777233))) (node (node (lf 13221798021) (lf 97318121824393) (lf 53332287234073) (lf 3342663)) (node (lf 5570207763) (lf 417827) (lf 486445941139456036) (lf 13892812828)) (node (lf 7969822186296669536392) (lf 140200686117023) (lf 8389500973) (lf 13422788680)) (node (lf 123705863938201) (lf 1794243) (lf 572024230805094494) (lf 123705863938201))) (node (node (lf 9740205143287027277828) (lf 486415151055323148) (lf 14967070875) (lf 3244383)) (node (lf 10537312403) (lf 531454995955236886) (lf 130857454854310) (lf 11275108392)) (node (lf 846764701413228684) (lf 141300197744829) (lf 69826438291503) (lf 15033204832)) (node (lf 1351717) (lf 1695823) (lf 17248813248) (lf 1351717))) (node (node (lf 95118293049477) (lf 7449468967) (lf 53332690001951) (lf 12214919222)) (node (lf 87421443301523) (lf 101717040758936) (lf 7047258185) (lf 105565330604086)) (node (lf 10671579287) (lf 55530236715013) (lf 974899) (lf 10671579287)) (node (lf 95119098552453) (lf 123709085556937) (lf 3211535) (lf 95119098552453)))) (node (node (node (lf 1089541) (lf 26940786663461) (lf 999917878962077846) (lf 3326247)) (node (lf 5436219409) (lf 3288670225) (lf 1013431976446263456) (lf 123155503644696)) (node (lf 396334361072549896) (lf 69823216672799) (lf 130857723322538) (lf 13423370312)) (node (lf 53330676293657) (lf 3837319124235667931144) (lf 8389615707) (lf 53330676293657))) (node (node (lf 1368199) (lf 8560081976655523119240) (lf 14564384969) (lf 3260747)) (node (lf 10403111059) (lf 3422855189) (lf 1892455) (lf 126454307012636)) (node (lf 120407194837147) (lf 17114325167) (lf 68726792233005) (lf 819279)) (node (lf 106113677861009) (lf 1679437) (lf 572022031244836926) (lf 106113677861009))) (node (node (lf 110510650499205) (lf 130303739076749) (lf 68725718605853) (lf 3195245)) (node (lf 10537312389) (lf 855785096552431766) (lf 1908841) (lf 100067101294636)) (node (lf 2214846487) (lf 141300197728433) (lf 1076488969238724782) (lf 15435874404)) (node (lf 6778298403) (lf 909391) (lf 3227907) (lf 6778298403))) (node (node (lf 253969) (lf 11745452199) (lf 105784551419033653416149022) (lf 1105999)) (node (lf 118208171548823) (lf 12752224426) (lf 57731139051561) (lf 117659958689846)) (node (lf 14966579351) (lf 13490495621) (lf 811091) (lf 14966579351)) (node (lf 56628003282983) (lf 941365585509941392) (lf 3326223) (lf 56628003282983))))) (node (node (node (node (lf 286725) (lf 10847144907794660253730) (lf 14497120404) (lf 3326229)) (node (lf 1433745) (lf 1450033) (lf 140202699612375) (lf 15436144742)) (node (lf 7895918115861830975622) (lf 12953559213) (lf 128108608430249) (lf 139650191573046)) (node (lf 35736342749209) (lf 1468220762757857351) (lf 974951) (lf 35736342749209))) (node (node (lf 4630683653) (lf 468400752277372964) (lf 53332287348809) (lf 3277119)) (node (lf 14026940553) (lf 106114751783081) (lf 7181475939) (lf 92369446043676)) (node (lf 119307280507017) (lf 12953575599) (lf 68726792478821) (lf 15436636262)) (node (lf 106113677910173) (lf 114912455598217) (lf 8389607532) (lf 106113677910173))) (node (node (lf 40133852209157) (lf 1342130966160039970) (lf 15101272265) (lf 3277139)) (node (lf 15944596496389) (lf 294932) (lf 61029808136231) (lf 105564391079976)) (node (lf 981871590655615122) (lf 1581121) (lf 1957999) (lf 17046683727)) (node (lf 8265006124671624773776) (lf 7315497029) (lf 140754603065534) (lf 8265006124671624773776))) (node (node (lf 110511187435657) (lf 8707709976289488437388) (lf 12839366271999406604316) (lf 3252619)) (node (lf 47830836387863) (lf 104465886920854) (lf 860263) (lf 13892943916)) (node (lf 4228112407) (lf 9445602264933595480224) (lf 7315529777) (lf 17046683772)) (node (lf 6778331173) (lf 53331750395977) (lf 3326211) (lf 6778331173)))) (node (node (node (lf 1597573) (lf 100617059377319) (lf 47834326425623) (lf 3178785)) (node (lf 927837191354318982) (lf 4362477615) (lf 1843297) (lf 92369177608216)) (node (lf 13745439023113) (lf 1564735) (lf 7315742763) (lf 13893107776)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 8523800663) (lf 35736342732825))) (node (node (lf 11074117765) (lf 97318121824421) (lf 48934106505241) (lf 3227973)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 59930162520101) (lf 13087506460)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 7315693645) (lf 123158724870216)) (node (lf 123708011454623) (lf 1679555) (lf 2089087) (lf 123708011454623))) (node (node (lf 40134926016521) (lf 1053937981860438178) (lf 1008925627905540248) (lf 3277149)) (node (lf 10182728842672787832836) (lf 279253416822489110) (lf 4353927054535982366758) (lf 13892911144)) (node (lf 6936696433977169445004) (lf 35738289045536) (lf 7449927727) (lf 126458199326806)) (node (lf 11208532131) (lf 15906513101) (lf 141304358772929) (lf 11208532131))) (node (node (lf 86321394720901) (lf 7449485359) (lf 69825498701915) (lf 10470088732)) (node (lf 10256632915856673923090) (lf 106115288604825) (lf 7047274537) (lf 126455380754476)) (node (lf 10805829787) (lf 1630403) (lf 59380607877168) (lf 10805829787)) (node (lf 6778298373) (lf 5436416017) (lf 3227913) (lf 6778298373)))) (node (node (node (lf 1597587) (lf 127005875364007) (lf 4353827965996922093590) (lf 3211559)) (node (lf 5435957257) (lf 4362477613) (lf 436900847076180000) (lf 13087473688)) (node (lf 144128933447761928) (lf 69823350956079) (lf 16040960235) (lf 126456722931776)) (node (lf 53330676293661) (lf 40136939708425) (lf 7986667575) (lf 53330676293661))) (node (node (lf 7231862348606289805445) (lf 101716168335497) (lf 6510288921) (lf 3162443)) (node (lf 3422740499) (lf 417811) (lf 468429893160960036) (lf 117658213859356)) (node (lf 7969822190145161576584) (lf 12819292335) (lf 7315497005) (lf 139651399532616)) (node (lf 106113677893777) (lf 1925315) (lf 572024230805094462) (lf 106113677893777))) (node (node (lf 9740205152083120300036) (lf 486415151055273996) (lf 14899962010) (lf 3277151)) (node (lf 86321931657349) (lf 531458844581478422) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 846763051944411276) (lf 106115691389089) (lf 110621361574202983892762670) (lf 126458870415456)) (node (lf 2751766563) (lf 663631) (lf 3162371) (lf 2751766563))) (node (node (lf 112710479093893) (lf 7449600047) (lf 69825498701855) (lf 12886007872)) (node (lf 100615582834835) (lf 105565532782744) (lf 7047258153) (lf 13087719478)) (node (lf 12819095707) (lf 1459208065542299652) (lf 1007715) (lf 12819095707)) (node (lf 1368103) (lf 123709085556881) (lf 3244303) (lf 1368103)))) (node (node (node (lf 1409359877) (lf 22542605918217) (lf 122060287959190) (lf 3195179)) (node (lf 10805715085) (lf 4362477585) (lf 1153045214564909216) (lf 10201366552)) (node (lf 396334361072533512) (lf 11732417495893667069982) (lf 1941613) (lf 1597519)) (node (lf 53330676293649) (lf 3837319128084159971336) (lf 8523833451) (lf 53330676293649))) (node (node (lf 1630343) (lf 8560118005452542083208) (lf 14564384921) (lf 3293515)) (node (lf 84672462880915) (lf 3355738132) (lf 61029942616135) (lf 10469998620)) (node (lf 10537361555) (lf 17114325151) (lf 110016824868412175078228012) (lf 1695844)) (node (lf 123705863905425) (lf 5436448837) (lf 141304358887647) (lf 123705863905425))) (node (node (lf 92919001325701) (lf 6936768500368374268044) (lf 68725987057741) (lf 3211631)) (node (lf 1237015) (lf 104465954168998) (lf 7047274597) (lf 105564659515436)) (node (lf 4228128799) (lf 141300197695649) (lf 1144045712428351662) (lf 1015908)) (node (lf 3020234789) (lf 1712335) (lf 3252619) (lf 3020234789))) (node (node (lf 385041) (lf 12819226795) (lf 105785658223678075989245982) (lf 1695879)) (node (lf 118209782161559) (lf 12752224410) (lf 860233) (lf 123157516910646)) (node (lf 14966841503) (lf 13758931077) (lf 811059) (lf 14966841503)) (node (lf 56628540153895) (lf 6107619411) (lf 3178773) (lf 56628540153895))))) (node (node (node (node (lf 286739) (lf 10847144912193109418018) (lf 1761367) (lf 3211543)) (node (lf 1302663) (lf 35737416622125) (lf 140202699579551) (lf 1106044)) (node (lf 7896026205551422750854) (lf 12953559197) (lf 15638249672) (lf 13087801408)) (node (lf 53328528793625) (lf 1468229558850879559) (lf 974935) (lf 53328528793625))) (node (node (lf 4630814725) (lf 468396903785332744) (lf 6510288983) (lf 3309887)) (node (lf 11879587985) (lf 106114751766697) (lf 6778806307) (lf 94568469331996)) (node (lf 101715631349909) (lf 12953575583) (lf 59930565189677) (lf 1597564)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 8389607516) (lf 123705863954589))) (node (node (lf 40134925950981) (lf 11745468587) (lf 15101272217) (lf 3178845)) (node (lf 1946361877) (lf 1499191) (lf 4353927054535982596166) (lf 13087604776)) (node (lf 1286173) (lf 35738356162593) (lf 7449960551) (lf 17047347326)) (node (lf 8265006124671624741008) (lf 7315628109) (lf 140754602934462) (lf 8265006124671624741008))) (node (node (lf 110512261177481) (lf 1433647) (lf 12839492372788972978204) (lf 3187075)) (node (lf 47832447000599) (lf 106115288719529) (lf 7047274569) (lf 117659287601196)) (node (lf 6375596055) (lf 9445602264933327044768) (lf 60480388137040) (lf 6375596055)) (node (lf 55528088969221) (lf 6510223437) (lf 3350935) (lf 55528088969221)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 52232641372183) (lf 3244321)) (node (lf 1187857) (lf 35737416605737) (lf 53332690051105) (lf 94568200896536)) (node (lf 48929945346069) (lf 35738356211759) (lf 7449960547) (lf 117660629778496)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 8523800631) (lf 53328528777241))) (node (node (lf 13221601413) (lf 92919941079177) (lf 5973401625) (lf 3211591)) (node (lf 1204243) (lf 797232803100295312) (lf 59930162274341) (lf 109961632350236)) (node (lf 7969714099905612644488) (lf 140200686117047) (lf 7315693613) (lf 13422592072)) (node (lf 88521223381137) (lf 1794253) (lf 69827243663423) (lf 88521223381137))) (node (node (lf 40134926082057) (lf 1417261) (lf 6376104027) (lf 3342685)) (node (lf 86321931657363) (lf 531458844581576742) (lf 131407277777095) (lf 117659019165736)) (node (lf 720662262378037388) (lf 4362469408) (lf 8523735087) (lf 14362312790)) (node (lf 11476983971) (lf 13758931085) (lf 17249059040) (lf 11476983971))) (node (node (lf 95117487743109) (lf 4228243499) (lf 53332690034719) (lf 11275395112)) (node (lf 10256777031044749778962) (lf 105565532897448) (lf 57731273269289) (lf 11543740460)) (node (lf 10805829783) (lf 1613893) (lf 1007735) (lf 10805829783)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 3326217) (lf 88255274378863047984037892)))) (node (node (node (lf 1597603) (lf 8486285992611741450374) (lf 4353854988144777674774) (lf 3227943)) (node (lf 3288604689) (lf 35737416572945) (lf 436900846807679008) (lf 109961363914776)) (node (lf 396334361072549908) (lf 69823350956063) (lf 15906726059) (lf 12885917760)) (node (lf 35736342700049) (lf 44535120453641) (lf 8523849851) (lf 35736342700049))) (node (node (lf 1122439) (lf 6789194545579406164104) (lf 5973286937) (lf 3195211)) (node (lf 5570224147) (lf 3691405347) (lf 486444291670442020) (lf 123155772080156)) (node (lf 7969822190145161560200) (lf 12819292319) (lf 68726792429645) (lf 14362001487)) (node (lf 123705863938193) (lf 1925339) (lf 572024230804963390) (lf 123705863938193))) (node (node (lf 84122371432581) (lf 97318390292621) (lf 68725987057755) (lf 3318163)) (node (lf 10537345173) (lf 105015777091735) (lf 127558852591782) (lf 11275305000)) (node (lf 846764701413179532) (lf 141300197744817) (lf 140203773485287) (lf 15033401440)) (node (lf 55528088969251) (lf 647239) (lf 3187075) (lf 55528088969251))) (node (node (lf 112711552966797) (lf 12819243183) (lf 69825364451415) (lf 1597575)) (node (lf 118207768879251) (lf 12684976283) (lf 7047258185) (lf 12214460470)) (node (lf 14966579355) (lf 1459221259950268420) (lf 1007699) (lf 14966579355)) (node (lf 30239321546787) (lf 123709085524113) (lf 3260687) (lf 30239321546787)))) (node (node (node (lf 2483101701) (lf 26940786663433) (lf 118761685827734) (lf 3178801)) (node (lf 14026940557) (lf 91880723694654925561987088) (lf 9445746397715736690848) (lf 126454038577176)) (node (lf 101715094462613) (lf 11732696719620923834398) (lf 7315742821) (lf 14362894422)) (node (lf 87045020344130017658339344) (lf 3837319128084159954952) (lf 8523833435) (lf 87045020344130017658339344))) (node (node (lf 1122313) (lf 8560118009301034123400) (lf 123709622509769) (lf 3342667)) (node (lf 1220629) (lf 409636) (lf 57731273252903) (lf 139648446742556)) (node (lf 120407060603027) (lf 140200551833775) (lf 15906717900) (lf 15435874383)) (node (lf 123708011454617) (lf 6241787981) (lf 141304358756543) (lf 123708011454617))) (node (node (lf 110511187370117) (lf 8707709976289488486564) (lf 53332555702301) (lf 3244399)) (node (lf 30238247673875) (lf 104465954168982) (lf 7047274597) (lf 13087637548)) (node (lf 6375612447) (lf 7121298999747529801888) (lf 7449976913) (lf 17046683748)) (node (lf 24741763391493) (lf 1695943) (lf 3260675) (lf 24741763391493))) (node (node (lf 1216014783430770704) (lf 16040452267) (lf 140202833862875) (lf 14362402902)) (node (lf 118209782145171) (lf 104466222497946) (lf 860201) (lf 12214632502)) (node (lf 1318945) (lf 918844288368394372) (lf 679987) (lf 1318945)) (node (lf 56628540137507) (lf 5839151123) (lf 3195157) (lf 56628540137507))))) (node (node (node (node (lf 141839281831940) (lf 100616656707747) (lf 52232641470535) (lf 3227927)) (node (lf 1433759) (lf 35737416622121) (lf 8265145767599913156766) (lf 17046757502)) (node (lf 1253401) (lf 12684992669) (lf 15638003880) (lf 109964048269376)) (node (lf 53330676293663) (lf 1468229559387799623) (lf 974903) (lf 53330676293663))) (node (node (lf 10000343173) (lf 468400752277372936) (lf 53332287348761) (lf 3350935)) (node (lf 14027071633) (lf 97318390276241) (lf 7181492323) (lf 100066027552796)) (node (lf 119307280490633) (lf 17114341567) (lf 68726792478765) (lf 17047249022)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 68727664902236) (lf 106113677910169))) (node (node (lf 22541666230281) (lf 11611234467) (lf 14564270233) (lf 3195229)) (node (lf 1677893637) (lf 34638307680279) (lf 4353927054535982596134) (lf 109962437656616)) (node (lf 88521223397525) (lf 4362584112) (lf 8523735147) (lf 123159664394326)) (node (lf 1335331) (lf 6241755149) (lf 1153061708313116862) (lf 1335331))) (node (node (lf 110512261243017) (lf 3288719399) (lf 1826911) (lf 3219847)) (node (lf 47832446984211) (lf 106115288719513) (lf 7047274537) (lf 123156845821996)) (node (lf 6375858207) (lf 9445602263833815416992) (lf 60480388137008) (lf 6375858207)) (node (lf 3020201989) (lf 6510223433) (lf 3178761) (lf 3020201989)))) (node (node (node (lf 1335431) (lf 127005875314855) (lf 4353854988144777773126) (lf 3178789)) (node (lf 2214731785) (lf 3288703017) (lf 53332555735073) (lf 100065759117336)) (node (lf 18143619768329) (lf 35738356211743) (lf 8255299691) (lf 123158187999296)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 7986798679) (lf 35736342732817))) (node (node (lf 11074183301) (lf 128104447402149) (lf 6510288969) (lf 3227975)) (node (lf 1543675923) (lf 450611) (lf 486445941139456068) (lf 10469629980)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 8389501005) (lf 126457259802696)) (node (lf 106113677893785) (lf 1925325) (lf 69826438225983) (lf 106113677893785))) (node (node (lf 9740061028098951421956) (lf 216197523944275980) (lf 6241869907) (lf 3211615)) (node (lf 10268876947) (lf 531458844581576726) (lf 130857454854342) (lf 123156577386536)) (node (lf 846764701413228692) (lf 106115691421873) (lf 69826438324327) (lf 139652339056726)) (node (lf 93469629776035) (lf 1062963875027648652) (lf 17249059008) (lf 93469629776035))) (node (node (lf 95118293082253) (lf 4228243495) (lf 69825498701911) (lf 11543830572)) (node (lf 10256777044239291965458) (lf 105565532897432) (lf 860261) (lf 139649520484396)) (node (lf 12819112095) (lf 55530505183301) (lf 974947) (lf 12819112095)) (node (lf 95119098552483) (lf 101553310987325458780586000) (lf 3162383) (lf 95119098552483)))) (node (node (node (lf 873787397950718084) (lf 1384489) (lf 122060287959238) (lf 3309863)) (node (lf 5436088337) (lf 4362477609) (lf 436899747296051232) (lf 117657945423896)) (node (lf 396330512580509704) (lf 69823216672815) (lf 16040943787) (lf 139650862661696)) (node (lf 53328528744465) (lf 3837319128084159971396) (lf 8389615723) (lf 53328528744465))) (node (node (lf 1237127) (lf 8560118009301034123428) (lf 15101272279) (lf 3244363)) (node (lf 10134659219) (lf 3691405331) (lf 486445941139210276) (lf 10469802012)) (node (lf 10671595675) (lf 17114325175) (lf 68726792429613) (lf 15033172047)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 572024230268092478) (lf 123708011454621))) (node (node (lf 92918464454789) (lf 130303739125925) (lf 53332555816989) (lf 3342687)) (node (lf 10268876933) (lf 105015642742935) (lf 130857387475110) (lf 139649252048936)) (node (lf 1302559) (lf 141300197744801) (lf 140203773452463) (lf 139653010145376)) (node (lf 3020202019) (lf 778319) (lf 3195139) (lf 3020202019))) (node (node (lf 918828891648401540) (lf 16040468655) (lf 69825364418591) (lf 13422878792)) (node (lf 100615985504407) (lf 12819194011) (lf 7047258153) (lf 13893025846)) (node (lf 12819095703) (lf 13758963909) (lf 1007667) (lf 12819095703)) (node (lf 30239724216359) (lf 1008921229322191048) (lf 3293455) (lf 30239724216359)))) (node (node (node (lf 4630585349) (lf 26940786647049) (lf 122060220711062) (lf 3211569)) (node (lf 10805715081) (lf 97318524526761) (lf 1153045214162190496) (lf 10201563160)) (node (lf 88520954929289) (lf 11732696719070564040734) (lf 8389501035) (lf 15033983072)) (node (lf 87046200935750735069642768) (lf 114912455614661) (lf 68727732019293) (lf 87046200935750735069642768))) (node (node (lf 22541129293829) (lf 8560118009301034107016) (lf 123709622509721) (lf 3342673)) (node (lf 1677893651) (lf 409620) (lf 61029808365639) (lf 94569274638376)) (node (lf 14698127515) (lf 140200551833759) (lf 15906717868) (lf 1015887)) (node (lf 123708011454609) (lf 7315529805) (lf 140203773386943) (lf 123708011454609))) (node (node (lf 110512261111941) (lf 8707655931444491223180) (lf 68725987057693) (lf 3285391)) (node (lf 47830433718291) (lf 101167352037526) (lf 57731273498697) (lf 109962706092076)) (node (lf 2080595991) (lf 9445602264933595545776) (lf 7449976881) (lf 15436054630)) (node (lf 55528357437477) (lf 1827023) (lf 3285391) (lf 55528357437477))) (node (node (lf 1187975) (lf 12819226791) (lf 140202833862871) (lf 15033491552)) (node (lf 118209782210711) (lf 12617859226) (lf 7047028777) (lf 126456051843126)) (node (lf 35736342749213) (lf 1630279) (lf 549504032302579762) (lf 35736342749213)) (node (lf 56628540203047) (lf 1522266157846519826) (lf 3227925) (lf 56628540203047))))))
set_option maxRecDepth 524288 in
private def p2292223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ec1d4407d8bee01f22f7c5ef00f917862f9807c800f178400345dd8bba001a3ebc3070fe91dc617487d68a17164c3b840898112142a3b9c5910ee50176223805c90071374401438b86d60e2a3dbc2e50f6d154e1ec855288f70f5c23d447987ae11e21f7c3d307dd0fe619b85c887b70f6c1fc43f787b60fda081c0370205041601b8104842b00e410a455987c21562244c3df09110df61b4837c8ab70f842ad448787be121a1c7c36b071d0e361b5838c910309f444047f987be1fe2080c0370201235e2a488d58942131a469c5cb06c923462e5847f093517d62fa807c9003001c4008604902b0acc15881e10bb10c6e40a831a919f039416845d78bae001a466c05704691ef62a485b2814b02943de48cb8af612c2464c0fd05b9174e00381ed0ba6199430748c7896215ec16048c5854e022a461c24705f1230607f82dc883303ec20c48bf811622f601b803905b122ee18388b984920be245bc68b03c61a6a457c8af059d182e305807c916b01f40ce860b8bde199430548b383f6152426548b184c6145412d461183da184c3338610915f036c09748ad81b622ae01e812c91530c7440ac81500f917d632f85f49077160441d48a783c61ba23c8c2af0f2122962c285870df1228e181832706c522860f18802913f0abc3c7489d8a5216a244dc0f508351f5e16e82db01ee1f5a44cc20b05b520ae2c0882a912f036c208432986560ca4045489583d2076c368489383b621823dac2ab0f690cfe19e833f011522461f3856a911f1fcc3cb488d8a6216a2445c5950b4922263f982be910f1df4096488581b6220e233841a9103145c125487f83de091c12d487d848e073a43dc3fb08d2103a43cc5950b6921ce03788728feb1fc43fa8873835a055231bc70f084a1c24388852910e60f9c1f284ef0c6e168a43bc6650ba6001a31bc5730b32165c25884af075207ac31b887586e618ae331862a90e71c44294870f0ba2161427785650a8621cc248849508be168c2b9857510ea12c425784110046076405781090bf521d62bb82be90e7119c23785c10e2d17ae33185ea8f730b943dc487188be169231ec63d075121be0f184f3045121b60f982e290d70abc168486987d20e6a3ddc2df05ba09fc3dd486786160b8a432c1d10469218e25384a90efd216601e885890c30abc15e485f81c203742ed485d83c61e0242dc467083d21660f9822690af078c3ae485581ca164c167485383661f02428c3810991213e15482a10115187614e861d00f920be218882e909b0a4c1a645f18be201f215dc1e30575212e1c0884989421312423c28d069921160f487ac9087083c16d484183260d3241fc3e7092d20f607e82de9077161c38148398c6e0ea241bc18b069120d607d841c906703ec16e483186160b6a417c18d105b013408d482b8b061d82414c0fb104f0ba416e411f823e08d2325c20705b507760ee82288c73192c2efc3a90bbe18e2412c04d086a045a2d3c5a7104715cc258482189fe0f9c1cd481f81f60b7a3c8c5910f21207625885730b45206e27081fb044513b60fd84ed0449206619082fa902f06e415582eb06c90c7e03e831f102b17d432f8622902714a42d145fb800e032c2e986650bf5204607b808a901f05f41a4480d855e0b3a405c2af0f29202618885b4900f02f43c24633841e135202ec05d06f20e9a2eac5d50c660ea2402c0fb0fa1200e25084b09003199c2eb438b871e140c1c547ff85f611442e447fd8b2a168a3fdc5090a1a12ba3fcc17508a212222dcc39901260e5a2dbc5b90ada16da3fbc5710aee16d23fac06f0fe11fce2bb85a48fe31fac0458137066a0bea3f5c2450fd51fbe2a485648fdb04ec05d46358c6a0ea23f5c33305f11e2e19c878a8fd311fc2e247e783de08d23f2c09106991f8e12382fe8fc306c409647c186461f023eac46f0b69142e0b5816f85f60bfc0b787d484a70cdc16e424f84160ccc16c4243849e094c28582428fbf0fc424f47dd865e0cc404547db847a072c11f47d986420b723ebc20b01151f5613d808a8fa7160c2c286d307121b323e8c38908391f3e2ca85370b451f3610382de8f97081c11a47c9865a170a3e3c01706d20dac1d347c58b0e1f0e15782cc8f830c9404547b984161ee23dfc20705b11ef613a87bb82de022a3dcc32905b11ede151820b04791ed6151808a8f670c9c17d47b1837a04b23d7c447019e04c230dc6670c351eb625084dd09651eae38881bd0ea11ea60ba81428f4f01f41d485f10cce18d2080c171017204023d2c18b06991e8e0fd84c68f4301f402985ef0cca179a3cfc13705f51e762c884c70af60b422fcc6310bcb01f42f285f88f37117c249479983a20af23cbc1db05791e560f482bc8f2706ac0df808a8f2307ec16647778b221dda3c7c1e305791e360cc83488f170cec045478983260d223c3c1df0961176e003807d0bae199c2f845d9800e176c2ec4785855e0afa3c1c0db059d1e0615782c08eff001c1d485d90cc618da3bec0bd057d1dee14183468bc7001c2f285e28c3b17bc332861c8ef306d40d2808a87670ecc00b477783f6131c2bd82cc8eeb164c072842708251dce0ff854b098d1dc60748471061e1dbe208857d059d1db61f2845d092d1dae22b846909251da63b48425085e1ca23b4c74708521caa3b3c4ef09c61d623b2c293068d) (ReplayFast.packedGroup 6 0x279e157893693cb072415e48e1861e238422a845b1355278e2cb85270b4523862d285a90b3223824f0c2af10a9277e14d88e18a5e23824eec3810829276e0cb811893af07dc0fa85da88571644072842b0702275a4ecc2b50be1275e168857d0825254e4a9811893ab0ad416849d3862216343e149c9855e27241a349d181aa100a4e7c455139b16642d249cb8b4a168c1e284551071272616682190579271e1a3834d12ea0c344e2c19b0f4d270e14a819b0699270623884690f4d26fe2b984ae937b0b0c15e89bb818e1c724dcc5f10bc2175c38e80bf057d232e46582bc914314a4450499b933612ba4dbc523107126d605383a49367078c25b451189e6078c1114241848214424d8c1d1058526be0e880bd058526b618983150f4d26a628f89a893570a2c47087a71353165c2d149a78a9a151c3d348158586205415f49a583e6132a4d1c4e50a9615a24d0c0af01d5267e27283810735267626d85890a92212246bc4db11ad212e2c585491095266e2b985a09333008c2fd499788de11c418f499584220b8a4c9c3e7092926463de85730989262e2cd898a922f147448b498f86e21c724c6c5490f7a16dc2cd88fe931716743d34989850608d24c3c579098926162ce85b091f30fb447c498381ca109c42a89818afa1042417c0c5105d25fe1c084c492fb0f9c27f856892f714b42b3497983660aac1b3497786020be4182814292eb0c3c4b9c187069125c616882cd0bba058c30480ec92df18b41c1424b84f2092a4b6c1eb058125ae09d82fa92d316344b4424b839a092a4b4c2af06220b3a4b3c3830c5e20e22fcc4c7098a07e42fc838281870104061811a902315dc2d9478785ce0ca416d82dd04262042292c5250f0d25961fd83fd0efd038e07180df0bb50ad615a82b70bad258e23f841692c311bc248495f8b1611bc2d8495d8a62168a4adc0fd0fa11436286857e8f0f128c3c34959870e0e6a4abc27104d6088a4aac5790991129641c84a50bb1254e164822692a30a1c1898346929f186c2f8494d84e61e9a077c0ef0231252e14a8195832a0d3231cc35d1182213a231c63908c5252619682dc928f14bc2d04945821608920eac4a503a9250e37087a683bb01040ee48ef859a23bc1674941832a17820f2c04103ca08a249fc071006524f60c183489277063408a465b8cb6154a49cc741002a002c0098674926f031415f4189808e062408d493583320d32499c28f052e1b6a498c319062e17c2463c1e3118d07560ea84b0925f058c08a492d861621b2495c19912530a5c1a64927852e0d1a492c223003a089a491c04d044911b6236849292430f4c1ec856886970a5c1a5491f87a60f5c24a491d851201341f3822704e215a248dc80101dd24660ad815d0b6924561ec83d70b611b2e3658914922f14ac41c4915801600540098642922718c41c349118a9216242d8490f8a3a128c258490d830a0452479c00b11e5229e0ed88a69217076c161490986260c542f045138a261562483c36d096509de13b8558920b150c2b347d58b161f523dec5890f79240e2f0862f070924062c881fb09c2128426448ff88d611cc3d348fd808e065c08d48fb809a13fc11448f7801623da47cc3e50f4d23de00980150c8123d614683469043013441048f3802a004c32c48ef83ee23ba478c0e50e1923be0fa885e91db0f542fc838691d70a4c2b542ad81020ab2474c1df0451239e3a884f70d9d04160b880b902092396183806f04b5238e39b85da91c30a2c28f87a6846707cc16880db025a08cc09746578b2a21e41a483470b4a05742268479012a179432b48df8aaa146246ec6270bb5236e24f85bd093122fe153829f117d236612381ef040e073a415c0cf01e603c4095824f00c2022a3fac32106060b9c1ae884f01ee0b723f8c2a505d60d72393c0310a7a098a392c66b085a198a391c757084a1d3a390c7210d3210d43954721886610bc34a471f866e0c0238ec2b10566176238dc581105608443234719866e0be2382c05701550a8618182a105521c12078c0f1028202ea382c7c1011604dc17e46f38b52168c22c84610b2e20e236ec135025610ec08246c58d46183e0f186b683db21dc2ec860f107214d40f646ab8e160924005870b048e092400986648d270c1c3f8467b885e20fa044c0850111005e33f80168ceb1a14362466b8cd21a4a333c6710d55199633986668cc719f4332465f8d06198a32cc66b0cbd195634086588c8f1a1c32a46438cda191a320c66f0c850f7633b864087170f741c543b78cf60eda313c6790c4d0dae01d836a871f0f741c7438d87ba0e321c3c3d5070d0e161ea838487070f541c143b78cea0eda00ac015076d002e00583b68027004c1db40178e3e005a362c725002d1a4e34980168d571bcc00b46678e0a005a332c71d002d198e39180168cbf1aac00b46598e42005a32ac727002d191e36280168c871b7400b46418e32005a313c71b002d0ec61d8801686d70dac00b43ab8756005a1b4c369002d188631386208c33189c30c46038c4e180a2f6c6270bd90ea632a83a880fb195403e40078caa001a2eec65f0bb90ffe33183fe8c2b198c30a46078cc6181a2ffc6630bfd18be331862e8c6b199c31a45d78cce175a31dc6670cb117f633386468bef199c2fe45ef8cca17ba1ffc64107fd17ce32183fe8753)) (q (ReplayFast.packedGroup 6 0x6cc3c080bd02a9173e123855b08020964183800f014a05544d781ce8ab7100418580a9079e09641a58307001e091c0f981cb0422096c14182a10a221c4437e85871391100618388c284b30c1c12c88c2879f082443e434b801e091c1a586d5060e091c130825b0a3607441e787fd0dad0f3e38c8aae86970c1c14182a10d860be4140c30b068d02a618380a9118509d6130825b0a36074425840a984b20d2c2ad8307048e02a4130825b0a360744429832102aa02f455987810e0228cc37e40a9879e0c1c007824704b2029413a82a1050205cc04580a90ba2173c46d840102a9156e12c8307001e21fc15380a504ea2aa414043cf84b20c1c007834b050205cc1e788c510fd0f3e12c8307001e091c1e781d104b60a0c150830b0ab60d1c361455b8616078c28c43cf84b20d2c1408173001e2394183800f048e096428d826105420c2c1e786d10a33249c38843cf860e003c3f1824704b20d2c140851b04c205cc13a808b01522a9c18585290daa1d7c250879109661c041b687190ab614641e7801491cb214c42788e490a70c2c4298337155a1b4440186d2955b2ab44938ab095671e0437f4aad955a1b52429cab310a62ad44938712956b28fc55d48e5860e0c843e0836705e2035443948538eb6200c3af434b860e003c1238259014a239412d81d110a605f41858ab7066e0d2c557c8610d810d2e55a8ab906962aba55bc17d06162acc55c8ab71577249c38b4ab986961c5255bcab3147e2ad61a5871295671b4436a8a330da52ac63898aaf91421c42556c715052e1b54380875b10361d7a555c2970d9d0d062ca87d485030c1c0a84259848e003c3f1830700ea01bc00a87c10f160bfc0b98693068209ec14082590a312396123800f060e07bc47282ff04f62aa60b9808a954f2a9c27984e70eb12a9e36884db0da513fe27984ff0e592a962b685a290d3012c4344aa381921c723f1c307027e1f8a2aec59d08d616c42ae8490954313f402688fb044a200c25b81d505120dc42eb861304092a7e19382f8953b0c8c17e4a9b8a361ff254cc0bd152f07a41614a9580e2098a549c5b504e616c2548c24504b52a3e09f82fa951b145417c406b836601ac0aa4a8b83c607b2544c1e30aee0af2543c535150b116c2d44a838b2a28843fe85a50a6a2a0622a87a693770b0c15e89bb14ad23a60f081d30bb1182e17382dc833f182c0cf487d83de21f227cc4f911d129fe157859103f60b4253ec30705f529ee09f815288a704fc2294a7989de15a253bc2eb00c204aa53ac04713b51c9e1bd872694a30124528482b801a20aa2a0c0390076134a29fc53f075e15024d5c29b1355235e2c788d68e4f00b43934a51886221a22c5c58b14a1265e1eb8996934f0f644d348f987a623e24e0c3d713811dbe2c9876e9307164c4c1491d89fe2472415c2e9105523fe1eb88fe930f163c4c3496787ae259a0b8c2e502e1298e1728a629143139c45048f78e861e9a3ddca470f75212e26d884a919b0a9c466471b8e3620ea044c08101111b8e37188f681e3033c078438b80760e2a1c7c03b071d0e3601d838c94e70c1c0aa814f00e204ec3234a678e8a002c5334a71839a08524ecc04700822762537c24505f129b612482fe94d7006c2fd442781ca109c49d4a6986e207ac2594a678e8a0054009864687b7008406543c987920f6a12bc06d0062095c1e744e589ca0e044c3c9870825299619082da919b07c4466496788de11ac4b34a6394ba25e419448c1865223040454a6184160ccc16d4a5f82060b7252ec35f06c20a8c4f64a2589ca1524512441f81fa107a52dc3e90336125a52cc3e909292146183813b02a5137e26f84a110a1295e51089ca94ab0fa41ce4a5386de0dc43bf4a5188de1f542ba840e82ef0b7c0bb82da949f16542d84a4d866e170a525c52d149307a4401498983a22622523c03700720b7a522c2a700ae07c411f495592aa104a521c1d70bb128de29887fc820702e4081417186420c1416e82db041628dc155808b02e22062520c54912bd15462c483130aa216ca51fc5950f7928f638682930dc928ee38982930dd528e638882930dd128de18289ed06b928d6190835e946714a44014a3188e616d2517c58911ad28b625084db098d040e0b88102874313441d084d69457031c021811a945311f42e24a27825e009c09946378e1a18dc38a40a1846e028411d48c584ea2312479c59510e11ac635888f2944b0e042c5846f098a15cc2d848098b02202213fc04d0862046a13dc27b04fe073a511c1e3056602fc1604a218b2e148c2d14a1f8a6e07a44654a1d88ae11ac24945f3907217cc2cd857e94370f9c24844a589461292170c0f705c1286607987ae942f03ec21d841c942b2224509c1d903d603040f64a1188be031444449cd88b227324dbc2c3057a0304064857705621fcc2ec85a308b211844db4a0f83d214dc506c2bd141715dc2d1487788ae11ac248462990ee18a41b94a098a521ff2483c9070805281e2ab832f0b8528161c4896294070ba407b8132940304d40b6813093ff18542f049fd84d6099c26349fb841e0ba416d49f98af61e3a4f8c1d903d61c744f849f781820afa4fac2bd0af612ca4f9c1d90bb127c615f80c10bad27b60d989ec93df15d420849ed8346022a4f5c091012615aa4dfc9bf0b4527a6049808f0929) (ReplayFast.packedGroup 6 0x15c415f80c50d6e0d1c0518a388fbf08443908571057e031435d876501461bb23c9c5850ada24843a6438b89ae0e2c268477990261c4216ac5810ec616042b688130eb9028e21b8ad708fe10dc20b820f083603f407f80290b920cf419f82d50ef20a9c466849906d6028c3f340298aae13340458779054e126401480a306d607bc11c47218ada1c842c1875910261d7a0b8c2e502e200e4532474b8b0616143a547218e421e4c2c389590fbe1bea4acc5870e421e4c2b68959126a1f7e3ef821092b3161c4ac870093ff24dc353495984221e4c39089ff0866101425c8571041e0cb431982e505b2192c41e803701fe1ed43f486750e621d6c00c83e7057e02fc15e81d103b208d42f1803d0c6225624ffc7210f260844452c8a50fbf083c19682e505b51c8610882170ade15b42b885830b0a161c3ef87210e121c3c389870d0de218cc383871109ea287c53482bf057a168c2d28a21017e076422a81ec8e431f7c3908583137715b440987588e431f7c2c3856d0e4224d640986fc8e431f7c2e889bb0f260844083856d0c661c842d18483033224d41a4830b0b8a119c2b1849493771f7c2c2856d1243204c3a447df8e2a160c3ef875f0eaa161c3808199086615c449082bf069a031c1a482bd04d2066448f875b0e620a6c0ec8ad092b720fc3d049218c660842483c50309a923b619b82e28fd313ec277872c8fbf16143a647938b021d5c4ad85810eba1d0c2b685711375084610889ff0daa08464908211120e172c3ef832d065e161c452867108fe1e4c21b849a8fbf248410889071582172c3f485870b0a160c2e58a29114a1d2c3a488ed03c6215c15d80c5017e1acc0db87df15421ca2483c2110b021d742c085850e9e10dc4834aa18a522a82483c4f703c615c4160856f017a241a562c30502a91f7e22187de95830844490895b0b9616142c387010e9a281619687e892b716043b148578016004c00a866290431b1415e427f8b0a15c456d421195c208442b6827f0907204c3a8427f89fa284450286b684232b84108875111ce2812108c5830ae22b74570843310ae16142c184fd140a0844283872d009a208413f837f070e031c05f84d50c5a07cc2eb81d304490846490858709fa281437e832d0b0a1d2421c838915ae256c20b8483158202f4201837706f20da410880150aaa135a560c5710582225405488bb0caa0dec005491d802600541b4427f923a09fc41048fd8ae20af2476c5550f9109fe47e827f030a23b2502c56f1589248649086d513ff15b440986d0924316142c18ae515b227fc210843512421c4c3868a050e0d27fe5728ad912421614386847f0b061c4c21b841708360dfc1c480db0e0e01342808825017a2b041cc49218b0e160c2b8829709fa2484493834d057e252c15e815b0222074c113826f13fd2b962b6857115ca1b2436a86cf0da226ee15f80c7017e26ec4f98a5695cb15c4572878f0e212b962b8892b15c71e3c3a84ae18ae21e3c3ad4adf86f203642014add85a60af256dc78f0e912b662c086d710af16042b8885705792b5e01b8ad580761072569c16302312b464dc816713252b3e05e8ac0959b0c2c1a44acb84d226e2564c1f3158f0c2c16c4895912a229c35f45cf892e113423d43d187a2173a2adc3d10ab51ed61e887b481530f44054417187a205c2460c3d11181298e1e88a6293db0f444f6478787a21e1a31cc3d10c71002e1e8800a80270f44009482b87a220aa427c3d1109d22fe1e888be85430f44150401587a200523fac3d10fe90ca61e88328814b0f44052433f87a20cfa3c5c3d10f151f761e887dc8ee30f443b847bb87a21eea3ebc3d10fad1e4e1e8879282df0f440b7469387a21a4a3e0c3d10f81022e1e8808a8ef30f443bc4ac583c614a42584ac380ea096c017815486f703641bd8402896b12d4560c36d080500a60f882390052009c20146338a060e2431942bb8ae20aea55fc0db0fb12af627984b0957715b44094ab989260ef424a4ab581b60b7a3a2c1991099065614d81948e83024c2b4473b83361c6614d834c87a30f443a0470b8bc618c237bc0bf018e178a1e8c73b0e8a0f4455a870a87c3023c1ce43df8702103a1e8c3d10e761d121e8c3e107be0fe437b8ab905160a6c55d88610f0a1c6401083d1069220343e180af02b2176e0e485da95770f841ef83f90b0e1bda542c52f15092ae638c8346956f14bc23085a8956b0f7c1f083270b911cee3fe85290e752a8e55182c293ff27fc1024ab381b61052558c1e304511c661ef83e10e312abe07982de955b02643d34aa980a217ac2f04a95808a1c742f04a5d80461c72165c1fb059528ce0f88a9492f3102c26448e594d217ea46dc43b082d23160f1881c90ff078c1124853815e0b42400c2910f4d1f8e18583408e330c2c2e445cf860a25e43e08a5c8ab705dc530808a8a330f9c2b2428185060a02169c1e30eb10b2e1698571059504761088995023a0b6a1a5c57b0ade0b3213ac8850b69096606d880c839f20044d040a9860e091c12c80a9079e0d2c2e781cf0eb613dc4fc8274839f0c1c12382590b9e098428d87fd01520f3c12c834b001e0c1c12384010ab6073c0e885cf04c2146c27e830b038e05143f18abb0e321e2c0468519124e1c243788587055e1e0440689b3015e008c47785fa8fc72a7c19087c10e06))) (q (q (ReplayFast.packedGroup 6 0x22d24b9c8f30da9253e4e58607016525362ca89109207278c4e28846829706840a548fd88e2105247ac6ef11cb02a4539474b8ada15c44a8874a916f0a3447a81db108e254418a8229042b023c0cf41cd839a085243ec6b910cb0e0435647e3858608a415882b314d51f7e01a87de839b0b8c0e682f8842b0b8c17c827904290676210806905d2067438b870f08761f4e386846f0f27083c4108575156a10420cec069041e067439b87930d6a0ba416f82db02460c2c1a4834705060a2c11a860b03a203fa3c9c19d00d2035433f82e9041e049416d855b06161d94373887d119a005a0cec069033a0ba410784210f261f4c3f186bd0e9e1ccc3ae819309ea0d341a4876d13261cec14582830616270451c890f024621923f1c20f05d21f8c452c193112f20c41a4419d828a01a43f180d50d0e0ba4107812505b6156c18587650dde21f40ce47e38f261f8a447c0af0bf5208610788310fa91f8e10787d305d2041c16f82db02460c2c3f48347050608d40e882bd058615dc2bd82b105661f5439488e50e911f4e174820f00ce140c11e828310620d1a3c9c2e9041e207a0cec8cd0c8d01a603487170e1e06742fec6a911e61c52256c19114b10676034870f0e2e1b0c2108709058a041c0a2843b088e1c34383846f033a124c55c849507d2183420885fd02c612b43ea45fd8166181430485fd0bea2a4c2ca859d08c918362be83fd057e0af40f081d30bf512b638b85950e290676280846f0e1212b40ce815913de24620cec8b500f62a4c0ce85770aea183415f82bd082202bc47444ad812a012c11481e30e2101a603487570e6e1b3c2238951095a1ad42b685710e97182c1a68349052a2422305c17f031e17822b8c8e901fd15b615989f6895b1b3c08384ad15560d32256c1450eae254439585010e6e1d542ca8919033e0a54025822903c61d42034c44700d104a622a845b025103ae18a89728167268407580b3057d084e1ea890280d30b14034842104261d0c36b87330d7a1d8c0c9879b08be21041a4816714b60a1c18f4213842609fe36a88f30d45084e38d86ad0d5e12b435d40ff95460af2034c069060e084c3a186d70e661d8c3778501111e278c14681db0f2e08a422a845b01fe20e2109c421060e10ec10986d5048728dc35f4213860e15b43cb857d146e2544398874d04fe11bc44b41298a1222da034c0690dae1b5421d87fd0ade14c435f4069858a01a43a187330a0204a4377828d03b6211c1a38223030e066c137831e82530354054887314e604a4109406992a210ec06a856f0ada0a340ed8797069a15dc158817d030e066c48a815500d2253c121456f81aa049405487d7006e002401c86850cc61f8c171456d8dda1b7c37084ad9116115422d874a84ff1cfc18386ed051a076c42387970442061c0cd8a9480e701cc0aa4213948e1a4a092c0f30fd903fe022871c8147084c19982e2805303fc051856d095a09fc092858500521a2c36680fb08fe10fc20d44ad8b0e12b437e8587095a2aec38044ad895a15b6305882101f61f4c51c44ad8c1609fc36a86cf024a0cdc13f86c900521a2c2b7856d0ae21e4c363842f0da213d450b837f057a29a42d18a57095a17ac1cc85b9009d182e09283370052161430586968fa70cdc092479381f628e413f87d3142d182e2c2827f13f61b3213fc5870ae22294410827f024a0cb43c980fb0c15234637683090d752086014869f0ada204c34d42bb80160054502427f90420aec13f474b9252249c39d874b1352061c4a648b78e761e9a15dc43b0575208613f858500521a5c22285850e1a1d343a3873500521a5c13f856d088e1ca449485a3030e066c28f852f124e1694468874a84ff208415d85870ae22294092827f08fe03ec20d482184fe0aec2c38571114a15c457182170ada15c445b882110e22b8245bc57101aa2b5c15e87d7114d22963c786fc80ab034c02a883b835a04b238dc29710810aee10b8029116e23f2092c5850b0200a441d86a10e9e03ec540858100521a842c2874f08760aec2c080290d421d7427b81e3114a0db4201812501ae1c6a15dc58100521a842c2874f107603ec15d82e70fb11c6e2c085850e9e20ec07d80cf0e360b7a15dc5810b0a1d3c01486a10876160438b80290d4216143a7883b01f60aec540c6d705d2083c16f42bb8b021d7414b82ba94730ba410782d88577160401486a10b0a1d3c41d80fb057602f4096803d10dd28a60dc81a70115018e0318134940b004c33549ff825e04d407c8061011526ee186828b068d25660d6808a925b002c00980150ca92486523833f0ee123461398a80914b15bc25947e780aa04d23bcc0630ef11f7e031808a8ef306b409a474b852e25f2390c05b144e04c4052802f046908861a3892d04410b560668664842321cc34940298e4200a42c1858705aa172c108874b140a1bfa108c587042200a416a87210b96229423f87790ae227fc21b81b711a11de619685c4805300a407fc58313761d7a014c029014715b42c389350e0100a62b680290ef21c52014c2d50422083c390879308fe10dc20d841715ae03f407f80a30fbe2aec39082110ae20afc06286b7154a00a429886e88fbf1c8410885710eb60afc06286bb057a00a40f486ec81470b543c9872108fe172418587df0ada204c39082d504221e4c23f85c90616) (ReplayFast.packedGroup 6 0x183606a82e9025e27dc3dd45ff80aa0ba403480fb0a9e20d43e6838d00ce17f63d780d706d515be110870d084a1f4a27fc0d70cc90f0e23784110aea2082199c3c3084a0cca1e1c20f05d22294359433388de015417487928443083c17480fb106a20f451c87cd0e420daa094c2e90a9e03340944211819e198a0cec035026104a617480fb0a9e20d43e680d306d5049e07980cd026103ae274838101d5047651283dc81d72acc2ff405580aa1c3c3678737020e1d2c35a80d504221b9c47388b680ab03ac0ce86c300aa17f2051c1630821015638980690e2a165402a856f07861c5202ac0d5024a19cc38482c501f6107440280a306fe106c3838467085e14042da8a9310d20c2c18d899502ae0dac02a808a81d7049c0ce86d301d6035406b80cf0d46190c0c98acd0239049e075819d0e36035406b80cf0d76049c32c888b023a0c2c4e2823a824f1cf43a586b881d703ac36481270d9a11bc09486d4824f03ec07580690daa23cc351841d00761f5c3688a0f0d7d03ae38d82c5020e049c237842501d61abc27f86ba81d7049c03480eb080a15ba075c42508de0b1408380eb066608843cb80db13010cce212846f0dda1b842ca87fd0666293a27fc5950ffa293c07583338c1a14244a78410824f067403481270d721abc35980fb0d7603ac4a8841d06fe0e24356842f0a0221a454186b6824f067409387350e9a1ff444580eb12a211541e289030665049e03480fb024e0884201841d06da00ec1c487d70dd2225427f847793f212ca0a5c1370295049e07d873d0ebe049c3fe888b01d625443758455078a240a0cec19d0e1e19fc36784eb0e6e041c3a586b5116e11dc05486e68cff1b3c2758737020e1d2c35a88b70dce0846183867f042115c62b685708fc71d3447986b28a9f03ec098812f013e1eea0cec19d0a9e03542fe454f833a1c5447987150b2a12e403486a90a9e1e66520870c8a9f1c5407d812707871b6c3e7871084870f0c314419d833a090c05e80d50d461b5413fc45f1111090e0ce827f033a1b2403486d50a9e1b3407d82428a9f165423784251116116c22a8551149e03ac2a787a703360d34146c0990929090e25c8127048506760ce80bd01aa2544075871b057e0b0c35782b1056607842eb89c30be10676083819d01b603ec146871b0d6611bc212860d08210f6e1bc8032866715bc372428d828a13ac083828d0ade20ea146c28d03b61f8c3cb41cd8a2a215a0cec069039a1c6c35d819d0f321aca0cec4eb083a0dfc0ce423b90f20d240c986ba839b12e403483330ade049e1838127039a2b5411d433389d60f6c199883a87b70a340ed884707b608a241dc6ed0dca1e66237894c86670ccc110c28d03b6211c11083db82fa22aa199c6ed1106253214ac2950bc108ee19a833301161f7c41d419d8a921314265857303e6219c3de4127871a20d2034c1270e2e1d5c0ce806908761d3c3b08421088e1ccc0e784210ec2111c399838109d20ba406d8123082615f42bc84c903e61e64282823a839f0e0427482e9058a041c1ed86bd032615b41a4830b05b207cc264857b0af212a415f840f0826032423881ce87b71a1c1ed498987fa02bc209491594961d7243ec1ef046a0a7c153808a90c7034c066865e87af082c11a412787ae1c3c0ce875300d2049c06d80fb088e1d1c210872b09d20e042a48986824f1d4c21d8447024d11de069887c824f11dc093874708420ba410b82c50e5613a41c080d501ae033c2ff86b5002e28744ef820713120d1a23bc4470e8e108439b82e9042e0b1439584e90702245435a856d0bfe11d423b89df143a0d241a3817d031e04ac01e839b07320eec0128863099227f4471c1c911c5287618585af134a0b62502c3350f7d277e2b682c3057a03242bb857b0562154426489dd8bae184c10049158cfe0f6a43ec0cd002d209e0f984de87af0f5c413846f08761c32413c3d7033a1c4c210882701b603ec386844713ba1c1a413c3d7033a1c4c03482e9084210ec38684470e0e13a41c085ff881e15d42bc85b5159213222c5c05b01a627dc09581a101150f6e17480d513ee093c413833501150f5e0ce8421020e111c2c580db01f60f541eb846b08e611bc3a685950b46222c24689df06990f5643e814507aa1cf43af81298b2a222c52787fd01d62a4c09443d5922a104420a857d0aea0ff41ea83810b621cc42a789cb057a0afc2ff83da922b1cd43a687290b2a222c527855101d6116c22a854f0f4e066c52c458b80d20674210843b016611bc3a6888b091a0d241858826816729ac43e80b30ebe23cc35c40b385d2093c1628107140a03ac50e80b30c0e162c05e82bf0aee15f44af8915081e153c1c089cb0e61162e174858b14e30c2c16e4a6b85d203544fb824f104e0c2c19a808b10f21a1243ec87d14d61cba43eca1d082210542ba83fb07aa21f42da85b10aa2064c18a854f069a125455c8aac943b1ca43598193095a03ac1a48313143929ae35c819313252816006882b01e205f4045891f011a2ae41a483150626281250ecab9123e1acc4c585e5143a16c42a7863c940b262c488458b85d2203c174824f006a016c030808b066a1efc1ee86630702162a4fbc061035a04aa4acc1a112b127be530808a901f203c09549c5891a0d2213cc2f905b609e453849a19526124c2488919012e)) (q (ReplayFast.packedGroup 6 0x11de0f184768e5f137427b84f50e5e27ec3634811859a0b3c0ff81fd10bd2036237898290131bac05486a30cbd149e29c85270c79201625384c4900326f447480bf10291fee0f98a2e8ff303640aa47ed81a2036400b47e7805a100a025c28b0cfd00c60188368808b011402547e381ae1f9a3ebc0d101b219aa330c6190cc11f4e29a84ae8bff04ec32f454d82b224642bb82ce82c315340fb85fe82bf05840af87f7059d18e6341808b10c621ca270c59109c1183645e8638824f0f4c09343c38b120f0a200c5890801156e523855a89cb163c272458b8012162a270c4e10c191f2e007887c8f870ba449047af805221aa092c0d10249137e2c784de8d470c1c3514799837229da3c9c029101900b61e6802c8e8f0acc15f44fd89fa089a3a1c5670ad20efc1f747238536063e0c7834c8e170ad416746e181b604b231fc96906921e1431f88608d570a7c0454637868e0d2414d828b0c6d080630a82008cff060c4a046578276053a31fc159052917b603081348bb702441cd40fd81fa106a263c26f098d16d62f6863e898327a408c437d8e3a0ffc2bf433383e600f411c42598bae17a4029423b812200744dc41298b3a11ac2da40f9878204a202ac23b0e2e015438187570ec603e412c845f08b6115435e82af0e860afc4ba8861052a0c3420483070ddd096607c82af0e861d743ca86ef060e1af41578795113e222443085a91442273450940f98eae1d7426087570eba227c36b82af0e860df43ca84210e4610bc377873300ce0964033868706160bec17c88c30ff2091444d841b0c8e03e406b81f106f2022c036803284b30ccc12c44c188b611543a18975144226ac4e3425986921af40be80d504b204b21bec2af057e25d443085a50b52288414a85990a6a0df2204c97513c620044e3429580422034057829486fb18d44e3830d068a1c2c2f8404b8096275a199c7890ead0a561a383490f86025413385da84eb0d342b88294847709d43aa870f00aa1bec1be833308121d4c157859506221b8411d44098e6e165418884c1101a21e42a884090cad08ee18889d30b6607cc11d44c1855e0c442bf89d3098216ca31bc17f01fd10062a48990874b07bc104823886670abc188843b0e8e20344e980e701d20afc1a3834910c20084133809511c509d602a867f0de20df438a8595055e19cc3848107100e18dc13a846f084a23cc354834113420c2c22d845508060ccc1bc87110f261004183896b06d10cce38a842506820c642ca846f1526257c3cc870684eb18dc4038715055e1c3413a830b0d561c1c38887930666019c1d281f106f224fa355c71511e61aa438884f5143e1b6c1d2830706f60bec17c813f0d5509d638687150b2a09d231bc43b0c6d1e66384836d0e2213d43cc88f90f4e0f861f084948f3313d43fd47938f2a1b6a33fc0550cfe1c042ca89348cff041c18882af057e274c4b4878910c202bc33f40ff8be217844f880fe8ed313c429683e711d51cd602d81308e431374424471b8392080a385c099092d1bd614f8a908b5b1c740eb82bc86fb0df42d643d588de108c50d427584ea20321bec05507aa0df21d2c3a501521992364c2f90d920bfa370c2cf110a21e21eac05507aa1b0436a85950622222c4e2880887ab0f5437a87010b2a1bf427b81e313f2168c29189cb057a0b0c52e84b2878715241e146c982e6050a357c1f5111d1a8e09d8a6d002518360fd88d48bff204416645fd924a01421d2c0cd07490df637886c3113e1c42016c02d06f916b638780550df61b3c1eac31113910b5606982d4874b03d43f6428d8e160e12094c3c5096d049e04b819e8167025414640698afe16b4263405580aa17fc17487170eae049c35e819300d2083c44b406980aa1c5c03485ff024e1af43ab819305d21d84094806707aa0e3c1a68283016602f406780d70586191c0e887ca8167019c1748687026204d450080f30386029c1d2891506f21bbc059864687ab019c0e7c2e901f6285c2a787cd0bf904a63b0819305d21ccc1c68a170e9e0d2418582db104e1d72093c0550e2e01a42ff80d5024e1834079875d0ec6283c377812900b60f3c323412985d204d40d683d4824f03540a2875705d21a1c3b081290e9e1c8c0e7873300ce1de409381351402022c0be820b069a0a0c14982350dde07bc0f88646839f041c2748381039e036c209857d0af20ff415f82bd099219fe01081c90bf517fe02a86d70e2e19fc2ff86bc8cff1c6c3ab45ff80aa17fc1c8875d09ee078c4fc82bd058612cc25882b10566008c12145ff80aa051408387330a021d740f189f9057a0b0c534856f85620acc2fd4561857a0b0c15882b31331120e054890b0ddd0f5634386928787131c2b989108167081c43e405580aa02cc3aa4221819e035c00b40b38b2a120a02ac05505d201a405986730ade1c54110833391e61aa2110c7130b2a015403481290f3102ce02a82e900d202cc523822106660ba406a860d01b603dc1e187690ef227ba1e1c3c3041e1d344458897091a293c11dc543071502ce02a80690bfe19fc05984250fc502ce08387e308de08ec03380b301b60f5211dc7e308de0ba411d80db082215f42ba82bf12be02f409a817d069a158424a423b85d229c411d467f80aa0ba40348a470c1a03dc33f806113dd19fe30680f701aa0ba409a81ad13dd) (q (ReplayFast.packedGroup 6 0x4b40d8865904ff1cf4340426584ca03341578421058a0bb43be819c84cb03341578421006a00dc0de8886819b19c43428037007223b4343800f001a002417183210cca0c2c4c040898ebe09fc35c83250dfe0abc3c282bd017a008404482d30da502260e882af0bfe02243a9869d019a1c4c0de80290d06085c1758233046a198409780610a6214a406d808b05a209940e4861104050c963af827f0d721d7c0448753019a1c4c34e82e7037a1a0c33085310fea1baa13fc0890ea60334389869d037a17fc3b387610ebe0c94404875f01121d4c34e80cd0e2606f418187f104fe1d623b3c5cb0902126a35cc0cd0e261a0c3da884f0da6076c375466181121d4c34e80cd0e2606f42d187fd13e6234c3b045ff8d3a02242228752842b19842a94127842a0d32066c34301121a74083875f0d72051406686eb14761d9c2988765069a159c2b5815b04e6049a066c6b901121d4c34e81b1060e03342ff473d944227343c28861019203044f781d908c21dfa35cc6b90ebe1cf43ac882304bd20fe4e689a9107d21662e185c510b2220417c485980221ea417d47e58616238a3d2c0c5005210b43d282bf106e09a42be88830fc920fe55b88f08d3b1a7439e875f0eb21d9c497852903d607642d185730b32165c38484af0b520f043bf4809946e1baa31cc2e706ba0a0c42780f70256216416c42f385e60bc419082f887ab0fb414c856a84ff14a43698aa705a62072044c75f0ece0f5435c875904fe1cf429485a1143e1bac3fe88cb135216a43b081d105a607ac0ec845b0da61dfc183883f0152202438480890dea18e434e482183e21bd2256c5e110421e9a1eac759142a1d7a0c0c3e710ee0f54237845d092a12b40c089a7124215a250ac5291427117c2d4465b8b4226a43fe85a908b618d432d483f860e17fa1a2c28b068a20fc4c9845502ce1e9a506ca2902421ee2505c06705d608fa410c897121d051e0a3893c85530d9c1b082a90f81033606680d3104109fe05e827f0dd61d7c4fec53114160afa13fc9fd0d7202f413f875e93fb036406888208bff02a40a787f90bfd1e7e18487c106461e7a1bec02906f927ee15f82b10586066408a811b06920d340b18091003a2b2a404c6eb060e1a0c038806f00ea20243c58a8e8b43166422a85a083bb0a3c0ee4161862e05820aec0e1022a21f40ae876e93ab0e14109862d03ee27524f9c595064e1d824acc36706c20cac3da491589ee24523fcc0710ff122de183893d02a1123e29889a90b4616a42b58599091e22da10ac347044608a40ad826f0429245629b81df103923c62b888388477062c0628837057e0d3418a831305620b0c11d811a8fcb03140c580ff0fca046a278c8971379012e484834900960d1a146c52909e212ba06fc411081e037c14642d5832e011c24b80990451006600c871083b7076c16a4709817e1d1a16ac531141900660f184f70e2a283c36d89f301520b54348891513f6283c36d80a9122a13dc0f18a0f0db602a44f986730032199409d889502dd00660be84f703c614a425884b70ae60db42d084030842078c27b801914461c2407c852903aa12c440184b70bae18a4252836d0c26013447d84550806089408c82670e1e10dc478820485ab078c38a802909ee283c36d89f30ce60b540d8895900aa0ce453742d581520b544fdc0a902aa053c038813b0cc927ce40e8537060e1b6a4f8c44f0afd27be2d485370b4a165c4e68a14839f019c21d81ce93bf0a2414c85f481eb03d420e488d88be22324edc36706be06e43e047d387fa0fec4b28a530fa5276609f884681db0b44166816301d921d6012887493a726ec55b818f061e05fa0c7c9a9139a2adc3d389ab031d24761bc837712391c6e10d871a9393185c10149c58a9607e426549c38532089a4d0c04913b5109e06284269333090c25942cb83f60b2c27082d104e627624cac5970a4616824c8c2f904fa170a4c1c0a90d1912d616182bd017a15ec25a49818b2a16042d983470abe1ff24b4c46f082918fe188863e86470c8c537496393c6253e2d4894d88b620e2402c545100905fe4e68347069205fc4d548238192030427785290b46208c0ec85d90de525063e08a8c927f09241508260927b0c1c4f68245153924be294892e926b157c40d492f89de2072492c411081e03a41094885851e2212490c5b10b6e09a44c5491581b20344332490b840e1f2a0cec0370339240e51089e30dd1197e32f84dd0ca905960b28792916306ec5148054878f056c5694251878e0942455c3c1095d218e187893c8e4f22ac0f389bc8e3f0c3414283468d57218c38f405f83e201c402f43db860e01c401988b10e4d097e44782be846f07c412f405f80be0f6a050c0a10d5608da475c0db11cf119c20a485b90b6264a471c0db0f2522f641c8599139522ae38e88aa916f0ef423148ab857e02fc2d648a58e76238244dc43712c5225e0f589f2912b054c04d814e8f3f1e7c045405780ae07c4019488f8aee204a444c7850df5145e19b82da84fb145c13e8558910b13cc0ef822284bf01b412f488382ce028a43ec15b125d1ea622887a890cf0fe43ff87a890c722042e1424b8a2e092a42bc5390b51214629a85a890931294259484782a6053c037816e9077214403a86a2904f02a436c48218152197a2d6c5ad0bb1205600680090cd5) (ReplayFast.packedGroup 6 0x2884313894d000a0f341e7865514420da420186470c4e0dac00b889b0886198c1ee87a509ea118c1b78535137d0fee5108709141e1fcc2d285a9057a18442cc81d915150f3633a859507990f3e33a80bd057e15dc1e6c8130ca90ede1c084e90a92139406d8ac7080109de25c827684fb12e413e43a5897226421d0c4b90a2502264218088871f0e940444279897209e21c5c38b01110e36319808887130f3c0444325940e0222171c78701110b2e46f808884ff1f44044420d841a0222104c209011109961c4808884b3155c044421b8aaa0222107c20f0111070e2668088833b140c04440cd89721562042c4d7011101fe269808880771344044403789aa022201ac4cf0111003e25c838e801b12e4282400989720e32002c035019a161c33c80050c7e1a1a002c0050076002444d867c8013033415782bf057a008403f8035000a003c004800d006e205434089e10e12218c0ec830d032a237203fc00f0012003432c80cd058a00d41a182af057e02f40628669000a11140ce82ed042e19e413f868480730d8c1b082a505e100de22280d5038500d606682af006a19bc3ca8680806b03340078005055e0afc05e8009001a19cc01a8659006e205403f84370cfa27841858305036e053c09f8085007209244bb407f801e02f4004800d006a196401b8815060a06dc0a7813f02aa0334042807f08062b5c1e6867d076e01dc4f08249061625da01bc445038500d605e8035006e031433484450f6107260ac8348838700d401b87e082bb088c0488224800b0014342403982aa053c03a813f076d001600280cd055e00e40078009001a0b140428035057e02f40ae8659035e0c9436e415d819a0abc15e800f0012003400b815d03b21a020aec0cd055e0af415f8021139a15b422f85a50b2e19e455b877e800b00e4066800f001a002433282c5000a19b417680cd055e00d401b82bf017a04ac0be8928800b003c004800d002e0994066858702ba00e421d867d0cca142c15784470cee041c33c82170d0a0afc15e829500420c340e1834d1082066c2f885e10bee18540658005015e262416883810405070e0668679114900e606682af0386003c01c867d02ba10e433b82650012003400b803b006e216a0e1c00f102a070c08482e28387003c40a80cd038604443c241c384ca003c004800d002e20540668587059e0b441378185032e045c06380bf13ca237201cc00f00120034066858704ca005c40a815d080a112c0e180e50392104401c8119032e11c406680e50b0e086c165825905a10b2e15780cc8073003c066881513c2003c004800d002e03342c38265102a03940ae84050896072420884710eea0e441658683007219b453a804113a900e601d8039120d0b2e0078009001a005c066858704ca2054072815d080a112c0e4841108e21dd433c83a10d020b2c2a0886b072219e413784c30f4202443a043a1819a161c25e886a839303342c38265001e002400680170386191c1c880e50afa0ff442a82d1061607242338471080e0fec0cb81190122024c1d080890cbe261c2a185c8874305741d0854314f21a021fdc26f019a099433c85ef0bce096408a81190036275c02942598cf209bc2fa862303320c720e4c0cd0b0e09942be885501ca0b4413783fb07fa15e40078009001a005c1c88415039207ec0fe84c104b223742a080c7022d1506066801b003a1e0212cc87d078e006c12c44c1832e1302234c803004a12ba0e4c26f072209940078009001a005c33c83850c6218bc30c84690406072434084ef122e12c2234c62f0c6209bc066867914ea07d42f085e300820f1a1d0c0390741070e1c880cd01ca11bc406896908220c5c18c857d0aea0b444af84c30a861a0c109854114ea140c336415d82ba2b5c33e415d82ba0334132800f03862054004800d002e039423481990232125c04980cd01ca066408a81190036142c2c38679055e278405f82d1061a275c4ad4611818e25b2234c00f0012003400b81c3102a057430880cd0b0e09944f080e5055e0b4413786790cc215d4208847108d21a142cb88a911f2065c24b466182ba16943424611819a161c13289e101ca0abc168826f08de0c6424884110aea0fec4af854711f1057600781c3102a0024006801715ae057433e421b93c203320aec265019a161c0ae80bd01ca19e40078009001a100c342868106da0abc4f080c5018e02fc22d84550f2a1294168830b0cb219041838a8f05f209241db8377079a19dc0aa84f502fa212425781190392086c29181ec82bb03342c3800f00120034072815d022e0454047848d08221dbc2be83fd05a209bc3c0801d039223722ffc0e11219070e0078009001a005c0668587006a00dc0e1868700aa17fc32c80d5035e04b22ffc8f30d090b8e3c280cc8387033415782bf006a00dc05e812d033a0334042807f05c6070c192c2eb0cda227c34042e3806a00dc05e812d02fa0b8c0078009001a06bc3328349061617442e242e3819a161c13282af15ae19f4083800f0012003400b80350cf200dc23382bf057a02f4010812d02fa1a1455c879b0d02076451085fb12ca0b4e057841084cb00ec0078009006e00342108265002e109420e867c84cb108401d800f001200dc0068265083a1c92132c6850842033401a8679001e002401b800d055e099410b82bf017a))))) (q (q (q (ReplayFast.packedGroup 6 0xfee1e983fa8ce30f4c338462787a6189a11dc3d30475012e1e9804a83030f4c0c0475587a6274a32dc3d30cb512b61e984ac891f0f4c24744bd87a612f2093c3d3024d1d4e1e989fa8ea30f4c3e9474b87a6258a39fc3d313bd1cf61e98916831f0f4c0c7417f87a605fa293c3d30a4d1ce61e9877e8b230f4c2c8463787a618da39bc3d3135901161e980448cff0f4c33f40ff87a603fa204c3d3081109d61e982748e570f4c4c5472587a61d2a252c3d309490c6e1e9831a8e270f4c45a460b87a6182a0cfc3d3033d18761e9861c8e1f0f4c52b45f387a617ca37fc3d314a51bee1e989b68de70f4c4d546eb87a62632373c3d313951b761e989b88da70f4c4e346cf87a62382364c3d31151038e1e980e28bf30f4c2fc46b587a623ba355c3d312111a661e989308d0f0f4c3d3446387a6118a1d4c3d3075117561e985d48bbf0f4c2ef463587a618d231ec3d30c7917961e985e48be30f4c2f8407d87a601f22f7c3d30bdd1a161e988388bc30f4c2f041ed87a607b2341c3d310bd0c7e1e9831e8cfb0f4c3d042ad810e0ab22fac36106ce0cac28143d987a61944327862f0c6a0e0c402401787ea06fc00b43d38e721cfc1ec83d30a5217d233cc1bd025d100613284008ce314a434245918b222042075c58901d50ede2c483b68caf164c492454d82b615321efc58f07bd05862c6816082bf16340af405585d6015231fc4e7138910c621889a08bdb0cdc35545d185d617b22e6c4410cf9001617280048107020c31f448b891617320e2c48b0389112e245844a893b122c2e843f789160fda244c48b0911121e2458486802f127400b44998932005a24dc49b002d127e24f8016837706ec00b41bf837e005a0d2c1a5002d06a60d48016835706ac00b41bd837a005a21bc437002d10fe21f8016887b10f400b44498892005a1f9c3f3002d0fd61fa80168903120400b447d88fa005a23fc47f002d0fc61f88016836306c400b41b5836a005a222c445002d172e2e58016836f06dc00b44438886005a2fac4ef0ac91416132803687bf10a41ef4345886606641a683450b52158c24b434588661cec22a845b0332247c1a6878d13f622f41a289ab018e17ac02983c689db125c249809913810f8e510894e872704fc53e432387c6116c24b42a182961d8a12ec709086600a41e780c5031a0afc08d82c30f0a15dc158801d04ba246c23787d513d22a4c18d425d90fa28c2110c3030be907063d684ed072624020dcc1e3136d05b63fc83230a09005e00b86cf0eaa1d440a5c52909e6231208fc3030542096a04dc2a7053e022a02ac5570416047c3dc40178d06015438782a50606005c0f78247153e09743ab8a9b0ea9005e02a870f002e052c110832105ca026c0b684d1038105b60b682dc81370154387868306060b9419080891172005c35a80830372026c34c80c50cae1d5c4a487b3019a02e443346578eaa1a0c02a870f054a1ff428d89b104c508860a580550e1e08842ab868300aa1c3c11bc3030645088637d80170ce21ad20a5c0170d6a0154387868306060a940a587f106ba1a6417286788297005c35a80550e1e0c2c19084cd0df608dc110814a846f19c437d414b855e00a402a870f0f061e6200bc0550e1e052c34180a90612141430c813b0292208400b414b8d0602a438783090fda195c3fc801680ab1a0c343869900aa0354183823703e2016c03883db02961bd4153808a846f1a0c18380a9002e04ec0b7c89502de053a02ac02906861a1c34c80550eaa1a0c39b86b50ba2274c37d82e9066e094c46c851714c21a7410780f70f86293400b88bf046d1ae629484ef112e20720e4c2af0052218415f81c9059d1a7607982528d0f1d443aa87370d0e0e441fdc4ef0a5224bc2d181eb03b215cc257870907f61a4e1e086288d0f1d443aa87370e5624bc38489a9102607642b9859914a60a32342c4ef0b4615cc25784b1156e21d437945ed837217b2171c1b905c51a0e3aa86e7141e1d42340c2a10a06095409b865e8cfb099407a427f887209fa33cc0c5111119de03081328ce7155c0994671855e24dc34c41cf839e002450b466f83d213bc29688ca8cdb133417d454b86520d921aac2eb06aa0b842a043b78a92138c1c089a5076d131e1748088874303dc04542958a96131a0e4c1c905290836106808a846f09f41d082368c4f07ec157802905a21e440b1881b10fe09a40488aa88beb0aa42fa81a70a050046008824701521b22035c06b0c4d001600289588c73001431c4669800a28320a3c005028d0aa600282a88cc300143cf465f800a22da31fc005116118ce002893e8c4f00144a04623800a276230cc005127917de002891c8063001401845f5800a276a050c0050141156600288468aaf00145144555800a27fa1e8c00507a1150600287b48a270014460450b800a298a282c00513d90b8e00282e28a0700144274369800a0da21d8c0050761139600287c6876700141d942a1800a0a821d5c0050755135e00287f48653001419440a5800a029219fc005067d1356002878a89a700143ee44d1800a1dc20b7c00502dd133e0028692899b00143e0408b800a022a25ec8610f0a1bcc0f380c10b5912e641386a6880f11cc48c8492880310e420b43cf818a24ea1e6c675079a189c1fd8654879b19541e6859910250f36384865509e2) (ReplayFast.packedGroup 6 0x844222834f0462051c0e780050766198c091822b04ee0d543e4811c82470d3c108844505d208f40f98231028e073c33183dd05d20edc06d80f11292048a108c34f0462051c0e787b70aae0ba41088a0301b615043ed823d07ba198c0f983b6869f051c0e7800f04621edc2ab82e9088e017450184e50a821f6a108c2e9042108be002822f05d229921a0c1bd047f111409a423181e6033c07842118f7219ca078c2e90f72155c0954055819e103a002c2e900aa08fc1088005088a04ca002c00500aa03c417480610462152a11fc005041603c411f400581e2015400282e9070a15041a782e0847f03dc16b88170115047608e86468423015410880f1028e0ba41a0838506ca081c19482d700c21e6411f8132868303c402a80050422051c1748541069e03dc3df82d90462280c095823f888e08fa02ac34100a9084607887c3065a205a078c14701e20d64105855708ba003c1f0820704221054225874e88bb0ba407d86770a25112e1748949106a03cc207441581e20d6410583e10aae084420a844b05d203dc04580f3040e11742e587e301aa0f1432a8a150cb1117606b864688970ba44a4879b02651056108814701e20d6410583e10aae081c0f982e9076e036c4a48a27019e191a1dbc429070213a42c1895484230d6410583b701e20f840798211040e07cc0a380d711ae19521dbc0f106b2082c1f08557040e0ba40998a2700ce0edc06783dc876f0ba4108814708520eda108c0f106b2082c1f08557040e0ba420a8133144e01842898210882b03c41ac820b07c2081c07980fb081f035c33143e18aae0ba42e883a1025d0d661748355046a018419484d086a31cc421483e081e31114334814705d2111c078854105560d5407b87c3040e08c4095823f81ae048a078c0f10cd20ba41ae832d0915048e0048a17081d03c622382e906b2051c0788123001a08fa078c2e912920d443df8833028e111407880d7081f033c20740f1888a0d4417489490f7e1ee441981470cd204ac3cc805b081e03c4045440f8cc60f743b8864687c31d8c39883b70e990f1606b8674870b0ba411a805500c2152a169c87d063d0ad62d284f508b6168c29182b50ebe1b9a148c437037d0a164f181e70e7108260dd81a98352022a0c8c20f0a2d060614882850bc102ce10485048163036c3d7407f8bb2182a034c6b714121aea001c587084a11bc001831106320c5c1578069020e02cc52788f300fe116c22a82bd057e1ff401085090c7a180c06580b105a502ce157800306221c540c080b306061bb43ca875a8303000c188871500d2041c2128317063211bc0be81af09262ae424a86bb08ae11bc1f681910e56257a059c00306221c5403482af061616ac15e848b06c20bac36a81e30eb501fe1638713092501a62c38003062e0c641888405100e01fc03483910896100c1b6846f084a13ec1f383e1030101a621280b311e601fc344800306221a442c3846f149e0abc034808d0cc21a6c3ca868c80d30c5c18c831108de01a4389887b1572269a03fc587084a11bc0598a4f0a86000c072807f0f5e10541c081f306fe0212109c68913061f5a059c587084a11bc34f80e50f5e104420a81f30aea0dfc4af85430986021200cc0190d5101fe23780e509821054034c46f01660c5c18c821300fe12ec261806886830a8c2ab42c7870a124a0c8c547134e23e455c849108ba1c4a0c0c46f03021c4c4c940b38afa0b1c208406980d20b4203fc46f0af201fc207406992f201a203fc573097e257a03ec067088e04d2022c5430a31000e406846f084a161c3b787d50b6e1fdc07480e70aea16742cd8543059a103c0f9827106fe130c03f88f909b2124405985ef00fa195c39585e70c2e0f041ce8045009e000c10140b388de161c21287d50b3a16dc2cd876f01d21fdc16682710aea103c26188f9092212540f9854306fe01fc26c8341016627a40c8839d078219121c2c097092102ce03c846f084a1f5405985750b3a166c20788f9070a12443168635078a15aa059c46f0165186618881c88bbf177c32943b586da11144e842b5903a148c15e89f5131e1d620b6c28b1345051e172820f14c9047e0f080c70f0101ae15a870b059a03740fa85d6804f02a401383af076a1a8c323824900e2047c1818633005e01aa013c3030d0205b40a3802714ce04fc32f806f0cd9009e054807502a204ec09b8647005e2b0c0138263048a0f2c055808a82db02a418188e50c3204ec0b68646808f011c4e147a7855e21fc45682d08f4b225c16147a18b4615dc2b985970b320afc25785a901820f0437f86288f3f1d8c2948763125e076433884f50b4615dc2b985970b320afc25780c10dfd1e6e0338732868b26a41a2451386522264289478b804a008c161422988aa1a1a01fc299007e08a23c3c8970cfe1c642f0478389d225fa0c7c18f068d1dfe0da808a8eeb02342c84771885211bc07541bf88fe105a0d5c1ab037e022a322c4650baa19123b3c47f0b891d86032823885530c0c154835f037e13323afc029112e12ac159857f01620afa315c09f011505be09f816e891f1144244437386e60f8e3158684831f0d340ad85310ace123c139818e80870e041f3899f0826105402183fd08e217642f043d387a60f8a3acc3d3117909761e9825c83730f4c0dc475787a620fa0e4c3d30391)) (q (ReplayFast.packedGroup 6 0x1154369422f847e07343768903045e051437488130a5213bc2cc856b077a118a11fc6ed0463227437441cd8536023c36c86ed12060734186830f0dd2204c29484ef0ae616642d484af0782250a117c6a5011e1b643aa86ec8433143c28641698ee607fc186834a82bf17f427e412181c2057c2398168813b18dc39189bb061e03fa03bc07705d61afc04e86e9114e048203bc1af01aa086404e84030dbe0de41bb877900ee2b1210cc447013a1b7a095c8e3025508462b2826b0c39073e0c2846c837712942f9414d8e3618542f0411d8dda027434686e909ea14a4481881311961c242b9859903b21bfc146409d8dda0534374809d088a047204ec08f0db2161c04e81bb0dca13ec376814d039e14a427d83e70aca2244135865a84030f9c2b2826b073627ac10f804f0bce17bc07488fc839f128426f8381051a07f4402836d06e2100c3a88445082621ec07386fe839b023c0e486d8837710ec37486ed029a0476201836d051a15cc409409d8dda027408e86ee829b023c40386d8813b10a437284350d1a10bc2108391011e1b6423f8417001206ec2e586db0eaa1a940d880d508a6100c24c83c9013a0fcc0a681550dc614fc17a82ca837711fc0dd82590412126a0ddc47f0b8106a613782028323165c2cc868482ef006c010822482e70adc42940cf8ace033c2b2417187b211e20adc605053208642f880ed01d20b420a0c58709d61e8a099c6990d6904962808922824313dc05d408f811e1bbc376811d94121ba2067c0990c3902ce04487fb05b5023e059808f065a0b9432580050d1a05c412986a50dda28442e58767020617b2059c6ed0dd2052c35f408f8dd202cc36d82c503c613dc4998ab10a2211dc49482bd124e1e2c0ad808f0e3a09bc355831e816702cc34686e9019e1b7c27a86ed14421c24409892f0a5215cc2cc81d90dfe12ba07dc1f311aa083a067c6ed07221ba405983fb0d1902d6139826b068d02ce37486bf05d21b6c05986df00ce02d4107819d098e0a0411e40b58d7e02cc36f806705d21b6c16284dd016a1bbc3fd8a2f0a9202ec0e881d9046a0a0c1a6834714f2025c18982010d5502ee15e89f511960ac4159878b048502d635f802b080a003c05986df00ce0ba434e83370f86192c0188640816700a435f802b085213d417482c5016a15ec2be82b1056629a42ec80bb041e02cc16f851703a2036c37788cb082211d439e40bb89be08443c140b580521afc0158429058a0afc15e802103a2076405984a109be0e043c18989042102ce35f82e90db6083c263855b061601843bd823481070674059408189ce22ca03fc4450cf101b605a80e507fd015e1ae835f091606aa02ac437083900c62238379136a1f8a015c02b0876015c02a817d06160d24018405780aa00ac07d82e90266019c030881f0416083c045817b0012106202ac829005500c601582e901f61f34002803109fe00ac067803185d203ec3e6800500aa199441e88c90a9e083c22080090061015607d82e900b604ac01487bb04a6020a018c2e90a9e10fc07d80bb083e05cc129848e805701fc174811d00fe0ba428b8055041e00ac1b688450e9100ae03f82e90d3a1b9402a807f05d200ac018836900ae08d4466809b067e0b8202bc749041e136c250805506da1d3429484ae805f0cdc17c82fb0f5200ba02ac74900aa1b942968a4900fe0ba40c8405580aa083c03f82e9155e00ac3e18177119a242c33140558242003403380050e1a01fc17487c30102242c02a81410cc601b402b412180fe0ba409287c3010201840d481bb1216291409041bb80fe1f0c3a486e500c21ca4002870d05d206ea0e5c56f057906ee54c8769037608fa0d4c07f0f8601843a482e90351049603f87c300ce1d2417481250353083c11e82a70cde1b92092c067001e111c1d341218396198a03fc74909de048403f86b3024a1b9450f874c824b03540d48125060e02a407b8663013601c41bd81f11466096c53d81cc824301fc35981a9024a048433786e5060e02a43fc866280ff1d243a7807f0246111203fc0050e1a0ba403f820f106218da0d4c2e904a6093c3a78581035201543df8335011601840418133039e11120d4c2e9049e073c2228131025e01840d441cf845e073c359422f85d2093c09280d513ee162c0458a050cc5073e17482530e9e048e479874c80ff0ba403f80f3019e20ac098809f024501fe3a7802905d2073c07b807f0cc6015402d813501062984045407f800a2364372807f147a0d3203fc1c702fa08bc05e82bf058615dc15981e70aa201fa117c2e9026a08bc030808a845f0ba453041cf85d208bc3df830b069205f40998061039d08be33180550e6908b621789928457160c1c08429082615f41fe82bf0192160c4aa8987082609c44ee857d13c9084613889dc839f093c19a808a8397033c0e580f305d2048e09180ba839703cc17480610d3a160c04180cf0255050607982e905ba0c2c40741238282093c045411d840e145a078c29f07ad00be13e83f8805701843e14005800a00ac174822d14c900ae11781230f6e155c002814705d2073c1a7811d005e00ac0f880f10682036c07b8541011608f438281f305ae072c1fb83ad075e121c06685c88397072c3a48a4b0dc9072e1db86df0e5a1ccc3e783508247001417481cb0fb6150419582e0823b) (q (ReplayFast.packedGroup 6 0x288412f8231094213742588469095e168c44b836d06e615d40578403072210ec1d686b285731adc35d8a21075e08c425084dd05720ecc25785a90782118a1d9c6bb0a521ada15cc25f0d6e08c425084dd0b0616642d2844d089e15fc15c87ad01760db41ef8403086e1aca1d7c0bd0d76097e12f86b6875b160c35688650852104a1a5c3e7085e0e7219ac4e3031f0a4c0c7419f833e1c9c2f0426b8d76283c35b423184621adc49786ba84631adc27786a90c1e1aec35b81d903d600a42948813144208fc2d485750b320f0439c84630c6a0dcc384826b0e7606ec217865b07ce08c41a54277864e172c0d585c5066a09da1bbc3270b960dda19ac481054d0a660de827884630d341a48269014617c204ac0950ad508760238935100507e626e85830a9228bc19a823103f229e43f78299043a147429586eb078e1a1a1d3c2c1159e26ca171c2e304f10e5e094846b15260c6a1cac0bd01b20344241864682bf06944f185ad02be1b9a131c7090729002e13181a7151e002a1cac4f1045f1c3c543819082df00ac37c401582ea08ba005c0150026002c1e6866a81e305bc156407781e201da013c02700ed0aa6154807680bf017c03b42ad907601da126c24d0559088611080768023004403b4393872601da04dc09b00ed0e3e2fa807687130e3c03b4385871201da01cc03900ed0e0e3fc807686f718e403b4377849a216211bc23700ed0dd6311807686e30f6c03b43598dea01da050c0a100ed0d562ac807686a328cc03b424b849a092a1a7c7cb00ed02a605480768613230c03b425784ae01da183c60d00ed0c0e3f88076854f140c03b42a591b201da13cc4d700ed09de451807684e722e403b4263917601da130c87300ed096e3f5807684ab133c03b406f80de01da124c25500ed091e124807680e301c403b4245848e01da113c2a500ed0896130807680eb01d403b421f84c601da0f8c1f100ed07be0f7807683c30a9c03b41d7861201da0d3c30700ed05de190827882cb07b43d0415f8a7216b40c84141855e0af44e782bf03ae02fc37b8527034901ce06c8072810f0bac04381a70aa90436122807681cf09c413987c48127059c0b240838c06032a040c1fb06aa2172036c25b00ed01762e6826500ce0674041805d09c90146072815b092e0734328864f08b601b413b4047808e014420281e080a3014427581fb0102089c073874c8103024c023810703f613ac2c3808109960d3c2b4839502be16d43a1408180a20a5c38a828f00ee0c0c0238093037a01443a6828306a20c2c0fd84eb06c6172c3b1808114fe10341e140518126011c08381fb09d6161c1a8814109961e742bd8163021a0d6439f860900a20e0407680af044901461a881fb09d6161c3ce8163069e132c023810701260d6414485ef0bce087c02881770f010d661a785670ad214bc1ca83ef0b6a057a1a7c2990e8108961ca8569043e1e02086c04709d607ec08383510b0e1e740b181410af6089c39f8609021a13ac0fd822701cf0a241a8879d02c60a642f0822501ce23a20f0c10703f6161c0a084a9055e0af43c281e1069d0d560f181770c4d0d46275877682b7173c24a410d81da02bc3c240938282129c25485730af607ec275877709c2161c02381070f0a0af40b9817711d2175c37385870f0a05cc15e87970b0e024c134815a812725f411385670ad2024c1df815f0a7618ec2f4404786a207ec27582af0f2229fc15f80e101ba042c084810d12a6089413488e9008e17821a8c69f0eae0abc0fd84eb14fe0afc057814102ee12a42fd434f82e625c2047c7ff011e172204cc4a10a9216344ce877304620e0c04c86310c5e188439e85650ace0fb414e434b8aca15a439e862f0bd60e1c1cb839b06e202440274313851e25ea114c32906bd066e1898980830f1ff41a6852f0a3e066c0c389510452222a135c52909de0f9c18c826b0ac90cfe2c18720866b139c2a483e707da0f941188335078616dc2d881f90ae615d42cd872b098a18d4051896e866b139c2a483e707da0f9423784730bf2129c47f89670c7d0cae06c80d10ca90c7e2988566863313ec44840a388e2028a17ac9cf0e3e102422d885685c311542ae85a085af116c4a3401f87ce18d4343862d070e16e41cd8091003e0b5c140410184fe040417d42df89aa1722163c1b507ea12620ffca93058e17c2021c38114a2163c21580e503fa07fc02142d78a522242165c363056f0c0c03b42a386720be214fc2eb053e155c19782a306bd0a7e1b0836706621502146c19d0ec10a061f18374812f01241cd8097023109f621b841684ef086431a41cd839a125a118c46b1309073622684948377061c0cd85f0834b1d2c2d185ad0aee079c15e4175834a1dfa04cc549070618c431781750fde159c04c83e50bca0c6437541758a4214cc4b389850d090476328818d055e161c3b6811d1326115c0dd847a8103161c0404017887a11fc3b3801709a504860c28319024104760c6867a811f05d424340778dda08c404786d913520abc15f82bd004204741c881cd0db61ba44098671047e07642cc86a507821ce403b80bf0d19047608e86de849f07642cc86fe8267175c0994243855e161c2ca87fd0a4614d415e888b0ebe12ac4f88684847f14a427789be845f127c2de8498839b023c36c86ed1206073411f822f08b6) (ReplayFast.packedGroup 6 0x9c00a802f002e06641a68283034e02a43ad832b03361ff407886d10a360d4432a4017804e0054017875b03361b440d380a9065603c432a8071070609ac0ba40158096024400a8027047610b400b4015809602443ad8a11002a02d2048c04b031603143ad8a11016a108421a842d016e1d24048802706920d341618709062a079c0c04091866a06fa025c18b069a031454b80910866062c06280150096009a048c18b018a20dc134811b10fa024407f40178e921d6c50889e70dfa02d421a8017016d02d64f3818b018a0d340ca823b106e0a2c16940178eb6005c00a838d004e066c3684015884210d421680b7002a02e43a68291037e0dfc26e8281067e1c2405d80b50abe225c33f834c8503128426e80291006078c0ec81eb067e132438480b513ba218c3c340158eb600543a4425781520dd406880d9076108c6054826301e219d40388a7b048e24e412b823084f701c40368231021a18aa131c0d901a219d2064c0c901821ce20c0ca43030108ce0d3802e837f09940df41ed855e00a4403823283af043415141cb83960b0a0cdc19b1296200433f86ab0691012e38c804b0e121e920b8c3bb077e12da05cc263111e0afc05c80291442283c3848145057a18440b8859903ae16a423183c1047d075e0ec81e303d905c651085a50b4614d425589f108c5057e36a8131913e1c02095c47f004d035601080050dfa01ec03fc305005d01ee29884bc80bb111c02e4021800a1bf401082eb068601ec01788f30f561e143fe80bd0a6201fc3f2830280f700840d780050dfa1ff4298830300ae05c2010c0050dfa0abc1758217020e0d0c013829f0eb6172c09881af01aa01f439687e90f0a0af44e7802113522a141d485d5050218942f3834b007a013c095807b00f20c72098c75b053e172c017845f000a1bf419381310e5a19ec3c289cf0ada05f4064815f060504c6017829f0b961d6c1758131017a01f42ab888d046d04c600287850df902c6058813082e30bac11381d6827f055401741138b2a257a07ec13f005d02de39883fb0e59007608681ab0071005e21684350866108400e8027016e005c23f8009082d02de216843507f61d2200ec4e30b0616543de87fd1222222c297844d02ce05c200bc4e30b0610cc210847f082e0dfc00a85310b4615dc2b982bf098a03142a1802f058e0b7a00ac421086611fc20b82650b06106c06d80170e12005407e80b708060db41cf823f09321c4437e817d12520abc3c2886105a207f418340158866005c23f8421082e0994271841b01b600742c1837f086610842bb8573057e0af426280bd018a07442a18403005e17241bc8369073e09ec00a401d86fe160c27188050842204c2d185a50e2214bc00e8459005e02a456f836a803b10cc2318685031603144de82bf0226007438e40178b96005a183c0c70ba50bd604d81f100d90ae617a875a85432184380401980321b0a135c1f106b109861c0895484bf00a4049854d132506c60d8802e83af075c1b34255852a059c06742538806093e06a802e846303641b8405f83ae00ba013c05f0d421d7401382af0ec60fec294823f0b4624bc15f802506de16642cb81d9017e1ce208ec2af058210cc0c6811b003a0f3c06e84270bfe076444b85d70bba194408e85e902b60fb402942098cfa045a102c19713d6046a0e9c1d303ea1e044a287ae80bf017c11886d680bf1d743b1805f0f3e069611f83b5005d04d6030812a80bf1d8c245805f0e2e0bac09a845f07a200ba09ac5a90a62088202fc027139e1cec4dd897513522a1447b40278ec604d40d28717004e1b5c38182050d4200ac212805f0e6608240178871032621043c4845f0b2e0c8c13484ec84131d7410286a101aa1d8c3818a0f034e098412a405f804e1b5c38182050d420ba43b1806714321d743cf802f141e035402f82a50c8d08160d287170ec604d40138344834b1d8c09a80270e061b5c00286a1091628444e7802f0a161c240eb8531034904d63b181350d420814399870913521d74497823f049e204a102c1350d421d8c1c883fb0eb904d609a875d0f3e2a5c01781b101aa23d209ac763017a1d743cf8a0f005e06c447a412f841204d40978061074102e6062802e804f1d740138205017200bc1ca8297069a05f447a423185421d72117c56113e9009e1028717004e1d8a10ac30714bd009e01781db004d08163ab8762836f06dc01740b9851e14b40ef84f71006159c047c52d03be22144ab852503aa0854102402f8d7600bc362892f0d6d00be35b822f005e1a2400282eb0d4e202c034c2b70442015c18181bd0aae122c0868a9e80af0c2c19384cd06ae1e4c24580db04bd00be117806904d600bc02b4069864e01a202bc22f056e0bea00fc547003d00be11786b7011e051c1728a4b05b6089c15b820b00ae094c05c802e811f1adc047866f045e0adc118806980d21af2118c22f0b960e94118408f8d4e1adc277843300d21af435d85291016168413b808f0bfe02fc35c83d2811f08bc15b8a9f048e043435b86bb0a52168410b84ef0686033c2a1808f0b921ffc24287a90d62022c05683b9011a12b213bc0e70ace099c13487c484bf1114175867681fb10dc07e42318b960ddc1928276845f1adc1d786bb0572227435b82630d122a1c4e7822f0462137412f859f056a1d7c05d425f8d6e)))) (q (q (ReplayFast.packedGroup 6 0x54a11bc233026e0bea116c06f01150886212896083f716142c3802b0e0103d607a800b0d3d03d626e858309420a541c88009085e1da403086d50616041c07a84df070207cc19f854303f61c0418782c903fa104c1fe886114d21e1444b85fb0bc221041f485da83f70ba416c88eb004d03d63a6843b11b603d4233822d02fa064c11981fb0cea01c404741fb86160c22035c0e501b60b240fd806b0c5a1d3413f838710d21cc20b4c04d09f104860378263103204ec33a808f81b204fa02cc2e30242001436a82c5011e016207fc18303ae0d92069c07101a604fa034c73107ce10bc03481470e2a1cec0c988410f121254145816701fd01a6090870100d21c5439d816912ea03fa034c70113ce01a434f40ff81fe1d6a034c70105d61d6c525806882a7043417c4147800a0b9434f8abf079d0486277875a8167002c38a405782760bea02ac43b0e99001e3ad8061000e02ec38a81e9044e015415782b70e020b945328a350642082c1ae82570355015638a81e9044e074439882bf017a015434f80c511a2015c1728701010e000c3a68439013201b41238153080603f42fb409991a201bc03884cd061219d409d866c810f23440db813f029e098c038813b0ce9015e0f488d1057e02f4113805704ae06dc09f835d00de133202bc8d106ce0d7c0d984cc80ab1cc410b8715141600141758067033a1c041a080030131001e030871500aa015c00382bc80af0abc043400780aa001c202875b03d600a41c880570d3e1c240ec85e30c620e1c2eb81e900e6018438a82bf017a0314468822f14a2051c38081210d321b743e282cf025209c408585b30732166c37f400780aa015c34f875b042e018438a874d000e021e0a38700800f1c24157886110aa039430881d9062e1ebc00389c880af1d6c0308715000a0bac38082af0f0a1e5405e8227056e0884043874d000606f402b835c80ab1d6c030871501661c0415787850f2a02f402a869f10961d34043c43b0ba2021c05cc237011501563ad82af057a07643ca8785094229a41c880610e2a01cc38480c5112e17742eb88d100aa1d3442a838101ca025c34c4055818a02f415784a1072200a420280550d320124117819707d229540e680b8845f10dc0db80eb8fce04fa02ac405055e12845348391001200a42c882cf0092036c02a80290252295405cc36f0be502ce3ad80610e2a0b9419080b280c31d6c005869f09de1864380822f0daa00ac174840500c20a44250800f006203ac2d780b880630ba439880bb088e019c0e881e9143201dc15283c50cea2804018808a80c3002c34f84ef0c321c0411786d505d200ac1a4817d105601844258731017601f40e881e9014a0f12117c00b03c627e4392820f839629a405d4061868e0a0c00582e9041e156c030823503a218dc117429186160c442638700805b00b4129428187760dca016c02d027d09f613586c284f7224c37e4207825609f2023c6d5008e1c020dcc19f0336022a0bcc1830461059613f8179080103de17581af06cd0296103844700ce0d3c11a80f71406029416c40c1886e04ac20d409f86161f140f982c5034e022c38a8a1f013e1bec0dc8785139a28840f581d90182059204fc06f04da06b40a980a5013e0bbc00c89af046909b6037802e849300bc12482fc8037008c00d80b484d71c540a5871084cf05ac10d42418a520b5c2d084db143e15941f684db0ace12840148277145a0a740fe861f0c36090431a42638466091400880fd05fd098609b82fc84a3099c2b4417982f2094212ec54303fd096609d83aa840305ac26340ab835a022a032c1b500ca0fd403780aa82a3288450f86fb037215b40ec8164828b164c1004143828a050a017c151005d054e0a9802e829f053c01741b5836a00ba0d0c1a1005d068e0d1802e80df01bc017407180e200ba069c0d3005d036606c802e836706cc01741ad835a00ba0d7c1af005d0346068802e80eb01d40174139827200ba09bc137005d05260a4802e827b04f4017413b827600ba12bc5ab091509462d58488804f1724013423b8b82009a118c5c5004d086e2e1802683ff171c01341e78902009a0ebc5cb004d071610d8026837f0ce401341a78676009a0cfc331004d066e197802683330cf4013419584b2009a0c5c327004d060e1968026830316fc01341758b76009a0b5c337004d057e0f183a682ab101c0ff40eb885203aa097c5810b61046e005825c81e3163c13040b98b1e1e0a05bc4330bfd02d627d834a81530ba4097405989e60c4a018c0590061029e21a882c80e710d405b404b8de61b4a00ac47d004d002e005866f00161d1400a40178fd2063a00ac01500160a4c42681950eca1d6c0c18531033e1c9c2d185a904da09440c8400b802a00bc00b800b00e6069c054832b01e2012c32a407380160054017819908661e341a6830b05061d4c05e81a7015225ac1c9865500e607c449586d080e701c40d3806d043e1454496807302a605ac13d400b802a029c0cc834d06920c2c14180b90015029e05c8017002a00bc0d380a904ae098c156867500970e0c0eb8174802f005401780170172012c0d380a904c603c433a8071070605d412d826b02bd024644f86d4809706641a6828306920c2c005c433005e041c1a18753034e02f4005835500ea04dc0aa81c5014e027c11882f8802f) (ReplayFast.packedGroup 6 0xa9c3a6842d01ca1dbc1858094802f00445078015014a00dc0eb8011002e02440bc852909de041c02c8094802f13bc0eb846703ce04ac15386cd002e037c40985770b3218440a84017885a0c2c0c180170d8102560eb82b7055200741794091831600da016c25b005901660eb80a8802f03943b74015806e004400a8091002e1a7c3808a4b00b1005e0488011002e245434540178122005401b80950d820b9c04d8016812b076c048c015006e075c04b80910d3e0254380409783ae1b04345809585ce06f404b4091802a00dc0eb801101221a3c0c180950192037e0db805f06c5025627b81d705060a9c0f381ff0a522412048c037031606f40eb8445093606f40eb81e7054e0b2a00ac0950022005404840d7838a086a00ac015018303240084015858a0052054c283054e159c0f3825c8137075c0de82e703060d9412687d901ae0a7c0798142812f03fc0c382a6805b06ac1b14015806e06dc02f81d7002a0bc401c829d06cd005601b81b703ae1114127802d04a6127c0a783a3002901fe0c5803880930b9c11440378092002c00880370d3e19bc06482130466023c0378096806f012403f8037088a004404d870101820ba431b830b0c96298413880a901e60f12060c2e9088a093c03d80a8813711140088065847e204c1b685770efa100a01bc01110160124008809d009201fc0d881c90616019401b4097836a04fa032c237011e026c032408f8466069c15240498022023c024409590160042047ca0f0e29012638a80110192012203dc20b03310126008807f00f61a4429484ef011e1bc417782af0c220124497823f0b521c240ec86928093023c3788277055e10d404b870d10aa0a44072830b03e6015c04a803d009208d436481570135025608c83c70d920fac04a4097886a0e4404786f10256081c060837f0012036c04b87930f5e0c2c36481f300ae009c0ab81c30141023e131823304b605ac0d382fb011604ec03781b5011e199202bc263046607c402b866480ff041436a801100fe032606f86fb03b207ac4e68a210e7203243a34105802209f4082807e824f227c0084105852e18dc2b88511069a09bc30540df88c2214206bc26702d6092c180407f80fe035c361800b0d15035e135801109ee078c00589f9041d03562c284f71006075406f40a582960042044c66f002101fe03d86d5002201ec38a84f7020e078c14b812680f706940084037846600b2010c1a702a608b409f4015893604b40958104802301ec00a80370eb60044508869b01aa1d6c0088015006e2844010869a80f700543ad8011006e117c388800b03261a6c03d802b1426109424b8563069901ee388807f0df900de3ad80d70b2a00dc00a807b12ba0b9419082b7054629840d5407b80f604dc06b407b80f600dc00a80a50e2101ee01b80d70eb60044396801500f61c44002869b018a01cc445856d057e118422c82b105860a141908217056e174c151817d145501ee04480378dfa01ec37e8011006e279c34d40378dfa00543ad80d7006e008615b802081af00540a080d70e220b940eb81a182fe03fc2a0818783ce05e20bfc18305ca22640d540d78282005406b875b0016061c34d40d782fe050400a80a580161a6c1748067143211240d080a500ee195406b80a8834307bc0f8865482ff050400a801102fe1c44002869b018a06844fe875a8343050400a817f0e22075c172818f844e0aa20bfc141011300543ad872d00161a6c01582e9058a085c00887e9156e05fc185808905ba036c11541418dfa050403dc01100f61d6a0a0c07f0e22005411387850e22075c00a8011017a031434d82eb0f5611141b285d10371044e0ca802680ff1d6c3aa8010802b1b443ad875700231d6c0898015028200440c182e514c201fc14981b305560d72078c16b04e20b6c06d81f301e100463888141002a002c34d80110eb6061e19a8200828300443ad81db0da1005600a8011026f28dc3ad4113946e004201bc6190e21005637e875b0022005434d81410d360abc008803700161c440db81d700161c4415f80bd031601fc0a78363026e150201bc8930da1005e0db81d7031601fc1b040158022044c388801505721bf200ac0110dfa044c13d86d10e221d6c222825303620cd40c7801709b201743b281ed06160e2c01b801502ea0e7c24c41138226004209ac30b026a06e2089c75b03b60354368401180220a540d0875b0b2a002c34d86190dfa061c368802b0226151c2d289cf1302116c39d8736830f1d6c14b818683430044005869b046609b40d681a1054909b6131826c84c305ac139401180220af412b829480231c4400880b98366068c05c40118e220044388805f06c609b4153824504c10af6388805f03160c2413682ad8366068c152c15301150a760cf82a6852b0a5414e42a3844e0b941ae429d853a1c440db805f061209b613680d101b2195214ec711036e004602f80110999092609b8248852b002c34d81b1049e098c136c233029e04fc09d8294802b1fa427184490936127c10d801507e20a72016c445049e00b2008c06f04da04fc07e813b01b2004432a4231831608c214fc01502f10a760e2892c80eb01d409f429580e21952149c66d026e022a148c587119d08a61c781a303660a9c114427182d60b720ccc19905b5092e12582da834f069c11b4153837e)) (q (ReplayFast.packedGroup 6 0x244a015c3e708660384072810b021202d40e6815b06de177a012c433055e18443c080b70046045c3d78793086209bc0a6402383b2039406e88970bae1944316815b070e043c1cd40138daa10cc398819d006e1ebc3c981f304de00ec0098115032e00aa009c22700be02f405f800d023200f411e823907120d6c0f8867500ea053c09e8012801b05f40cb818500ea04fc0a785f1127201c409e85d7038e19d2004c01100361a7c00a843300520abc308800b002e022436a8227068612843b980250722010c006874d001207440ec8023007210c402286dd0126264a011c023032e1a0c08b83330f5d00261c8800907ce128421980290ee60abc30887ad0f02243c05f80350f5e07f437f8045039900d606d810910b50096250843300521dcc157861110c2076401a80bf0bae17a401c8045004a046403c8052808b065c0c28032807303840848024806b10cc01181970d0600aa00ec00b01121b54113801b00be004401a82e5007201140d181b306a60074045404580be01fa01cc22700be00d41728701055e1a7c308804b055a00e2012c2af0c2210cc0ec8023017e1bdc2ec86dd0c9a0fb40e684970e7a22ac2324023822a037434185d9040a0fb40e6873c80370224005805f002206bc12780570daa13dc00d870103060dea00dc00b0112093c02b86d5002200940f184f700be06bc03a8107002a1e0410e80230a0e1cc400d80450616016c3d781f3009200ee0e2803a80b70b2405781630446032c39f8600808b1f1435787928047093c02b86d50052078c10e84f70f02017c0d780750686111c3d3805b03e607d40fb80450e9a10940118027009324e409f814f027201bc22881130115009e0e28085004e0dfc473402383c6243c08380db015e03a409685fb007a008c01f886f13661c4c2f8852b0ac6073431a4045880209940ba8084804b00440058089049e015c36a8049008a093c02f81af00ea035c1b18939004a0a9a02dc30b033e066c3c987df0dc10126024870103c613dc08380598382020202bc1af00be00141758303026a1c0202ac1470e01013e51188c70582030c417857b05622662025c30b0eea06e2024c05f0091011e02f822701ed01160c5800a806f036c072827f0e9900d61af8367036606e2019c6c90e1617c2018c24f00f900ae21980b70411002e008866f0015009609c814e8033031408e400f87ce09dc2b58565040605142a987af08160862005c0250016009400c8015002200d434f84ef00661c040158405008a0804007803700610116380802b084a0ba4277824f0402011439880bb088e019c03e81d1140201dc055404581e21c02019c09d0d3e07ec10b824f10c21e140e489bb12ea1cec0e881eb03b217842fd82630c2a02b40b98675040601c402d80f500660de4398403787ce05b421181930c6e1cec4cb8494806b009400a8019002200d424e84ef0a52207411f85a3113a012c0f585990b2e116c3478373008a099a01ac4ef0a52085c44e823f125e168c032845b08aa07ac2cb8191084210ec1b985eb06320f9c39d828b0aca013c32d8035133e05ba01ac3e70a5215ac14d828b0a5216845428a210d9e18d40dd8348804b005424e801109de1c5400c80370052284411980550e0e00940b5826104ce096c02b8543011e033407d81e10519009610b802508b61c1c29485a11422041c27786f105de0abc13b8611006a128425783730b2e151412040358de208cc083819d008e1c3420082650202060401a4047842e2154148830b03e6015c10d80a10a86055c06740258a52168427784331336169c4ca802506e6011c1f28197030a08442b54055802a28441198263002214a4277801907ce15942a182670de2086c11d817b037e027c045813b05ee01bc17a8664806f1c5406486910043093c1198020805b05ac02c4021805a008200cc019016600da00cc03700160062023c5a1092e2654140899a803300dc00a8a11003100de13e8015006e1b54008868b019201540b5804703d214dc50f872f088e12d2023c16b0466011c02cc0fd05f5015636082ed1016016436382b5085e072402a85990b2e167c186830f0a6a296c3434059849e111c0168063011d01560e485a90b460c34187845b08aa165c343808d011d012e409889d039216642cb845b061e012a023c233049e05ac139802d00ea1b2a01bc27d006e1a7c00a80110052078c27b89f9017610bc534878f058627d40e5857d017a0db40c988410f120a1c13a80a300aa100a01bc015002213dc0f1881d0a4614d43c782c313ea273c15987f3004618f422f8082805b06b4047401d832a086a00bc4ef0021005601b81d7002a005c17281a0802f004400b87011016007401b801503ae063a00ec0170e02004401b801505d61a7c04889e703ae202c11380de802f005401b801101220074172817f01fe005c113401d8122005401b801109de075c00e8a1f031d005e0eb84ef0506005a00ec4ef05d6287c0eb82b7003a0be200bc54103ce07fc2a1831e802b00dc0eb8015002e0164008802d02f21b540eb818b03fe150c0238195051e06ac0b487310886126a02cc017002200b400a86d508ce04ac3a684f7085a077c147852d03ba05a455e857901a900b601b81d700b205e401b81d700b2060c0f382a7056e00b202cc015002e00dc0eb82310e02041c23381e70256) (q (ReplayFast.packedGroup 6 0x96c2ab40018022000400181e30df61c040938003801200040138005000623cc3804003804e0014008800100061374479800a80070014013800112e6001401380030002048c01380050002004402e800d09ea23cc003400d8002009c00288f30e6100260008005004e23cc00940018012000401780308013000400c8030800300240138005002210cc00b81f9004e004400b84f7001200940078433000a078c00082d50b020b141a18015001a16740e78396802b004427b8027086600140b884910442119c3a684010e6201341b7839c801b004400b84f700120094044800503c600042c0801b001a128c258851b0a1216cc185801480372a24008400d8c6a009c00884f70866001416a8581080e0554343846708de255c3a685b3080209a447d873080030094007801700120b140068011000a009c0f184f701f2288c21984650c8a1924251859b0c0e12c4284812f12be11cc246800106f900360088005004e00240128089002e078c27b80f9144610cc2c0805f0b3a11ac0948a93061609cc00a851b03aa231c4d980bd018e18a40068992802b017c04c8015027e00cc015824504490006000804101dd00662948010801f002401380050022160421980250e020abc308801709ee078c511800f14ea01ac0ae40178022009400286d5002e13740034017804a1b54044805f070a00ac05c802c802b017c0d181b3054e1334045810d00420892004c009002e00240448036801300241a180190d3e005400e4019801200142c4808900be009c0d7824f002a0064001801b055e1b543a682eb060610ec18588ae803302240138035000900560048011002a006438040158012228400840098012005400bc0890426022402f832104e602e401c401581120b8a004c089002e00a400a869f0d1e1a2c1098005004e000c34b801100121a5427a842f003d00e603a803b029d007e0028595004e004429483e705c209dc16b825f003e1592004c08900be009c0028009033a068c0d9820d0a0900560028089002e009c00a8035806a1b0200ac089004e001400a80350da900560028595004e000c00880390d9a005415a8728807302240d7805f049e009c01c8004806b095c0234017806a1a7c002858100221a3c27b8016807703f415d4035835e00d4044805f004e001409386f9049e00e621d800901d5005e157801103c614a400b842102bd005e0028595004e00442948161121e0b5c17083d511fe005a01ac027000a022402f80030d1e093c0d7814f01a604ec01a4037835e09e2019c05f04920a9a013c025004e00c200bc635002d009e0198027002202240a58299026100ce012869f011200dc01982c50072021c131802a80730e440088027000a288c0f184f70b020d0c06282c10aee15ec1588abd096614ac314803f03ca0a242af85b30b62059c18d40378022009c0f1869f011200cc162803700be06dc16180bd027e053c117806f02061cc4194886d024900de0398011004e078c51180c5058206242bd82b10e62078c27b88fb104a029c534828901c6056448d40338d3e009c044803300be06dc0168011011202f406c80d110ba00d625c86668067009c00880c510ba1c02013c027000a1b542ca88130021008e0088023006300140308714805f1ff40024027804a00442778026805b026409f402b81a2036433a4027800e0012012c01100472824002401d802200142c084ef0a52165404484a10a9228fc12a8910803700141218010802b0bac00a40178b1a1a6443c4015835e00c2009c11b0d3d003e2c082af03a6047c099400982ca0024200400b800e1b52004c451029d0016004800b000a284400a400b8012004400280890016005400780170296017c08380130306206404781b30429004e2198529125e07ac0ec801300520d0c1418227054e159c360815701ce0abc00e400f800a00440a5800b0112003c00d402182920bf200dc00b0112017c01082e504c62064016826102761b2c00d86428043004400280090016022449781d100be041c178822704c60084037821f00da091c29e83cb005e1c1412c40218112023a00ec0cf003a065c1f689eb00a2046200ec6830065006e06c80748033078c27b80588013001406080088027017c0c5800f06b90026005808900be0024109818b001e01d417d82f901fa091c15d400f80be0ab2004c08900410016044800b002a0044004800509ee078c0078433031a0314027400f842e1a7c15b889f0e020b9c0bb82e2800b1b54004801100160054002843300320152002c00b01121b541138009002200a400a869f000a1c04157801303a207ac0ec801700360074398842f07ce15b444b85d70cba18143098023059a03b4185800f056e1cf4181817d0ed5008e10180e704a1006e00a800b000a1c041758089044e002400d8068803b0674505401b80ce111c11a81f30f0a02f4058401380161b5400282a080130044044800b0012227c380805f011e06cc09040098112002c02f86d500121c040c182e50546068c0d9807b01150026008801500361a7c219801d0016005c044805f055e1844004801307ce009405f802703b2175c30980230f5e06a43c9402381c2008a013c3e7004a02fc2198029055e1844487802b0f5e1e4c21881f304de0c2c013867b1326073407c80930d0d009e05e8185022200342f2839b004e) (ReplayFast.packedGroup 0 0x230002002404482b704f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292223 : (runProg 6 (evenMask 217) (s2292223,get4 s2292223 0) p2292223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h56 h58 h60 h64 h90 h93 h106 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292223 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z938 u3 3),(R u122 (R u106 Z2159 106) 122),Z3417⟩,⟨(R u71 Z320 71),(R u71 Z1175 71),Z2418,(R Z3928 u114 114)⟩,⟨Z540,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R u60 Z2667 60),(R Z4048 u126 126)⟩,⟨Z762,Z1773,(R u60 (R u57 Z3000 57) 60),Z762⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z991 u28 28) u148 148),Z2223,Z3551⟩,⟨(R u71 Z366 71),Z1210,(R u57 Z2490 57),Z3959⟩,⟨Z579,(R u93 Z1580 93),(R u56 Z2757 56),(R Z4092 u114 114)⟩,⟨Z785,Z1852,(R (R (R Z3179 u58 58) u64 64) u190 190),Z785⟩⟩,⟨⟨Z155,(R (R Z1044 u5 5) u29 29),Z2258,Z3701⟩,⟨(R u26 Z446 26),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2607,Z3982⟩,⟨(R u93 Z637 93),Z1604,(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z4129 u126 126)⟩,⟨Z806,(R u37 Z1910 37),(R (R Z3258 u123 123) u125 125),Z806⟩⟩,⟨⟨Z184,Z1126,Z2349,Z3825⟩,⟨Z499,(R Z1392 u123 123),Z2651,Z4006⟩,⟨(R u7 Z720 7),Z1655,(R u56 Z2869 56),Z4161⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z2000 71) 101),Z3325,(R u26 Z878 26)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z947,Z2183,Z3427⟩,⟨(R u71 Z331 71),(R u56 Z1189 56),Z2432,Z3939⟩,⟨Z547,Z1540,(R u37 Z2703 37),Z4068⟩,⟨Z769,Z1799,(R u57 Z3010 57),Z769⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z996 u28 28) u148 148),(R u60 Z2231 60),Z3632⟩,⟨(R u71 Z370 71),Z1222,(R u57 Z2503 57),Z3965⟩,⟨Z591,Z1584,(R u56 Z2764 56),Z4106⟩,⟨Z791,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z791⟩⟩,⟨⟨Z159,(R u93 Z1058 93),Z2267,Z3745⟩,⟨(R u26 Z457 26),Z1358,(R Z2618 u179 179),Z3988⟩,⟨Z680,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 Z2811 56),(R Z4141 u114 114)⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),(R (R Z3263 u123 123) u125 125),(R u1 Z814 1)⟩⟩,⟨⟨Z247,(R u7 Z1137 7),Z2383,Z3896⟩,⟨Z512,Z1428,(R u60 Z2655 60),(R Z4011 u114 114)⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1692 65) 101),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z728 u143 143)⟩,⟨(R u26 Z882 26),Z2029,Z3352,(R u26 Z882 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z958,(R Z2193 u171 171),Z3489⟩,⟨(R u7 Z340 7),Z1196,(R (R Z2456 u64 64) u176 176),Z3945⟩,⟨Z557,Z1560,(R Z2722 u181 181),(R Z4073 u114 114)⟩,⟨Z773,Z1818,(R u57 Z3014 57),Z773⟩⟩,⟨⟨(R u65 Z71 65),Z1002,Z2241,Z3651⟩,⟨(R u1 Z396 1),(R u57 (R u26 Z1244 26) 57),(R (R Z2563 u58 58) u178 178),Z3970⟩,⟨Z596,Z1589,(R u56 Z2768 56),(R Z4112 u126 126)⟩,⟨Z797,(R u101 Z1898 101),(R (R Z3232 u64 64) u191 191),Z797⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1100 u30 30) u150 150),(R u101 Z2317 101),Z3753⟩,⟨(R u106 Z473 106),(R (R Z1365 u28 28) u155 155),(R (R Z2642 u113 113) u123 123),(R Z3993 u114 114)⟩,⟨(R Z702 u110 110),Z1636,Z2824,(R Z4147 u114 114)⟩,⟨Z864,Z1958,(R (R (R Z3316 u120 120) u124 124) u126 126),Z864⟩⟩,⟨⟨Z290,(R u7 Z1148 7),Z2389,Z3906⟩,⟨Z520,(R (R Z1444 u90 90) u124 124),(R u56 Z2659 56),Z4035⟩,⟨(R u71 Z742 71),Z1728,(R u57 Z2922 57),(R u71 Z742 71)⟩,⟨Z902,Z2048,Z3384,Z902⟩⟩⟩,⟨⟨⟨Z35,Z971,(R Z2218 u105 105),Z3506⟩,⟨(R u7 Z344 7),(R u56 Z1201 56),(R Z2483 u110 110),Z3953⟩,⟨(R (R Z571 u28 28) u140 140),Z1572,(R (R Z2748 u113 113) u125 125),Z4080⟩,⟨Z777,(R Z1842 u164 164),(R u57 Z3111 57),Z777⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1019,(R u106 Z2251 106),Z3666⟩,⟨(R u65 Z424 65),(R u26 Z1296 26),Z2594,Z3975⟩,⟨Z629,(R u93 Z1594 93),Z2773,(R Z4120 u114 114)⟩,⟨Z801,Z1905,(R (R Z3236 u64 64) u191 191),Z801⟩⟩,⟨⟨Z180,Z1121,Z2339,Z3811⟩,⟨(R u106 Z484 106),(R Z1388 u89 89),Z2647,Z4000⟩,⟨(R u7 Z710 7),Z1647,(R Z2855 u120 120),(R Z4153 u114 114)⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1974 7) 37),Z3321,(R u26 Z873 26)⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1167 71),Z2404,Z3919⟩,⟨Z526,(R (R u93 (R Z1495 u89 89) 93) u125 125),Z2663,Z4042⟩,⟨(R u71 Z749 71),(R u106 Z1753 106),(R u57 Z2926 57),(R u71 Z749 71)⟩,⟨Z924,(R Z2060 u120 120),Z3390,Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z940 u3 3),(R (R u106 (R Z2165 u105 105) 106) u110 110),Z3420⟩,⟨(R u71 Z321 71),Z1182,Z2420,Z3930⟩,⟨Z541,(R u93 Z1528 93),Z2683,Z4049⟩,⟨Z764,(R (R Z1787 u3 3) u33 33),(R u60 (R u57 Z3001 57) 60),Z764⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z992 u28 28) u148 148),Z2228,Z3610⟩,⟨(R u71 Z367 71),Z1213,(R u57 Z2493 57),Z3960⟩,⟨Z581,(R u93 Z1581 93),Z2758,Z4094⟩,⟨Z787,Z1857,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z787⟩⟩,⟨⟨Z156,(R (R Z1049 u5 5) u29 29),(R u106 Z2260 106),Z3703⟩,⟨Z451,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2613,Z3984⟩,⟨(R Z647 u69 69),Z1606,Z2806,Z4130⟩,⟨Z808,(R u37 Z1911 37),(R (R Z3259 u123 123) u125 125),Z808⟩⟩,⟨⟨Z185,Z1128,(R Z2351 u42 42),Z3854⟩,⟨Z500,(R (R Z1393 u89 89) u123 123),(R u60 (R u56 Z2652 56) 60),Z4007⟩,⟨(R u7 Z722 7),Z1656,(R u56 Z2875 56),(R Z4167 u126 126)⟩,⟨(R u26 Z879 26),Z2022,Z3327,(R u26 Z879 26)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z948,Z2185,Z3469⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1191 56),Z2435,Z3940⟩,⟨Z548,Z1553,(R u37 Z2710 37),Z4069⟩,⟨Z770,Z1813,(R u57 Z3011 57),Z770⟩⟩,⟨⟨(R u65 Z67 65),Z997,Z2232,Z3635⟩,⟨Z386,Z1225,Z2548,Z3967⟩,⟨Z593,Z1585,(R u56 Z2765 56),Z4107⟩,⟨Z794,(R u101 Z1890 101),Z3211,Z794⟩⟩,⟨⟨Z160,(R Z1072 u69 69),(R Z2274 u124 124),Z3746⟩,⟨(R Z462 u42 42),(R (R Z1362 u28 28) u155 155),(R Z2619 u179 179),Z3989⟩,⟨Z699,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2813 56),Z4142⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z3300,(R u65 Z840 65)⟩⟩,⟨⟨Z284,(R u7 Z1139 7),Z2385,Z3898⟩,⟨(R Z514 u3 3),Z1437,(R u60 Z2656 60),Z4012⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u71 Z733 71)⟩,⟨(R u26 Z884 26),(R u56 Z2030 56),Z3353,(R u26 Z884 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z961,(R Z2194 u171 171),Z3500⟩,⟨(R u7 Z341 7),(R u56 Z1197 56),(R (R Z2458 u64 64) u176 176),Z3947⟩,⟨(R (R Z567 u28 28) u140 140),Z1562,(R u101 Z2729 101),Z4074⟩,⟨Z774,Z1822,(R u57 Z3015 57),Z774⟩⟩,⟨⟨Z87,Z1004,(R u60 Z2242 60),Z3661⟩,⟨(R u1 Z401 1),(R u57 (R u26 Z1245 26) 57),(R (R Z2565 u58 58) u178 178),Z3972⟩,⟨Z597,(R u93 Z1590 93),(R u56 Z2769 56),Z4113⟩,⟨Z798,(R u101 Z1899 101),(R (R Z3233 u64 64) u191 191),Z798⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z1102 u30 30) u150 150),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3754⟩,⟨Z477,(R (R Z1366 u28 28) u155 155),(R Z2643 u113 113),Z3994⟩,⟨(R Z703 u110 110),Z1638,Z2832,Z4148⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1962 7) 37),Z3317,(R u26 Z866 26)⟩⟩,⟨⟨Z291,(R u7 Z1149 7),Z2392,Z3910⟩,⟨Z522,(R (R Z1446 u90 90) u124 124),(R u56 Z2660 56),Z4037⟩,⟨(R u71 Z745 71),(R (R Z1734 u33 33) u42 42),(R u57 Z2923 57),(R u71 Z745 71)⟩,⟨Z917,Z2052,Z3385,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z973,(R (R Z2219 u105 105) u123 123),Z3519⟩,⟨(R u71 Z362 71),(R u56 Z1202 56),(R Z2484 u110 110),(R Z3954 u114 114)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1574 u29 29),Z2753,Z4083⟩,⟨Z778,(R Z1843 u164 164),(R u57 Z3116 57),Z778⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1020,(R u106 Z2253 106),Z3668⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2600,(R Z3978 u126 126)⟩,⟨(R u93 Z631 93),(R u93 Z1595 93),Z2778,(R Z4121 u114 114)⟩,⟨Z802,(R u37 Z1906 37),Z3245,Z802⟩⟩,⟨⟨Z181,Z1123,Z2343,Z3820⟩,⟨Z493,(R (R Z1389 u89 89) u123 123),(R u56 Z2648 56),Z4002⟩,⟨(R u7 Z713 7),Z1651,(R Z2857 u120 120),(R (R Z4156 u114 114) u126 126)⟩,⟨(R u26 Z875 26),(R u101 (R u71 Z1988 71) 101),Z3322,(R u26 Z875 26)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1169 71),Z2408,Z3920⟩,⟨Z529,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R u60 (R u56 Z2664 56) 60),Z4043⟩,⟨(R u71 Z751 71),(R u106 Z1756 106),(R u57 Z2927 57),(R u71 Z751 71)⟩,⟨Z926,(R u57 Z2076 57),Z3412,Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z943 u3 3),Z2170,Z3424⟩,⟨(R u71 Z327 71),Z1184,Z2427,(R Z3936 u126 126)⟩,⟨Z545,(R u93 Z1529 93),(R (R (R Z2694 u114 114) u120 120) u124 124),Z4066⟩,⟨Z765,(R (R Z1788 u3 3) u33 33),(R u60 (R u57 Z3002 57) 60),Z765⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z994 u28 28) u148 148),(R u60 Z2229 60),Z3611⟩,⟨(R u71 Z368 71),Z1219,(R u57 Z2497 57),Z3961⟩,⟨Z584,(R u93 Z1582 93),Z2760,(R Z4100 u126 126)⟩,⟨Z788,Z1866,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z788⟩⟩,⟨⟨Z157,(R u93 Z1051 93),(R u106 Z2262 106),Z3742⟩,⟨(R u26 Z452 26),Z1341,(R Z2615 u179 179),Z3986⟩,⟨Z652,Z1614,(R u56 Z2807 56),Z4131⟩,⟨Z809,(R u37 Z1913 37),(R (R Z3260 u123 123) u125 125),Z809⟩⟩,⟨⟨Z186,Z1129,(R Z2354 u42 42),Z3866⟩,⟨Z503,Z1425,(R u56 Z2653 56),Z4009⟩,⟨(R u7 Z723 7),Z1657,(R (R (R u56 Z2880 56) u64 64) u184 184),(R u7 Z723 7)⟩,⟨Z880,(R u56 Z2025 56),Z3328,Z880⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z950,Z2188,Z3471⟩,⟨Z334,Z1193,Z2439,Z3941⟩,⟨Z550,Z1558,(R u37 Z2712 37),Z4071⟩,⟨Z771,Z1814,(R u57 Z3012 57),Z771⟩⟩,⟨⟨(R u65 Z68 65),Z999,(R u60 Z2233 60),Z3644⟩,⟨Z387,(R Z1231 u120 120),Z2560,Z3968⟩,⟨Z594,Z1586,(R u56 Z2766 56),(R Z4108 u114 114)⟩,⟨Z795,(R u101 Z1891 101),Z3226,Z795⟩⟩,⟨⟨Z161,Z1076,(R u37 Z2278 37),Z3749⟩,⟨Z467,(R (R Z1363 u28 28) u155 155),Z2626,Z3991⟩,⟨(R Z700 u110 110),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 Z2815 56),(R Z4145 u126 126)⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R (R (R Z3311 u120 120) u124 124) u126 126),(R u65 Z849 65)⟩⟩,⟨⟨Z285,(R u7 Z1143 7),Z2386,Z3900⟩,⟨(R Z515 u3 3),(R (R Z1442 u90 90) u124 124),Z2657,(R Z4015 u126 126)⟩,⟨(R u71 Z736 71),Z1712,(R u57 Z2919 57),(R u71 Z736 71)⟩,⟨Z887,(R u56 Z2031 56),Z3359,Z887⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z966,(R Z2195 u171 171),Z3501⟩,⟨(R u7 Z342 7),Z1199,(R (R Z2460 u64 64) u176 176),Z3948⟩,⟨(R (R Z569 u28 28) u140 140),Z1563,(R u101 Z2736 101),(R Z4077 u126 126)⟩,⟨Z775,Z1825,(R u57 Z3106 57),Z775⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1017,(R u60 Z2243 60),Z3663⟩,⟨(R u1 Z402 1),(R u57 Z1250 57),(R (R Z2566 u58 58) u178 178),Z3973⟩,⟨Z598,(R u93 Z1591 93),Z2770,Z4116⟩,⟨Z799,(R u101 Z1901 101),(R (R Z3234 u64 64) u191 191),Z799⟩⟩,⟨⟨Z178,Z1105,Z2332,Z3756⟩,⟨(R u106 Z479 106),Z1373,(R (R Z2644 u113 113) u123 123),(R Z3997 u126 126)⟩,⟨(R Z704 u110 110),Z1641,Z2843,(R Z4151 u126 126)⟩,⟨Z868,(R u37 (R u7 Z1971 7) 37),Z3318,Z868⟩⟩,⟨⟨Z293,(R u71 Z1163 71),Z2394,Z3914⟩,⟨Z523,(R u93 Z1481 93),(R u60 Z2661 60),Z4039⟩,⟨(R u71 Z746 71),(R (R Z1737 u33 33) u42 42),(R u57 Z2924 57),(R u71 Z746 71)⟩,⟨Z919,Z2055,Z3386,Z919⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z976,(R (R Z2220 u105 105) u123 123),Z3545⟩,⟨(R u71 Z364 71),Z1203,Z2486,Z3955⟩,⟨Z575,(R Z1577 u29 29),(R u56 Z2754 56),Z4088⟩,⟨Z779,(R Z1844 u164 164),(R u57 Z3117 57),Z779⟩⟩,⟨⟨Z141,Z1021,Z2254,Z3670⟩,⟨Z440,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2604,Z3979⟩,⟨Z632,Z1597,(R (R (R Z2800 u114 114) u120 120) u126 126),Z4122⟩,⟨Z803,(R u37 Z1907 37),Z3247,Z803⟩⟩,⟨⟨Z182,Z1124,Z2344,Z3821⟩,⟨Z496,(R (R Z1390 u89 89) u123 123),(R u60 Z2649 60),Z4004⟩,⟨(R u7 Z714 7),Z1653,(R u56 Z2862 56),(R Z4157 u114 114)⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),Z3323,Z876⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1171 71),Z2411,Z3924⟩,⟨Z535,(R (R u93 Z1497 93) u125 125),(R u60 (R u56 Z2665 56) 60),(R Z4044 u114 114)⟩,⟨Z758,(R Z1761 u114 114),(R u57 Z2928 57),Z758⟩,⟨Z932,(R u57 Z2080 57),Z3413,Z932⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z945,Z2181,Z3425⟩,⟨(R u71 Z330 71),Z1187,Z2430,Z3938⟩,⟨Z546,(R u93 Z1534 93),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4067⟩,⟨Z768,(R (R Z1791 u3 3) u33 33),(R u60 (R u57 Z3003 57) 60),Z768⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z995 u28 28) u148 148),Z2230,Z3613⟩,⟨(R u71 Z369 71),Z1220,(R u57 Z2499 57),Z3963⟩,⟨Z587,(R u93 Z1583 93),Z2762,Z4102⟩,⟨Z790,Z1868,(R (R (R Z3183 u30 30) u58 58) u190 190),Z790⟩⟩,⟨⟨Z158,(R u93 Z1054 93),(R u106 Z2264 106),Z3743⟩,⟨(R u26 Z454 26),Z1353,(R Z2616 u179 179),Z3987⟩,⟨Z679,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u56 Z2808 56),Z4140⟩,⟨Z811,(R u37 Z1914 37),(R Z3262 u123 123),Z811⟩⟩,⟨⟨Z187,(R u7 Z1135 7),Z2382,Z3868⟩,⟨Z509,Z1426,(R u56 Z2654 56),Z4010⟩,⟨(R u7 Z725 7),Z1658,(R (R (R u56 Z2881 56) u64 64) u184 184),(R u7 Z725 7)⟩,⟨(R u26 Z881 26),(R u56 Z2028 56),Z3351,(R u26 Z881 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z952,(R Z2191 u171 171),Z3488⟩,⟨(R u7 Z339 7),(R u56 Z1195 56),Z2450,Z3943⟩,⟨Z551,Z1559,(R u37 Z2714 37),Z4072⟩,⟨Z772,Z1817,(R u57 Z3013 57),Z772⟩⟩,⟨⟨(R u65 Z69 65),Z1000,(R u60 Z2240 60),Z3645⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1239 26) 57),(R (R Z2562 u58 58) u178 178),Z3969⟩,⟨Z595,Z1588,(R u56 Z2767 56),Z4109⟩,⟨Z796,(R u101 Z1892 101),Z3231,Z796⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z1097 u30 30) u150 150),(R u37 Z2281 37),Z3752⟩,⟨(R u106 Z470 106),(R (R Z1364 u28 28) u155 155),(R (R Z2641 u113 113) u123 123),Z3992⟩,⟨(R Z701 u110 110),Z1634,Z2817,Z4146⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1957 u110 110),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z287,(R u7 Z1146 7),Z2388,Z3902⟩,⟨(R Z519 u3 3),(R (R Z1443 u90 90) u124 124),(R u60 (R u56 Z2658 56) 60),Z4016⟩,⟨(R u71 Z739 71),Z1724,(R u57 Z2920 57),(R u71 Z739 71)⟩,⟨Z891,Z2033,Z3382,Z891⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z970,(R (R Z2217 u105 105) u123 123),Z3505⟩,⟨(R u7 Z343 7),(R u56 Z1200 56),(R (R Z2461 u64 64) u176 176),Z3952⟩,⟨(R (R Z570 u28 28) u140 140),Z1571,(R u101 Z2742 101),Z4078⟩,⟨Z776,(R Z1839 u164 164),(R u57 Z3110 57),Z776⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1018,(R u106 Z2250 106),Z3665⟩,⟨(R u65 Z415 65),(R u57 Z1251 57),(R (R Z2567 u58 58) u178 178),(R Z3974 u114 114)⟩,⟨(R u93 Z628 93),(R u93 Z1592 93),Z2771,Z4118⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),(R (R Z3235 u64 64) u191 191),Z800⟩⟩,⟨⟨Z179,Z1109,Z2333,Z3757⟩,⟨(R u106 Z481 106),Z1384,(R (R Z2646 u113 113) u123 123),Z3998⟩,⟨Z705,Z1642,Z2850,Z4152⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1973 7) 37),Z3319,(R u26 Z869 26)⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1165 71),Z2401,Z3916⟩,⟨Z525,(R u93 Z1487 93),(R u60 Z2662 60),Z4040⟩,⟨(R u71 Z748 71),(R u106 Z1749 106),(R u57 Z2925 57),(R u71 Z748 71)⟩,⟨Z922,(R Z2058 u120 120),Z3388,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z982,(R (R Z2222 u105 105) u123 123),Z3546⟩,⟨(R u71 Z365 71),Z1209,(R Z2487 u110 110),(R Z3958 u126 126)⟩,⟨Z577,(R Z1579 u29 29),(R u56 Z2755 56),Z4090⟩,⟨Z780,Z1845,Z3166,Z780⟩⟩,⟨⟨Z153,Z1022,Z2256,Z3696⟩,⟨(R u26 Z443 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2606,Z3980⟩,⟨(R u93 Z635 93),Z1598,(R (R (R Z2801 u114 114) u120 120) u126 126),(R Z4128 u126 126)⟩,⟨Z804,(R u37 Z1908 37),Z3257,Z804⟩⟩,⟨⟨Z183,Z1125,Z2345,Z3823⟩,⟨Z497,(R (R Z1391 u89 89) u123 123),Z2650,Z4005⟩,⟨(R u7 Z716 7),Z1654,(R u56 Z2863 56),(R Z4160 u126 126)⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),Z3324,Z877⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1172 71),Z2414,Z3926⟩,⟨Z538,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R u56 Z2666 56),Z4045⟩,⟨Z761,Z1765,(R (R (R u57 Z2929 57) u58 58) u185 185),Z761⟩,⟨Z935,(R (R Z2086 u33 33) u42 42),Z3415,Z935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292223 ok2292223)
