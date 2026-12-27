import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2064451) (lf 155653) (lf 155653)) (lf 99517145063587) (lf 15906611405) (lf 1040503)) (node (lf 95117487743109) (lf 1433773) (lf 123709622395033) (lf 3277079)) (node (lf 810733704834072708) (lf 101167217803412) (lf 9445746397715736690848) (lf 10200743943)) (node (lf 414364153214640148) (lf 5167980613) (lf 139104396091621) (lf 15302197288))) (node (node (node (lf 4630585349) (lf 2064591) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 62128917192777) (lf 69827243663423)) (node (lf 5435957261) (lf 7449468967) (lf 53332555702301) (lf 3326257)) (node (lf 118207768879251) (lf 101717107974297) (lf 131407277777095) (lf 1867783)) (node (lf 1826975) (lf 127008023060679) (lf 69826438324327) (lf 2064556))) (node (node (node (lf 1122439) (lf 17047519358) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 8265082710607389065360) (lf 141304358904033)) (node (lf 1204243) (lf 11215908654132681310224) (lf 69825498701911) (lf 3342663)) (node (lf 17593863929864) (lf 35738356211743) (lf 7584161865) (lf 117657945423896)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 1974385) (lf 13087719478))) (node (node (lf 84122371432581) (lf 468400752277372936) (lf 531476438915366982) (lf 3285391)) (node (lf 29138736029701) (lf 132504104607913) (lf 1843297) (lf 3277151)) (node (lf 7969822190145161560200) (lf 35738289045536) (lf 1080992019110232232) (lf 15302098972)) (node (lf 123708011454621) (lf 1925339) (lf 9445818463007429755056) (lf 126456722931776)))) (node (node (node (node (lf 1106053) (lf 15302459464) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 647239) (lf 8523800679)) (node (lf 112710479093893) (lf 1925295) (lf 123159866572952) (lf 3244321)) (node (lf 30238247673875) (lf 279253416822489110) (lf 13060772241828601151522) (lf 11275395112)) (node (lf 990879889489035404) (lf 125907840344261) (lf 139104396091565) (lf 139649252048936))) (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 101553310987325458780586000) (lf 572024230805094462)) (node (lf 3288604689) (lf 16040468655) (lf 123709890977949) (lf 3211583)) (node (lf 118209782145171) (lf 106115288703145) (lf 130857454854310) (lf 2064391)) (node (lf 53328528793629) (lf 1646665) (lf 110621361574202983892762670) (lf 12080144436))) (node (node (node (lf 1122313) (lf 17047715966) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 745555) (lf 141304224686273)) (node (lf 10134659219) (lf 106114751783085) (lf 69825364418591) (lf 3260747)) (node (lf 88520954929289) (lf 69823216672815) (lf 132506789404901) (lf 16912678936)) (node (lf 87046201075363972919820304) (lf 8560262142083443769480) (lf 508967238281003056) (lf 117659958689846))) (node (node (lf 110511187370117) (lf 92919941079177) (lf 122610110881991) (lf 3211529)) (node (lf 3557007381) (lf 3557187619) (lf 53332622934096) (lf 3178861)) (node (lf 1794205) (lf 140750441873584) (lf 7449960547) (lf 139648446742556)) (node (lf 123708011454609) (lf 6241787981) (lf 974899) (lf 13422362691)))) (node (node (node (node (lf 1204359) (lf 139651399532616) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1695943) (lf 7986798647)) (node (lf 385055) (lf 15906218149) (lf 1810651) (lf 3227941)) (node (lf 30238650327059) (lf 531458844581478422) (lf 1892455) (lf 12214255623)) (node (lf 4228112407) (lf 1026932878649893058) (lf 130307497500845) (lf 1597612))) (node (node (node (lf 13221601413) (lf 15302656096) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 132506252353741) (lf 140754603065566)) (node (lf 10805715085) (lf 1450033) (lf 139103322218653) (lf 3350935)) (node (lf 7896026205551422750854) (lf 864792845495992488) (lf 130857387475110) (lf 92369177608216)) (node (lf 18143888220177) (lf 57729796874311) (lf 140203907735783) (lf 13893009460))) (node (node (lf 40134925950981) (lf 8486322024707295297670) (lf 6174687300) (lf 1157564758318907584)) (node (lf 29138736029715) (lf 132504104607919) (lf 140202833862875) (lf 3244369)) (node (lf 119309428007061) (lf 11732696719070564040734) (lf 132506789404841) (lf 98966515908636)) (node (lf 106113677910169) (lf 876611) (lf 132507191877809) (lf 131953610063926))) (node (node (lf 110512261177481) (lf 128105521160359) (lf 122060287959238) (lf 3211535)) (node (lf 99516071190675) (lf 1482805) (lf 123710025212121) (lf 3211631)) (node (lf 119857371906194) (lf 1153027619828400288) (lf 1941613) (lf 105564391079976)) (node (lf 11208532131) (lf 7315628109) (lf 811091) (lf 15033172035)))) (node (node (node (node (lf 873787397950718084) (lf 1867983) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 53331750395977) (lf 17249050861)) (node (lf 1433759) (lf 3288719399) (lf 53332555816989) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 101167352037526) (lf 4353927054535982596134) (lf 14362001415)) (node (lf 1319071) (lf 56630687899719) (lf 69826572574827) (lf 15033794656))) (node (node (node (lf 73735) (lf 139653010145376) (lf 73735) (lf 73735)) (lf 88859811120685952352403462) (lf 123709085524113) (lf 17114710238)) (node (lf 14026940553) (lf 35737416572945) (lf 1135028616763637916) (lf 3342661)) (node (lf 18143619751945) (lf 35738221977629) (lf 62129454243881) (lf 105563317338136)) (node (lf 53328528777233) (lf 468418346611163144) (lf 140203773452463) (lf 131953475846196))) (node (node (lf 40134926082057) (lf 26940786647049) (lf 6174572564) (lf 3195139)) (node (lf 3556941843) (lf 106114751766673) (lf 122610245099679) (lf 3277149)) (node (lf 7969714099905612644488) (lf 35738356162593) (lf 128108474212521) (lf 109961632350236)) (node (lf 106113677893785) (lf 1794253) (lf 9445818464107210014896) (lf 109964048269376))) (node (node (lf 7379454313395251101828) (lf 8560081976655523119240) (lf 122060220711062) (lf 3326223)) (node (lf 99516071190661) (lf 32988906012692) (lf 9445746397716005191888) (lf 3342703)) (node (lf 51131384602653) (lf 811075) (lf 132507057873069) (lf 11274936360)) (node (lf 29139809902627) (lf 14027432077) (lf 2072805) (lf 15435874371))))) (node (node (node (node (node (lf 286725) (lf 2064579) (lf 286725) (lf 286725)) (lf 125905424130211) (lf 14832738445) (lf 974951)) (node (lf 95118293082253) (lf 1417379) (lf 123159866687688) (lf 3326231)) (node (lf 810733705035423876) (lf 1499191) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 10805813397) (lf 4899512325) (lf 132507057823949) (lf 126455112319016))) (node (node (node (lf 2483200005) (lf 17047347326) (lf 2483200005) (lf 2483200005)) (lf 25841275035683) (lf 53331750363153) (lf 69827243532351)) (node (lf 2214731785) (lf 7449600047) (lf 6241755165) (lf 3195197)) (node (lf 100615985504407) (lf 106115288719529) (lf 131407277777063) (lf 1867911)) (node (lf 1318945) (lf 7896134315035445444742) (lf 69826438324271) (lf 17047060606))) (node (node (node (lf 1237127) (lf 16913317990) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 8855378520966094717072) (lf 141304358904001)) (node (lf 1543675923) (lf 11216124826914795094032) (lf 53332690001951) (lf 3162443)) (node (lf 84122774184073) (lf 69823350956087) (lf 7584161833) (lf 123155503644696)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 62129856716849) (lf 109963377180726))) (node (node (lf 92918464454789) (lf 468400752277356552) (lf 531476438915366934) (lf 3326211)) (node (lf 1677893637) (lf 132503030800529) (lf 53332690051105) (lf 3318163)) (node (lf 1302685) (lf 35738154827808) (lf 1080992018976014504) (lf 126454307012636)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 1007735) (lf 131954281152576)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 778319) (lf 8523800663)) (node (lf 112711552966797) (lf 128654538801314) (lf 1794139) (lf 3326241)) (node (lf 47830433718291) (lf 531458844581576742) (lf 15906709733) (lf 1409159)) (node (lf 2214846487) (lf 112713432342661) (lf 132507057627309) (lf 12081004596))) (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 101553901283135817486237712) (lf 572024230804963390)) (node (lf 5436088337) (lf 1433767) (lf 139103053766813) (lf 3244351)) (node (lf 118209782210711) (lf 106115288703129) (lf 1071984270166769830) (lf 2064519)) (node (lf 35736342749209) (lf 44535120453701) (lf 132507192090855) (lf 13087703092))) (node (node (lf 13745036271621) (lf 127005875364007) (lf 679955) (lf 141304224555201)) (node (lf 1220755) (lf 132503030849709) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 101715631349911) (lf 69823216672799) (lf 128108608659657) (lf 139648178307096)) (node (lf 88521357631641) (lf 8560262142083443753096) (lf 508967238012370992) (lf 123157516910646))) (node (node (lf 110512261111941) (lf 101716705222823) (lf 122610110881943) (lf 3326217)) (node (lf 3556941829) (lf 3557187603) (lf 53332622934048) (lf 3195245)) (node (lf 1302675) (lf 140750441873568) (lf 549499634927362146) (lf 11544100904)) (node (lf 8265006124671624773776) (lf 7315529805) (lf 1007715) (lf 13423370312)))) (node (node (node (node (lf 1335431) (lf 14362001487) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 1827023) (lf 7986667575)) (node (lf 9961593105864873607174) (lf 15906218125) (lf 1827035) (lf 3309861)) (node (lf 47832446984211) (lf 101167352037526) (lf 61029808365639) (lf 12214919222)) (node (lf 6375596055) (lf 918844288368394372) (lf 139104127393965) (lf 1409103))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 123709085556881) (lf 17181958382)) (node (lf 14026940557) (lf 35737416622121) (lf 139103053652125) (lf 3178821)) (node (lf 1253401) (lf 864792845495992472) (lf 1908841) (lf 11543969816)) (node (lf 35736342732825) (lf 44535120453641) (lf 132507192058031) (lf 117659824472116))) (node (node (lf 22541666230281) (lf 1384489) (lf 6174687252) (lf 1157563658807279808)) (node (lf 1677893651) (lf 106114751766697) (lf 140202833862871) (lf 3342673)) (node (lf 119309428072601) (lf 1581121) (lf 128108608430249) (lf 100066027552796)) (node (lf 123705863954585) (lf 876635) (lf 141303419314385) (lf 16912924726))) (node (node (lf 110512261243017) (lf 97318121808009) (lf 999917878962077846) (lf 3244303)) (node (lf 99516339626131) (lf 33538661834789) (lf 123710025212113) (lf 3244399)) (node (lf 1286173) (lf 565315) (lf 200118431989836) (lf 11274838056)) (node (lf 1351843) (lf 14027432133) (lf 811059) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 16107044943) (lf 1089541) (lf 1089541)) (lf 8412526040113757855906) (lf 62127843418185) (lf 140754468831452)) (node (lf 927837191354318982) (lf 4228259887) (lf 6241869853) (lf 3178801)) (node (lf 84023517546408279781031942) (lf 101167352037526) (lf 4353900032388126785574) (lf 14362402902)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 69826572574823) (lf 1867948))) (node (node (node (lf 188423) (lf 15436906598) (lf 188423) (lf 188423)) (lf 96218610196643) (lf 132505178546321) (lf 141304359002353)) (node (lf 11879587985) (lf 62126769446953) (lf 1826911) (lf 3211591)) (node (lf 17593863946260) (lf 173727132655644) (lf 7047274569) (lf 10201096216)) (node (lf 53330676293661) (lf 468418346611146760) (lf 8855513644349823500462) (lf 16912908340))) (node (node (lf 79790579942186610048679940) (lf 216195324652584968) (lf 1761367) (lf 3227907)) (node (lf 15944596496389) (lf 132504104607917) (lf 140202699579551) (lf 3162463)) (node (lf 7969822190145161576596) (lf 35738221944865) (lf 132506789159081) (lf 13892812828)) (node (lf 123705863938201) (lf 1925325) (lf 8892402629997261095088) (lf 117660629778496))) (node (node (lf 7379454317793297612932) (lf 8560118005452542083208) (lf 123709622509769) (lf 3195157)) (node (lf 99516339626117) (lf 29140413874196) (lf 8302034753247350751392) (lf 3252619)) (node (lf 51131384569869) (lf 1614019) (lf 139104127639781) (lf 13892911144)) (node (lf 29139809902597) (lf 14832738501) (lf 2072757) (lf 15436636262))))) (node (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 8707854109071898083468) (lf 974935)) (node (lf 112711552868493) (lf 15772000419) (lf 123159866687640) (lf 3178785)) (node (lf 1237015) (lf 34638307680279) (lf 7181492323) (lf 10470088732)) (node (lf 14832378013) (lf 5167947781) (lf 132507057823917) (lf 131952670539816))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 62127843385361) (lf 69826438225983)) (node (lf 3288473609) (lf 495430047092826150) (lf 12839366271999406604316) (lf 3244349)) (node (lf 118208171548823) (lf 106115288719513) (lf 131407143297191) (lf 15436144742)) (node (lf 18144022470681) (lf 8486430125394151096454) (lf 69826438291503) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 8855446076609906966672) (lf 141304358772929)) (node (lf 3422740499) (lf 11216124835161333678096) (lf 69825498701855) (lf 3195211)) (node (lf 101715094462613) (lf 69823350956079) (lf 62129453998121) (lf 15302066200)) (node (lf 87045020344130017658339344) (lf 8560226109437932765320) (lf 62129722499121) (lf 12214460470))) (node (node (lf 110510650499205) (lf 97318121824421) (lf 531472590289027094) (lf 3350935)) (node (lf 3556974613) (lf 132504104607889) (lf 53332689952801) (lf 3342687)) (node (lf 14698143901) (lf 141300197695665) (lf 7449976939) (lf 131951865233436)) (node (lf 123705863905425) (lf 1679437) (lf 974947) (lf 16913006656)))) (node (node (node (node (lf 1335429) (lf 131954818023496) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 909391) (lf 8523800631)) (node (lf 253969) (lf 11879686309) (lf 6376104027) (lf 3178789)) (node (lf 30238650343447) (lf 531458844581576726) (lf 15906676933) (lf 12080021511)) (node (lf 4228128799) (lf 125907571875973) (lf 139104127590605) (lf 12215222326))) (node (node (node (lf 10000375941) (lf 16913186902) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 123709085556937) (lf 572024230268092478)) (node (lf 5436219409) (lf 1958063) (lf 139103322218701) (lf 3277119)) (node (lf 6715326495144419672198) (lf 101716973658265) (lf 127558852591782) (lf 17046757502)) (node (lf 53328528793625) (lf 57729259987013) (lf 140203907735787) (lf 109963242962996))) (node (node (lf 22541666164741) (lf 6715398561535624495238) (lf 6107619411) (lf 141303419248833)) (node (lf 1237139) (lf 106114751783081) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 119307817394327) (lf 11732417495893667069982) (lf 128108608659625) (lf 92369446043676)) (node (lf 106113677910173) (lf 630851) (lf 508966138500743216) (lf 15302311990))) (node (node (lf 92919001391241) (lf 97318121824393) (lf 119311441649815) (lf 3178765)) (node (lf 83417800140907063963435012) (lf 3691405347) (lf 53332622835744) (lf 3244397)) (node (lf 1794207) (lf 140750441808032) (lf 16040960235) (lf 98967321215016)) (node (lf 2617548835) (lf 6241755205) (lf 1007699) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 15033172047) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 1958095) (lf 8523833451)) (node (lf 1302673) (lf 1062946280693858444) (lf 1810525) (lf 3211559)) (node (lf 47832447049751) (lf 12349530278) (lf 61029808136231) (lf 12886007872)) (node (lf 6375858207) (lf 1026932878448541828) (lf 1957999) (lf 1695916))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 132505178579089) (lf 17181958366)) (node (lf 10805715081) (lf 62125695688745) (lf 1135030266232520908) (lf 3195205)) (node (lf 18143619768341) (lf 833265998702641304) (lf 7584161895) (lf 98966247473176)) (node (lf 53328528777241) (lf 44535120437257) (lf 140203907735727) (lf 123157382692916))) (node (node (lf 40133852274697) (lf 26940786663461) (lf 5503483924) (lf 3162371)) (node (lf 29139004465171) (lf 97318390276241) (lf 140202833862815) (lf 3178845)) (node (lf 119309428007049) (lf 35738356260913) (lf 132506789388489) (lf 105563585773596)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 141303419314353) (lf 139650191573046))) (node (node (lf 6198790635083801870468) (lf 6789194545579406164104) (lf 122060287959190) (lf 3260687)) (node (lf 86321931657349) (lf 33538661720085) (lf 123709890896033) (lf 3285391)) (node (lf 33537319477269) (lf 581699) (lf 132507057873125) (lf 13087604776)) (node (lf 1368227) (lf 14832771277) (lf 679987) (lf 1867843)))) (node (node (node (node (lf 1409359877) (lf 16107823216) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 62128917192781) (lf 2089087)) (node (lf 1187857) (lf 7449485359) (lf 6510321741) (lf 3244337)) (node (lf 87421443301523) (lf 12282282134) (lf 4353927054535982366758) (lf 15033171975)) (node (lf 14966595743) (lf 98531217785703672605851654) (lf 62129856897071) (lf 15436447846))) (node (node (node (lf 319495) (lf 16107995248) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 132506252353681) (lf 141304359002337)) (node (lf 14027202705) (lf 62125695639569) (lf 53332690034775) (lf 3227975)) (node (lf 13745371906056) (lf 173726931255324) (lf 7047274537) (lf 13087473688)) (node (lf 35736342700049) (lf 128107668906181) (lf 9372026984762365821102) (lf 139650057355316))) (node (node (lf 79791760533807327459983364) (lf 468400752277372964) (lf 47834326425623) (lf 3252619)) (node (lf 29139004497941) (lf 132503030833297) (lf 8265145767599913156766) (lf 3211615)) (node (lf 7969822186296669536392) (lf 35738289143856) (lf 1080992019110461640) (lf 117658213859356)) (node (lf 106113677893777) (lf 1794243) (lf 9445818464107209818288) (lf 123158187999296))) (node (node (lf 1207006482650996740) (lf 8560118009301034123400) (lf 123709622509721) (lf 3211543)) (node (lf 810733705035423890) (lf 32988905898004) (lf 9445746397716005191840) (lf 3187075)) (node (lf 270233571774595084) (lf 1630403) (lf 130307900350637) (lf 117659019165736)) (node (lf 1315073083908046852) (lf 15906480325) (lf 1876149) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 663631) (lf 974903)) (node (lf 95118293049477) (lf 1925293) (lf 119311374549144) (lf 3211553)) (node (lf 17044108140563) (lf 34638307581975) (lf 6913024035) (lf 11274616839)) (node (lf 14832345237) (lf 11953832472922519257092) (lf 139104396091597) (lf 16912810024))) (node (node (node (lf 4630814725) (lf 15302574166) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 62128917192721) (lf 572024230805094494)) (node (lf 5435957257) (lf 11879702695) (lf 139103322218715) (lf 3277117)) (node (lf 118209782161559) (lf 101717107875993) (lf 130857454854342) (lf 16107233392)) (node (lf 35736342749213) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 105565196386356))) (node (node (node (lf 1630343) (lf 16913399920) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 712787) (lf 141304224686305)) (node (lf 369322658711633939) (lf 97318524526761) (lf 69825364451415) (lf 3244363)) (node (lf 119307280507029) (lf 69823350956063) (lf 7047028777) (lf 131951596797976)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 508967238281003088) (lf 13893025846))) (node (node (lf 92919001325701) (lf 101716168335525) (lf 531476438915268630) (lf 3178761)) (node (lf 29139004465157) (lf 3691421747) (lf 53332555735073) (lf 3195235)) (node (lf 1286291) (lf 106115221553312) (lf 7315742819) (lf 16912711708)) (node (lf 123708011454617) (lf 5436448837) (lf 974931) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 16913072200) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 1712335) (lf 7986798679)) (node (lf 385041) (lf 15906250925) (lf 549490837760467026) (lf 3195173)) (node (lf 47832447000599) (lf 531454995955236886) (lf 1062977070777794724) (lf 12080701492)) (node (lf 6375612447) (lf 125907840311429) (lf 139104127590573) (lf 1409091))) (node (node (node (lf 11074117765) (lf 139652339056726) (lf 11074117765) (lf 11074117765)) (lf 30239724199971) (lf 132505178579145) (lf 572022031244836926)) (node (lf 2951695242168969035784) (lf 16040452263) (lf 123709890863261) (lf 3326271)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 53330676293663) (lf 40136939708425) (lf 132507192090799) (lf 12080242740))) (node (node (lf 40133852209157) (lf 8486285992611741450374) (lf 5839151123) (lf 1157564759124345056)) (node (lf 1220629) (lf 132503030849705) (lf 123710025195735) (lf 3211601)) (node (lf 119307280507017) (lf 11732696719620923834398) (lf 132506789404873) (lf 11544002588)) (node (lf 123705863954589) (lf 745539) (lf 132507192107241) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 101716168335497) (lf 122609976533143) (lf 3162383)) (node (lf 86321931657363) (lf 3691405331) (lf 53332488618016) (lf 3342701)) (node (lf 1794195) (lf 1153027619828400288) (lf 1958123) (lf 100066832859176)) (node (lf 6644080675) (lf 7315497029) (lf 1007667) (lf 14362894422)))) (node (node (node (node (lf 1597603) (lf 1867855) (lf 1597603) (lf 1597603)) (lf 125906229502117) (lf 1712209) (lf 8523833435)) (node (lf 1433745) (lf 1433647) (lf 6510321755) (lf 3227943)) (node (lf 84022336846697872777953286) (lf 12349530262) (lf 4353927054535982596166) (lf 13422878792)) (node (lf 423372451981025302) (lf 1630279) (lf 62129856929895) (lf 14362706006))) (node (node (node (lf 7231862348606289805445) (lf 16913268832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 132506252353737) (lf 140754603065566)) (node (lf 11879456905) (lf 62126769446959) (lf 1008927827197264028) (lf 3227973)) (node (lf 13745439023113) (lf 864792845361676440) (lf 62129454243913) (lf 100065759117336)) (node (lf 35736342732817) (lf 468418346611163204) (lf 140203773485287) (lf 15302295604))) (node (node (lf 40134926016521) (lf 22542605918217) (lf 50583038361620) (lf 3187075)) (node (lf 1946329107) (lf 132503030833321) (lf 140202699612375) (lf 3244381)) (node (lf 6789122479188201341064) (lf 35738356260897) (lf 132506789388457) (lf 13087506460)) (node (lf 88521223381137) (lf 1679555) (lf 9445818464107210014928) (lf 13087801408))) (node (node (lf 7379382255801213173892) (lf 8560118009301034123428) (lf 118761685827734) (lf 3293455)) (node (lf 99516339658901) (lf 32988906012708) (lf 141302345441441) (lf 3309935)) (node (lf 51129505521685) (lf 680003) (lf 139104396091627) (lf 109962437656616)) (node (lf 1351717) (lf 15906513101) (lf 549504032302579762) (lf 1867971)))) (node (node (node (node (lf 2483101701) (lf 2064463) (lf 2483101701) (lf 2483101701)) (lf 8412526040113757855876) (lf 53331750395921) (lf 69827243663455)) (node (lf 3288473613) (lf 4228243495) (lf 6510321693) (lf 3309873)) (node (lf 100615582834835) (lf 101717107974313) (lf 4353927053985891008550) (lf 15033491552)) (node (lf 1302679) (lf 98531217821735768159698950) (lf 69826572574767) (lf 16107536496))) (node (node (node (lf 581639) (lf 2064612) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 8855446076609906966728) (lf 141304359002305)) (node (lf 7674638256168252833928) (lf 62126769446929) (lf 69825498701915) (lf 3260743)) (node (lf 17593863946248) (lf 35738356211759) (lf 57731273269289) (lf 10201194520)) (node (lf 53328528744465) (lf 128107668971721) (lf 9372022478413690945710) (lf 105565330604086))) (node (node (lf 79791760605864921497911300) (lf 468396903785332744) (lf 52232641372183) (lf 3260675)) (node (lf 1946361877) (lf 106114751733905) (lf 9371954918371161129118) (lf 3244383)) (node (lf 7969822190145161576584) (lf 35738289143840) (lf 1049465172316979368) (lf 123155772080156)) (node (lf 123705863938193) (lf 1925315) (lf 9445818464106941382832) (lf 15302393920))) (node (node (lf 86321394720901) (lf 8560118009301034107016) (lf 119311441666201) (lf 3227927)) (node (lf 810731505810817156) (lf 12416622757) (lf 9445746397716005126304) (lf 3219847)) (node (lf 414348759850450956) (lf 1613893) (lf 139104127639725) (lf 123156577386536)) (node (lf 1315079680977813508) (lf 13758931085) (lf 16913301684) (lf 16107724912))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da284c3790a1110ae203842a870f0dcc1c345a7881a169a266c40d0b51132e20584cc8887102c265405f8072017a02ec03900b9016e01c805a873f00fc1cf439d807e0e721cdc03f073510a62038428823700ec08d411980760462154c41505510e4e1bd839280f3010403c4075808201d203bc04100ed103e20784428883103c2204445881e111221fc40f087d04be021812e8263010c098412d808604b22ddc2ab10e9093e022824e89bf10542dd424d808a0932128c04504a1104e20984de87230dec1c845bd882a16f226ec41309b90e9e1be83a687470df41d143a5882a16fa0c3c37d074901ee020807a8197061c06548d588262352442c04311092746223810f08c5250e1d089428ceb19d404948df800e237c33e46ad8c52172415a86ac92cb112c2fb46ad8c4e17240ca82bd069b1ab41a6488b81ca25921eac4cb07aa222c36e46598cb2001a4e7c06304e927362cd8628939708b412f49c98a8620f24e3c4bb0c71271609483168cab001c0fe86550dfa1a324e1c2dd0596026a43bc06f10ed1bc621c84fa8d8b0f542d386c50dfe1bc24e0c32506d504ae0958316937f011418e49bd8b6a17724ddc12708e526e60218045062526de0938158936b01cc0b049b3808a010c18e49b181ca0be24d7c0e5027526b607289369357161428749a981ca219a4d3c4c9098e22324d2c4bb0b2a18e2342c68501250eae27483ab08c1268e2ca85309343024c0e286858cde1bf4342499f8b0a25f24cec22d0b361472347c6ff0d1d266e15a82bd13330d3c356c6ad012519d637a8674932f109c15e85ca8fab18043ea499585ce21c24c9c6050c0e1f2243bc43b10ed2646170898f865e0d9a4c6c2e70615262e072872e897305cc25c498981d2219a4c3c5b50c6d26160728452930703944924981874211c24bfc3fb092212d24bec20d0a1d25ee093847491770c5c18a8123117525e6120831492ef00cc08048458c0221124bac10508c50c6e082831a92e71914461497186fe0f02405c80b0a8e14ec3c1480b90161dda4b7c0e912490fce16f83f292db01b405f496b8bda11424b4c44708c9259e024825a92cb17a417c496385c20dba4b0c4bb08e912f622684bd08c12576041895c92bf2304467895d83ae06224adc6fd0caa001a35bc6fb0d6d2566087813c92af01cc13e4955821204f24a9c5b10a4d254619188a2929f03a449ac93505f125362c482948d971b2c1ea494b84420c724a4c2e7061d251e21183b8928b03940a0494380e60f1a4a0c5050a0e218a49fc3a10a4d24f62f6845292770434084865c927310841dd493785f624d62fa84529267043c309830c90b70b64164809a85830b0442d8092926306d4277492f821e04ea338c671012524b62c989009257091418a492983760d8a493c49f08a5249622384529247037c4894921884213ba48fc12906311f5630387d48d8f1b1c1ea491d888e114248dc12708ed2466271813a922f070409d4915824e0c5a489c1b5122301640a048458c062112487c127121b0c9c18b490b81160622484c0e508a9241e07282fa920b0b842f04903829209d2364c23d062919861ea86610d912406045829491ff016409e48fd820a04ea43ec1d310f923ee2a28421077123e6093831891ef0e842a5852c90e3184443848f5807600f4187421f81ca0bf210dc21b001a087a065c0cb092205c2430c1e305be2182479c09306a21ab633a86f50d5923c605d809a91df16dc31948ed8b5a23ae2bb85d691d316ac29348e78246026a167c2cf013523961bf889c88df056423783c28d870b94168809a855302ec154809a8caf195c36183d491c7166c26085e291c30c341858113046608c432e48df8dfe196246ec3a70aa60e8a46dc4930c7123662b682ad0b79235e05280a306c123560d0849309bd234e22384628c5f0be4316c5f508a9178e31785e30c5923462f485ef0c55233e04188c0919b0b1c13a48bf890222fa460c2811181232e2cd85c691930e8423c48c78d8a0f52462c63d1187134c31a48c182c6026a45fc1db02b122f6260862a83e309f40f8827e9177090404d48b985ae083413f48b7840609ea45ac33905f922ce10482d704fd22c6122827a915f16c431948a5890211fc45248ad8d021afe37a86be91570e8423b423b847609e2454c019114f0dec1be83c6914b227441248a384820c4a450c23d0625227e166824104f90fce166809a872b0f241e383f307292276223845491370e842964899841a156413c4897893e116244ac4370791224e2ac832d042209ea448c1a102e1223e2ce8597111b024c1ea867111171bfc3624889893e06ec27548878a9a14a2442c19f019a04b2441c1b306c52206122852c90ff08b428c487d83ca026a405c53d101521ee049805f0cde1bf433348798c2214642f9830e8cf31b04332c0930cca19e243bc083017d21d60fa825090e70b6c1b64871845a0c2a42cc61110b121be22385f690db07041af486b81060a52434c5f91011197600380930cb21bfc338465b800e197432d486785ce0be2432c2e705f5218e00383d50cb61bec3634861865e0dc242fc0e905f1217604982c310b719bc37e869a839f077c0e7809a87bf0f7c00c4859845a215e28c85f306152156087846490a708cc2ce851890a304542618341109f118c2fa830c909b20ec425c5351079) (ReplayFast.packedGroup 6 0x178c30a898e956b185c4464a27944e19c2559c10508e52ac602482b104e92abe2f88516955b185c3134893884e224a555c10f126617d4231491381ba244a554c39708cd2a9e1cc85168d730e1c33186b8954b10842a285ca820717b454540fd81fa002c0814aa38c4a13b2550c85311b12a7e1a08a9d835e0d7a54dc5e7088e112c28d8a998cb21aec1cd428b85560a2a54bc16705061c22171c60d152d0a2e0fa828a859f0b8c1674a9785ce0d0c1864a958d7a1b1a1e5c4370795036e02680db02812a4e2f7862891cf0c9418a83170496239a548c2ed05de1962547c22d04c12a361a1860d0c552a2e30584c10c4d2786305846113c2189a544c45913ca0e044464a87855e0932542c2bb11052a0e2b485f6911f17342e48427083a223a540c3a112a516be2d785dc94ff062c0c984ea94fb07fc12f4a7b91fe062c4884a798be2146a526c95b149929de2d6863094eb038c32d4a73860e09824f4c6db145a27a44464a71821a04ea537c2b3068a0d72536c2490a5129ae054814094d3168c3144a67857206f41b14a65835a043409f4a638b3218a2530c407081613a252fc13704bd29761bb837308a1281e503838694b723d43884a59880e10342e340c78896031a52bc9e313f6223252ac8170fea1c844464a5380aa0502528c5fd0f75293e34d82c48fe70c2c3f9830c949b1a340ff4a4b837a197a524c087006d291e2fe883e948b098c0f68260948706d409d4a418542098251fc23904c1041e0698107027528f64108017001e00543844a3b80a606c40a0493b927628de2c48593103916362c0858d103b207400b800f002a006251aca370c35163e51a85890b1d28e630288d2946f16243c54a358f3e16043cd4a3385620db2518c105062d28be30387a4945b0d2c1a486709457064409d4a2985d20bac0fd865b13b9289e33d833c942f014c50b4a25837213ba511c1f704b927562e689d5084e19c2510c9f308a6198636c8660943f097400f8260943b0a743144a1b80b2097a50cc03b007204fa50bc1bd028120d631e863b10692856203840d0b95284e1f483e708b1163e2c7883c942307045064a0f809a0502506c407081613b2505c3871139282615a80590842098415085ca940f01340138262940b107424e84e88db3114c1f684548cc3198436c84a48dab27cc33786750daa1b842218447113a114c1f684a49407009c32c869494030b1412e49ff82f2114a4fec9f3088527ee1bb837308a927e62fc884093ef0ae40de836093eb06ac0c9813a93e711242468452891f112424b84bf091d237e223844b11be046a4f8c66f0ce21acc32c844b08a611541f6838693df06340c7862a83931a140e449ed881a102c31349d58b9a172420e89d493d3167c314477b8ef627a24f5c215060127a60078017002a1ac24f3c59b0c12189a4f2c449092e114a272c5cb09ca178a3ffc00f0ffd278e01d8039027927861cb85950a4d277e262811a93bb0d141a3865e918f10ac32b86cc8f631ec446349db8ada137a4ecc1c103661d7a3e3c7c7002e003c00a870493af037c49346cb892e127436549d58b321b6a45ec60b1179273630489cc93a7197c35e839c93a3162430d499b8ae2186a4c7c4bf098a22324bec053037e05024a0c1410276014c46c493b8f2a1e7c2c38805801e2012476c44b08a5231e00b8015001e1bf237bc0930dee169a449c41d1119201600a80170b75200e15d83608fff005c00a86ea8ff7016447d47f384521fca3fbc4bb0c691fce11288d88cf3102433c839e8fdf16dc29347eb8fe2205438e865c8faf10f432085e084df0884187810502b209bc0ad47c18cca1b923d5c32506ce216c3c8c123062d1dd6169898e8eaf0a1c00a473d80de10ec05f472785d20bac32d472580c602fa38dc2e706191c5e0b783dc8e2b184c4e840198e4e0062385c71f0f811c2639587aa8e071c0c39e47058e261e4237fc7150ee91bf638787568df71c6c37f46f58e4a1bf2375c7050df51b9e39186f48dc71cb437546b18e121b9a2ddc70b0dc5104638b86b087c71044449437d808e0df2022c0450b750e9e20883a6874710441d141878822061a1cfc409073d0e76204839c873710241cd439f86ea0e7a1cec37507390e6e1ba839a802f005c1f1400f801e0f8a00ac01507c500663ff80188f831fcc00c47ab9006006239ec73d00311e463e080188eeb1f5c00c47578f56006237fc7ef00311bf63fd80188df71d5c00c46f58fee0062375c80500311b9e3ba80188dc71e4400c46b18fd600621eec3dd00310df61be801887af0f5c00c437b86f60062331c6b10cc51abe35886ae8d431ac4350468b8d621a2a341c6b10d0519ae358866a81271b8c04940078dea001a34bc6fb0d2d1a4637d86908cff1bec33f46bd8df61af2284c6ff0a111b6e37f88c68cb31bfc32c46b58dfe1baa351c6ff0d6919ee37f86a28cef1bfc33d466f8dfa19ba339c6fd0db514263738508812719dc049466f8cde024a32fc6730125001e32f80068cc7198c00348e18c1e238246ec2bb133522ee19388ba91b300ec49d48518c262142362c40d0d89229e1bc8940882b105446c4395914e0e5243dc03910f5214e3088852917315344be489f8c7623b2449c37d11b921d62ab88b88b7f0c8c44f45a980e6224a11cc03d047108d601e8234822f00ec08b4237807a)) (q (ReplayFast.packedGroup 6 0x3945c44bcf838217e45e74bd18c0620ea5e7c60702660bc419b80e517121f325e6c3a115fd254e2a789529503153c5404bcb802e10425e4c5470a8620325e3c587085e175a5e2c60116b12f0e021804708ed2f062da809a85530aa43194bbf84420c4a5dec4ef091a132a40cc2bb06c50fce40c83f296f320645bc419990320662581c81916052d2640c8b4891cf206447342cf90320b3a007c819001d005640c80148eaf20643ab485b9032216a00bc819002d1eae40c87aa9177206445d49c39032270a4afc81912bd1b0e40c86c2919f2064467487d903221f2460c8191181026e40c809a839f20640e748d591aa11d25ddc591177308641c7850e976f2cac3b34bb581ca245a5d9c0b9017a09f2542c33915092ec62c787a10b0a211a5d7c6510c350fa627583e909d92eb615f83609757029c2e54ba9857e0d8a512c42714490c6e110831a8cc7198c3604ba786460c525d2c32306252e8e0f6865c97430c945cfc1d906cd2c4626088d281cf039c17e43d58c2a185c1f583d484732c4411c49ff95d61b520bac17513fd2e7606c82f89737021c07a8188973317b44f34b97898222225cac1f504992e4e0828466972317ac28c48218962186a40cc8210bf220625c7c72705ed2e360e18664971708b41844b6984162da2016c20b005a0a5222ec45d0a352e26518813a970f0c9448a4b8581860c3a5c1c2ef02120c3a2e2c83b0b8a20c24c7c615131d2e060728744862303dc1804309862217a41844855888e21522f2c5f30bca0c2a5bfca5d01b21962272c4e506c12df6401884696f70d840e0874896f3164c2bf801696ef015c4a34b758012004c2084b7386720d8c1af82fd05ee0ae44ee80e781ce1c9a5b8c2bd056a263a5b7c5df07ee17625b6c5770c352dae3d285fd0f992da6043829496cf18ac151862696cb1f4c5b1c5f90f992d8642083430f99160e0fd81f90cb515d62c1857514792d7e269847d09f92d760c582290d0b1a140e34b5b840a08543844b0185ce1844116830e8af3162c2bc8a3c958f101c56349e98c1a27a2510c9fb14412a6e1bb8a9a958b0b5c58048df86ee237a544c4c115891ab64f686ac93e327ec4f849e993da27a22b5c4070ad5115e22b8a888dab102c36a488f942a223a510c40b14412a6e2f88a9a96a30ce44944b418c162d0256cc40d15b1224e2038892909f184c4274af1807a2bc2555c6131555269e20589a694131514504498f8816263a557c60f155d2c0e1918b0295bb185c56e48df8076237a3ffc54d0ffd01de191807695ab0ad456a4b058b162c12543c54b150d273e16a89ce9673156459c4b098c86170a247c617091d19e601f8678946f153c584458d8afe28da2bdc57b0b19201632489d08f2b1e5440243e3808e0f8a1d3c047074d061e02381869047208c0078b5096b327e442443cb89020f2a5abc1f5049d2d5608281a302b52d4e0878a42876f108429b83b696a3208c00b80150dc5171640488f1104d15ae2e2856a851b15fc30d41858102002c01a802b051a0a4405f8405030a05c25a7c53707322abe5578464969b09145a549cf8416273a44dc55311352d2e2a6852c8b7f275c3b340778b7e09041668077005609da1d1c047074501de04b80770b7d2d26095809a91e314dc2cd88f0968f04a423c4b458846070c2774b43884613b25a0c4c1117a17b42304b3f82521c2259ec2d500c62cee105827e967301ac1c683c4966f091418c412f819a04ba581c317062a090458182df033e026a59ac609068a16943144b33842609fa598c201041e1b8a366c6cd08552c0e58183668b8716d4319445786ee0dcc22b456b9126170c2b5412f833e04ba027c0e1009e0502597c4d10c692cb61248318816f09dc05b827a96570ce43f247ff8426080c1be852c8eb71d6c3ff4b2985760d72478c3990c16130428b85eb0c4d06660cc88f08a5f154c1d0852e95df2bbc1874b27893212fc2754b25884213a2591c59b0a312c8624a861a963f126425f84e8963b16e43194b1b91fa0c7258cc339093e253a458c32711612c5e05288f2962b0c9c091815e962705840cd815c96231a5c32f4b0f8e4e0352586c245064e0c52585c63b115d217e19c885e81ab035417c4b0383ba2c0a584c5ab127d2c1e2d58528960b0b5c480411d823a055a581c1cd01352a1e47b8a87127d2c062c2820d11720a541ffc03107fe0e4a56fc0a5014e1732154c36b06d22b7c1544aff8a92254a57ec4d30c8218c257dc0a7014613b253cca7908c12be61cc846095ef037c4924af585ce0bda579c2e712652bc611482250cb92bbe12b813c95db04f4575c0d301c61962539ca73027d2ba6548830e95cf0d0c306898c95cb0b9c1ae830b04aa0bda571c1a306cd2b8615c81c306c50346338865f0cb21c9c06882f895bf066c18b451f8442147a56ec4c70c16166c3134adb868a0d1c4464ad58a722b5256cc59f0b322232014c029006609ea465c4210a6e232a56bc057084a2b4256ac59d0b952b4e061811695a314dc1cc83b8959f092418e4acd884213b2565c33906bd2b264e685eb0a2d2b1e2e188930c2a18a2562c3610bc622f40d781c30b3e166430b888d13aa224c1f884e895870e6428e4ab58c2a2ad2560c6c10d7a19944ee859f0bc52afe2238460957b23441854abb868a0adc1b04ab9818a045a55bc59b139a) (q (ReplayFast.packedGroup 6 0xa8c47940bd8472032c1298bc503be0bc419b8743091202f41d089530e8d0e3e30385f90f9a17e412485e9071e0be4067879b01d21d84143828302ce26cc5e186e6871f077c3a2424984920e3c3d08bb70e560a1c54b88c102c605a4030808701ea003c4ae83f507f6061401b438f8bf2181c3e68239019609242fc85e7024e2f9c1c7879b05ea114c235c317092a26cc0a8895e871f17e45e2838f161620f21c7c2490472049c065847f115e0aec1c742498672181c5e282390196094c0ef82f1066e1cdc3a4872f0e660c5c1438283025211ac18a870302d218e400785230b262ee43a242398c0a092441340cb8c0e032c4b982390fa62f145af84d312f52d7e302882c92e708e40658bc50c0e18f45f084d30c6216dc2dc89730086049c43e8b5f094e12b43e34be18c0a2f7e2fc8826847308e43ef8bdf0472032c30387cd17ca049c2f482f901d22f843b04be597ca2f9e19c876097cb049c5f0c79b050626cc0b38be10dcd2d4607a8b5097c712542754bdf84722f7a5e1c95f02d212cc0074239847217e43f242398c0e08e42fc87d2847309240658be30bf220dc5e285f9024e181c30185e904722f0c23a84db05f203a417b81f717621e844238767138621ac46042398576150c40c82f9034606bc0e180cf02b201245948a15148a08e25f1c0cb0492049c2fc8bb70f421cac54b8be191822f7607a806116a3075c0ac438f92960972124c6050bf220b2065c1df0e8a077c2fc8748817b077c30387370c0a1d0415d854316a21cbc18b89b3062a04ac09482210496092412e826101361c0c0fb804900fe1ccc1438169001e16441c78901006e02f4065840497b3049c3e742e585ca17825e8c4d70c712cde0f181d101352c7603380f514912c6e00a8702950b0cfc15b835c9503075c04d4993801e005400b86e691770c9c45d497389a611d243bc2dd03ae21da45dc9b9117522de11e88b6911701bc04d484583ae05823eac2bb15491f3e1938b3689f3164c2598bae83bf1f3c0ef87d50c8a13e44618a8489f313e40ef87d50f9e25cc54089928fab077c27c87d5150221122dfc63d0c610f8e29883e30a51077e44581df108a2a143e78603118a210a0efc1df0b7e181c3e945bf83be1f543e784f9026618f430385bf0f7e134c19c86310ea61e342db88210b2605a43e341df8f9e13e4300813303be21242df89b3176e134c31c85b70b72073c3d08bb7152e2304043806305aa05a405f8823886628f20efc7cf09f2180409981df0c7a230c2df41df8e5a1f9c19c87690f460a0c46081df05aa020c0b481670dc61c94143843310451f3e27c8bc50c06181c58d8b1d0f9e0c8c3648b8910860aa631f82a89713004400486f4963b2c6c30384f9163a2a043e54b1d9636181c27c8a810fa613e45e28b1b150218fc58e86070e26264c2f3863509b60fcc04d836d03ba275c3a94b1b8c0e13e42f48b1b01ca0be43e587dd06721d7c41b879902ce0a0c14389b317121c2a58dc88b0c0e180c27c8b1b0fc21f3c42183390ec61e741418287179b059c4d986f5171323040b4820b05aa24b40074b1b8c0e13e45c487d3048a181c3e987e501ca2c6a5c4c60717122d8a5d3c4ab09661f1a5c4cbcf01ca13e41228b1b83822c6a5bcc16301352c0e19189b916052a16301860510512a061228ba68b7f181430185be94131e2441e48ef82d229b23c4c541101116fe4c98829048a16fa376c241013516fe097831c89f316fc300878909f218143be86030f06179c3c3863f11de18d426b877b0dda26143cd859316411bb62df85f90f0d16fe2df84f90dda282432288c317bd282627c85bf0dda180442046ed8dda191430285f9118620b23f7c00f002a005c37d46ed8c0217e442445bf8c0616fc41d85bf107e16fc3f78a088b7f16fc3764a6d802a003c00b870a8d9f248c40745bf8d9e179c2fc85be94131b3c30085e71072275c3b446cf8d9e2f44367883f0d9e2f143f7c4f90c7e18142f388270c6618d42db84d7130a1e6c24a861b0b262de400a800f0dcd1b3e36786ed8bf220da367cbc501ca181430184f9140e1fbc2fc880f0dda1b3c4234a078c0617e442147ef978a039430285e70bd2152c2fc882d07421fbc17d890903ee0dfc28787a10b2226060b48a3c915f151c40446cf94121b3c3fd46ed8c8622ba367c97d122206b433c44f989f22e245e286050efa23143c344f997122f1409982f1066e13e407286cf0fb2181c3df8a3111fd1b3e30287db08f6134c30189810fc113e609982f1066e2e2427086cf178a13e4301860517ba2f6c46144f9978a2e2409982f1066e13843678bdb0c061bb450384f910862a0442344f9971211ec5e284d301ca180c2f4863114da10dc2d884f909620be419c876294db2e2409982f1066e1384367883c940f17e44218bcd108d1bb65ed86050c0620b44c988291056153c2d8843714da23ac3188bd909a2161c00a800f0df51b3e07286070bce0aec2a18a85142e261448486d90d9e016447f8261020a088418c8b648d9f281c35186b70d9e1b5c3768429094a17341e9857297bb2f744134afd8b622bf25efc605104d2f761d1882915fe20aa5edc63d0c82211a11cc261007a0a7c11c4bd98b62153c2eb4b8997122f5e41b8bd58bf220c25c4cb8917a71f945e7c5f90fbd2e265e781c10c0e04cc17883370fa6) (ReplayFast.packedGroup 6 0x139643b8bed121a010c08f8123082611fc082873d029a139239ecbe3105113965f288130982102c03983a9064e25e404d809d0e7a20ac2cd853509ca277418a86bd04420e6c28e44e58b36130419389cd09ca187c1588797044209d4141820b0df5204e193881312f2026a409c09d0fda2f9451c88130e7a20ac2cd89e7140a178c30a861715b51cf6039855b059e1cf40f8827f005e1bea486c90d10ed1bb637683128c3f17ac30f851897db21dc487848290ef2fb45fa887697db2fb45f8887697db21dc5f684c10642301e5188a3897db301c43b8bed1059301e2fd887696af16144e18294939f0c541558b5690ef21dc3f28877139e20da600c09d1181273e43b89cf17c12d7e1ab84ea939f21dc4e78786818b19fc06249cf90ee104c4e78b5e97e72bec13147ed86ea0ddc3f684c108c12d7e4248be5060604cc421882d0e562c444e988e30f422ffc141849512e6257a4e7c87708261e840938c06822f1a0408b4877979e3004021811f028e21dc3da8839102a1fc438e877f17e61e64460828312ba2d7c385487790ee30344e787bc981b30040938877020a2f8c604487793f23004093810510ee2f8c3be48779802051c0938043020a30345f2841309060c0c09988c112ba125443b8bff09f121de5f18876981b2f8c3cb4bf38ebe2ae619c80d508d229bc55c492981461a12456cbfb17e51c663d9871910261fb43ae81bb06720354494835f08d222b2605c03b007e119a5e2cbc5180f0a0c5f948e388120dd422384c111c622f42f186150c2e169460388c698131ecc58c875c918f10241b083e9118e0acc1cc86c4980f06bc0e18c0498032fec6004c05956a19d436c868115a5300e1558312918f0d841f484ed0572231a445c04111152a2615d8543151121de414853d105221dc15d859b09c930062098bf297ff29841a384c1124a28e42758ad3038619fc4ee4bfd85061daa5e2cbc50f152fee0fa831c97f31e2c19c874e97e70c74155824e88272fcc5f8841297e7104c5f98bf58bf621225f9cbf3082617ec5fa8bf7820a2c46588882c97eb104c190831697e72fb42094bf18bf620da5f7c35f03761d9a5f6c32112292f8e2608a389787127c4b74413961a104a5a1c1b91685104e5e9841317ad2ae6271836306be22b615c89dc89c7069c0db865e88d3160c07340d585d60352209c511060604cc20983a908fe11a438687a90f5e1ef43b687b30982111c4e98a39073a1aec36086bd0d06138c45681af03862f0c537878e915b13ac1f484970db5138e30a8a8b117a15a41a38ab90bed11a6209847f07521444181813308d2138c45689cf96321da2456ca9d163222b43ae44e3976e0ce43b4846b8bf2273a234c41308fe0ea42888303026611ac2348849153a22b441644698a220c0c09988490f420a0c400881f105a25cc26089d302ce28e41ce8709020a1b0435e808708d21a0c0c48bc317c511ae20984e313f22a7423f83a90a220c0c099846b0efa22b626089d314720e7445680c4953b0d1c54e40c595a6045c06282f888d729bc23f8be5075214445f6836306be0ae41a3878f08d6274c3cb4bed94de2f941d481af03861e3c4e984f90f2d274e2608abe8f1f10244e944e3882627e409983030a220ea423f878f09c611ae23f84f9098228e4275810508d513e60b4828710ee1fbc2e084f897d7164c5d74877850620ac43b8be99182004400486fa89c70d5c5f384e308122d044094be786ea2d043f64be5807600fc4b4871889c70d5c1d4851117ca127424b84e30bf218ac2f686150db61aec1ce8461104d2f961ab83a90a222f7c54ac4c1117a2d0448e84e90c2a185c1ce83e715291e3e3cb878f0f2613042238a3908c20e7435d86c10d7a1a0c5e184eb07d2125c36d8615151622f42b483470bee0bac08b4bc3888e06bc1ab8ad3117a279436c86150d8d104e2098bc317c31eec5eccb190ecd039e07382f6978b2c643a74bc388262ee65678b0b8bf21eda567cb19140f17e43b044138906049c2098a0702a22cb44b94a078826281c0aa8b0a8827120c093846902c62b3c0a880ef01ea2cb44dc837d07ba104c23c4acf824e2b3c093807f8bf2059c37385f900121d0c03f85e90312086c5afc4ab09660a1c0074b0b96162c6e14187a09617059c24181270f421cac3848743010e257424884b507f600dc10c883e811312cc044818895ff06bc2754a07922a120a4e7c827172e1d824bdc77d172e1d324b9c0ef01ea1c224a9c0ef01ea1bea2f4c1d70bd11d0e2368b788bd3018403f8523831200dc259839088db092c18e446982a60c5a124c12911a902f630180bd107602f450341df872e11b41dc804902ad02f630380bd04921f4a05ec0bd08d22f6412481df0e9102f612480bd0f0d11a60ef860508d21d02124c2490c0e2d8a124c2490a46049c05e87cf0bcf17e43c04523849211a630280bd0efa091419387cf0d92047c37d88bb139e1e5a1c7c593052902f61c786070fa611a405e8b870c0a0e3c416446983be1d241c7cbc5017a181c1248b63064a0aa64dc82a88493077c11cc5f90e89032e0078017163502f65e281df019608e405e847d118a1d2205ec0bd0fca2f3c05ec38f107e0e3c41b80cb04920e3c05e823908fe2f1429188470b622bfc23486388a47181c30082bb0a8620640d781c316522854394880f0faa)))) (q (q (ReplayFast.packedGroup 6 0x22c205ac5f9016a11a63db8b190ec102d6017809f121e11a42608327137217e44698979020a058c4508bf5016a03bc3734469864e26e44bc816301361e5c03681d70506254c0b040c58a760e6426080c4864301cc1938559116e0f1c1c688a90493047c18b41eb823e03bc0ae414b8a760e640624145841a155c43a8b051356019c1c940c597262efa017c02f17e200bc41b802f0f6a1f743bf871d0fe2205455c875f0f320a0c4a780c4824f0644231404195f60982017c02f0fca2f3c017c041013e00bc0a2878302960c8407880f701f2049c4bd414b828a1db4376802e828b00bc020809f028a0c8407880f90bf6210c0938a311621049e0938477165a0df20a2c02f028a051e03f86b70ecd05160a2802f08d617e407780f50dce0a0c3cd4145824e027c0a28acf03d50516093802f013e03d407786828087111c1d5891c805f00bc19089150086130419087ea808717f4413402f805e027c5cb804280ff1eec19c814480872c643d98127028d00be396802f0082027c03f88430982091c0b3804280ff1714020845b0296130404f807f048f041451c40b5937202d203fc9bf050623040eb815900de01fa0a5c09f0e7a04143ce8283171223045ee81670de900be3968041013e052c0178163122a26e405a811f0f2e245446087bd1089052e416809f024e092402187a281ab072c0c4404388da1cac3d082830e122f745bc402f81aa20a43cb8283048e010c08f814b11821bec27c85f9005e17a2123c283048e059c37d4247801600243a187bd16a1035609388d4808301043ee80d50efe081438e87f1102a2ae43af88a3129d03563bf80d5040b2fc43da40d58e3a1fc440a8ab90ebe1e6441b80c58e3e23044ae84ab09660a1c536409981aa11a2020c041013224543ed84c1122a301c3ed4041818a010404c83030266245412387bb01ee20b42608c0e818b17ec04c891500820c0c06287b30982234c44481050ea203d40778bfb0df9031606285a112f5031609980c50d721c62020c09900820c0c0998915048e1eec48a820509821fae51888d2840b0c043cb8215040a0c5c08f86fa848f20b406287868083026404f82470bf624543d984c111a62224082875102ba056c02081cb0169091e58c809f0132091a05ac15d02b6300c05a809a848f2454123874d0efa058c26089d314720e64082877702ba300c4454247922a0bc41818133018a3024123815b02c2010c08f87970f7b230414180610df51e8e09388ac8ed302b4276414583760d7c1b182b9103e20043948b7313ba07ec587846881332f4c1908099028a1db4376cb190e9a168607a80ef17fa1ac20a2c3210132051437685a1064203d407786fd05061e2a376c6ed16321cb650387668ddb04cc18180c50132051404f80f501de1adc34186b992a60a0c3cb46b7963625ca341c47706fa0a0c2e2c5f90f35026604c83bd020a049c5f187da81330264260844712ea0ef22d0c511178903164e98409098228e4605845b0fda111c4718347068a2ffc062849d092e168457d8c0517da22322d0c497093a14f41cc84090982098c13081fb0a2a189c30a86cb0d8e1a0c35b8ad3141503161a382b906aa03144ee40998132086e5ef882c805f05a40f986fb005e0624259800f050e17e410d424783ae1e5c1418be883d71d440a3c9611111026604c832101771edc2fc87ba8133049c28881470132091c093809f08ee0e5c1248b190d721d9c2d087650b8a05640f580bb016225343a745c58a22049c04f84770b8a061a123c511024e027c23b8187049217140ac81eb012e091a35ccb190a7a1d32123c24703e60df2123c511001a093c18e4147828e1444093809981320c745fd824e828f027c28881470d7201a41248127048d1ae604f812702b2072c0eb8477008e026c155831c8b8b01a4093809f048f11dc445837d048e0c722d0c59b129614721dec5111159051e0c3891a813f027c43b890f105e20e40a387bd088e0ef406780f7124e1da21dec877013e051c3de8327121a047c5988300828f027c3f3883910ee243c1938b1909061da41de814701ea03bc45086e289cb0b1c16a809a877b01cc272811f077a1b8c14187a2877b048c039872d064e0ef43d18b3d0416026c120827a877b0ef43d1820b1491139639683270dd9104e3d983390eb90efe2e2883c829f03e4450870a813f13945f884e50fba1c743f88815082620cc43b87b50b420414093811f029a053c4128483147213241df875f067203a406a82f905fa22942f782e9004e2cd432d87eb09c60d8c04f817c877f1c7c19387990506230404182d50e1602fc1df8b3c8b431c743f88833121e20942d080cf09060ea445284470db2228c4a7875f0672035417c82fd05d2009c35c494f81ea3052451c2830f311686412871f0e3a1fc440a8327090601cc0ab84470346228c56d875f067203a44a78363114a0be417e86d909360ac401385f30e4e07dc189827f0d8e088429985a10a312b6e56d8bee982b03bc3854c13864e2f8c608c3010402083c37d4c0f91121d9a606c5fb1085139620984e5181a12ec26087db024e11fc0c38478981b13944868105024e28e43ed4bbf88c217c45df851a97eb019c07a8adb02ae2fbe0e5809a97db1684545469f8d3e0b0a56dc06d03ae055a376c1570396075c3764a8183962a02409cbb717dd) (ReplayFast.packedGroup 6 0x120c1d486ed06860b9c47a85c517ce08bc2fc832108d20bc460481530506254a234c5e909f221440e188e082a701cc1788c090506059c37d820b010e00dc143838b02d21fba048c6ed0b8a010c2fc8091064207dc57382f104a61fd40a980c101b2112c22a837f08d20a0c58e86e686430bc400d832108d1054e0f68343042a1952048c343045e2b9c11082e3020a2c6423f845b05ce0bc417d80cf01d603640488152845f103420585e282a71d64141816716ea1044033820b05fe054c4668ada812308841298133012214cc504846905ae0a0c0b386e700ce082c13c40918fea0d0c10a822f0122023426281af14fe2a3456683610c2a0b0c35086ca845f046433e86810cfe196435f822f04620e7c32f88d7128d1bb601786ed0bf61e92376c02f0f7e1c4c58c87530f1a0a0c0b3870501ea021c1438ba70312257435cc1cb0502026a34fc14d02a60a0456d404380861a7c41b46b78bf61ed234fc04317a91a0e29f839914f1198e2608b248bd313041a18a8d0bde17b430a86170616214423085e309da0a8428a85d59126169c36286f9083e19922e9c38d0a1d0e562cd8394840b178c315861715b107ae2f1862b0b3e281455a41df888e112c08c417f81b223b20adc0f913d50286116853d0a3a21e41cb8ab280ff127c07480d50cbe06e427780a102fd010e5e9802f008606ec03f87790ee61c1c3b78343093e0d844448b2709de131404f814f85320a740a3ca930615027e0568093158e1a7a03fc07f148e17ec03fc04300fe010c58c8b0a8087010c3b3820500861d342fd81eb0ea1010e021809f148d02d6130805d943e017204fc5fb008708141a1802f02b6027c3bc87730e0e1df43b684c1029e13e454686150c2e263402185e30542127436586c50ba62b3204fc15b040a00bc198809f03be20b40a384c114722d5405a41df840a056c01785f90f6e0d0c10a8be7132a26341148827102e13044288a8903be02d20adc5d50f0e1754102802f013e20fc19887bb06860b8c39587a1020a0a0c0b381470e12056c04382190346072c5ab8b7c8bab08142fc809f0f6e0b8c08288d4840b00bc5b240b589820d0c4018a8d0bda185430b8be708c2231c2f1409f816a1f743bf809f0ebe1c743f888151572081205ac0b517a50356074893708a6112c2c140b5813e03543a68b19016a1db22e9c1af1719035604f80d517b2174c523807e8ba71d442b1c5fd0ec1035604f80d4843b25ac3144215807600f418440d58bf6035458581eb86862b9419c8a0681ab00bc3a98b1916d5027e04f883717aa027e04f80d50f0d054614182150d61035604f85e6818b03d407786b0813f2f4c04f802f06862d9204fc151013e17f43cd80f7060208542fe8320813f2f4c04f80d50189077e0e1815481ab11fc06a41438cc60e7206ac3a90a2213e410d40c5818a22bc2a385f9101d0316017809f16ca120c0a88133028617fc3dd845b02660b9c407871b131a296c40f872b0f4208841148225028e0a0c0f58167018a125438488470432021c06a8b56828717e43db85f905ce296c3cd8809131a089411482210e3617e422d87f5102e07ac24e81430a5214b42ca83970bc618a45bb898e828717e42b182870b120a0c2fc845b102e07ac24a861b0baa174c0b489930116240420280350439031640184210faa068c0ef89a2813f00bc099809f075211fc062814309f103160628828813f202c0178b650906116c09985e90bf2027c42145e9813e20ea0f5cb4514fe19c432f81eb0cfe000408c45a181561a12291c0a90ed113e622d8be713a622f4204839d0c2a185c54a86bb093a1b6a17fc0870a45054601783310bfa05420aaca8d11a2178c30a8a5b081a1bda0a8c15502a605442fd82ff0f360efc190c28306410efe043818912fe00da190c1670dcd07ae52e86591522112c18680c308a505762fb86210a31053e260876f06862a342f7830b13a614542f141438982302c45e8b4111a217b443888e308c5031609980c508fe1f243be853d0686027a062c7c30eee0d0c405809e816b17ec3c3409f845a21c45c588590bca146c17788d1007610342d28375098a046433e8681152219d415c8a1e805f2d640178327125602d43ee802f064e027c3f0814f00e61f640c380c512361f6a05ac02f064e24ac01783270492027c01781eb00e6061c48d80b50bfa20c4039806702860c9c0ae86c90de905762608327029610440ae84f91141050e03383270df622840a18c1083d700bc586814f829e027c0178327016a26e448783a7064207ac4188827181a1304193883d109a166c18a8221072b14642f589e683d70c84193855b0b420e54107827e82bb03dc4448758829f061c04f802f064e02d42f4891b03d620cc4038825073225a4082814f02b907ae04f802f064e061c48d89b9016a07ac2fe83be83d70c9c2f481eb0b4209fc0f8820f04221b9a2f4c0f1023e05722d0c3270f220b3a0f5c5571076155c19381ea89f3041460941eb904e031440440b5816a07ac41b42479732118a0f5cbd5016b02d43f2802f161a02d45f080b503d600bc04f882d09820c9c421814b101e01cc5fb8327114225cc0ae41eb921e00ba05ac02f064e02d449587a7005e027c3f0890f0fb607ac5e1875483d70c9c260814b0fb201cc123832703d622840ae80f50dfd11ae122854d0ffe)) (q (ReplayFast.packedGroup 6 0xd84394881f10022ae43b3872b09c218a44f7859f18021a123b9c729103e200455c8345068e1dec0728773104b285c1ab89dd0d462514393841505f51dee3b3874903b61e84141828712e62092062c283050e05a43bd808b018a0622418c5a10b9520be3d0876705060a1c0798825930212bc4854823892a2472409c0391251201e37485728fe314444e747eb8b2215f43d847e18e56230416a8281039e233c54b828702d2208c39246f583561bd23eec72701a21e445d447db850625cc0ed816100ce1f660b387088fab00540078bca8f8712b42c9861a8f7f129c3ad47bd80c202fa3d1c2870f611e460d58a4a81f7291451f40f38ece03cc07d4783931a2d7438d477f8506062404381528efb01641304779804e1c9a3b9ca67136228a410f4769831600ba3acc3a70e3d1d5620d89a680db01b40b0474382be090443e473d84021c2238fc55b11290de61ba83790a2d1c662238af88a6f0e642cd853715ba172c2e4851707d61094282888c8e17052c29d83990c4a2aba381c14b0a760e64312851c8dff0a2c1f0817082a305441048201041e16ea0a8c1510ed51be612489b9060203dc07c8317062a048c0fa83dd02e11bde14e885c8deb06f433846ed86ae04ea12bc25702811b4e013845881f703ec3b346b98fa60c7c3c346b78bf6291a20ec61d06a61072351c0e3141d1a7e2c285e081f703ec384441d800a1074348ca470f7502462f785ed0bd20c2c36c80910bc51986330893c8cff0a6442e441d8bf6107227cca1d10b910ae4b88450883b001458543af8b0e186a0fec5fb0e69001600281fd0fc90bce14f851883fb00145e7405f88b213bc0a080a714260ed4215805f03d719ac369413f95f604fa0aac8c105ba21aa04fc49d083a13ba002c155004a001441b874901ca2004394869f093a24d2002c155004a1d245db87a101ca20dc4008729103e070448b8141075e0bcc00f800506860c2c5bd88d709f100160e080e502822004394881f075e007c17989170e56027c1a3834503d6127420a8c01068a0d1c4ee8ab50cfe1a440fe800503de21bc08d4415803e0394029805903f227c20f5c01f01ca261422c84ef11be0ed405381f910f5027e3e981f701ca07040a0881f0e5220045bd88d7056209643c3809f093a20fc395881f0e5220040b188c1010621ac5ab8bb1082a2aec55b8843048a221a04fc0e513ca07044c281eb0bda027a1d7c0e50382050448b8865135a0bec24e83ae8d430bac5ce409f813e18a20aac15517a917a62f68615144111a60a08ab106c1055601285e906ee0554234849d0d6e1a7e0e0894510da26c45da8343075d11a6012815508d22c644c5893488d300941bb85e914c2055449a817f01ca03ac34f87310e661a84234469f953a2b84537865f0b062e3a0aac2f102aa2ee227cc1ed053223620aac69f004a0ddc2f4815509f20d0c57382e3045e1adc0e0894501ca0d8446b88650532007c0f688d889f317e424e86b7038225145da80e5020a1e043cd83af05f607dc3e68287062e0c740b4826b125a264a1d7c5f505d20bac48480210cb2256c33e86b3070e0ed41d784ed13a6277a234c283050e059c0b487030196082c23441558d3e00941bb85e909f21a8c1a18ae702aa070411c415583d629840aa46a383d605fc35b81c1128a2ed407289ad09de007c49284591426046c1da867d0d460e1a35bc02504711a8625984ab050e032a34fc0250d3e2d8c1a18ae7045e089411485f906ee1d145c081c1128a01344a0469f804a0bc412983370bf21a7a1bbc37706e6242439d469f8e8a19de5188bb48bd300ec5da870089f3185c25f8b5f0c550e460fc88de805f008c38d80c307210096012802f10910efe02b8af087230d741af898d01520a645d1402f93f20096012802f106d010e2cd8ac8805f009435b8025072200bc3e582e70fba010c42f875e80870094021879900e6059c141894f0e16082c0438287006e0e2c4774391805e00943e582e70fba0d0c38e8815008604cc38d8ae7077e0ce43af879902ce0a0c4a7870b00ce082c2fc8087006e0e441fe84b3160a2eba1dfc35d06be0be414c80a9031603b6074868481230a8455a40258122010c01787e501da1f4c01287d30f420efc3dd832d09f10efe1a1881305c61cac54b810500ce03d41058bdd0d720efa076c0ed0fa61f94012c7a1068606ec565849f04a604cc01287bb0bea0cb410484530ac7033c18044f98f760824190c30101ee158a076c7670f422a5c004806701ea1a7c3b387a1152e082c1df4091979e17ec0484025868608bc10a80ed14ba0092076c0ed06e62472048c091161500961a1832103d60c2c01281bb164e05561b0815509dd03b61a184c101da2af2012c30b004a0c32234cb0517d507ae2628afe813f0d84277829d013d055614c809e81231bb41a18091008600bc1718ae7020a11a45f380ed0f2e3024141816712a61bec033820b02b20a1c0d1816906c2003c158892c81db0d0c1178215098217a4076885113a6178c0e18399054207ac0aa44698dda0b8c082809111a90c860e18361015a13ba10ec5fb0f6502462fd80911615077e141815382ce1bf2076c343098213e44e985e311a214541854025845e009422985ed03be18a434082a10ce9009611780c3023219f434086770cea03b41508025043902465e780430122) (q (ReplayFast.packedGroup 6 0x31406f860113f606cc50c8abb068e08bc19c813905f20bd62f789ec845f088c58581de844717ec0ef4205818a278c4fd80c50c0220cc117841d09c208120fec47b030d077e2e080f18c02010a062c6010b82010c311841d09620bd40ed81fd01e2088c2f481df0836041406285c502ce0a0c2fc82ff0dcd0316062876a83bf076c2fd81de85ff076c03380f5041622fc17f462d8bf61eda311c5c10086088c503461f880e17322f4c2bb044610742e080f100860d840d182390b8a281c2588167050617e45cd86e683bf1d443c584b103be03d43bf45d5831627bc2f7830c83fb170402181fd16c50e161c284588b3f03a419c8866828f167c11481468447088c19c80e903fa1704021886716c5088e2e0822283fb17040fe42f58b8208e4021402f85ea00ba0c2c3d90309028630880a08b4303ac5bf45638aa6158a2c0c3f507ee186a20ac0390829035652e80d4830b02540c240e786e6039a206c40d0ba915e63078682880f101c2d043958c120e522bac60f169d158e23f89428a6f02f44a4452f8c1e1c62214c03f0f1d106e05e871a87ab02f44c6431186560c421e8c5890af10c662c08574846b0aac5ca41fd846a010c1e8804301e207f418c820901d20be42f789cd0bf22c3441d431980860c641e8c33904110c66021835d0576179a0fec319067207f218cc73f0e020d741af82bf056e069c32f831903f903c60788235808608e420e8235096212b4253874f050e1d6a11aca0702ce171414185f9046a1b9a18dc5430bcd08d600480f512bd03c602180f10c3a17e45b040f184460c6c19c83d1121e1be4078831b064e24ac19c80e905f217bc4f682e904a60d141a189dd0d2e08d41ea8535107220a4073889c87ab03a417c85f307aa039c44e8b2310510f561ba851b10710f46074833900860be42f789ed079e03c418f43cf807200f438382bb079b150c130431f868e0d142f38ab9079a0f3c1e885f914a90c6e19c80f10e021cfc19c89dd06331c0439d80e905f2039c31642498b92172c1f584288447010c104c5fb161503c615f81b706c5039e073877905f1010e20e84e104461ca4400881f108e03b402180e501e220cc0a882058cc218ac4fa868482a306cc56540f1903e20043948343068a0d1c3e980f10ece024408281390f420d541438981062e0c74122826b04ce210c480859b0a6a15c42e4413981ca0be410f85f50fba009c22a409181ca04ec09e8357012103c607281b306722514048c2f9043e007c3ee404381da211c40f88010e52088c3dd80f11066010c3e982050122038c09c810f1266213c2f78a91099218a42cf867082731ca4400881f0f7603c4102809101c608244198139021a04d455d8a2682731ca4400881f10660544102809101c6094c184830d04420bb454881390d2a0adc11b420986be2a1437a813515220c32102c833083a13840d980df05fa2aec087810d0cea1b844fe862b040a128c49e4091906610742708091035629c2048c0910d0905462cd8535139a215c2f785ed046608c418688d9021a038c36c8ab48087088c18f80430a6d04e61b081ab108620cc40f88010e52107441681510c56178c1028ac10bda165436c839f0a5e221c09c880f0f12106c1dc4151905a210c40f880109c2226c407854102a218a42e483d50b9505464218595110e20fa021c223063e211c07680f1103e1ca420e84e10b3614d44e685e30086185c30f83970442054441682490411054625d831f04a62d1c18c810505fa05442f442fd8366037c09d42098f4217a4104856281e3207c3948253083a13841a18345068e1f4c35c892b1086166c29a80f10636189c26382490ece0b8e3f087a08493111c0d980df113a04ec0a086d90216117c01088a70a2d03c649588430b361cac40f88010e5220b40958979062a026c110809d0a320e5433a86710a0e1b8457589fc81db211c111841d06a61d2412480f10f7603b43d08bb703b60a0c4b982fd0fa60b8c41681670e12019c1058087006e06241bf882285c725cc0ed847d02ce1c2403382e3020a056217ec32705fa14de495884285fb14d43ed847d090220b44078399008503b6124881f10021ca407687d301f30b8c1af88670ed22bd2076c729103e09240768843161a1d22076c41d09c2166c31485e306ba0d7c2f7818f057e0adc07682f881e3088c3a487a104120cb4141830101f203c438442498e92207c400872904a610741a98343068a0d1c3e9890f064e20b449588430a6a09243dd831b05fa1e845db83550fb614dc240880e8637166c2f586230a320c6c12342fd8a6a166c2238347068a0d0c20e84e105fa03ac06c80e90e160afc4ee87270cb6141c2fb470b90620d8a124c32704a60922381c70b06361c0a41cc73b161a1fe23eec2e90fb90bf622382f905fa17cc17482eb0a3208d45018454906706f45d64783820a25a20a8c1510ac51be6380890f17c9092637c824902a1088e20e84e10d221e1c3948801103e211c15d8ab90ee60d8411180e5035606f434286618c2a185c33046858c5218ac2cf86d484471e1c394881f1002150c55c8767083a1dcc59487a105061d244b982bb06c2068c27086850c2a185c33080eb01b20bd412e82630092235c3c187d30446063c0c588d3105a11f44db42239026071c111865b0d1119862f686608d0b10743b987a10576) (ReplayFast.packedGroup 6 0x256c35586d70d660d4414d8363038212942468a39020a0cb4421852f070d188e178835302660d5c3d08a97050e260409d8105062e0c7419b8271177620fa08dc303103e1ca42b580e5005a046c41b81c10a3f0d8c14d834508672c5c4a2411b905a0c0c400881f0e5215ac07288c309a62f6c31c82f90b2a17d417482eb12121b6410f8345004e04e432c895b053619f4359811b070e04f42a083b50b95011e2b580e506a61f4c1738047176e0be2023c7d30ad610cc0878341067e207c395872901ca00b4023883703821e8454b8287050221944a281630036260404d81f7082a02743c38665160a1b9428f88468867039437689a8808f1f4c2b582e706820cfc40f872b01ca04cc17c83570f42059c1418a9710ca2514143828102c622140238087082a260404d878708660b5439245e98c7628d424885e88ad715ac05d45e98c7618d431984bb0ade13ac3d88495075d15ae2fd86908a3f05044f2887b09962b3227cc7c1099513de31e831e89cb15bc15684de8893112422944738ece12bc41b441d8cea1b844f2814113f6132c2768acd10f6008422a85ed0be215aa16ec71d0382286210ec21d1059083e21a82dd041d0e160c2886a868f116c5f2432d86360cb2093c195024d0d160c68a2a865b0cdc18b431f821e1fdc51c42238c8218d431984d51781081650888148303181455f417d89262242023c1cf0012011c37d84d3118613dc23941538c72236c44840ed8ade0a2a073c0e30709010e32088c2805b1804073881f01da1074270802d02fa0d741af80a9036606ac02187290f7620040a980e505661984102417d868e0d14021815381ce207c07687290f762004072821f136218bc174802701f203443c88363014a251207cc779043d01f63a8877f0f15010e03e80e70c02107402181a3105d010e076860101ce010c03e836305621d9c3d08167050e2d6c111407d81ce03b401681b301be0d7c1b18a190282207c1a38345014a217407681b301be0d7c1a38a1901ce207c1a283630282029407c86a300f903e6251818080fb19bc336807d02f9039e073831f0c02107407c85f902a503e6016879e81cf17ec07c825301cd0c7e2fd80f904a6180420e802d01ce0c7a161c5f91079039e076802d0366037c1af8363143205041a38345014a0b0c42e869d01ce1eba07cc5c50c02107401680f9063f17e45038151107903e62fd80ed0c0210740d980df06be0d8c50c8141014a03e432385890c3612540c040f9805a206c18f87b881db03e42fd80ec840b180431482050c5503b6076883e840b27d437b41df82d2264a07cc601083a00b407c833909f21ee43c58647146a1f0c25387a280330a0c0b18167003200242728b6882a71e6c32385890bd103e60768601083a00b407c858f02a6191c41e415390421d820a2c51f0f7103e62ff80ed8c020d4c2fc80430bfa1e8427c80f901da1e1c1068153028a2eda0a9c751050615544d5838d02a503e62fc85fd0f421804021841d09c2207c40087290ece1eec0728a170cc203e40a2880f0a8e0164488877303560d6c314862b14821b520a2c2830aaa26ac1c687d881f30a0c10c87d881db1e1c3d085570b0a083416b829507fe26aa034c1170bf2045c034881f10021ca43c385fd0f762ae43bd83ca80d3180407683bf022e0f2c0ef87a100d229443008557041a26ac1bf87291002207c07c862f0fa603a419381450ecd01a616b807300d20cb444c87d30f76088457340e781d2039c3174069864e155c240806900e61c7c10288b7008e0b3c454827d023e1d0a0efc3cb077e180407683430c021f4c193890f03be24ac416880f0e06210a1dfc7490bf2045a196c32d0ab60efa28fc6470a3d13e619c87ba82a3191c0a84117805a0f2c41f883d0c8e1a0c30083cb107e00b408b8623102e1c8434287b701d20ce417c835d06be17bc0db81a709f11a162fd883e8c4700b441e86470c461a0e3b084b113a21e6a311c8170fea1c8455c862c8bd31f0c143861b10421efa2c5c0e91169147e3a884b11469045e30e8b61079620fc3a285fb005a1c843fa8817107a1edc28f8761022e20240ef8ab90f01147e32384b102d220845b6893a822f180440b87f50e4203a419c8ab905f21e042f98327121e24ac41381171075145e5b6861b0b1224ec0b4874e8797180420e43bf80e622ca17fc4c115550bd61f486cd09d908be2828516800b02f4002422382d226041e88900841f162c2f04039807e00e41dc420583a62c5201ac03506f5077e240832700e6243c495875880d31554034838d0795045e1cc89690a5e0414312851f0625001e003811682a3162441040c580a20efa048c20f0e7900b60ef822302a20314016820501ca2c2a016c601018a10740a881df02660d0c1a38345045e03941bb89e301220bd41aa83570276251408282ff0f1a1d4c0b382830e0a021c14384b10e2605a414081630f8e073c04d859303120b5401642ff89c2170418d85e9050617e4143884d142a198417f8bcd0ec517a63c9879d0cc214d417f431b848a0c7217fc59b13ce172c05386d485eb031430080e513c604cc1bb89b105ea04e2048c0c5045e03944f1813306ee0d141a383430446077c1a9833701221f143b788250271024607289e302660ddc18d8317020a024409d8359142905460ef8223018a0bfc0a88b0a85ff))))) (q (q (q (ReplayFast.packedGroup 6 0x26b40fb8154803f05a40b9879f0c76145c31984b30b5a1e52009c49f124a04ec1b0883314fe0adc20e401181f2004c00881b3140d00460098043008e06f4008814506c2007c06f83390f4a046c3da401f808e0d8415b8833003e1d4a0a2c0110086004c0de80f9027217e43b083390bd21ed209cc7b906721d92008c353026606f4199801301f2010c02385f90272200c1b082b10ec2037c19c82fd02821e943b68105021e012420984d3002216fc23c85250a4209f209cc0f90086004c0de8047028a0ce409c8752828b03e43dc88c5035504e63b281450272106a08dc2bf056e011c401802d05ba081409d810d021e1072009c0f9002607045ea80f90c7a12c42fc81690f361f0c1468992820f163402fc79f039e1e62009c353026606f4199804706c2017c4018833056e004c5b2817301f2007c31e84b10bf21f0c14681de803f28640238133040a041c072841b128a0f544328377021a04240f6801f0cb9041e1028607008e286402187a90f6a0cf435286a70cea0434083830d0306245a009c0470f1a1dac3c580e50025017e0de8a19008e0d8402f87b90fa21ff440d821c80bf03e40de81fd0bf20a0c02383610c7605442c489d1092a12cc255816704d603944a28459023626b401087cb04b2017a08dca5d05620814111811b0f0109ae3da87b109d612ec53b422396d21b9a10ec41b128a0f5408d810d11ae19fa0fec5c501f1073e31d882102d20baa0dec5fb01f1060e1768a7481f303e40218353176e1a4209cc105021e1d7457e801081f30d4c099869105e2207c40080f90f0e0cdc09c8837023619dc3e941398d220bc41a9813301f20cdc3c3872b0f42039409c8281050e230418b8169152e073c0078105025e12bc269832d11fe203a09cc69101f21e1c400881f0fa6046e17380e5017a046c093c1fb10c9046e02389f70fe503e6348872b06a61e84023813305c620dc0e08b7b176a0ac408280f905020a1c18d8169152e003c5b4811b13b6194c31940f981ca0bc4023835302661f4c199801387aa219411081f708d1004626981fc80130b3c16b80110012004c2dd40ed85061c3c0b381690dfa0a0414387b102c6021c04d82d516d20fdc1fe87250306018e031820b006d010e016804313f2010c0168848808715ac09c80ed17ae049c07c8641008615ac076826a824f03e43958223087a15ac17885ff0c82010c22380bd06a604cc5978635063212ec4ba84f88087010c10d40f9808e03e40938af316c9049e02181bd01f3010c10e81270bf61c343d787a901f21e92093c729103e20043e980f981f2049a0d5c21d035617ec27b87a48357190418f87d28087010c35b80bb027306ac2fc80470e421fd440b8139107906ae0238729103e20040d54043861203b402188370c76039449a849513a21e621a3c5c301350c2602186b7061107f60fe847881f306cc07c41fd83fa11d2196c47b0de10c2607687b485d715ec49d8577107906ae423813986ba0adc1af81ab02710a5e03883c4837b26a43e44127821e011c51c893306120d7c1ae82ed053206ac0de81c113fe1bd207cc04706bd03b64368047808e012e0168b58808f00b4023856b01ca02f417883530266012c22d8447068e049c17581b303820d5c196830305f224d41bb862f0db203e435586d706a2129414b848d1472041418b831d066e091407644098a6a1462076c1c106a604cc076863d0c760a2c4ec40ed8c6603b42b784de865b0bac1ab856b01ca0be4173832c85d715ac072804b008e0bc41a982eb067204ec4928105021e1254196845b026610241458a068813170431d851687a318ec4e842eb80960bac2b5426b888e02f431a84bb08c604141788353026603b631a89b309260c5c19b831d04d609c431985ad01da13e41e8858114d90f463eb822281db1624076432d96c6011a175c9a9017a0d1c219840908160602138c317063a09c419b428b862e0cdc18e824102c605a410f80ed0c7218cc31e84dc8097011c2b5813300960d5c175863d118a26a43e48b2f0c6615bc09787ef063a1f0c14542eb808e012c0e08bd48097011c5ef802d008e15ac072835302660f4417583550672286420a894506ee279428f813b020a0d14178813300961d4c3b2874f065a0c5c18e88ad13660a1c14084df0ec6099c135863917a214d444784db0eb615c404d80850529012e28f813305e204ec082804b052e17145b1821f850e058c1968317063a22b44d984df04ce09ac04d86330c3221aa025ca0d068a23cc4be804b043d00663e8879f065a0064456451f8b8218ec31a86330976135c2d684eb12762c8220ac3d10ad60bac50c8339005a011c46280e5067e0d041028865128a279420a801f0a3e281c1a0833f043f05a40b18623043e21ec04e8afb097618e415685f90e46026a311c79f0f0a00662c680188a3f170431d805f0c6a18cc24a84d70b5a24ec30d42eb87a20bac2b58a19141a10ca27cc317063a0cdc138826b0bc110ce072802d0a3d0f460238385918a2f52175c9a90ad5087e566805509f1046e0b18281013605a41e889c3086a0e12023c56b06a6011c181821f176e1d9c08d80bd088e049c0d9881f0e5200b4441829b0865087e023856b01ca05cc311811b0ad6039405e8447024e0c0c400872905e200b41a9813305f224d417482eb043e18bc36c802701f2) (ReplayFast.packedGroup 6 0x82076c61301d9052e304814a80bf184c02f455b831a175213dc53f04f5051e306814683c70cbc0f141d1864a07422a2c60f15f105f629c817c82ab15140aa41398c1604e21e5c55b079501b6197806c8ac311fc2b045ff86460daa2f4c643130d174e2ab899e800b192400244e189c2193a241c4e1090512262708488890b138424244b789c212da25ac4e1096916fe27086508b731384329444189c21102222c4e1088910fe270843e89bb138426e45018a022f5a27dc4fb17ad13fe27f8bd689fb13f45eb45038a062f5a0f2c1e517ad07a60f48bd683a7074c5eb41d583aa2f5a267c4cf17ad12a62548bd6894f129c5eb41e783ce2f5a23ec47d17ad11ee23d8bd6890312045eb44f589ea2f5a21ec43d17ad10e621c8bd6886f10dc5eb44f389e62f5a26ac4d517ad13462688bd689a7134c5eb443188622f5a256c4ad17ad10b62168bd68b6f19045eb41db83b62f5a258c4b117ad13c62788bd68b6719345eb45b18c8e2f5a2d5c63d17ad16363228bd683c307845eb45818c962f5a2bdc37511d5001631d8647000915e632482e1045505e61d0831a82ef05e40bb82f8804b009440b43cb85c2158a012c5f9103d001605e8025000a15e41e5874a8af3004400242d59612149a0adc32b02b50b1e16a82c70135078e293824112062542017c2e7017a2bd417c802f061901b60f1806c87fb078c1fe456f9612026a2b1c32f12ad07461b481d10a2115861d081208abf0c8c0ccc36906d60b340cc455d8a4e057a2a9c141027a06c446c4551964224da096c12d03360db22a7c4951009153619783f30a97048c189454986ce14c60b183f2851b0c9c261402f851a00ba138c36b06d2074428f426784e2099a0a6c271029914b61388b78828709c40a1452b84e22a0201ac271006914a6138895e8a4f09c459b43f384e20fca0ccc271033114961388b4887fb09c41fe452184e21c5a28fc27110b50dee138837a87bb09c41ee451b84e222a21efc27107bd0f5e13883d68a3309c43d5451784e2270a288c2710d8513e613888c0813709c404d44f7854e0932272c4c513de13aa26fc0dd14850a5e2ad843b052d0ee61b983b8841f144427241ed83da083a0e0c1c1041d004e288801289b723a410744c39256083a257cb4d041d11ae235820e88db11b410744a5910e083a246c563041d11de3e7820e87c70f8c10744699192083a232cb4b041d10ce3ff820e883b2b141074419927e083a20aca87041d104e51b820e881f2c1c107440b93c2083a1fec8e7041d0fe6288880a87a322e410743b99102083a1dbc8f7041d0e9e455820e8497092c10742438486083a1d2c525041d08fe11f820e87430e84107438f8b66083a1c3c5b9041d0e162db820e86eb16ac1074245848a083a1b9c551041d0d862a6820e86bf154c10743518a22157a1a3c54b041d0cf62a7820e808b1444022424f8a22093a19bc51109bd09462888250866714c4107432d8a56083a18fc529041d0c6e296820e8633149c10743098b62083a17ec511074d0b8e28883a485bb14442ae41878a22061a167c549041d0afe2888560856f0db41b582d306690a360c5835e85170fe4207427f84ba029412f427b80b2272a09fc1bf027d04ee08681ad027509c639585f90e4501a60088068841f083c421426b865e0daa0fec1fd06c5099e3d58281166d012e2108b1f0cc6130425084ed168606a456c804b0b95053659b814d12a1091e039832f04fd087e24f821e845f2b6402585c884570cbc1b442238c86218445d421d80ce2cca00cc23d0031051e1a48146805700ac05f41a5821a069409d4021893e181c06f81410276225c4f2893d09d608741da80a7021a00841f383870d6619cc337865709960d24534421f835213aa10ec49f1261083e2fc883a840b0c8c36441fd86ba0974131818d053e204a0f6c54f0b5617620d5c5470c0a08b41cc8579005a12f428e84c30be6141c28285e5061e0a8c08981aa839f159c2fb41c180e6154c13d41bd8ab2174a0d9c2b5057a19d2090c12108ed06ae5bb888d0ce2106432c805107710466187830b032204620c1c60b048d05f62ce822b0a39055602b8153857a09820a8c10f088e119438a830f126608941168229032a10a41ce805315da1aea0a2c53f0ef9050e1a381a10c69001600287e682731304233411b831a204a083c597045d03e606f8b5281db111c51c84610226050a02fc46308c20454214404b8c4e178c14d8ab4808f155c34f40438326106a016c605073214ec28d401f821e20b200cc20304ed004e1ba83730fd20edc3fc4011809603e402181bd002600444ec814517f1004600981c1037a004407c8353026600642e08385003d00660088169002607040de89b301f220d402f8107050e046c30d4013837a03e400880431366011c1a9813300322fe4140828701da04e4401814500260ce43af874d06c22ed41588105062e0c7418d826709be18e40a981a10136236c3ab8085071d004e0238803005a1d4438687af0f6a037c00941458c7a1f0c59786350eae05f2076c2810c7618d424981a102fa026c3ab80cd04e2083a00cc1bd002203e40238353026600642e0880303fa0a0410f8105135e03b43b6401f825e0a2a00cc01102d206f407c89b306060d4c09982eb003e0a1c08d83d10f72006407288fc8237125425987b1103a)) (q (ReplayFast.packedGroup 6 0x151c02041398b820554270826b0f0d02d630a8a8315150236046839d15161aec30a867480b703dc025800306861f940488bc30ece076402d80b5108e26443c3408d8c42023207bc0910c0e012c2608749021e14dc2318467044217b41cb8a8b0b2a1454199409189821c540018139068605740258a39020a0c1c3f287670e92059c18881d9027e03dc195809103ee055c15889670f0d02362fb808d0ad20e7435e866c82bb181c260800305fe302c22d87ed06920d2c223849f0302017c22880ab09d202341f386ab0bed04fe1958b9e8273012c3dd40c5859a149a05ac0030982181c0ae404b80060d0c260813f016a012c06281390ee207bc3c2413980060d0c5e784c100060d0c0c1813f016a181c02580c50692130409c805f8156111c22883ab00bd04e62bc8215093e1d92062c7390e6204e43a3404b8c0e031409f818300060d241a583430982116c30e85c10096027429180ab084e12542e584ed0b9a16540d181b90ae2098c162825b0e5e14b415583e2858b02d42f342638b7e186a12dc32f06ce1dd4298874e83df19242fc879b05b60a04293836c82731924170836d03461ccc2a784ea818b02d409f818300060d241a583430982116c30387ed18160bfc09c8a8b0bda185c30a8461018a02ac0f7839d0d76127433a41ef872e14cc22d86070752108c1d684ed0346227424180cf0bf20c6c3c0826f0e89031621486ab0762031209cc4c1030614cc0018621088e102a055c0ab09d502d60c1800306920d2c2608607016a151c09c8429157d04e605a85470c0e116c3f6818300060d0c26081ef151617b430b861508c20e7435d81390ce907be30384c115f6148c05a85470a66000c17f81830b2a1884131825b088e11842fb839d03de15a428486ba8273107c27484950271098e110830715520cb209cc5f913921f7c402879a8207160c2b540b58c0e04fc0c1800306920d2c1a184c1016a04e4025c4c11816116c3f6804b0852017c25e81030b322b6444980c587d213a425086a680971304605845b0fda012c3538acc816b03142608607027e060c00180b5027301041838a38816b130417f8c0b08b61fb41a4834b06861a0c337869b016a111c231846102260c1c1628a1f04c219641d981ef09d213b42fb86a709421aaa05ac34b069219bc34d8667068610a409c8307058a02d2062c6070982000c605834906960d0c131866f0d3628040018349069613043038c0b04c6116c3f68183060e118c233844f018a10a2131c4c10a462fca062c00306920d2c1a180c504c6148c11bc66f149d04fe0c1800306920d2c1a184c108b6181c08787ed18160bfc2318467027e0c3c2f6844f089a0e5c214866f04422a2c34d8595065a14cc11b80590d4623fc36a80230d7d08de260810f0c0e119c1cb800305fe0c3c110818308c617b45458595065a14cc1a4834b181604fc214844d08b61fb41a182370cc62b641f882c10d2d08de11b878106e620f211bc361059e1e120c1c0030982181c0c1810f05fe118c233830f0bda1454545418380061304303818302bb08b429e823702ba0bfe2fa830508c505760ae830e846f13042f8808d08c1057622e815c8307016c001834304122f0c5e785e703061d1c3b28215865e07642a441838af208e2046c5eb0a262a2a02dc0030982060c29a83070729000e17f84c108b6181c10a87ed109e22f42f188d1022a044c2f686170c2a1654185846104420a841cb8515065a103429984e9011a19bc049805f0d56199c34c83ed0776031402d8003046d02362608607117a185c10a845b0fda178c30a884f022a234418582a10bda118428a840d09d208842ca8397065a14cc046852315f60eec1f686c50cae201c2e640ab815613a2046c08d0982116c3f688bd0bc6148c2f686170c2a1184206839d09d21aec35e86750de60fc42e685a68dab10845928ad907da0eea020c4c10082148e26085228c770ae454745ff864616042ff81d507e60da2261c323098511de218839281c307ec070886486bb05ac04d415385b2020414a405380a6054a153c2a704a10ace54f8ae10cbe0acc19f835c88d711dc08f846a8c5f11ec21b84d30c5e17a431d85008d9b13f41fa8500829713040a546cb845a14f408788788d93145c2ee46c783aa07a404d46c383c20db235fc2c504c51ae6269863480e301c413c402f8d7e1b82012c025005d154e0128552809700940254021804a00820fec02503f906ae01281aa836700940d9411b804a046a359c02510c5031601280c48cc3009433046ab804a2ad21a6c02506991a9e01289a080ff009403f44e3804a138a160c02505811a9601286ca8d47009457840d1804a034234fc0251331115e01284568d3b00945504697804a27520e4c02503911a4601287f28d0b00944f84683804a28b233fc025111919de0128a568caf009432b4675804a1b6a332c0250cc919ce01286748ce300943384093804a024a337c0250cdd19b601286c68cbf009432f465d804a2372329c025114d194601288d88c9f0094479464d893e24da325c4310a05191e2578245123e0e8a322c5410eed188e2c0862283a307444e0464189a611c623e84708c7b009436f86dd0d7a1b6c1cd81068c77075404d462f887207a4280462b89a629da311c4ad0c35182e30086268bab12040f38502845f29641174021836a) (q (ReplayFast.packedGroup 6 0x172c05383eb00ba15cc35a8668809b18fc41e82d506da0b6c3cd404b8bf61edc29e885904c614142f5822d10f2064401d860706f20074099830310822d84025862706921f7c41384bb014211fc404807f009a07bc41e404d954a05545b886a7013d0076116853d10f208e430383790d96037c28e8b8300760434131850710b204dc14d8233073609ec02c801d01c624e4013825a803b14f4116803b026e0a6c086813507361aec36086590cca013400e8a6a826b0a6c086803b045a14f413d80e3026a08dc1ac891081c702a4488801d12b61a3407281fe81bf037c07188010e5214f411c822d00a6181c0ea8b8310f2051413d810d056a040e081865e83ab14f411680530c0e2e0c1bc82630a3a21e4283803f026e0e6c08682b50409037e29e822d0472181c07188010e52211c00887e504c616cc2f885070a0a2e0c42c88790a3a043409b82b10536037c361876681bf037c51d84530db2126c33b40e38bf208e4008823901c608ac12983030ad60754178833481c708ac116853d0c0e2e0c42c887906f2098c28e803b021e04342838505026e0a6c11980e3073508ce35d86c10cb2199400e897c81c7216414d883f107a074c07182b9037e108c3ef854f09dd038e1168879021a00ec12d866501c508ae116853d0c0e08ac5c1887906f2098c28e80530076043c0868507026e0ad432f825b0d7a01341cd825f0842009c1dd422b8a7a181c11582bb045a08cc1bc8053143e096a115c83f0fbe098c116853d0c0e147428385f30e421fd4116853d0c0e2e0c187810f026e181c11685f3061e141c2c087f505620ad415e865104560db43b081a301b504de0a28a1f153104d609b8135003a29cc14d865083ab1f7c0ea883c847308e43a4429d8afe074a065c5b101960fa4206889f09e629da065c5b1053a2db42d8829d019618c42e7861a819716c414e84d1075e032a14ec49509621cbc206829d0e8217ec4b78734881b129c2064411900a074a206c4ad01950fc619e841887df164c0e943e98b620f8a073c2b107d1038e07186a513ca039c33b43e98bc20f9e2c281d285bf10dc16f43e393a2074a1e5c58903a50f0e36481d2841b15641068246832f13141a58a7f0ab6065a1d8c20b0bc10eb610b81d287570e5c18d439d89520bfa1adc2810a4d0cce21b85d4865b081c0e94315802e003c00a837c8627134431a431180221d120f8c20d03a502e62ef8b6f08822ecc04b80b903e20942183c3d707ba12d217fc2ff060b12b423942ff947a12c43ad42f389aa1402177c60317210b7e0ae8500850f0a1c0e942278a0e089c59142d39356074a154c60d06961a0c3518ae884b708b4308887f10f2141c328424180221cd2105c2db03a5081635e865e82570b4c0e940b18bf2157c3248323062a088415484c3109617ec2ff80b11606096c42040b186460c54120855f16060814292812b05be27141b381710dfe02c4290820b0c320a5208ac65b022a197a0e1c4bf155906be0d781c30ce10b7615182f2859b10dc23b40f781ee1d02048c7a501221eca135c4250b9908ae2c086c2818b08ac062826a8377181c0dd4273835a0d2c13942c5836a2482155c4930342137209fc6c709fa140c26a813e837317340dc81a90581088e32c8222853b16dc315417f82fe19642d086d310c908ce4298233067e179202ec05d079909f61ad8359004909ce08684c5032d045e008811684db171c14e82c0804712ec2a2401d803a008c12f426985de2e12056c5c9015a171a132c10f0a6d095633e82bd04aa19c408c8115061d098e303853d10fd08f6177896484471a0c34842018c4e18a41a5844283e7151c50d41d58b660dac1b481d50a2107961f783eb077502b605682c083c7190c2f486c709fd02ae1af80aa83a717143d041bb8a7226720c1c421154a2694274414d837624820a4c4d1094e13fa091c3970f0501b6487821a8033019c59d4009864e08f400c854b001100d6091803504e60c9c0e9814906cd00d6193818311f2060c193854b07e6048c0a68263020a047c10081f3006a00cc1ee86fb17c61b8c384863f04d100d60f98201029a098c08f8327024605840ec80350422084c37e86fb17861baa01ac14d064e07cc1008263023e04140c184c3024600d41e5822303c6082c0f28796806b0534036832702c207640918263023e07cc01a820109860bf40c1854b07e609f416e83c3088a0f640b841f383e6048a0f2c1e517c62042100c14d04ca060c193854b07e6048c0f3816104c6047c1008ba112ed0996091814d064e079c0b0803304c6047c37381230066047c13641838246090429382650305098e193826284db08342dd4269864e18d41b784dd03cd098e4a8855c83a7048c19382690625048e0a681d30482149c193812302be09b41b3412383a60904293832702460fcc1b341d3864e15340e9414d829a0b7c45d414d829a060a12dc82709820e543b28bc30f7107960a5884083c71bec208814b0dc5074e0f1836683070c9c1b3415d83ca074c04d408981ea022209fc439013504e641e80b58bf2211a055c23f02f10236082853680bf12044da405b865e258a020c0ab0d4e13aa001c0f701220c0c173860714b6012c001834906960d0c26087e5178628e43b3830703b2016c02f8447016a13040c088010c3a127424b808d0cfe04e442389910f0e) (ReplayFast.packedGroup 6 0x2f240f4c097101d078e0b4872c8293092c18f40e784fa1f92065c4cf01cd025e2d88097094e0f8a04bc5f90196025c5ac81170fbd04fe29e87808197032c2d885770c36082c1b686c709ea16ba092c4ad1325032e17b84ad0821025e1e580cb05b6025c0f385fb05ae16c40a4813f092a12b417f8017001e00543d8837d01d219044928124827f16c416d81e9012e17e40f1833309aa144404d85dd0bc20c24430835081970b6c21e85b10195025e16d85b1012e10f4065c63509aa15ba04bc09705b60b5c2d881e90d8e052406584ad05ed032e0f1850309a6121a04bc4370b620b6c0f486c7029218bc0658097027e13c4208413f85b60b5c0f1849505fe2bdc09240978b620b6c21b81e9012e04fa0f4c2d1137904fe04d86c705e5025e16d85b10c5e10dc2fd82d7012e07a409f8149092a12b417f82d902490b6e2d882db05ea12b42fc864b0b86057413842f585ae0bd417bc5f913250bd62d8831285b70f2c2d882db09e2186a16dc5b10c690b664b787b085af16b42d88632824b129c25687ee808304942414001832e0004020862513290b560b9839c8083296c0208b670b4a17ac16e85e2859702f451742c9817a010c2ad8acc83b7076c39642c7901e23c441642c3837e2b7c4a242b983f208944328a5f0a6d0ade379865f099a265a11dc38d0919080e101823a854311fc150429b81d227920f0c1e10e590a6606085c905320a6c1ea42b38b661b1c00e416b8cca1b92042c0c302de05ac04d821904c602140b0420d82560832150c35f00e602ac2b0851a852b19e43fd86a6852707e417482f6852304141de428f864a099a029c0530ca10a16061809a8507030c293428187fa046213fc435096909f6008874884f714fc553412f825e0ef206bc44b01ae114a138c3110fbd074e263840a80af015c0e9420d841a074a00cc01903a509a63f581d282a7054c0e9426784e2074a0adc15b03a5098e16381d284bf099c0e9425b856e074a12cc41d03a5011e02381d280c7018c0e942558ba6074a11bc52903a508ce5dd81d2830b06140e9422b850a074a10cc75703a5085e3ba81d28423147c0e9420792ba074a102c87503a5020604081d283ff0a4c0e941eb851e074a0eac2cb03a506ee16481d2836715f40e941af8522074a043c08703a5022e04581d2810b02140e941ab8b22074a0b0c29503a5051610c81d282870b5c0e9413785b2074a09ac1e7023314640e940d381a62552086c28303a5040e001802081cf11f427e40e387a2074a041c08303a5037e27c81d28193084418040c38502074a060c2a105460f52021c195008502d62cd8004814f195c40340a18c2a298a02ec6a7014602a4130401d90e6074a002c01d0002001423e860704c602842f584bb09a6189c5ac404d809a1ae4424404d8bf21ae4420403f82be03240b04005809a14f4116805d04c2086c15a82bd04be001430383790a3a21e401f81910226040a02ec04d00020074099822d0a7a181c05a851d014e172c1d9805d03d6092205ac04d05762f4c00e800103ce013410d82b1045a14f41b683670b02163419588490f7606ec580845f0729029e15e8baa804f009c44e409d8a2e074a049c4370aaa178202bc57d0b222072026c2fd00020074116853d0c0e013441688471586203c2408437107e15541e4809300921f94130805701cd024e2d984471586203c24084370666155424a842a80af00042db800506862122026c2c317be0f2c2fc80010c5a16c430d8495096225bc3b040058a7a2162000c22d0a7a181c43c837904c6147442c803b0322141c002833f000206ac089845f009a0aec15c83590cde0bd2026ca1f04c2196c57d865e800314f442c800504c6141c2f9822d10f2064401d86070a3a0de400e813300020cfc1a18191007608b429e860700ae013433986650dc21a04360804b02320e6c06183b310ce0d5413040578c0e09f41ab8a1f05660be4134865a80030cfc1a1822d00020d640d7825d143e1a3c0ff4001845a013433980930cca1b8434086930d82012c08c839b00020ecc53e404d8c76029c02b804b005e0e6a025cbbd09d9001600282630be614f442c822d10f2064401d8607003a04cc0e9804b03ee085c103821904ba02740d98681009a046406080c310ca1bf2026c1910076000c32e404b809a074c00282630a0e14f442c822d10f2064401d86070a3a0de400e8133016a037c00181130cba097450f804b1499037e29e825301be0ac414d82bd0cca1b041cd83a908420afc2e38571052a0ffc287404b84c6141429e8859045a21e40c8803b0c0e147400e81330096044c06f829b057a096433286c10dde0e6c21085c703ca15ca06fcaa50b960e6c21386c10cd60172025c1fb04c6141428385f30a7a216411688790076181c1bc801d02661964025404d800a14f442c822d10f2064401d85c1013a07dc2fc804c813b097413f829b046d01360e980050b0a14f442c822d10f2064401d860706f200743f2856b05b60a541ad836d0c8621241a4807f0ece021c54b404b8c0e037c14d8254800b20fc13185050a0e14f442c822d10f2064401d860706f2007409985fb0f6e012c02687df067e038c41e858f000a186c0a18495013a05fc33840e38576037a026c04b0c3a14f442c822d04c6141443c819100760074099804d0cba037e55282610b92)))) (q (q (ReplayFast.packedGroup 6 0x156400140f38f0e203c2ac8179023a20b2064c83f0f0e203c11082450fa6032441680f301f209143e98243044201cc2fe87bb0a6e0414091815d041a08243f241238f7605a45e187e503b20cbc0af40f9848a1f4c11f8243044203e403984810bfa05a43dd87e517860cbc2938537020a07d40ab40f9848a1f4c11080f38e92043c07940c9848a1f4c11f883f0ab21704400872904761d24091847b01ce03e40644123848a1f4c11083a7020a03ce29b8a50811b14d42a185410f0e203c07981230e92070411082450fa6291c3dd8265105a11ec04683a6824720fc2fe8541101e20fc2a187870a6a08ec416807308d61f4c30380f309021eec173820d0fca00f417c80cf01d2076c10481590246119211dc23b0541082601e82e70c0e0be4067826e838314d42998541101e05e441685430f0e04763a480110fca130c3e9860507562152079c541101e150c3c3883f0a6a14cc0798179105a000c3a4860500221f9426187d3021e11941cb8968800705e4416807308d616a43e987bb02d2000c3f2832f0a4e158c5e181c107e610cc077811c81e7150440785430f0e20fc07985fd02d208343f241f581ea03bc38440f381ce1d2429a85430f0e08fc2a0880f107e14cc2e081f5019308243dd832901e60322104c749048a1f4c11f8243044214dc082810f105a10641d082f30e1206f459c856d07ee11a418782df147907d629a85430f0e09143e988010e5203e607c80208007090c0bc882d00060a5425241ef810e04340f6c2f30e11074617384c30fa506760ee836682e700441df412d81120bfa059c787000a1f4a04ac28b05fd005600a864906a900561e580150c920dca03ac36906da149c19a401581660cf4324819d025a002c0b984db002a10bc2c38bc7012a186c1af838f07f60f1403a81d1049a0c6a0b9c0b3067a19240b983a5178e0c542bb820b03d905ce0ce812d01660cf4324840f02e600520cec0b30c920cf40fa840f02e6005a096c0b30c920cf409681ef0412103c0ce4209867a1924104842f001e0dd42bb820b0bb1082619e80970c9215ec007858707160d7c2f085d709ee0e940e88485078107be0598649067a104c0cec00f02e710bc2c383b0825b02cc324833d07be0df41bd83d703de0fc40bc838f02e6093414b82e10542026c0968479033a0db20b9c38f067a025c32481d107720f2c04a861b00ea026c0b983c5039a17441b641ef81660cf404b86490fde000c3e381d1077212141e083c7087601d2059c3cb05d607bc10483d90c920b5c074820b012e19242fc878106be1104059835a83df21a417585f90c920f2c16b8097124607bc3a243738922186a16bc2d70c350dc619781d906e10bae14385fb05d50d7e1b9890485d717e43db86490bf21704175899306b2186c07484030c92082c1adc16103ee15421acc3130c350d5e3f180970fc90d5613f8300841f083c18443518976063a1a1c08b02c105ce0b984b6820305cc080417182e605c207ec17301f90ce6258872c866712a439641cb83961cb20e6c1cd0e59020e041872c810f021c39640f581ea1cb20eec1dd0e59075e0eb872c83b3076439640ef81de1cb2189c4b30e5905960b2872c82c7058c39643118c3a1382171c61d05c50c3e30e85bc861318e45ac43018c662d6217fc63716b10bf626a8b5885ef16345ac42f1870a2d6216fc4d716b10a561c38b58851716d45ac427f86122d6213ec64316b109ee31f8b5883930a540e441d38c2e074a0cbc60d032d0546309815084031834100414f8692053a13ac60f04f509c62a08938846f120416f42278c12089a0a6c49f0299084e01e8b288013155c00440478286011a031c08100c501de01a807680af0f9c02b41bd842606f2103c0b30515062601e8af4830b044c2c14167938e2d6206fc4d116b100f617883390e5a00f406f81690961037e19c872d031200f2030c5ab16b100f619c872d04fa0a1c086897302ce1c2404380df046e01844c083f5030a0fec01b403b807600f429b871083130d4c103416984e203c6078827f017503c6008874904ea02ec58c872d06a604e407885b916b204340b38635018625cc384852b010e058c0c481690556026c24a84b500c213a41fa83fb0842203c23f846e84eb02ec1a984bb04e209fc078827484ff00443a48b190e5a04344b9816701861c24295808704fe0622138c0bb16321cb41a98207096612ac14382f6840f043406185f904e2059c29686e701ea081a17ac50708110bce0b3872c84ff14ac0438163013602740b4827f0f7909d62dc818f8c6a2d620c1c2b102c1056e2db8b588113134c5ac40798f6e00d43e68865006a0d7c0fb8073065e04ac022827480831d141d4878905e602243a2842109de068c08c87cd09d2063c3c083a90e420d4c0c1865f0d4e03543db832b02b60d9c1588211026e17342e580790aca115c0678b130082055a0c1c147056a060c5ac40898e8a127c396883f021a0764143816702d21b9c044899285e71084179849f042b085439642f382560cbc57184ee85cb0854396849f14490b6e06186c705b60db404d828703d605b4311899285b71b1c2c0813706d9077e396861b07de0a740ef413183121cb204ac43b05c901be04a843900de0f240af803f074204c216cc82d00061f4a16bc4ab0e59022e045872c85ab0b5439642d18a8e) (ReplayFast.packedGroup 6 0xdea00fc031003e08fc18882d9047e024411f85710266122c1a9860104ce0cbc00a872910021f4c3dd826d101e1e1c1648421028e045403f85c70316027c56c403180620b62065c26f041609940fb80c505f6033c015403180621eec065803b03c620043e98787027e211a065c031010a09bc1058265054a078a031c1f10256050200fc063003d024614180ca80c7024411f83e1046e091c06181e301960c3c07e8489063e067c04d8235021a018c2904091854e007e07b809103c6137c00f87d2833f13640cf847484cb0994156c3ff02c10a9e01881e3010a02ae3a486cf0f0d021611a8270806307c409580e302c20ffc01880ab07ba07c404242a583ee07fa0d9c1ab036628f20a9c33502a503de07b8736847708ec09c401582722f24322400d801a005207cc0f90029080e1018014828b051400a41f183e20052106c20d00290a861d6801481c7038c00a40938126005202bc05700290a76196801484d309a400a40098012005214bc64700290a3e1b08014850b12bc00a4283868e005213dc415002909c61db801484df0b3c00a425984b200520dec1bd0029011e023801484ab095400a426d97620052119c233002909ae219801484cb0b4c00a4205840a00520d9c1b30029096e2aa8014849b0e3400a41ab83560052123c50d0029090e2878014847f0f9c00a423b8aae005211bc50b002908c62fc801484470e2400a41bf8ab20052025c39f0cf21af40df86df0095083e11482b507990826341822907a907a651d8650822b0af41354113822604520e6c801101e1f4c02c81470aa5066e0f4880c82f30ab417140cb8832032c0bc82af061d05c630082e70572038411140cd82560c5c26183670336083c24980cd02e106b60d681bf09ce0822084c1090189055e0e68156833b0c8c4bc816302ba0fcc0ce421f85be11a2092c10d0e1203bc092821d80560312104c26d0b99062e17382990d4e06340c5830c83ff03a432641af824a06ba0fec0f10fc9077e14a830083330bdc0cc40f3864a079c07941dd83c20db20afc15f060104b60f081d481e704b407941d785ee096a0eac2f706da04b60968210804b00f401241cb83b6058c06182630136020c21c896c828305040b041bb857607f20d7c1310283030c0b18140835313a436f81a90995065e19180b112f21b1a0b7c2f70abd02760ea809d05fa08da00ac015107d04de04489ba824b075c0e58284818b058c142402b810604c40f182f3096a00ac062411783b2040e0308366818b043418340bd83ba073414240b182560c8c1b34061826e06ec0ae4041807a00440128363067e0d0430f4015802a1f7c35b816901621e0400a87df022e018404b80110e8a01043e6830101860a1c19b828c8083010435b87b701d200543ef803d10cd02c604b883d002a1f7c08b806113920aec18082870b2a02c44cd85c88163129c0924041802a1f7c35b8169002a1f7c08b80610672077a00ac01504f61c842c087f50082031405e80b102061f3205ec0150b02031402081b50d6e1edc13d87f50e421e0406d807989be037405e8103093e275c49b893d09ca0e42020c0150b021d140b78781018a192441e812b0e8a1adc3db80e9093e24dc0fb82e50082202403c824682df005435b8649107a09ec06285810f6e1fd4390825f0f9a04fe0a381ea818b030c0f1816305e60434143815d04221b9c4c9808303ba0c4c06280330261032e2b68418818b0fbc1a14015818a1d1416d86b7002a1edc3fa8721027e02c43e680cb004104fe0cb829d07de078c4c940cb81ca043c4c189190e2903160628014806f037c0c740158f0200540cb829d07de264c09f80cb05b61adc3db80e50266030c0b681e302de06bc0ff810d013603f449188970dce20241bf8065006d032e0cb829d07de264c2c786b70f6e15c43a2828f0f9a032c14c828f0f9a065c14e83ef13261adc3db87f50e42078c0f5c07f0086087a065c4a703ce032a09fc197053a0fbc4c986b70f6e209c09f80c30d8e07ac1b6415181ca0b9c0a8805912b104fe5e181e2802b272409f8014834304ac1b84197850e0dcc4c98359032e188c10487450d6e0314180818f03420aac156809b170e04dc03a4209893e06d41a884ea832f188c35b87b706b203a43fa8721093e065c3a289ad02061f34058878109be114c0fc81fb03eb29fc46f419786b2127c35b87b701d20f943fa8721018a186c3c084030aa20a3c0fb81f903f61f3414d80d7032e0584359807f0562168c1a4822905490706342865111fd057e2ca800504fd05760b1809a82b30dac0e6821106d1055e0ee809a82a70da41b581bb0d8d05360ad83548283020c04d412d85fa063a091c05904e1047618c812d074500ae040840107ea00ac0b04109850e043417981e30e1228f441f80f9828a06ac0a940f584fe09f418040f385ee0dba043c08701ea04c2027c7bb101e013c01480f2809f203c02780f3829a1f92027c7bb0fa6203c129808d10021ca41a9804f01921d22027c0bd058a06d406e84df0276128424c804f02820424329805510a61a74160867f04620bd42b2888e81930cbc095828306cd00a601a83230e9228c426f400d801a00a4153821c80071e1c407883f0ab203240bc882d0c0a03cc039846b0b521f4c3dd8003090208343f2803d0b3e219c0ed8465019e0e5c3c181588007)) (q (ReplayFast.packedGroup 6 0xa8c14f85cb04920f341da845480a301040018033051a00fc09983030f7607f40a6813917a600f4046872910021e1c15d81bb06c607ec0fc82130d4206342c186590d121a540e3808f014603ea020c051007f00cc1408002806700cc07340378466003a019c03300061eec3a48109006e00fc40787871246010201bc3030506130c01b8787005e06d424f81ff09be275c06d81f903e900de14a8148806705cc3f28033006e000c1818061007e1ca440087bb0472203c3c380e90a8e016451d891114f604f4082846d063a0acc110884703e609840fd81f9056a237c0ba80d080c300cc01b80030f7608e407484c30f0e2004394828302e618041818a3b01ee211c143808d00c20884125830f08320c644168397088e074c44e818112d2042c26486d906fe2b6403485ef0c2a0bec2c1866c80d318a4356834d0ae20ad4511824280c30a0c18f80c3061d00ce0b987e5006e000c03484c303c601bc0f181e104d20a1c3d8830501160184098816100660bcc07f406983c601a201bc00303fa00dc03c80ab007f0914147828500ee0c8c1d18525052e00fa03cc1e303fa00dc00184c30f7601be3a4880f0f0e03942a3805911fe041418e822103e609840fb82b1036607bc0b0403f84d602da01bc1fd0006130c01b803f00d30a0c0d98287147a088c1198243053a07b2021c24d028a090a01fc00303fa130c0f18037893e297424f87290f761d243c389ad03f601e2012c2f7006d000e1188002803f00fc080401585420cac19040038d6e007c00a87bb00061f4c4c480411655000e3dd80150596007c02580030e5220043e987e50f0e03a41738043101e0b4417d81f703f607e40348847028e07343a481e700fa009410d8447124a1b6424d8085022a044c0374085814e18540e7402585ce03a417d81fb08b611f40428449127a035422c80d70dbe0e040658024810b0b9c07482fb03f607dc16884950936128c042811500de021c27d84bb045e0d2c08880a10049021e20b820703061732042c0a70c2a15942b38201047a160c36f407d901e051c16888010e5215c40d9811500de0414089882d08fa133c23a406f85ce03a420d80c7055101a6137820b00ab08fc132404385060ea43e982e701d21e1c02587e510021ca407b88470a8603ac433886503ee07e40a380550e92079c24080690ae2024410d8447124a03b424a817b0976010c27d841702ea1a1415e8adf015d01a614180850486239410d405583d22bba001c7bb002a007c3e9804b0fca000c40781d110021ca412982590272150404f857103660a6424580550e92079c10b40558a8203a40d280ad0b3201a422c893d070227a402a81b1128901a625181770cfe01544a24003851e094c1d4800301ee04e2020c2f703be00be36381d4804b19d408b86b2802b007c01780f500fa01a4198806f01c6005409c872910021f4c3f2880f0f0e0b9c008803d0576062401282f901d60d8c02081f9067e0d0406c811b080e256c2e581e50dd215942b9406f8506039c0ed848100de031203ec0f5003e049406981db00fa0ccc18282870f6101f6086807d010e03bc37e40e384de038a092c01f025903ae0758126823b08940fc825c822f0bb411281550d060c2a07ac06900a301443dd4069803e01a40f080f5020707bc043813101de043438440f78b6610dc105823f0bc1033e2d9801c80d3007c017833503c2040a017c01f005e033c03440e384fe056c08e40cf81c61f4c3f282e7007a0be406781af01eb0a1c16a40e383e2058c0628263010605840f1826881a709043d3406981ce00be0178068819716641004069813e078c0d9402f803e00bc0e580e680a31f94025c03d00d100be1d4825300c608fc065401f8d6e08c40fe86b704621f4c06982cb003e1eec3c380f7101e1ca407a8847084200bc5e1849f01aa0a6c0d48920805f03d4423842110021ca41a98125124213a40d184bb008600bc0a889250e92033c08b818f06ca0872017c5470096038c02883d3073e00bc265412590021ca424a813b02a2049209dc49501ea211c02581258e92076409240f78f7604ec4168bc310021ca43c3813b105a05443a48283027e249406780f7021a124417984b504661c2209fc8010e5220b40a8874903b21254092c087024903de0ec81310556022c041830905e20a5407b8a3c824b0184092413b850609ec20c8271053a0bc41108537020a087c0d9801701fb088c121404b884201643fd8a65041e012a07bc1650135038e028839f0d821af434582b7011e0712028c8fb16ee01440e481c504520ad43438aa515220a8c18540d38fa6007c12983530f7600ec069809f04b215c409c80e3093e000c046892108420a640dc40e384a60d4c10a80030e92023421080e505860a642e6813b0581034e12983a901ea032e001813880630b9c30080e504e60384432897d03f207041a48690803f08c400f86b703f9007e35b801f03660b64069801f0062027c39488010fa61eec3c380cb03fe127c0fc81eb02fe023c10440cb901e027c3c3854710021ca40ec80cb0622211c24782c9028e038c1f28a33154a1a5c2b280a681c712d451e8087021a0bcc1ef40cb85ce032a069c01f0366007c018809f0e521d2440087d30f76203c3c380e500b2151c4be80d302e1027e0f8812b055a038a018c10d04f6038c0de82230432) (q (ReplayFast.packedGroup 6 0x7f200ac0010fc9004e0008bd28023000411880e6801b08c400080110fc9000635b80010026005400682f701e500360018001002a004c0068187003e2d9401182f7001a08c400ec003101e02cc3c3882d0b2a08b400e401f8002004c00f80148047022423840218272025c3c34005800608b4002859505fe037c04482fd00ae0084406801d105500861e1843d0862026c010801d05121fba010c2890fa9007e1978198803b000c01685f100460bfa00ac013000208e400e856b02de0034118812d101e00543c3401d803a000411c801305ee08c43dd80dd009a054a00ec00103c2004c0eb401581ba24440d181d480270004009801d000600542cd8253046200d200ec0030026094c006801d0b820afc001800d047214f42cd82530c0608c43dd8729101e02cc010801f01ba0a4447f4021800601642cd837907322b440178ad7020e05f43aa401f8006094c2cd82310166086c0f1810d00060a1c1de8037167d0076000800d033608c442385b30416077411887bb047216cc06e891103460072009c001004208c43c38003001a007c0098603046214d42cd8239101e0e642ba851d020a043c1108ba50fa5007e000801f004308c40f382170f0d007e11887870006007c0008231002614d42cd80bb0c0600341a980e906f21ca44078749032e1f4c17381a5004a008401485ed0c2e1b6404240298006166c30589cd13fa0d240b540218362294a00fc0010462004c05d878700060784118859b06a620043a480e50cc2182c4e689f3032a110c05886dd0fa619ec19d8866802b079c06781388027000c0008139012e004c29d87870006082c2d9823b04aa011c0f8837f082e0eec024820504f20c8c0224013812e0102000c231002600040158001001a0054001800d003e00042e082bf00261704001800d03c60ef40618287021a00cc0b180c5006e04a40ab8211010601ec1eb843f017d0006009801f0b82000419180cd033a004e118801f00020d4c3dd8013019200ec02080030fa602cc3c3859d0052000a009c7bb003e00041a9803b00420104210801300061cdc3988ad5005308b4580899502aa0182009c0030a6a003400980210fa602cc3c3859d045a2c0407082b900a50086006802100821d2401d80030842094c29a835300c615c42e3859502ce000c2108535159a06b4274401f8462007c12f802880570c940344029908e000400f827d0052082c06180748053000c13e800d065e08ec170802901720a2c293402984fa016a00ac7bb0f0e203c4898748800308c400180010b3617041888029001a0b1c00a8b87016500560068021034100060018029001a0004192880f02962e1c416400180061eec006801507f200ec40087d301661e1c4ca85a5069601fc00187d305ce04cc304835303b2000424a81028053000c018801f0b820c44304859b0a6a0de43dd81c3060600a40208421119600e42e587490f0e0af415a80e500b2048c1138a7b11fe197c0f2838311be1c9c0424029801a0c8c014401f8f76003400f80ab00821d243c380e51222068c0f18287005628f2018c00306a600c42cd85350f7600ec02084210b96013c3e980b500061824164814f0581013e05480a5128a1d22018c7bb0076007c3e983770e9200c43c3401f801a007c09c4041801a203a017c0030a8a17c413a40178456005a00fc2e1003d00a60ac8021809e000a00fc1f1027208ec02a401584760cbc09c82e1000607c40228276801b08c435b8003008200bc4008729004200543dd81350fa6007c014800d01d220b442387870166111c2cb845512de0fb424d866d1602061443240418d6e000c01780210052211c2cd800d006b04d4059400d806a0032017c6b700420104061802e809b0bdc026882d0e92065c0eb87d3034624ba020c003002a1d243dd80dd0c062004394802107520d4c01488470b3614d40208787016a28ec1438051147a0f9403289cd13ce1ab402f8345098e029c1a6856705b9019600180dd0bde24f4177890702ee095a02fc0030a6a180c4e689e7068a27cc31e89fc80a305b4108810d01861484363809b0872019404080be808300840cb8050804b0a64056400d800600840f38481002a06fc197800c803f008417b81e70902005404484fd0d9a009425c400d80e6017c006801e80530104010c6b7004200a2034c7f10005008601086b7170e000c3dd83a90e5200543e9849f01d208343c3853d045a07fc0fd81f91536114a010c6b7004200a6014882c80bb0ef400140298f762f0c00a40218d6e000c3a480150f76008401483bd020a137a014c0290029008600a874910021ca422d80210fa5005600a81e303de0a1c0d982d5147a10b411184048083096c07b401580820054001804102660d4c10680690e5220043dd87870fa602cc29e822d132a2c04060819100ba01ac42380b50b2e0d3c32e86a90d5e0474352817e80d7165411f820b04b6176c2ec8417154609f2034c04103b20462020c6b7008101860c8869e8083078c14380411479014600181bf025607c408680c304a209e4038806b06ba1c22020c0bd005500fe0f881bf035603f2019c12f000500ae061816302ba0bcc108802b01f203fa001c2310d6e000c1818033007e0a3402080510f7603a45958bd301e2053409c872910021e1c04682bb05f20d8c2fa81b7034e084c04c864f0da2) (ReplayFast.packedGroup 4 0x35b823100261eec01e80010012002c00383cf000a03a42c582f910021e1c0fd85f30e4e084c40c800309c5001e00987bb007a1a84129800501d2167c2c582f90e5220043e982e9001a009c32a4005802605a40868007060a0ccc00281ec801b01b4008400385ba000a005c6030005002629a8002800f0044009816903b6040a002c287001d00061188005002a05a40008023002204e4005815b000e047c02e4005800600540b48001001604e4011815b000a061c0038009003a1f4a004c01108fa0482003c255059a011a000c231021a0002002c01102b608fc04e80928003000c006800102720014004801f0606180c384801b0056061c0118017003200f401087291002066c416844707320a4c2a289690d42064c00340198006061c00b813902b6180c3d687b30a5e0e644b484bb020a0254127831c802f004423e81368013004411d814304aa0c9c004801906f50016118810d002e007c09c8025005200ac01687d30272056c002402d803e0082015c23f04b6010a014c01f02b61ac40af8704804b0004011c04b0f750006000801f06ad005e09c823f0476050c12a801f00460dec16680470bb6056c0128029007e005a014c00307260f6c0bc4025800600441ec83e107260b8c03982028047004400181f100ce011413c401f8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h42 h44 h50 h58 h60 h62 h64 h93 h94 h95 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4099 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z892,(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z285,(R u93 (R u85 Z1051 85) 93),Z2267,Z3427⟩,⟨(R Z491 u106 106),(R (R Z1335 u89 89) u94 94),Z2486,Z3895⟩,⟨(R (R Z675 u13 13) u142 142),(R u42 Z1723 42),Z2790,(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4129 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,Z2028,Z3226⟩,⟨(R u7 Z338 7),(R u7 Z1148 7),Z2344,Z3551⟩,⟨Z523,Z1423,Z2626,(R Z3927 u50 50)⟩,⟨(R u77 (R u71 Z746 71) 77),Z1799,Z2817,(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4157 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,Z2059,Z3298⟩,⟨Z387,(R Z1203 u22 22),Z2388,Z3651⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1559,(R u60 Z2664 60),Z3952⟩,⟨Z777,Z1865,Z2859,Z4037⟩⟩,⟨⟨Z178,(R (R Z995 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),Z3324⟩,⟨Z454,Z1226,Z2435,Z3754⟩,⟨Z598,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2698 u124 124),(R Z3974 u50 50)⟩,⟨Z800,(R u101 Z1901 101),Z2911,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4108 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨Z291,(R u93 (R u85 Z1064 85) 93),(R (R Z2275 u106 106) u124 124),Z3471⟩,⟨Z496,(R (R Z1362 u28 28) u155 155),(R Z2511 u50 50),Z3900⟩,⟨(R Z704 u94 94),Z1750,Z2794,Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z2033,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z342 7),(R u71 Z1165 71),Z2359,Z3608⟩,⟨Z535,Z1431,(R (R Z2642 u113 113) u123 123),(R Z3935 u62 62)⟩,⟨Z762,Z1818,Z2832,Z4020⟩⟩,⟨⟨⟨Z141,(R Z4167 u62 62),Z141,Z141⟩,Z958,(R u57 (R u42 Z2070 42) 57),Z3305⟩,⟨(R u65 Z415 65),Z1210,Z2401,Z3666⟩,⟨Z577,Z1571,Z2674,(R Z3958 u62 62)⟩,⟨Z782,Z1869,(R (R Z2881 u64 64) u184 184),Z4042⟩⟩,⟨⟨Z182,Z999,Z2201,Z3352⟩,⟨(R u42 Z459 42),(R u57 Z1244 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u93 (R u77 Z635 77) 93),(R (R Z1654 u94 94) u95 95),(R u37 Z2712 37),Z3979⟩,⟨Z804,(R u37 Z1907 37),(R u57 Z2922 57),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,Z905,(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨(R u7 Z314 7),(R u85 Z1109 85),(R u101 (R u77 Z2311 77) 101),Z3491⟩,⟨Z505,(R (R Z1366 u28 28) u155 155),Z2594,Z3905⟩,⟨(R u7 Z722 7),(R Z1759 u106 106),Z2798,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4147 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z2051,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z362 71),Z1182,Z2371,Z3613⟩,⟨Z545,(R Z1442 u124 124),(R (R Z2646 u113 113) u123 123),Z3940⟩,⟨Z769,Z1824,Z2837,Z4024⟩⟩,⟨⟨Z157,Z969,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z3315 u124 124)⟩,⟨Z443,Z1217,Z2411,Z3691⟩,⟨Z588,(R Z1579 u29 29),Z2680,Z3962⟩,⟨Z790,(R u37 Z1883 37),Z2895,Z4046⟩⟩,⟨⟨Z186,Z1005,(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z469,Z1288,Z2462,Z3820⟩,⟨(R u77 (R Z647 u69 69) 77),(R Z1658 u94 94),Z2753,Z3984⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),(R u57 Z2926 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4121 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,Z2022,(R u122 Z3195 122)⟩,⟨(R u71 Z330 71),(R u7 Z1135 7),Z2333,Z3505⟩,⟨Z515,(R (R Z1391 u89 89) u123 123),(R Z2616 u179 179),Z3923⟩,⟨(R u77 (R u71 Z733 71) 77),Z1773,Z2808,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4152,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z943,Z2055,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z367 71),Z1199,(R Z2380 u106 106),Z3641⟩,⟨Z557,Z1512,Z2654,Z3945⟩,⟨Z773,(R (R Z1843 u44 44) u164 164),Z2850,Z4030⟩⟩,⟨⟨Z161,Z982,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u42 Z450 42),Z1222,Z2421,Z3746⟩,⟨Z594,Z1614,Z2689,Z3968⟩,⟨Z796,(R u101 Z1891 101),Z2907,Z4067⟩⟩,⟨⟨Z190,Z1019,(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨Z480,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2482,Z3825⟩,⟨Z668,(R u37 (R u1 Z1678 1) 37),Z2783,Z3988⟩,⟨Z866,(R u101 Z1935 101),(R u122 (R u121 Z2977 121) 122),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4100 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,Z894,(R u101 Z1940 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z287,(R u93 (R u85 Z1054 85) 93),(R (R Z2270 u106 106) u124 124),Z3430⟩,⟨(R Z492 u106 106),Z1341,Z2487,Z3896⟩,⟨(R u77 Z679 77),(R u42 Z1727 42),Z2791,Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,Z918,Z2029,Z3227⟩,⟨(R u7 Z339 7),(R u7 Z1149 7),(R u42 Z2347 42),Z3599⟩,⟨Z525,Z1425,Z2627,(R Z3928 u50 50)⟩,⟨Z758,Z1813,Z2821,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4160 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,Z2060,Z3299⟩,⟨(R u1 Z389 1),(R Z1205 u22 22),Z2389,Z3661⟩,⟨Z574,Z1560,(R u60 Z2665 60),Z3953⟩,⟨Z778,Z1866,Z2869,Z4038⟩⟩,⟨⟨Z179,(R (R Z996 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨(R u42 Z455 42),Z1227,Z2439,Z3756⟩,⟨(R u93 (R u77 Z628 77) 93),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2699 u124 124),Z3975⟩,⟨Z801,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4109,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57)⟩,⟨Z293,(R u85 (R Z1072 u69 69) 85),Z2276,Z3475⟩,⟨Z497,(R (R Z1363 u28 28) u155 155),(R u122 Z2578 122),(R Z3902 u22 22)⟩,⟨(R u7 Z710 7),Z1751,Z2795,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z2034,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z343 7),(R u85 (R u71 Z1167 71) 85),Z2365,Z3609⟩,⟨Z538,Z1432,(R Z2643 u113 113),(R Z3936 u62 62)⟩,⟨Z764,Z1819,Z2833,Z4021⟩⟩,⟨⟨Z152,Z961,(R u57 (R u42 Z2074 42) 57),Z3306⟩,⟨(R u77 (R u65 Z418 65) 77),Z1212,Z2404,Z3670⟩,⟨Z578,Z1572,Z2676,Z3959⟩,⟨Z785,Z1870,(R (R Z2884 u64 64) u184 184),Z4043⟩⟩,⟨⟨Z183,Z1001,Z2203,Z3359⟩,⟨(R u42 Z460 42),(R u57 Z1245 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3811⟩,⟨(R u93 (R u77 Z637 77) 93),(R (R Z1655 u94 94) u95 95),(R (R Z2722 u21 21) u181 181),(R Z3980 u22 22)⟩,⟨Z808,(R u37 Z1908 37),(R u57 Z2923 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u85 Z1112 85),(R u101 (R u77 Z2317 77) 101),Z3495⟩,⟨Z509,(R (R Z1388 u89 89) u95 95),Z2606,Z3906⟩,⟨(R u7 Z723 7),(R Z1760 u106 106),Z2799,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4148,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,Z2052,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z364 71),Z1187,Z2375,Z3632⟩,⟨Z546,(R Z1443 u124 124),Z2647,(R Z3941 u22 22)⟩,⟨Z770,Z1825,Z2839,Z4026⟩⟩,⟨⟨Z158,Z970,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R Z3316 u124 124)⟩,⟨(R u42 Z444 42),Z1219,Z2414,Z3696⟩,⟨Z591,Z1606,Z2683,Z3963⟩,⟨Z791,(R u37 Z1885 37),Z2902,(R Z4048 u62 62)⟩⟩,⟨⟨Z187,Z1008,(R Z2218 u105 105),Z3385⟩,⟨Z472,Z1293,Z2463,Z3821⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2778 u22 22) u50 50) u62 62),Z3985⟩,⟨(R u85 (R u65 Z843 65) 85),(R u101 Z1932 101),(R u57 Z2927 57),Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4124,Z35,Z35⟩,Z912,Z2023,(R (R Z3208 u94 94) u125 125)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1137 7),(R u42 Z2336 42),Z3545⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),(R Z2618 u179 179),Z3924⟩,⟨(R u71 Z736 71),Z1787,Z2811,(R (R Z4011 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4153 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z944,Z2056,Z3292⟩,⟨(R u71 Z368 71),Z1200,Z2382,Z3644⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1524 u22 22) u29 29) u62 62),(R u60 Z2655 60),Z3946⟩,⟨Z774,(R (R Z1844 u44 44) u164 164),Z2855,(R Z4032 u62 62)⟩⟩,⟨⟨Z162,(R (R Z991 u28 28) u148 148),Z2170,Z3321⟩,⟨Z451,Z1223,Z2427,Z3750⟩,⟨Z595,Z1620,Z2692,Z3970⟩,⟨Z797,(R u101 Z1892 101),Z2908,Z4071⟩⟩,⟨⟨Z191,Z1020,Z2254,Z3413⟩,⟨Z483,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2483,Z3854⟩,⟨Z672,(R u101 (R u65 Z1692 65) 101),Z2784,Z3989⟩,⟨Z878,(R u101 Z1936 101),(R u122 (R u121 Z2979 121) 122),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,Z895,Z1957,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z289,(R u85 Z1056 85),(R (R Z2272 u106 106) u124 124),Z3469⟩,⟨Z493,Z1353,(R u57 Z2499 57),Z3898⟩,⟨(R u77 Z682 77),(R u42 Z1730 42),Z2792,Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,Z2030,Z3231⟩,⟨(R u7 Z340 7),(R (R Z1151 u21 21) u151 151),(R Z2353 u62 62),Z3601⟩,⟨Z526,Z1426,Z2639,Z3930⟩,⟨Z759,Z1814,Z2824,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,Z2061,Z3300⟩,⟨(R u1 Z401 1),(R Z1206 u22 22),Z2392,Z3663⟩,⟨Z575,Z1562,Z2666,(R Z3954 u50 50)⟩,⟨Z779,Z1867,Z2875,Z4039⟩⟩,⟨⟨Z180,Z997,(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨(R u42 Z456 42),Z1228,Z2444,Z3757⟩,⟨(R u77 Z629 77),Z1650,(R u37 Z2703 37),Z3976⟩,⟨Z802,Z1905,(R u57 Z2920 57),(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4110,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57)⟩,⟨(R u7 Z304 7),(R u85 Z1103 85),(R u37 Z2278 37),Z3488⟩,⟨Z499,(R (R Z1364 u28 28) u155 155),(R u122 Z2584 122),Z3903⟩,⟨(R u7 Z713 7),Z1754,Z2796,(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4145 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z926,Z2048,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z344 7),(R u85 (R u71 Z1171 71) 85),Z2369,Z3610⟩,⟨Z540,Z1434,(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z765,Z1821,Z2834,Z4022⟩⟩,⟨⟨Z155,Z964,(R u57 Z2076 57),Z3310⟩,⟨(R u77 (R u65 Z424 65) 77),Z1213,Z2408,Z3689⟩,⟨Z579,(R Z1574 u29 29),Z2677,Z3960⟩,⟨Z787,(R u37 Z1874 37),(R (R Z2885 u64 64) u184 184),(R Z4044 u50 50)⟩⟩,⟨⟨Z184,Z1002,Z2205,Z3372⟩,⟨Z461,(R u57 Z1250 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u93 (R u77 Z641 77) 93),(R (R Z1656 u94 94) u95 95),(R u101 Z2729 101),Z3981⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R u57 Z2924 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57)⟩,⟨(R u71 Z320 71),(R Z1128 u94 94),Z2329,Z3500⟩,⟨Z512,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2613,Z3910⟩,⟨(R u7 Z725 7),(R Z1763 u106 106),Z2806,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,Z2053,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z365 71),Z1189,(R Z2376 u106 106),Z3633⟩,⟨Z547,(R Z1444 u124 124),(R u60 Z2652 60),Z3942⟩,⟨Z771,Z1831,Z2841,Z4027⟩⟩,⟨⟨Z159,Z971,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3317⟩,⟨Z446,Z1220,Z2418,Z3742⟩,⟨Z592,Z1608,Z2685,Z3965⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),Z2903,Z4049⟩⟩,⟨⟨Z188,Z1017,(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨Z477,Z1305,Z2476,Z3823⟩,⟨Z664,(R u37 (R u1 Z1672 1) 37),Z2780,Z3986⟩,⟨(R u85 (R u65 Z849 65) 85),(R u101 Z1933 101),(R u57 Z2928 57),(R Z4091 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,Z914,Z2025,Z3211⟩,⟨Z334,(R u7 Z1139 7),(R u42 Z2340 42),Z3547⟩,⟨Z520,(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z2619 u179 179),Z3925⟩,⟨(R u71 Z740 71),Z1788,Z2813,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4154 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,Z2057,Z3293⟩,⟨(R u71 Z370 71),Z1201,Z2383,Z3645⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1525 u22 22) u29 29) u62 62),(R u60 Z2656 60),Z3947⟩,⟨Z775,Z1858,Z2856,Z4033⟩⟩,⟨⟨Z163,(R (R Z992 u28 28) u148 148),Z2185,Z3322⟩,⟨Z452,Z1224,Z2430,Z3752⟩,⟨Z596,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2694 u124 124),Z3972⟩,⟨Z798,(R u101 Z1898 101),Z2909,Z4072⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1021,Z2256,Z3424⟩,⟨(R Z489 u106 106),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2484,Z3866⟩,⟨(R (R Z673 u13 13) u142 142),(R u101 (R u65 Z1698 65) 101),Z2786,Z3991⟩,⟨(R (R Z887 u22 22) u50 50),(R u101 Z1937 101),(R u122 (R u121 Z2981 121) 122),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z290,(R u93 (R u85 Z1058 85) 93),(R (R Z2273 u106 106) u124 124),Z3470⟩,⟨Z494,Z1358,(R u57 Z2503 57),Z3899⟩,⟨(R u77 Z685 77),(R Z1735 u50 50),Z2793,(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4141 u50 50),(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z2031,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z341 7),(R u71 Z1161 71),Z2358,Z3602⟩,⟨Z529,Z1428,(R (R Z2641 u113 113) u123 123),Z3932⟩,⟨Z761,Z1817,Z2829,Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4163 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,(R u57 (R u42 Z2067 42) 57),Z3304⟩,⟨(R (R Z410 u13 13) u137 137),Z1209,Z2394,Z3665⟩,⟨Z576,Z1563,(R u60 Z2667 60),Z3956⟩,⟨Z780,Z1868,(R (R Z2880 u64 64) u184 184),Z4040⟩⟩,⟨⟨Z181,Z998,(R (R Z2195 u44 44) u171 171),Z3351⟩,⟨Z457,(R u57 Z1239 57),Z2450,Z3767⟩,⟨(R u93 (R u77 Z631 77) 93),(R (R Z1653 u94 94) u95 95),(R u37 Z2706 37),(R Z3978 u62 62)⟩,⟨Z803,(R u37 Z1906 37),(R u57 Z2921 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57)⟩,⟨(R u7 Z305 7),(R u85 Z1106 85),(R (R Z2299 u13 13) u173 173),Z3489⟩,⟨Z503,(R (R Z1365 u28 28) u155 155),(R Z2590 u113 113),Z3904⟩,⟨(R u7 Z714 7),Z1757,Z2797,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,Z2049,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z360 u136 136),(R u71 Z1174 71),Z2370,Z3612⟩,⟨Z541,Z1437,(R Z2645 u123 123),Z3939⟩,⟨Z768,Z1822,Z2836,Z4023⟩⟩,⟨⟨Z156,Z966,(R u57 Z2080 57),(R Z3311 u124 124)⟩,⟨Z440,Z1215,Z2409,Z3690⟩,⟨Z581,(R Z1577 u29 29),Z2679,(R Z3961 u22 22)⟩,⟨Z788,(R u37 Z1882 37),Z2886,Z4045⟩⟩,⟨⟨Z185,Z1004,Z2214,Z3382⟩,⟨Z467,(R u57 Z1251 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u93 (R u77 Z644 77) 93),(R Z1657 u95 95),(R u101 (R u85 Z2742 85) 101),Z3982⟩,⟨(R u1 Z821 1),(R u37 Z1911 37),(R u57 Z2925 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4120 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,Z908,Z2011,(R u57 Z3117 57)⟩,⟨(R u71 Z321 71),Z1129,(R u42 Z2330 42),Z3501⟩,⟨Z514,(R (R (R Z1390 u89 89) u95 95) u123 123),(R Z2615 u179 179),Z3916⟩,⟨(R (R Z728 u13 13) u143 143),Z1765,Z2807,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z87,(R Z4151 u62 62),Z87,Z87⟩,Z940,Z2054,(R (R Z3262 u95 95) u123 123)⟩,⟨(R u71 Z366 71),Z1191,(R Z2377 u106 106),Z3635⟩,⟨Z548,(R Z1446 u124 124),Z2653,Z3943⟩,⟨Z772,(R (R Z1839 u44 44) u164 164),Z2843,(R Z4028 u50 50)⟩⟩,⟨⟨Z160,Z973,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3318⟩,⟨(R u42 Z447 42),Z1221,Z2420,Z3745⟩,⟨Z593,Z1609,Z2686,Z3967⟩,⟨Z795,(R u101 Z1890 101),Z2906,Z4066⟩⟩,⟨⟨Z189,Z1018,(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z478,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2480,Z3824⟩,⟨Z665,(R u37 (R u1 Z1677 1) 37),Z2781,Z3987⟩,⟨Z864,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4092 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4128 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z916,Z2026,Z3225⟩,⟨(R u7 Z337 7),(R u7 Z1146 7),(R u42 Z2342 42),Z3550⟩,⟨Z522,Z1422,(R Z2620 u179 179),Z3926⟩,⟨(R u77 (R u71 Z742 71) 77),Z1791,Z2815,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4156 u50 50) u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,Z2058,Z3294⟩,⟨Z386,Z1202,Z2385,Z3647⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1558,Z2657,Z3949⟩,⟨Z776,Z1861,Z2858,Z4035⟩⟩,⟨⟨Z164,(R (R Z994 u28 28) u148 148),Z2188,Z3323⟩,⟨(R u42 Z453 42),Z1225,Z2432,Z3753⟩,⟨Z597,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2697 u124 124),Z3973⟩,⟨Z799,(R u101 Z1899 101),Z2910,(R Z4073 u50 50)⟩⟩,⟨⟨Z284,Z1022,Z2258,Z3425⟩,⟨(R Z490 u106 106),(R u122 Z1329 122),Z2485,Z3868⟩,⟨(R (R Z674 u13 13) u142 142),Z1712,Z2788,Z3992⟩,⟨(R (R Z889 u22 22) u50 50),(R u101 Z1938 101),(R (R u122 (R Z2998 u106 106) 122) u124 124),Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
