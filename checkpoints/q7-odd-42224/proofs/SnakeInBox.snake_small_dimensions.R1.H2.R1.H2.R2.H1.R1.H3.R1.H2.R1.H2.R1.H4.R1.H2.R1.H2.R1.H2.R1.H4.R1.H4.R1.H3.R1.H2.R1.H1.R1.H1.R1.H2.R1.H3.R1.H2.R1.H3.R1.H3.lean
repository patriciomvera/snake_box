import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2470728 : Store4 := (node (node (node (node (node (lf 1204357) (lf 216197523944275980) (lf 53332287348761) (lf 68727732019293)) (node (lf 12013756563) (lf 12282388627) (lf 15369789603) (lf 3350935)) (node (lf 1286173) (lf 12953575607) (lf 128108474212521) (lf 1490998)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 132507192074449) (lf 55528357437477))) (node (node (lf 40134926082057) (lf 4228243499) (lf 123709622395033) (lf 572024230805094462)) (node (lf 47832447049751) (lf 105015777091735) (lf 9003056068993060733092) (lf 94568200896536)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 132507057873125) (lf 138551351017536)) (node (lf 1324087980348211239) (lf 53331750363153) (lf 2023669) (lf 1324087980348211239))) (node (node (lf 95117487743109) (lf 35737416622125) (lf 140202833862875) (lf 141304358904033)) (node (lf 13745439023113) (lf 105565532897448) (lf 9076843046387410583718) (lf 109961632350236)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 8855504637150434525356) (lf 139651399532616)) (node (lf 22542605918217) (lf 1728659) (lf 16980549861) (lf 22542605918217))) (node (node (lf 5435957257) (lf 132504104607919) (lf 436900847076180000) (lf 3195149)) (node (lf 101715094446217) (lf 16980123837) (lf 62129454227497) (lf 126455112319016)) (node (lf 106113677861009) (lf 127008023060679) (lf 1144046262788374702) (lf 131956831289446)) (node (lf 8560118005452542083208) (lf 64877494992983) (lf 17114783927) (lf 8560118005452542083208)))) (node (node (node (lf 10000343173) (lf 130304007577765) (lf 53332287234073) (lf 8389492828)) (node (lf 151734483877909) (lf 3355738132) (lf 1876069) (lf 3244381)) (node (lf 103914654638235) (lf 106115691372719) (lf 1080992018976014504) (lf 125356540198966)) (node (lf 95119098552483) (lf 1794253) (lf 132507057660081) (lf 95119098552483))) (node (node (lf 92919001325701) (lf 11879702699) (lf 14967070875) (lf 140204578824383)) (node (lf 118207768879251) (lf 135802505322647) (lf 64878568865895) (lf 109961363914776)) (node (lf 12819095707) (lf 4362584096) (lf 130307900350637) (lf 1835104)) (node (lf 127004935774371) (lf 132505178579145) (lf 2007219) (lf 127004935774371))) (node (node (lf 112711552966797) (lf 62125695672361) (lf 140202833862815) (lf 141304224686273)) (node (lf 396334361072549896) (lf 12819341491) (lf 62129454243941) (lf 126454307012636)) (node (lf 87046200935750735069642768) (lf 9445602264933327044768) (lf 62129856897071) (lf 131955757547606)) (node (lf 468400752277356552) (lf 14564352197) (lf 1040503) (lf 468400752277356552))) (node (node (lf 11879456909) (lf 106114751766673) (lf 141302345490649) (lf 3260687)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 7584161865) (lf 100067101294636)) (node (lf 7084274890716363292816) (lf 1646665) (lf 62129856946257) (lf 139654083887216)) (node (lf 96218878664867) (lf 122610110881991) (lf 2056315) (lf 96218878664867)))) (node (node (node (lf 11074117765) (lf 8707709976289488486564) (lf 14564384969) (lf 9445872513900345131196)) (node (lf 86321931657349) (lf 294932) (lf 6980149284) (lf 3285391)) (node (lf 846764701413228684) (lf 140200686117023) (lf 16040943787) (lf 139650191573046)) (node (lf 125905692598437) (lf 14027432133) (lf 8892402629997261095088) (lf 125905692598437))) (node (node (lf 110511187435657) (lf 11745452199) (lf 68725987057693) (lf 9445881521099734106302)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 64878568857638) (lf 131951596797976)) (node (lf 14966841503) (lf 106115691421857) (lf 132507057823917) (lf 2064508)) (node (lf 100617059360931) (lf 132506252353737) (lf 2023603) (lf 100617059360931))) (node (node (lf 148437157003280) (lf 62126769446953) (lf 1144037465621479638) (lf 1157564759124345024)) (node (lf 101715094462613) (lf 855787295240175770) (lf 7584161895) (lf 94569274638376)) (node (lf 106113677910169) (lf 112713432342661) (lf 140203907735787) (lf 126458870415456)) (node (lf 97318121824393) (lf 16443449493) (lf 8523800679) (lf 97318121824393))) (node (node (lf 11879587985) (lf 132504104607913) (lf 1153045214564909264) (lf 3178785)) (node (lf 120407194837147) (lf 1135012671898615964) (lf 132506789404901) (lf 117659287601196)) (node (lf 12013838499) (lf 468422745127460872) (lf 508967238280806448) (lf 12013838499)) (node (lf 15772000427) (lf 8191327264458147414166) (lf 16980599003) (lf 15772000427)))) (node (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 119311441666201) (lf 1153060609204256956)) (node (lf 702645114753925252) (lf 531458844581576742) (lf 130307766132933) (lf 3187075)) (node (lf 4228112407) (lf 17114325167) (lf 62129722662957) (lf 123158187999296)) (node (lf 1026915284114751620) (lf 15906480269) (lf 1007735) (lf 1026915284114751620))) (node (node (lf 900803498022609028) (lf 16040452263) (lf 69825498701911) (lf 9408965512754617893054)) (node (lf 963870386419859607) (lf 106115288719529) (lf 131407143297191) (lf 94568469331996)) (node (lf 53330676293663) (lf 141300197744801) (lf 139104127590605) (lf 125357748158536)) (node (lf 1035923583082487970) (lf 1008921229187940496) (lf 1859795) (lf 1035923583082487970))) (node (node (lf 11678236816) (lf 106114751783085) (lf 1144036915530088606) (lf 3211529)) (node (lf 119307817394327) (lf 1126003272882405530) (lf 7047274537) (lf 109962437656616)) (node (lf 106113677893785) (lf 15369609413) (lf 140203773485287) (lf 126459138850916)) (node (lf 128104447385737) (lf 1098997070428668052) (lf 7986798647) (lf 128104447385737))) (node (node (lf 10134659219) (lf 1466419) (lf 9445746397715736690848) (lf 3326247)) (node (lf 120407194820755) (lf 69823350956087) (lf 132506789404841) (lf 131952938975276)) (node (lf 15235080355) (lf 114912455614601) (lf 141303419363565) (lf 15235080355)) (node (lf 15771984035) (lf 9076798001593970114710) (lf 2089211) (lf 15771984035))))) (node (node (node (node (lf 1335429) (lf 97318390292621) (lf 5973401673) (lf 68727664902236)) (node (lf 7748434236364146507923) (lf 1466531) (lf 15772475619) (lf 3178833)) (node (lf 51129505521685) (lf 12953575599) (lf 132506789159081) (lf 109963377180726)) (node (lf 6778331173) (lf 8560262138234951729288) (lf 132507192074417) (lf 6778331173))) (node (node (lf 1188972293469110281) (lf 4228243495) (lf 1008925627905540248) (lf 572024230804963390)) (node (lf 1252047979033116695) (lf 135802505339063) (lf 9003074083391570215076) (lf 100065759117336)) (node (lf 12819112095) (lf 1581121) (lf 139104396091627) (lf 139650862661696)) (node (lf 1324114369164197927) (lf 1513271052884049936) (lf 2056437) (lf 1324114369164197927))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 123710025195679) (lf 141304358904001)) (node (lf 48930482233367) (lf 105565532897432) (lf 9076870068535266164902) (lf 117658213859356)) (node (lf 35736342700049) (lf 9445602264933595545776) (lf 9298240007368015970476) (lf 123159664394326)) (node (lf 216195324652584968) (lf 14698602707) (lf 2072821) (lf 216195324652584968))) (node (node (lf 5436219409) (lf 106114751766697) (lf 436900846807679008) (lf 3162383)) (node (lf 6789122479188201341064) (lf 12684992669) (lf 7047258185) (lf 131952670539816)) (node (lf 123705863905425) (lf 14362935495) (lf 1144046262788341934) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 531476438982516758) (lf 16577781975) (lf 8560118009301034123400)))) (node (node (node (lf 11074084997) (lf 130304812884133) (lf 6510288921) (lf 141304224768237)) (node (lf 86321931657363) (lf 409636) (lf 59930430971941) (lf 3277151)) (node (lf 103914654638229) (lf 106115691372703) (lf 16040960235) (lf 126456051843126)) (node (lf 125905424130211) (lf 1925325) (lf 141303419314385) (lf 125905424130211))) (node (node (lf 110511187370117) (lf 11879702695) (lf 14698569883) (lf 140204578693311)) (node (lf 100615985504407) (lf 135801968320663) (lf 531485236149411878) (lf 117657945423896)) (node (lf 14966579355) (lf 35738289045536) (lf 139104127639725) (lf 1867876)) (node (lf 100617059377319) (lf 132506252353741) (lf 2056439) (lf 100617059377319))) (node (node (lf 918820095555379332) (lf 35737416605713) (lf 140202699612375) (lf 141304224555201)) (node (lf 396334361072533512) (lf 12819341467) (lf 7047274597) (lf 131951865233436)) (node (lf 88521357631641) (lf 9445602263833815416992) (lf 1648386740367253550) (lf 138552827412566)) (node (lf 92919941079177) (lf 14564352149) (lf 974951) (lf 92919941079177))) (node (node (lf 10805715081) (lf 132504104607917) (lf 123710025179297) (lf 3293455)) (node (lf 7969822190145161576584) (lf 139101174472877) (lf 7584161833) (lf 105564659515436)) (node (lf 8265006124671624741008) (lf 57180510879817) (lf 62129722499121) (lf 139654889193596)) (node (lf 11745468587) (lf 119311441649815) (lf 8523849851) (lf 11745468587)))) (node (node (node (lf 13221601413) (lf 8707655931444491223180) (lf 14564384921) (lf 1153060609606975676)) (node (lf 10537345173) (lf 1499191) (lf 59380608049188) (lf 3309935)) (node (lf 846763051944411276) (lf 12819292335) (lf 9224444023324234498218) (lf 1572928)) (node (lf 125905424130181) (lf 15906513101) (lf 9445818464107209818288) (lf 125905424130181))) (node (node (lf 110512261177481) (lf 12819226795) (lf 191321466445852) (lf 9445881521099733975230)) (node (lf 118209782210711) (lf 9076626847213796245654) (lf 131407277777095) (lf 138548666662936)) (node (lf 8191210140627843104918) (lf 141300197744829) (lf 139104396091597) (lf 2080894)) (node (lf 127005875298467) (lf 132505178546321) (lf 2056419) (lf 127005875298467))) (node (node (lf 1302673) (lf 62126769446929) (lf 1008928926708973726) (lf 1157564759124213952)) (node (lf 119307280507029) (lf 1126004373065187498) (lf 62129454243913) (lf 100066832859176)) (node (lf 123705863954585) (lf 15369576645) (lf 140203907735783) (lf 131956428636256)) (node (lf 101716168335497) (lf 134154915823812) (lf 8523800663) (lf 101716168335497))) (node (node (lf 14027071633) (lf 132503030800529) (lf 1013431976446263456) (lf 3195173)) (node (lf 10537361555) (lf 1564735) (lf 128108608659657) (lf 123156845821996)) (node (lf 15235063971) (lf 468422745127460872) (lf 508967238012370992) (lf 15235063971)) (node (lf 11745452195) (lf 9076798002144061571222) (lf 2072827) (lf 11745452195)))) (node (node (node (lf 1122313) (lf 3288719399) (lf 15101272265) (lf 2089087)) (node (lf 1237015) (lf 531458844581576726) (lf 9003074085041039229124) (lf 3219847)) (node (lf 6375596055) (lf 17114325151) (lf 68727060930605) (lf 125357211287616)) (node (lf 1368103) (lf 1062963875027648652) (lf 974899) (lf 1368103))) (node (node (lf 900812294115631236) (lf 16040583343) (lf 53332690001951) (lf 141304359002353)) (node (lf 963870386419851410) (lf 106115288719513) (lf 9076870068535266394310) (lf 100066027552796)) (node (lf 35736342732825) (lf 141300197728433) (lf 139104127590573) (lf 126457259802696)) (node (lf 1035927981531652258) (lf 1080978823225868432) (lf 1859763) (lf 1035927981531652258))) (node (node (lf 1187857) (lf 132503030849709) (lf 1843297) (lf 3227913)) (node (lf 119307280507017) (lf 1126004372394033306) (lf 57731273269289) (lf 117659019165736)) (node (lf 106113677893777) (lf 13758931077) (lf 140203773452463) (lf 131956697071716)) (node (lf 6789194545579406164104) (lf 134154513055892) (lf 7986667575) (lf 6789194545579406164104))) (node (node (lf 12013707411) (lf 450611) (lf 1153045214162190496) (lf 3195179)) (node (lf 14698143899) (lf 69823350956079) (lf 128108608430249) (lf 138550008840236)) (node (lf 8338730055520019054755) (lf 128107132035269) (lf 132507192107217) (lf 8338730055520019054755)) (node (lf 1053937981860438178) (lf 1777753) (lf 2056427) (lf 1053937981860438178))))) (node (node (node (node (lf 1335443) (lf 103915460059277) (lf 5973401625) (lf 8389607532)) (node (lf 1220629) (lf 1466515) (lf 15504007331) (lf 3293521)) (node (lf 88521223397525) (lf 12953575583) (lf 1080992019110461640) (lf 117659958689846)) (node (lf 6778363941) (lf 8560262142083443769480) (lf 132507191877809) (lf 6778363941))) (node (node (lf 1188989885655154697) (lf 7449468967) (lf 14967070931) (lf 141304358953151)) (node (lf 87421443301523) (lf 105015642841255) (lf 9003074085041038983332) (lf 105563317338136)) (node (lf 14966595743) (lf 35738356162593) (lf 132507057873069) (lf 1638472)) (node (lf 96218610196643) (lf 1513271053890756624) (lf 2007267) (lf 96218610196643))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 140202833862871) (lf 141304358772929)) (node (lf 18143619751945) (lf 101717040758936) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 53330676293657) (lf 9445602264933595545760) (lf 1957999) (lf 125358687682646)) (node (lf 468400752277372964) (lf 14430134419) (lf 2007269) (lf 468400752277372964))) (node (node (lf 9731940489) (lf 97318390276241) (lf 436899747296051232) (lf 3211535)) (node (lf 7969714099905612644488) (lf 16980091053) (lf 7047258153) (lf 138549740404776)) (node (lf 123708011454617) (lf 15436677319) (lf 1144045712696983726) (lf 139653412798566)) (node (lf 8560118009301034107016) (lf 64877092331542) (lf 16577781943) (lf 8560118009301034107016)))) (node (node (node (lf 13221568645) (lf 130303739076749) (lf 5973286937) (lf 141304224653501)) (node (lf 10268876947) (lf 409620) (lf 7248609381) (lf 3318163)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 15906726059) (lf 131953610063926)) (node (lf 125905692565667) (lf 1925339) (lf 9445818464107210014928) (lf 125905692565667))) (node (node (lf 110512261111941) (lf 12819243183) (lf 16846119067) (lf 140203773386943)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 64878166204454) (lf 123155503644696)) (node (lf 12819095703) (lf 4362469408) (lf 139104396091621) (lf 1884262)) (node (lf 127005338443943) (lf 123709085556881) (lf 2023651) (lf 127005338443943))) (node (node (lf 918828891648401540) (lf 62126769446957) (lf 140202699612319) (lf 141303419248833)) (node (lf 88520954929301) (lf 16845889691) (lf 57731273498697) (lf 138548935098396)) (node (lf 106113677910173) (lf 13758963909) (lf 1648386740300070958) (lf 139652339056726)) (node (lf 128104447402149) (lf 14161584277) (lf 974935) (lf 128104447402149))) (node (node (lf 11879456905) (lf 132503030833297) (lf 123710025113761) (lf 3227925)) (node (lf 7969822190145161560200) (lf 139101174472861) (lf 62129453998121) (lf 1409068)) (node (lf 11208532131) (lf 48383880929288) (lf 508967238281003088) (lf 11208532131)) (node (lf 11611234467) (lf 122609976533143) (lf 17114833147) (lf 11611234467)))) (node (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 123709622509769) (lf 1153060609606910140)) (node (lf 10268876933) (lf 34638307581975) (lf 130307766132963) (lf 3342703)) (node (lf 846764701413179532) (lf 12819292319) (lf 1941613) (lf 109964048269376)) (node (lf 125905692565637) (lf 15906480325) (lf 9445818464106941382832) (lf 125905692565637))) (node (node (lf 110512261243017) (lf 16040452267) (lf 191323345494044) (lf 9445881521099197104318)) (node (lf 819742003801809042) (lf 9076653869361651826838) (lf 128108608413863) (lf 139648178307096)) (node (lf 1318945) (lf 141300197744825) (lf 139104396091565) (lf 117661166649416)) (node (lf 127005875364007) (lf 132506252353681) (lf 2056403) (lf 127005875364007))) (node (node (lf 1433745) (lf 91882494582086001678942224) (lf 1144037465621479582) (lf 1157564758318907584)) (node (lf 88520954929289) (lf 1126004373065187482) (lf 62129454243881) (lf 105564391079976)) (node (lf 123708011454623) (lf 13490495621) (lf 132507192058031) (lf 138553498501216)) (node (lf 128104447402121) (lf 118761350267028) (lf 8523800631) (lf 128104447402121))) (node (node (lf 14027202705) (lf 132504104607889) (lf 1153045214564909216) (lf 3227943)) (node (lf 14698127515) (lf 35738356211759) (lf 128108608659625) (lf 125355869110316)) (node (lf 11476983971) (lf 114912455614661) (lf 508966138500743216) (lf 11476983971)) (node (lf 129204361715875) (lf 9076770979996205891734) (lf 17114816747) (lf 129204361715875)))) (node (node (node (lf 40133852274697) (lf 4228259887) (lf 15101272217) (lf 69826438225983)) (node (lf 47830836387863) (lf 531454995955236886) (lf 9003074085041039229092) (lf 85772107743256)) (node (lf 6375858207) (lf 140200551833775) (lf 68726792429613) (lf 126456722931776)) (node (lf 56628003282983) (lf 1712209) (lf 1007667) (lf 56628003282983))) (node (node (lf 147336437301261) (lf 8781505959783715651750) (lf 1576329145188270110) (lf 141304359002337)) (node (lf 1253401) (lf 101717107875993) (lf 9076870068535266394278) (lf 105563585773596)) (node (lf 53328528777241) (lf 106115288670369) (lf 130307497500845) (lf 131954818023496)) (node (lf 1384489) (lf 1761491) (lf 1728691) (lf 1384489))) (node (node (lf 2214731785) (lf 106114751783081) (lf 53332690051105) (lf 3293449)) (node (lf 88520954912905) (lf 12953559213) (lf 7584161893) (lf 123156577386536)) (node (lf 123705863938193) (lf 15369543813) (lf 1144046262788374758) (lf 138553766936676)) (node (lf 8560118009301034123428) (lf 134154915709076) (lf 17114783975) (lf 8560118009301034123428))) (node (node (lf 10403111059) (lf 1499315) (lf 15504023779) (lf 3178801)) (node (lf 14698111123) (lf 69823350956063) (lf 132506789388489) (lf 139649520484396)) (node (lf 1351717) (lf 128107668906181) (lf 132507192107185) (lf 1351717)) (node (lf 1417261) (lf 53332287348809) (lf 2056411) (lf 1417261))))) (node (node (node (node (lf 10872832132) (lf 130303739125901) (lf 6510288969) (lf 8389607516)) (node (lf 1946361877) (lf 3422855189) (lf 15772442787) (lf 3195229)) (node (lf 88521223397517) (lf 17114341567) (lf 1080992019110232232) (lf 123157516910646)) (node (lf 1315106069726691365) (lf 8560262142083443753096) (lf 132507057856721) (lf 1315106069726691365))) (node (node (lf 92918464454789) (lf 7449600047) (lf 16846151899) (lf 141304358756543)) (node (lf 100615582834835) (lf 105015642742935) (lf 1892455) (lf 1245208)) (node (lf 10671579287) (lf 4362584112) (lf 139104127639781) (lf 1753174)) (node (lf 100616656707747) (lf 123709085556937) (lf 2007251) (lf 100616656707747))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 123710025162911) (lf 141304224686305)) (node (lf 396334361072549908) (lf 105565532782744) (lf 1908841) (lf 125354795368476)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 69826572574823) (lf 126458199326806)) (node (lf 468400752277372936) (lf 14698569875) (lf 2023543) (lf 468400752277372936))) (node (node (lf 10805715085) (lf 132503030833321) (lf 123710025179345) (lf 3244303)) (node (lf 7969822190145161576596) (lf 16980091037) (lf 57731139051561) (lf 139649252048936)) (node (lf 123708011454609) (lf 15436792007) (lf 1974385) (lf 138554572243056)) (node (lf 19998818347) (lf 531476438982516758) (lf 16577650871) (lf 19998818347)))) (node (node (node (lf 10000375941) (lf 6936768500368374268044) (lf 15101272279) (lf 1153060609606975724)) (node (lf 10537312403) (lf 3355738132) (lf 59380608049188) (lf 3195245)) (node (lf 846764701413228692) (lf 140200686117039) (lf 16846282987) (lf 138550679928886)) (node (lf 95119098552453) (lf 15705260236) (lf 9445818464107210014896) (lf 95119098552453))) (node (node (lf 92919001391241) (lf 16040468655) (lf 1126021967331868826) (lf 9445881521099734106334)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 531485236149411878) (lf 125354526933016)) (node (lf 14966579351) (lf 106115691421873) (lf 132507057823949) (lf 1966192)) (node (lf 127005875314855) (lf 132505178579089) (lf 2023635) (lf 127005875314855))) (node (node (lf 918828892453707908) (lf 35737416572945) (lf 140202699579551) (lf 1157564759124345056)) (node (lf 84122774184073) (lf 12013887643) (lf 57731273498665) (lf 139648446742556)) (node (lf 123705863954589) (lf 125907840344261) (lf 132507192090855) (lf 125359358771296)) (node (lf 101716705222823) (lf 14564237461) (lf 974903) (lf 101716705222823))) (node (node (lf 14026940553) (lf 106114751733905) (lf 141302345490593) (lf 3277079)) (node (lf 10671595675) (lf 139100905906333) (lf 7047028777) (lf 109962706092076)) (node (lf 11476967587) (lf 57180510822408) (lf 508967238281003056) (lf 11476967587)) (node (lf 129204227498147) (lf 9076798002144061571270) (lf 16980599019) (lf 129204227498147)))) (node (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 123709622509721) (lf 1139548161054703804)) (node (lf 10537312389) (lf 279253416822489110) (lf 134706081112293) (lf 3252619)) (node (lf 4228128799) (lf 17114325175) (lf 68727060930661) (lf 117660629778496)) (node (lf 774711505958748292) (lf 13758931085) (lf 9445818463007429755056) (lf 774711505958748292))) (node (node (lf 756688309946753156) (lf 12819226791) (lf 1826911) (lf 9445881518900173848766)) (node (lf 963857191877664914) (lf 9076653868811560468630) (lf 127008828350631) (lf 92369446043676)) (node (lf 35736342749209) (lf 141300197744817) (lf 132507057627309) (lf 123158724870216)) (node (lf 819750800968704162) (lf 1080987069898653896) (lf 2056371) (lf 819750800968704162))) (node (node (lf 1433759) (lf 97318524526761) (lf 1144037465621446814) (lf 1157563658807279808)) (node (lf 101715631349911) (lf 1126004373065121946) (lf 7047274569) (lf 1376296)) (node (lf 88521223381137) (lf 125907571875973) (lf 140203907735727) (lf 139653010145376)) (node (lf 128104984289445) (lf 134154915823764) (lf 7986798679) (lf 128104984289445))) (node (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 1153045214564843680) (lf 3309863)) (node (lf 10671579283) (lf 35738356211743) (lf 132506789404873) (lf 126455380754476)) (node (lf 12013854883) (lf 119310502125765) (lf 132507192107241) (lf 12013854883)) (node (lf 15772016811) (lf 9076798002144061472918) (lf 17114816731) (lf 15772016811)))) (node (node (node (lf 40134926016521) (lf 7449485359) (lf 14564270233) (lf 572024230805094494)) (node (lf 47832447000599) (lf 531458844581478422) (lf 8707908163813707907236) (lf 92369177608216)) (node (lf 10805829787) (lf 140200551833759) (lf 1639371844329701420) (lf 131954281152576)) (node (lf 56628540153895) (lf 62128917192777) (lf 8188248114) (lf 56628540153895))) (node (node (lf 86321394720901) (lf 1450033) (lf 123710025195735) (lf 141304359002305)) (node (lf 18143619768341) (lf 106115288604825) (lf 8781695141208057757862) (lf 1277980)) (node (lf 35736342732817) (lf 141300197630113) (lf 139104127393965) (lf 138551887888456)) (node (lf 26940786663461) (lf 1794259) (lf 9224480056518695862450) (lf 26940786663461))) (node (node (lf 3288473609) (lf 132503030849705) (lf 436900847076180048) (lf 3178765)) (node (lf 101715631349909) (lf 12953559197) (lf 62129454227529) (lf 125355600674856)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 1080995317913796782) (lf 139653278580836)) (node (lf 8560081976655523119240) (lf 1761367) (lf 17114783959) (lf 8560081976655523119240))) (node (node (lf 12013723795) (lf 12282388643) (lf 15772459235) (lf 3277119)) (node (lf 981871590655615122) (lf 11732696719070564040734) (lf 132506789388457) (lf 105565330604086)) (node (lf 3020234789) (lf 8560262142083443769540) (lf 141303419363561) (lf 3020234789)) (node (lf 59926672416805) (lf 6510288983) (lf 2072701) (lf 59926672416805))))))
set_option maxRecDepth 524288 in
private def p2470728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ba1f8c3f10b5e0fda339c69b0ce524f60cd82988d23006c07246698d2219a214ac29507c90b5e162834085a30b5c2db82d0915b1724456493b83061bd23cbc27b0f2d24e62e685cf0e0924de0be8916926b0b741a3493385e60d1a498c4f70aa61652497c27b0f2524b600d8384925705f446a49298a2e182240ac2b1055e02ac40a492783560aba492c4d109d21cea3b2c5c90ec9248e185830900b124860c2817f0dbd2106148828d02fe21023d4c7a909de135c37047a98f521b6248fc17f11a91f7613787dc863f0c7418f8058923b02bc0754637805e01da31ac6370b5618d2252c27d05be0b5224fc4a50b4a127a48dc51d0a361d6a48cc39f0ae9245e41f828a922b20fc3cf491389fa126a488c59b0519243e2f5860691eb11f447a490d84e20d22485c83f0519242604d843707e5241e28881fa920b06240f6820e920707b40bd49018b4216940d68555097923fe01981e290b316842d2885891fb17ac31148fb808623ea421c5a30b5220f442188fb82ae045247cc183091d23de01a81e28cb71a5c32d48f58bba154c25d48f38bba12142df48f18b561684477c5330c1d1fae15c87ea91db0fd41fb83c308a923ae2e188e987b60f541de842291cf10c430348e58a161652471c18309c20722470c19b056d237e28a861691bb09ec14e48db87420dc23f1c2b3056208dc3f143dd810e032a1eac3d50b4e0f7246cc5ab055d235e01a838291ab09ec14548d383061e0a468c09f0bb60a6a467c15b06092336134825900b1232e2a28592914b102445248c9849a0cb2332c66500a10a260c18288918f093445a48bb82ca22ea462c2470659230e0c287c891831df41ed48bf830622f6043828e917316d42d188b8917716d42d1841d117311ec1c883d2916f06bc15748b582820cb2459c247039122c6278849c915f02c415948ad8b9e1c42455c13b065122a605783f4914f02bc15848a5827a228e01080ca8ecb172c3b248a1815e0af4158489f89ea127244ec1350659035606a81da9137172c2e787650e2202bc4004899834e0aba44bc359094522560cd84ac9127012410c489185ca07c410b486388fa13d443147ab82a61eaa447c4ed073e0dc2446c0af0565222e23e85e306c213cc26047978bb21e5a444c4f503b9221e267819f0389221613e830105a9220e0b0826f057e0d22440c05105fe19a4348867e90ff145c302487d824a21ee038805890f30d641e94877877e0f6a43ac47d06a613cc25048738b8a064c1ae84a0815b02b41f948718a9e120c25d486f887e21b61e183ee90d702ac02c4869826a0ca2433c27b0535219613d879c90c7062c24e486185f2188a12fc25f00b1217e17c83288c0717ac301485d810a1e1242dc52108fe126a42cc1af0981215e04a83d890ab00ac1aa8382900717b4401426184ea098402c485387660162428c071045e0162427c0af06c20fd2426c36709f60d8a425c5eb0c0921262858561047608d416948478c2a184c2918533104121161b088010b7213020e0c1c1034101861b7806106d5210e2d485a3008620f230cc55704be165230ac6150b461862420c27b0da520fe2ce8606907b20d402c80ef062a0b5241ac1eb106920ee1a9849a9073151c2b648378b66185a3e2c0f30f8920d618982d290671784158478f86321e3a418c5f30bf2193a417c4450bbe18ca416c18903b520ae0f682d89053024c413c5c3077a0f5a182c3030609204621c862282470b5416c81231021095e12b8058904b0c5c15841e783ce0802411c5b907ad20862f8838e903f170c40ec2ed0c25206e187831100b120660f1816d03c9205e18082b0902b06ac02c481384ce06440f2481184660162407c18b03c1203623e849a9017172c2e686e106c21b6a404c5150b21201e1ca860e900b17b430748038aa618c2400c3610bc60fd23ffc5eb0a3a18123fec4b90c711fee2f687d68ff316ac16a47f78b8a0d4c25047f5834e09fc15947f3834e076a3f8c30d0bc218c23f7c5cf0fdb09ec14c4305860a01623f5c1ab0fc31f8418487e98b620ad23f3c1a704fe0ab23f2c22d0fc7048c02c47e186120ab23efc25d0356078a3eec25d00b11f6e0f281e302da06623ecc3bf07ad1f5e2e186128fab17142dc84810f8e0f623e9c5df07e51f461b084c08f9f137424947cd89ba1242308c5c10a7618423e5c41f011a03a233dc69b0cf51f2626584908f8f023400347c58782020a3e1c63d0e311f0636c873909fe1cf21e4c5b9079212823dfc2f9064d1ef61de83f48f770f042df47b988fa13d425e47b7824e01f405a47b582760cb23d9c3bd07e51ec620287348f5f0ef41f747ad811a0f041eb47ab82c601623d4c4d90e751e9e03781de8f4b010c10c47a3886211823d0c6ef05d21b023cfc17f05151e760c2828a8f3705d40dd479982aa059c02c4797833e0a623cac53109391e4e0c1828a8f230514194478f863601623c6c14106511e2e1e385be8f130604247478789fe09cc0f2806f0b2d1e1613d828c8f0709ec1474781830a123a3bfc0e30efb0214146477b8a2a181233ec3b504e6165212ac05104aa198c34c867c8ef305740a780588eef13e40d781e28803176c04f840107c91dd63ba83ff080e1cd23bac74308061cda3b9c3ff08161aaa3b8c35307a51dbe3b7875909a21d6a3b7c4dd09961d823b6c24d064d) (q (ReplayFast.packedGroup 6 0x28962f28a24955310c448b4aa78a2e212a552c55b061e18c250ec36114392a8e15e80ab01d52a8615e8776953f03b409080e8953b0af40d781e301da03a4090825e953719d43334a998b86183a54bc2b30b7a1f4a401c63b0bba200a54ac4f108fa2a4e2e0849a952314cc30b4a8b82b62a2a4bdc54f090625ea547c54f090612f2546c26711252a2e0a68058908f1704423485392622a1c4294955861a17841a2834312aa214247ac4f111e92a2622286410c5d20ee2e2883a950f154c2ee862f026218c2542c27b13f92a0e133858e9503298414647ed833e0be42ea87ec853309ec14c832694ff024c1ea4a7d88fa12040dd4a7b8b5e0f6214cc299037e0a2a53cc24f028e0cb253bc087052129d628b88f892ab0484092895494e7060c0e24a7182fa0a42537c17d14db02141484a6b801200540f04839873e134c41c4a69827a1e8a533c4c914cb17442a384a894c710dc3d74a61810a0f5a4aac9550561297e13f85e503660ada52ec39f08c502d61fa83ef025e01e405a4a5b87e20fd447685bd0262255a32fc6630cbe00f252cc3bd07a5295e24185be94ab02541ec800d01d1294e1aa885694a3021c45249d183062742527c39f09da15ca526c5190add292e12489c0949311f42604a478b7a0f5a522c5f313f5290e20f83d894830b6c16982df01fd28fe17b8a3d82720ca21d4c3a9073528e61188a3892c30a0c4b04a3b850a03cc16a4a3982ea07ea12fc27304bd15a62b4836a902f09f440b4a378306124251ac121016928ce04983d694630f4c517c3d7145b005c1af4a2b875611ea0bbc177036d28a62208474944f16743104a258576248c15782b1036a21aa511c1f902f5288613f8281000d287e2e283531436128250ec4450f5d286e2d285b907b1286613582e9068d1e2628e8788942f146c3024a1581620f144004a1384a21ed2508c5450c3d283e112821f038928362f28485036612f2505c24f1413050c1964a078eb61d3c320875e90670c344194a05878616fa501c1430ccd280624084a293ff04f406349fd810e0a324fdc5c10a5a183a4fac9f713e927e629f838e93ef14e41c749f5937e1d6a4f0c53513c127ce37c852d0de927c60a2832c93df092412886ea93db046406349eb83060a42470c2f311c127a60a289e784a20cb2410c5ef10412796128832693c718fc32587568f871f0c39149e18a761d6a195c2510655277e11f81c493bb18fc3248768922714ec2e08616906f20dc25146858d0a19da1a7c34f1225276e1a784f3093527662f785270c2d275e17985450c6124ee0bf893a93ab05fc4e049d382fe0a4217dc2fb05fa199a4e8c4cf091d273e285855e939b01e405b49cb85da04524e4c22f0abd271e2a2856e9023174c408496f8ba225ba4e2c39d0ae9270e17585350c29270601084ed039126fe299838e911f008444749bd8a2a123a4ddc05304ed26e62ee8559097526de3a784e50db926d62e387b3127126ce1718043041d0a762d185b507ad03860ef80e103b9074e0cd829d013603940e980e68f4b0b8c3d248238b4a208a313c47b0c4e11ca4d8c27d03da06240d3817b0b5a0acc15780ab06260164017826503b526b618082dd057626bc1a08259119a02ac4d649af84c60afc1a049ad84fa0ab415885ab0bca0b4c0f681b8935707b44af838e93531ad42058756934f17f421749a58e06103435149a38d6a10343a047b193461ec435449a38806103435549a1933e1ab42068736933f102c20386a8933b0fc41f985e306c9266e2e2847f0b7d2666142869a8ee317143b844a581ea17f42524997932a08541cb83da932b0e541ed49938eca06cc003483d8bfa20f416a499184fa0c5c4c7c5f905a5009e013807693130b7412c826913111fe62d887f8931b1714251498b8dbe145c37140a5850a0f0405280f701052626182805901de0b424c3c28305b126162d185b507b1226e07680e3082602ea35bc5a90b7a0f6a261c6b703061b1a25fc4bf0b5a130a41ec0fd000d1a6e14180068d3314941c7469783e20e3a347c2e310791a3620c889a8d0317c44c246798d0219e2028c68d00a11a1634686848cbb1a3432e46758d2e19d2336c6970cd91a1e34d868e8cd71a6c34346618d361982331c6990cc5014633580508cc7198c02846678cce0142421c2e31085205615e8814907b09f441e489b8b92226a422c5e31089129618084a4930b0efc2174855883e2152448c52b1121260e265848e906b09f441a481389fe204a3efc2b90fbd240627c890090eb171443a48778b8621da3cdc2310f35241e11a890693030c34321834892ff19144bec44508e925ee2f183610975235e1b088d68cd319a402849798a8a18e24bbc09f053925d62d685a1094525ce0d6823c92e3009c0ed496f8a8e18824b6c4e509d61d6a0e7c2b7039e0b1a3f2c0710fc925ae240817a92d316cc25e496781620ac23fec7fd056d105620a847092cb099402c49638a2a085a12dc26d04b601624b0c1ed05a5257e2fd82d292bb02941e3808292b707bc0bd4959886e188a4abc5e701660ac24aac5b70c65254e2db82ae92a302bc1f8494f8b7216d4289494d85c617ec0f882d292971a7c0c186ae9293060c3ad49478a62127a4a2c17902ee16fa4a1c2c5069519c63388050928317ac2cf46718cc61a64338493f8a62064424f43f78a8e) (ReplayFast.packedGroup 6 0x5cc10b85151292221a4d9c5c316cd259610682e3120a09943f2822d16d2261a264c20d05c62df41958987025213244b28904899308341718b7d0656261c1668b6d000620ac0f68b6f099205f4107823f1312252646782f312920c9c36a494985e6060c4d948cf92921b8a264c20d05c62df41958987059a2db40948003105607b45b782f3119e145410a823f13121324193871e89930b8c001882b03da08345b78515042a262417984c90dbe26ce4f2871a89930b8c001882b03da08345b7832b130e0b345b684c90921233e1718b7d110e23344d9488785e6233c18b88870dbe1b8c57086e0910f221c5ba8b710e3d2dd608a808513ca1e0c3864af38f061c2a443c8870dc9233e5b988cf15e61d6c4c1876095e72bcc4f2871c95e72bcc5bd49b385c60c04182834b058a024c47d48cf8ece1d74570876286570b8c001882b03da08345b787e51366083c34c817d119e04d41798b77062e0cac588c8d50da50cae19588d50e190cae5ba8b7906562c425bbc13505e62dda5bec5f30fad2dde5b98b7916ee1da45bdc9e50e452de6390832b0ecd2dde5b9872f15e62dd6195871c96e71b7c37286e315c61b825b8c71d16232c4438d48878e421d9c128888696df06343f68216910f1b94387875d110e1d8a5b6c28303da0b8c16982d902520834001882b04b61a6244bc18d0a7a225a5b5c6dd04a21d4a26fc56709ce137c36f498785c604423f6c5290fd908360f6800310560b8c141804900860e3c182878f090e261c2fd81290d1e0c84560823b041a144a4d9c1ed000620ac1718283031224144d98049071e121c4c38ac116d304a402c4b67800620ac17185f30a5714ac30b47ed8a7a0e3a267c7090eb21fb438d44c98992133c3ac84d50eb5133e26784e10ec1132636f86e309921b82276c1ed05c60a0c560820f13120c82273c4e709c213b439c44e78eb6139c39e4b658a2e124a5b1c355012e0f6246dc5990c09007e00f88da89b7136c0cf85db09592d86087811300ce0132415c2e301ea17f44cc882a93ef17cc4ec89f70c2d263e183898e86070c0c1684b5f8be6184a5aec39107a92d6e2db8ae496b30d7435b4b578b2a0e4c2c746998d3208525aac51510952d4e0c28290956f168c55b4b5181de043a349c04704310146028869283ef0c0c0fb82d2930f17ec4c34b4f8a4212725a6c5fd01ea0b524afc50d12bd2d2e0ad803f022919be291838e814719a433780a29693177425f84bb0b6612143f88aa5036d2d1e2978521071d2d1615d82b08ce3111420b8474829319c40a44903850612140c489028d3314dc34c4b4383e214942a78512968303d44d34b3f8b8a286c24d4b3d8be62a6259dc2bf005e038a58bc5a5162d213e2f3884e95af0ef456b4a23890e288a54ec4f915392ce62e98b0a963b175c1f247d185721f4258bc5b9162d2c4626a8a7493630af44d849ab850626aa427c419109d2bf62e28afc96070ae458e4a8d8a6e2a3241bc5c1106d03f62fe80fc92e309944b84af78a022bda56bc5c315ad2b963218ae4952b17845814a898bbe2a22454c5e7115122c623e88b094470a0c51149db88fa276a1a7c52f069d264e4c988ac915f179c45749f98bce2c424bdc4f712f527ce2968a9493b317044ec452b8a5627e24f1c52713ed1f0e4f187c293c327844f949c38c92270a4dcc4831371029604680a4966f05d40dc4b35953e02ea599c06b00752cc60f882d8965f01bc01b4b2d86a60f62595c39f09a60daa594c39f06d52ba6029802f017603aa520c5af0b4228ca266c4cd091d049e16d8127148120f6098842508a903f607e8285000a00041c6883d15d20b62593c5ad0b421272592c1af0bca2922591c301163f09f41574971831e25c257cc5e700f91f4627d85e5035e0d843e884c104de097458f47d1835e13ec3e885bb0b5a06bc27d8af89643025c4754a4989ea292258fc5bb12ad2c763ef81ab04ba2c7400581dc963b015401c87de92af248c4ab805896372b2401c81e0963309f40d58313055d2c5e1e983d7002e01e40034b15890a06a425e4b1386be0f6a588c3c501620fe21d0c3a1028e1192587c2e301e6044a586c4cd09592c2e21c83e0825b0acc09682ae8c3f17ac30f4b098a3206145704b07850202da582c6c305d21bc257ec35d15f92c0e0d5831d055d2c060ee800b03c52bfe0c781e4913309fc44c4afd90e6025c57dc5b907b52b6e28d884a80fb01f456d4af9855e078c019892295ef00b457ac19303c92bce2f5896e95e31c5c12686f095df1c7412686f695db1c6c12686f495d70d841c14ae9846607ea22fc39d08bd2b9e180834295cb0c3c2ab863095c7145c570c4c9091d2b7e01a81e495bb05142044adb824e02da56cc093083e0f5256bc40f07ad2b5622085f70c652b4e13f81b305652b4601d80ea959f039c00480ea959b000c0dc4acb84fe001a564c1dd00da07824b2c22d12c92b1e2f588e6915f0a044574ac583261fa60c58006855b1fa415648618b92218243dc11f10f51026010840901952b0e2fe838e958308cc11b817a940b17dc2ef8a04957f1ba455ec17f0da52aee28e8780957314740c287ce956f16d41ed42b5857e09bc12e892300b202ac15a4ab5814e1f2a559c0af0bce104c3de4ab18862021c4854aa58bba2a92557c1850a3a2ab61458aab8b3a18124dec9bd1531))) (q (ReplayFast.packedGroup 6 0x17342e588c115d61d1a460c48909e611f441d88b3065a094412389aa91671664279847d0ef620ea164c2c90dad0f762df827f0502001c1ae88c08593166c16483dd0b96095e12b828a87bb0b245c085ed0b961c743a889e914e61d82164c98b0b862e0416483dd0e9e1c6439b89b70306008453b86c511d618ec49088b30de523ae5b589c10ea50f765c0898b05920f7438948df85de237a1eec14507ba2ddc40143dd828a25b44f3875b119e1242164c0bd1342173c2e685c30bda171c23e82c90e321cdc383874300420ef42df827f0502001c1ae83dd16421b12164c47d0b9e17342e185ed0b8e0b2438b86ff077a211e13e85be859311f42e685c30bda171c5c283bd0b7e23ac31d88030592211a475c0bd0b9e27a439e870d15ba09fc1408085000e0d744754b898c2e244c28a89190ddd2e1e27784eb0e792e160a2836311ea279c3a44a738c7627ea4c5c5c713161b5436e85cd1016102c0a286db077a10441fa809b018d262e2e1898b077a10442e58b8515d6095c5394b85931610441de85c31002026c5758b89170a2e1c3a74b898b861c6c5c3c18314e52e162058145018f031c413c085104d262e2cd85cb0b9a1d1c38b8743028a262c5c1c7930e89262e24484f308fa20ec462898a970317243994b7f863e18cc318844f0aae01624aac9550fe12de62cd879296ef0bcc1944b6582fa2d925bac16d036d22ce0bf88b296e70bbc3084b7185e620ba5b7c1830da2130c490875c96d3166c54049218bda0bbc30946d1924224ec3684b67880210f25b2c51509391e560c8847d0f292d0e2cc88e695d70ef450447bb94421eea1a8c47d0a6220ea016c02d06a22baa479c5f9050623ca588c09715f30d6c1ea4889958a2222004c18f03be003400483d495e713d45704ae387a6005c1eb4a2d8fba0cdc05982ac900f0f4c1eb880714592b8623e8ac510e62c6a03ac06f00ea078a34dc8df091901ee03d869a884f109c2df4a738b3629cc1eb4a9b890617ec5a14a73810a0a3a504c4110ee10a262cd828893d7026c40b49e189c2123a1eec13b07b927461eb89b3802e28824d5c9e10df614c43b349978caa18524c8c59910fd263e1a983d493171d1429d86f0930f026c4b2c27d0565258e0a288c892930b9430b490984a62822450c5e704fa2282482c14704a60cb2481c2e10c25234e047810e914f0bcc4b04887855e2be41564831857605641a0482b9536068a3c1c175036d1c4605382b28d33179c453469385f21e32313c5c30c2d189617987908b5b063c34945098a3a260a276c4130f5d139e0bf81c4899f0aec2f380af102d132630d832087a306144c1437d89ca23e216bc2e716f90a7e09682979632016212bc1830eb1085e14f859b052d08562f281b314be0344157403780da00da106c9090c4505ce1718003105607b41068b6f136605cc166825706fa08543ae84e507a108561718003105607b4106837d0d321cbc17181ed041a0df410a8515109605cc166820d04ae0a0c17181ed042e121416b817b02fa0bcc26489e50e2513264c78301060a1c440ad8783010a04521bec28303da05cc16b8217041a0b8c3f28115090a29bc0bd42d7842e0bcc0b982cd041a095c1718003105607b45b7819b02da06cc107823f13120b5c38d87090657173c14c42d789ca29ca10bc173059a083412b89b305c6000c41581ed16de25844d585a30b6a17a416b816d0366085c28a8995010a18143ae88d30e1d0b5e14182e3000620ac0f6820d16de05cc242817b02fa26ac4b085b50b460b3416b8a6d132d0b5e17182d101de096c16b8a6d02290b5e2d585b50b46214408284bd053a0f6c1be8508841b000c41582e3009208344d542cd8352240a12bc2e3000620ac0f68b6f13660a0c37282cd04ae03bc16887e5130d0b364d986e505c607b410a820f0a2a05f4166884b0dcd0b364c88b1084af0b8c11f898904b61b544c5884b0dce17e416982f3064d05ce4d981ed000620ac171817312c226ac16885b30b4617e4024889701de0b3412b86df0dce0cac16b86e486570b8c001882b02e626ac02481ed05a203bc12b82cd12c2168c2d988971366083c34c817d16e50b5e12d8aa70dc5095e482826504ad0b3614182e302e625842d185b3000620ac4d58897136601240f682d101de0cac0428093037a041416682d7058e17e42f485ab09921d7c26782af02da258c30244c985c605cc4b085a30b66000c41589ab112e26cc0f682d101de0cac04289ea87a30854107851502fa123a16bc9610b5607b4141875d07a21d8a166c1ed05c60b4407788cd059a0b5a1e8c183037a0b1c3c1870f055e27440b68962865701242da85a305c604544ca83db132e04d410b834d047e262412d817d09ce0cac3ae87c90ec50cae19587c916ca1d82195c32d0e350b360f682e305a203bc001882b135601244b085ab0b6a168c14188cd068e0854107869910620e540b683d3056e103c03e4173936607b4001882b05c608345b784c90656261c166812902e618945b685ad0ca20c04276811502fa0f420b9c20d13660cac4b282e3000620ac0f68b6f02e6085410786990a2a05f44438301022a0f460428af30f061c3c3868ae30e1105ce4b284c905c6000c41581ed041a2dbc4d98283047e1f941168989130e0b340948b6d00b201d432b86510c4e04541e583d10b7e) (q (ReplayFast.packedGroup 6 0x1724502875b0d96061424688df0df1281610e8145081617341298a05023a19a4345843c940b297423187390ad612324e0c9c10eb6138c39e49e9801606bc1de85c713a310441b084fb1002222e2608485162d102600581af170202f42e384f508fa222c2e28873097a28842ac8911140a10224e0c4e909ba1ce234dc5cd0b962e04005859b0b8e24e43a187470e961d240d781450bda170c4e083630e6a29242748745051a0cb40438af10d361b0a4e0c5c3028a17342e58747001613ec4888085010e1b0c4e0874509ba2324378869b85de1a6a4e0c47d06a620ec43b89e2936f262c250416b821e044c090806702d5240e1e285be8dc32ddc15b40c78b9217343a683bd0b8e1d9423e85c5115a002c0d784f510e628842df84bd0a1e02c456284a1008b17f44c5400b8b920114373800b0b9e1b4c2e586e1018e240c36f89910dc617e44124903808a172437385cb0dc2173436d85cf0da611f41d3c5c70b8a26da063c0450b921b9c00586e50bda18fc2e18902808b002c06380450c8a0e9c186830f127211143cc840f08e90e9e00580c7074e01124b6c5f9105d0e9e32285c715aa22e4222882f0c6a17d41d3838e9173173439343a78b6a1114322840f11720e9c2ad879891d717d45724045808a1724467c75f0fe3139451b4045919e17e402243cb881e262c52c40458016031c4678045061a0f2c49c40458b9a172c32285c7105e18cc31887470fe211242ad83590b8a23ac2358911010a021c1ed80450d8523ae3cc83ac874f0fbc23883a706c90f2e3228307105d01161e58059008a0b7c08a43ad88f60eb402c48cf818e233c2e485cd0e9a103c2d185b516d123a60428910919f031c460c5c90b9a1d343b2847d115a171c2e288be9173103c45c47f18c8a17342e585c712721d1c18687f115aa15641c748bf877a103c2df89d114b1031e46085f9018d2296261828a911f13bc272873884af17342cd8b8282ef21fc3a740c782ee172c2cd825702ee23042e780c70e02002c2cd8825119e0a2a39dc5cd127220943a440c7818e05dc147c4eb14ea1caa0bbc0c71182173c2e685cb0016171c2e281771382173c2e58ab10d921aec23e88250d9622cc45241778b8a23042e785cd0b96171c4e085c5018e23042e785cd0b96002c05e85c7111e05dc38587470ec20c3432187f10c6615442258aeb0e760a3c204c085131623a2147c59b051e10240bf813514321bda0bbc5c50b9e17342e5800b017a171c23e88b3018a0ef40bb85bf0e1a0a0413f800706ba025c474488f881617142e685cb117e1d1c1de888f13d21cea45fc0c7081623042e7847d116622944478702914b102c2e285cd0b8e223c4db8734818f230447580c714e5209632185530fe104f62cd828a818f002c2cd85c3103a031c36288bf0e9d031e00585c3103a031c09e80870512229439c413d96f21b1a063c00b0b8620742e580c70eb22b7436440c78016170c40e8b49077a1044412880112da026c00585c3103a2d24205863f018e04f45b784910d8d2d262e686c30e8a2b76043828891d72304005859b11d62b744fe86cc95bb2b740054b2f8b8a14e44024add8c7e171456e4ae58ab21fc256ec59b100a14ec146879f010e1ae24d4c35313e62bac3a448eb8b8a173c2e685cb0b8e207438787630e9611f41de88eb0b7d207631f881c9183172405e859b0eae26a456e85a30be62b942e4876b15621b3c2e6874d0eca02f42cc859b11821d044478769051618140be851511612b762e485cd0e9a0ef43b288ad0b36171c56e8ae58f261d7a56ec5c508fa211a50ecae3000d20ae24085be82ef2b94321847d0aa613c42df84bd0fe205da24fc3590a7a127a412c64306c2154c27b8b4885930d5400341c78aa62a22005c2c91702173400586db088a173c36985cb0dc2103c0e386e30c82154c31a831f076a11c20e3c00b05922e042e686db081e02f401b86e5077a166443f89310dbd002e2e685cb05922e042e381c707f61034005871d0e2e287438a41c785922e0400581c6882b09f441241c78b9a1c5c22285cb0e3a171c20787af06c2248438a40378c7a071a005c2c9170202f401b800b082a20ac22285c7077a103c3d783650aa6282e54485a316d124c62e28b68905717342e5859b018a2e0a20ac5cd0b361d241de840f16d20a2c2e288ce801717342e585c7105619041d8800b088a1052005c5c70b96173441586410b36002c5c1482b8e921d8420d8a1c838f170c2f68445077a103c56b87d315c6184c23a807902160262062c3630e8e23d43a4400b8e92106c00540378b9e172c2cd825109d62794196828d1416045c06281c7044620aa005c353076213f41c3837f00162bac1b3400b90ea24c400580368b1b154c27b858c85931b5c1648adc96431e4c3a74add8b360a2c0c1872a94e7166c3c9875c93d310445b446c186aa0f52164c5cf0b9a172c1648b810b8e171436089c18ea21c1c4e087428d8317142e785cd0b962e042e386c10e3a1c5c37f89c188fa26de1de85f9108d23061de85c506a613cc208836107060dfc5b18b2e8d83102c2e5814511821b04490873a8d83051446085cd08fa2e141de840b0b8a173c2e389210e7e2ac436085bf140a17d4488808513570f6c4c5c359071d2486277802106dd1b062e287030d8223ae13f8281000e0d7404b83da9183) (ReplayFast.packedGroup 6 0x173c2e3800b001202cc0068645017a0c7422280370b360ddc379431d8c8a171c1e5893881671734004800d0016172405e85990b8e22b43b2874d035e1f4430c86c70ebe103c1de831d0ed621fc3b484f9151e2c0c3cc80b3145610fc1c740b38fa213e45818799057206bc4ce80b30fba1ddc580803900de11e2363c2b9035e22bc3e88af28c3322b415c8765035e17343a688af0646116c2cc864d0f8628b43b4876b111221fc3af44b9952a255c2af879904de26021e5c1af061a0ae401b82ad055e11245834377881e057c4bf4037835e0c3415c89530c650026004800d0eca05dc22285c7081e1ebc1b280370c820ec42384037801200343b281770b9602f401b876306ee1d644c8876086ef0024006876502ee11142e3840f077a1ebc50483648013002445680bd0586003400585990b8e173c49c8445006e103c4da870f0f5e0d841bb83cb0e1221fc38680c78aa6031a1e5c4f508fa2b8400282a086ef173c49c84450b8e103c3d789b5077a16640d484b9096a12dc150870910fe282c38642a1877a1714439800700fe01e414e85be818f13e430c40098b9a031c3bc800d001616641e585a70b8a002438b87210e36111420787d306ee21fc2a9871e80130f2c2e285a70b4616940638779001606bc006859b0b8e1bdc222840f005a1f4c3d780b101661e742a989c10df600244c882a08013154c006800b0b360a3404386c711b6002448d86f48df70034005859b0eba0a3404386cd051600240c286fa8f3b171c00580c7035e1de41e585a50b8a1bdc00684450b46166c25e8a890c72131c179879d104e1d6c150cabb051a1be404382a10d95209e3bc80c70796168c00581af0b4a171437b800d1512171c222863905e61e742cc887f0796168c00680c7001606bc3bc85a50b8a1bdc22285c70c720bcc2cd828d010e1b1c19382a115d91e762e3800b001a166c3b3828d010e1b343b682a10df51bde2e6800b0b32171c3a587450c52154c43f87488c53131442684bc8797031c3bc83ca86ef173438b81af0b32171c3dc86290e3613e41bb43cb801606bc00683cb001a166c14683bd081e2982314c40f097a283458b43cb8b9a16643a586f70e8a0f2c1b1887f0e9213e42a984be8797173437b87450796154c4c88748879713ec2e686f70e8a171c25e85b313221d2432083ca8c3325a454443cb87622a1c33e861900b1031e3bc85c90ed617242e6874d001606bc00680bd0b8e103c1de879d0e82268c31484f508fa23042e280c7097a143c4ce843f079518a60d785990b361d7c271887f15761da437e84f90c511e7620784fb06c2222c4224779863a0c5c2e6800d0c7a17b42e38803105e18c456a87490a8a15641c78b2f0e8a137454c85150a7e2bc42b744b38ab2120c262431d8b9217343a6800d11d22b5a150c445081e1ebc1de802d035e267405880b3001218e418e831f05421de4132897108e6001c037882c8013156c25980590ef20994239800900de001c0c481de8eab18fc2f68954801b00341f5c5cb0e5905de2e585cd0e8d00362e783eb02ee2e0400687008ea713d423e874f8b8a1cde2cc859b05162d94302400d8016166c2e381af061a0ae415682af01661f74146828b010a05f40ed86b7001a2882379c9fd0d751b860d78b01144110264cc85be87d705dc5c0800b017a16642e385cd127206bc18682b9055e0ab42d485b70b7a0a04312873b016e1d1409786330c7e21fc3a5417782ee1c4a1bbc87f0e3d05de2e5872d0b9e1c045c081770aa6002c27c8377081202f42cd85c7035e00b425e84bf134216942dd847d07d61cdc3a784e315761bcc314c267051605f40ef801b06dd0fae1de85c7028a2da41f586e082ef173c38084090bfe195c1bb8b81001602f42cc85c7005a268431485a30b8a18143aa81770ea51d560a289f106520bcc319843708c615ac39746298b8e002c5c08377035e0ef420485990eaa1d4c43f86290e9d1d562e3800b005a17240a2875513820cb41948a050e5d1d5600581af077a171c314c4f508fa292431284bd0b6e17d42fb86291222262c15b808507d62612016c1af077a104450a836109f60fbc26089b908961214003802d071d0dde20485cd1702002c2cc85c7127206bc37b874510fe1d2448884f90aa6021425f84bd06c616942dc83d706ee0f6a37bc5c711660d8c524440988121c4a312c4f508fa21cc4f444098b962e042cd84090c4a1d8c2e1863b148a20143ac85350f3a1bda312cb810b9e1d54383870f0c4a200a3aac00b17021a6c1de84f90aa6171c0d78a8f097a12fc2d285b3104e1d540a28911010a0ca41eb82f307d218e2413c63b16fe18bc139844b0ea32d5c1c7469b89f2154c2e689390e9606bc2f6863b100612fc543831d06c6097c42944098b962e042e4869b08121d8c3a887610bda0514413892512220cb40438aef14321b22413c59b08221b16413828c88130ef42e78b810016166c2e384090e0e1d543a981af0bda170c4e8873709d20a3404386c5051629743a78185091a237c3794a5d89ea11f457e89e9944216fa4e8c3bd13a110262e78b810b9202f42cd85c7028a1024387870d0bda27a438184e9051a0cb446480870dd21aec50cc2ef1226281419449e98b860ef42088361016a0f5a204c1450b3610244f4828d065a021c194828b0e62170c5c085ed1382)))) (q (q (ReplayFast.packedGroup 6 0x5dc510402d801a0c5c016813d015e002c006828910061b8c36e82570dbe13741b886d9080e2ca21b8c0af0512002c4058ab284af00342e383dc827b00b42ff800b001a173436d869b0e920c5c078c5cd00161b6c0d782bd001a171c14482af1132029c05585bb000e16340bb89710e8a1bc4036c4dd0a321e02016c00d062e0024006800b0d3e200c35886ad0b9a1aac2f685c7077a170c016862513421aa44e08b28801703c4005800d00da173c00489390d46105c0b2897e81e3002c006830d0012173403686450b8e2b5407888eb071e0594322830d083a22ec552863308920eb2078c645061a25b4355406d8b9e166c09e806d0ec224e4209837080db04f4005800d0b8e0c3415d806d015e2d1425a84b280db00342fc85cd00da1d2c2cc859b0016003439d887f0e8a11f43a1830d027a171c4598363051a021450b86f10516181c0be843104ae1b0c582837502b220c408780f1119912ce0578413159e28821eec4130c5504f609e83a78bf2003209ec009001a002c2e786a300da1acc2cc88250d6221fc35780c588fa00242e786a30b9a1aac2cd85c7077a17141ee406d8b9e166c062813d00da1d8400685ed001618fc0de85cf0b360a2c55f82eb0c2101b6006800b0c7e17b4552859b0b8e0c3405782bb0dee01b43bf413d801600242cd813d05d61e7c350413d801a002c31f87fa818b0034005863f0bda1734004859b12721aac15d895505d61e7c378400b9172002c09e88b90016173c00480c5038711f40e188b8827b104c0de80090d19031620986a2801700342e785cd0b8e0e9c00580c50e2e12cc37f40c580160e9c2e7859b018a04f43388760827b0e9c0628371027919c62e3800d027a12ce22280af06fb1f4c1f885bd0b6a0c5c3fe413d8b9a1d2c2e6859b1706173449c800d0b8e11f44598363027a05f40bf86f106fa17d42fb837486fb171423e825706ea0efc32889e886eb262c1c7853d1319095e2e2847d096614a40d9898d06ba1eec00340c580160e9c00685c70bda18f406284450c5e156c31e87ab0ce10316005800d0c7a17b42e68a990a2a03141be8744818b002c00685ed0c7a2a642e68b2f06ea14ec293838f0e922bc444e8a28801703141d385cf0b36095c3b0859b164206f400685990b36002c45288e714e5002e2cd80930516002c49d42578eae095a3b0c7930e111d5e2cd86c48e9f0d845594257818a095a39bc15701c903161d3800d0b9e17342e380c50e2e18ac37f40c586e20312391c39d06d51b3e12888b48c570ef432885c508fa02bc1f98a210b7e18ac3ac8a5f0f8d19462e28650818b00342e685cb0d9e03144d488b30e951b3e2e385cd001a1d0c2e283a70ace0944367874b0cae22cc39a8b6913ca16d44eb8a4e8d9f13ac12885cd0e86171400685ed0d9e22d409e86c302fe1bc41778b888d9f17341a98a7f116a1b0a1d3c1bd00120e9c346c94b02790e9e00485cd0d560dc61de893083870e9c006c5cd0b9200242e388ad0d6a1d34057800d026a12d439183710dce0af40d78289038622bc15987e50ed209fc00380291192076c0c786fc86e3172400486b50b9a1d342098370896b0aec37b81b50fc10dc62e488cf0b92002435a800d0b9217343a683bd0b8a0f5c57180df06e100362e480090d6a17343a688ad015e171c00682bb102d0dc62e485cd0e9a22b405785c7011a28844c982b2801b17242e6874d00121ad445685c7001a1da40e183710dcd070e05782bd035e13e40e1868c86e317241b88b790ebd0dc62e4800d0ed2002435a85cd0e9a22b405785c709e212d41b886e6896b0af40d781c309690dc62e484f108fa17343a688ad0b36171c39b852d0b821b3c458818d06e11cde2e4874f0ed51b3e23e852d13e617042f988b10032001c5108902801b17242e6874d00121ad4209800c8d1b22bc56582b2801b003417985c900121ad42e6874d115a02bc2e3868d0dce0af40d78acf09691a362e48b7a896b2884159400d8b92002435a85cd0e9a22b405782890dce104c00643718f3e1bf2144c2bd035e0ab2006c5c90e460944006875f0b92002435a85cd0e9a22b40578289010a039400d88e2801b22b42e480090d6a17343a685c7001a1d5c09e817d02fe1bf423e80af077a2acc2e283f3087e0dc425a82b7144219461ae885686e3171424f849d0a520e3a006c47d001a13ac2e4872300121ad42e6874d115a02bc2cd86510ed61a343a08407073e0a3404280e500360dc2346c47d0b9217343a680090d6a1a3427985a70e6d194612885c90b3617cc45a879f0d9e2dcc37e400d8b92159c2e6874d115a171c32a800d0ca11d662e283d680db0d24319806d089e0162385c5f7089618e237dc35d032a263237bc16102a20162018c03101d91bce27c8a8284cb024c1328b5d0771099613287a4848b0bd412283268d8f097c3bb458d835e0c7c02c85bb0ab618a21bac8f50a5a27cc1b183750b19002e2fc82e3001515c64bc85708c3306cc260431f863e205225cc1a7101d0f2e018831c86ef00c402c431d82ae03b20e1c029057a06bc15682b30dc229ac3f280e282ef13d443940b380522b3c07487e5002a076a01bc32711c2070a006c5c1117e29642f785f11315002e47d868e8013171c005800d0012172c2e780b30c8a00dc0bb870b088a0c3415c86330c6a16dc2fa84b8806f) (q (ReplayFast.packedGroup 6 0xaf42cc85e702320d9415e85e7015e16644b2819b02f2184438d4091825a02442cc802d042a0a2617783ff05110bbe0d785e5057a0fb43614289887200b415e8456825b16640168091042a0a2415e85e5042a06bc2d285a90b4618a409682af0476016401782e70d8e21244cb4289835e179415e80931466208c2de8629025a0abc11d8059005e0c7210ac1af0bca0af405788af05121fd405980068123170c10a408b857a00ac0458090842b08542f3869b042a179c39342c9806a0d4c2808382842b16640168357042a0eb41778367006a0af425b87470d9210e41ff814104fa0ca423182f3073a22641588381014e0b2225bc2bd09960f9c1ff86c302820ca413e82f3112a0aba177c02d057a02bc10a803505dd0eb60168215006a0af42cc809307962a7c14b4357805a166410a83ad06ce1cac01a82bd0a0212e41c2838306ae001c51080a701d601cc3f143ad806a0af405782ef8fea02bc1de87cb02ed05e615e8035015e03ac17787e515ee1f2c0bc42ef857a00d405780eb05620ab42de8a2103560fcc43e8af6842b00b415e859906ca04643ba83e681230af4057802b0fea024208cc0af14b500b6394802d0e2503c62e1809305de0eb414e80f0806f04641f1402d806e00b425b827d06e2024c04a808d0d9a1cb4003890f042a0bcc2d98618896f1a4401b802d0b32024c34d84b70d851a4601b802d0b320f7c2f38093012a02341de8a21000e039424284b70d9100de36b802d006e16641b88237096f050419482f30e5a1c9c2f2827d015e0adc3de83bd096e039201bc037046f0f7c34d40378d7e00b4393827d0b32179c057872d006e1ef41de836107ae171442186f50da2223c248402d805a1ca2015c5e7015e296c1f880e900560d92016c713046e024c01685990d22130c049827d0bce02bc1de82b107e60bcc21b86188d2308dc0428093012a023401681790d221a6e1ff83e68d2317cc36d86c3000e05044e986f105ca229c194417984fa179c05783bd12ca001c0bc80e48cfb0d4c27e837e8ce32b1c36144c387ce0ffc1b886c2846f00b413e859907e208dc016859904fa0fc41f3402b805628821f8c5e7015e03a4073806b0fc50eb62e182ef053a185a1bec7ff0e3500b6389802d0dad06fe218890a81cb17cc2e185be81a31714596402d805a0344049837d094e024c04285f301ca0a34148859d02fe1bb417281bf0d8602540468811114e001a072c0850bce0a440bf80e502820ca4179862b0dd906fe14884d9116a06fc25640e58be6130c1d686b8805b00b405783f0805b00b4072837c8c3323f419481410d9903962cc84d90ce203941f8c3e7046f0ffc39340e58be6129c2f386ed05ca20d431582f3062a23b41b2837710d20392016c59909b219c411b83ff07e21dd4378802d02e6001c1aa8ad887e309f425385e707e2186444a82b6846f09f42cc82370cf91a362d085af07ad08de17182368cfb19f41f34671848e05fc4628671039119f62f386ed006f091c0bf88c5006e19c609a86908c5717cc172817584fa05d230cc315062601641bb87368c23132c25646078b8212821f8c0af0bce0d9445488ed07e216f402b8053029620f407282b7159a00ea2e3c02f02ae038a2d9c45d0651166e13e82d3055e08c459b45998e521ccc209851987f60f9e5858726829310e41f3405d80ba05220bac1750a310f7620983dc81e303c4309458d84960cb20bac2b702ea0b4a28cc2b705a608c40dc44b38e2e10e422bc1af0bca261c1f143ed82820fae19482f3163d0f761fd83a6875b0b9448942fd85fa28f21d3cb390e4d0df635f8371958e1cc20e1c1c30c250a861118880846f024c016817311f6210c34785b50bf617f41ed800706b60e3a0e3c5f30826170c5be84570c2e19542918533071e03d434041c38c2e03c629a8654818f179456940c58336277a048c091000d02b61df8b40805b09f405387c4801b17bc52b400b890a1862004c3eb0b9e00242e3800d001600b407889390d461b4c05680c50e1902b620b84450aa613e432081c7018e19f431a85b5046e02b402c40c581e2173c0e187090b8e003449c80090d46002c3698371005a105c1de80c50bda18f412bc5c3100d070e2e780f1001a0024351800b0da600b423e84f51272171c20b8445077a17144da88f3054103c6016800d0b8e095c0d780f1088a070c05782bd082e2a5a0e1c5c7001a00b412b80f1035e031c00486b10012070c357837d13221aca1bec02d01e200342f6863d062e20ba12bc02d001600342e680090b8e1a7c36d80af088a105c1be40c593221c3a016c5cf018a00b412b870884cb03cc041402d8b9e031401687070b8e003449c80090d46002c36983710e061c3c2cc859b09c621fc55d870d0dd2104c2a984f904ce0a2c5a1860502fa1aec28a82650b21095e2e780c5005a002c36987530e1d03161d680f1018a02bc12b8288818b0eb40d780f1005a003400485990b8e1acc06286af10fe1ac42a984f9097e12f42d985bb062e18e41f682b6818b0e9c06243ad80161b5a1bac65b00470dbc030802281e3003418b80090b9a1aac00586db057a00342e380f105121d24055858d005e1b1a016c02d0012173c35189390b36104c362437188320d8401a84fb11ae26e41c28391071e112c4364257862e00320bbc0af08262954003413d8b76) (ReplayFast.packedGroup 6 0xbfe0a2840b08c20474334868b087a1734334867f0eae0bfa2c6c145081610c448789f1043a29a4232811d00c619a4440868b16cd15c659a80e8889f1c6c37581810da90ebe12386e28747048405b417182da05c4157432582c61bdc00940c38b9a135c25640338e0200cc2e7880680671bb4019861b064602f419286570ace030c1fd840b1342140c43288d50f0a0ebc50340c38cc6202417b82f50186159c1de85df07be186c394866900a217e43458ab110ca10f435f872b0746171427f8afd08fa1022028c0510a950c963208324875f05f40428a1e864b103c22285df100604d4397851b0c0a17a4239839d0eda0bcc192857080671c043e680330e52050e20087268187050c2c640338f9a00cc37687c30e5100ce2ef80bd0d060fec4d080330652030c35d40338a06177c17985f90c6218cc2a885570896113c02c838f00660ebc1a683868d071bb440485f90d0520263c887288d07159c17986310c6615142a984370746198e0a2872887470bdc2e78241065a1cb4125872908c6198c254868309ae0e8a3e6c7cd0e0224e4403c727013e10141f24803865a1fee126872e84830bd412083268f9b1fec09a87cc8ff71fec19447fd8a5e165a3fdc5f916e105ae171828502d51f861df838e8c0f14a430347d395fa001a3e8c28112cd1f36207897c8ec3262c3b047cb831607723e2c72516561cb23e1c9630e5d133628e818509991ef63f684a280cf044c033810e8eb7278c4fa85230eb51eee16382b08f571e1438747a58a2208d42af479d89c206040e24799822e27b23cac5e111310bee2888a38826f0bec09b858c8f2706940bd478b8a0616523c1c3d30eff0d341c747798782001a371c24d0dc51dd635f876985c61bb21f5c3eb08ba03923b2c5fb13351d8e331868307491d86297849a8eb317f42df44d389a6135436c4757813e0f923a9c097022917561eb8ae3011e001a10bc5af146104b604f85d5025a085a3a3c47f169d16ce1a985010fee16cc50f47438be6252239dc50304be206239bc1b10559093e1ae8736827f093c09f4737812a0f5238ec47d09e222c424d800b0e330064003470b8b6a17ec2fe898b07a51c1e5a6838e8d2b023c04b80068cf319e434a46f58e9602bc35946e98bca06bc15b46b98f9a1caa2eac5d5144e234210ac0b104290e061bb83808bb30b9c17286b8863b176418e46258b8a189214fc27d053d0c7e2f0831e8d8717b436146bd8b8a1af2106c00904190fde2e883f68dbb174c1d346258bca18920bbc3bd02ed1b462e089f68d9b002446e402b88fa00aa364c41f14a51b1e2eb8b0c86bf0b8c1af43c98b8a0f22362c4f10f291b0e2e1881c86a313c41a846c182c22cea35ec481112d1aee00488668c53179c31444df8bbe1c2a20ac5e10829002e2f2800a872f0da426f4299872e0a62118c2310f0518462e0861084a7094c09fc13f06591ab62f282ae8d57179c4464137826e280a34bc5fd14750d7e1af85fb071d1a4e01780ec8d23179445b416b81e605ac5878083009216d41e3835e8cdf14c42cb4629878a02c41f9461f8a8a2022255c223095518662a285908c2314e430b426d8d1e09b43d2460788fe12722e3c5b50bfa17ec4d545b3812a1f521eec27b1501004e0098732874f17ac144c27b0b3d070e0c481a903bd004e0098728829714cc337411985ca070a078c5c30fb1004e0098712805713d4303401381e200ac0098701074e0ffc144874a802700ac07883dd0296004c045c27b07d9004e38785eb077a2b1c35d8093053a0f543ac884b02321c2428a887f155e1c343748b6d04ce022c1718007002608620e3ca2f14b103c62d985c707ba071c1ff87750d261afc53f80f106a61bc443287448b670f7441485b3038d171e1ee81c7074e20a42d9c2f90f1a1afa2ccc0950d81130e271878089730b9c35e44b7899612a20a4c2e702910a5e0c88b268297052c14b44b3811a0bba106c20d10cd117614280068297052c389445782e60b8c2de85b5077e0f0400382d316221a5a1f6c9410e610f2e16983cb05b10fae2428265850603920a5c14b04ca08dc36d41c780561c020a5c02b0296071c36986e5051317ac17c890f0b6621820a5c02b029620a414443cb825203fa1d6c2850f150d7e14280f316620e3a18ec19f09b212ba0a5c7290e26052c01582898d7e0504132885f0da5099601581c682970a5c38984130056052c0e386d30db61b9421c8264838f0a24380414b81260b9c0e3814b16a10a66009835e852f1c6401587070dba0a2617c829882330a14054811884cb17ac4304215850a04620a4c0f5021d04b62a2819b097d04661e2826481230614248408b8312063c003402b8e6600ac394402d85ca184a015c02d057a1664048802b07da1c840458ac70d79022e0168599075a179c045402b812200b42cc802b042a0a242f282bd0126046404d80ab025a1dd41e58296825b05240d785e50e96243c1f5845d1046187c2a286288057024401584c30b32290401682bd0b320464055812d005e0a5a096c1190156024c15e80ed02ae0a5a08cc093057a03a407385c7005228843f1402b805a0af42cc85e7015e00ac08c87f506ca00d418e4091805a0af42cc8091025a0fb610a871707fe12ca096c02d025a0eb611b871686af1fd4074831d8f960bbe04a800682f3170c519412d8e3a))) (q (ReplayFast.packedGroup 6 0x28a006c16b0e621ccc3948013081600242e181370232258c3c882f305f20f9c3978701077a179c2f982e7152209f400687068233170c08c41378b861ca4009810102d604dc08cc1190dd904de20581450012231417e8791065a087417c824b026e199433a866b034210d4258861d08c1004e00480130d4d05ae00480130d4e1ca4004801308161c4c0a2832d047e1e4417986b50bfe1ccc1f383ed05f2212c1de82790e0214542f3816b12c6231455781ff0e5e1b5c39582910b8a13fc0428afd042a171c415800682d71ca420581010dda1dd40b9816b129a2d34003838f008e16b44b3835b11261b5c208839d032a223c1b587248d6b002400987290d7e2ac456386b492cf05cc0b58b11000d238e16e88e292cb0d4c20f87d492ab0014001809892a7060c53b494b83061f2247cc5a114f5048e28b84e111f1035637b81ab01aa1faa05ac5e306c202d2033c0670246043a4a4c50315bd1c4614087108d270584349493b84562dd249cc161116524c628e83d08b672aac3cf454b844e152a164c3530b8a16cc164818b03260d9c00383bd011a0f62492c481000d23de15f88f6879317141a98a1f07920f6a171c47d0b7d080e4c488cd040603bc17148038156200a479c8f302a30544130491d88260fc248dc5530c5d21ee2088800906b0ae42f982e1106a0c04442834504ba21ea3c1c5c30f0521f62e1887c9223248c40a490f8b5e16f437b8161061220523e6c41f0f990ad615f81a711320ad4184892310321bdc032806f0c6d23be32488ee921712142f2827f0b7d21de042887686af0d5c1b28ab2920717cc31349018a6a1d0a47dc2e70c4d00b62e1802c91eb0c1416a48f3807a0d0c18486f68cc3248c1a4431f861a0c7a32cc2bb130100f615d8345069609d44914025804a00f4330865889cf09242734337857e0cdc3ee88ed81560ab2475c5e5164523a615e869080bb0cb40bf805c90130af40d7880891c7215c403815111991e4e14181f30f2509be1378636879700140f68173079523861de85e30b7d1b8e35b8b4b0dc512fe55886b0873706a425f435b86b60e6a46fc41107dd237604389fe91b7135c53248d789f217940d784c08f4b155c1878634894f129c4e4472d894e1e92356c6ad0e59112e225872c9013202439648d3894e273a3e2c4a70f890fae1f5872c91a32a84396487190e21cb2096c12d0e591ba6374872c8e3b1c7439648cf962a1cb2348c6910e592306592872c805700ac39641c383861cb2315c4a70c55166e253859a82eb129c0ba474f8e9e1cb2063c0c70e590036006872c8f731ee4396413d827a1cb2370c6e10e591bce379872c8d8b1b1439644b5896a1cb2406c80d0e591896312872c8017002c396435186a21cb245fca9b0e590b36166872c909f213c39648bd94921cb245dca5f0e5922e654e872c916f25ec39648b191621cb2459ca250e5922b64ed872c9153283439648a792021cb2452c9730e591ea625387a890b32164396486390c61cb243ac8750e592006400872c836b06d439641ad835a1cb20d4c1a90e5906ce0d9872c86c30d8439645558aaa1cb22adc55b0e5915662ac872c8a9f153c3964485890a1cb20d7c1af0e5917762ee872c8bc7178c39644f989f21cb227ac4f50e5913ee27d872c8bcb179439644f389e61cb227bc4f70e591e6e253879a8373129c0dc455f894e157a0ddc4a703751316262872c897f12fc39644bd897a1cb2260c4c10e5912ee25d872c8abb129c2ae476f894e1dba2a9c5530e59158e25385628907120c396447d88fa1cb21b3c4a706cd159625385648a0b129c2824365894e0d923bbc7770e5913c6278872c8a0f129c283489f84e213fc2cb489d868e0d1413182c4912f16a4523488d8b420f5a2a6c6790a99222e04a8af891131eb4003487f82fe29da43ec2e116bd21be175861290c300d405788610fd61bda436c30104fa0b4a434c4310c111fce0c587f281b31bdc06c87ea8593107c164486785d6244a412c38f104a03d45b048618832247242bc34b068a09a418248538a362aac146430385060c041818884909b170c3a1484984ea0c12422c27b1179210e15f880681e703cc469483d86020d2218fc2b904e2190c4c085e111061bdc5ad831e906b0b84573483185be0c04418482f80522bd23e5c1a70f9520b61de841307ad20a631d88048c07145430147bd86960d1418587dc879b0efc1e687bc8f1313943c44753808e1d4a413c5ef0a462a62181c2b9034e221a171c2e306060442412c9d906ba207643b838e9023024c4e5480f8fda28023dec5c50b721ef202ec327038a072408b822300b9171e2e285c6901705fc28d8aac901300d427d81e0889711f444f4357806a104c15e85e7015e0d5a1fac00907860fbc437844b002502a61e280a907e9201e1a5834302c20c12401cacf15a11fa60b0834a8f9f033403c8a348f9b16cc28088730fd11f0e1a98a7109451e76078838e8dd716d42f885ef0ba726541c743e38ba60f8a25cc291010e12e2257c549033a12ba1f4c3e906c501162fd804487670ecc2ca46a182e61a8208cc5f302311ab613e86ac8dc70c144af430385c62a2c0f583028d772bec4c6468b90961aca341c6eb13de275233fc1f905a519be28b87ce8cd316bc2d083d28cc709243ce416b811e05aa102c2db040a0b5221ec4ff0cdd) (q (ReplayFast.packedGroup 6 0xf5a12ec03d03aa23ac1b28ab303a2003c12e80070312062c37885050e8a1ffc17e874a84bb075412e841d000e059400781d711d60af40c5850512ce16b449182a9876a11ea12ec8df11d500f60e8800f057a005406a81db11d6003c0c98505063e159c0c780150032073415e825d0ebe1bf419b803d0552243c06c833107ae23e42d482ae866f2774266876a8553003c0eb82bd10790976475800f032614140c78365156602f446f87450de21ffc17e86f483b7059420e80ec83a3003c0ea81db000e064c0e841db801e062c0e841d5814e023406a41d191d60d945598735001e075c15e87390a0a0c7c3a081d10b4216bc0ea80d507ae026c15480d9083a0d041a4803f0ffe17ac47387a083ab0054046800703121bbc3ff82fd0e7d074600781cd057a2c8a06ac2bd0fd61bdc07140d3801e0af40e5802f12460ab200bc035084203aa007c0d3001e0af400b86610692069c49182a709661b0200bc00f01a6192c15e87dd065e02ac3f380170559034e12e80d4814b0af41a48aa30fb901062018b1c801f003c02081ab014a1bdc0d382bd01a62b3c3e340d3801e01040d580a5034e029c17740a58dee0af4327886b01cd010613e82bd066e076c0178923102a0ab4067800f0d1900fe01f873f086a0ffc21c83e2807f00fc46f85ad132100fe46f8434801f107406c82bd001e1f7419b80ab034e005e0e884b301c5003e02088eb083e00fc06c82bd0682248c186802f08b6076c0f281a7054e141407187c7002e003c01383b7072620da020c03f01b20c0434e403f883e09f415e83330d320cec47580d9017a034c05280a70156036c0ed81e5033606ac0d389870a0a016432c86490b1618dc003803f0082125c0ea84950e721d043ff86ee892b1b1c46f875e83ab19c43a640a5857a0ccc3f384b306660af43f387eb01b2038c36080290149034e19d82bd01a607743e581e5105e06ac01780a580b2029400340d384fa0af419980d9092a034c15882ad12ea07541e780e281a7125415e833b014e036c06987f30d76001a24bc6f501861cfa24ac4ff04fa0af41998699067623ac3068497092a20cc05580db01a6076c0d582ab11a6107422d89930b6a17d42fb85d2932716fc31c83bf08a520ce419845b083926463b3876b1313236c39f498792ce10842824661857a076c06a802f0cc121de43b8290879314041e446bb8b8a064c1ae86ba930b1de42ea41d383a626060b1815300b1086e10d82548df30ed418246cb88360ec423d42158b5a0852350c41d0f59080e36582030df11a7615f897e8d2b1a74350869492ff09c41a0425d84ba1bda1cdc47d09ea21cc1cd800692fb107c3b8497b88fa12724bcc5c312e70b843248b5e92e30bf4397496d806a107c076496987fe0f7c2e783e692cf16b40b28348918b0ae413888c50b5a0d0a462c5ad118923ae15c81af11d503de14288f501ee01624abc00d05ad253617089028fef14043fb49278bce248c4938956870f140c1d88386927f07140cd84bc9237135c254415d82ba0162488c30505a523ce220878291bf100c21c8656918b248c0b3864a84b7096c2c9489382aa059c02c488f8a2e2782430c18514ed215e230861290870ed423c483b80aa0ee21c2c5030709206e16e88570686059c18246538bca194a033c5fd01ea019a408c47d0a9e1d1c42d85210bf6144c45f800502de1c62401c05310051ef621484548f7317143a389b68f4b0efc3b8437f877a178c1b088df09ee0dfa3c1c5dd12351d861a9835f10390e462f183bd07211ca61d5847a800b000400281968ca706bc3dc45ab89d21b622a4c5ab0b6e2442216c057137502660808098807b194c01e4427884a109a215c42b085a16fa121c549048615ca1bfc3b1083610fc1b088b70efe0dfa0e3c3bd038d1c1e1d584708d6b0ed440d469389e611f441d439186c2237a039c47500e611c21c2c3b10b2d0e0e1c2838307220e3a335c16b0c25195e2e883e08233175c08c465587121d8206ac2bf01a90b2620f82c88ca70aec47944d582b22042257c4d5095d193e15f869284df0584137464d85762182325c2b90f7905ae20d816a8c8f190c3d2432580aa0c92322c4ff127d166620f8598801b1924006445b88b6193a320c45b0ca5108e22d84228c7b116c32a461d88b6195a1dcc45b07710ede22d83b688ab116c22a445388b6114a228c45b08a111e623c872888e711cc394447788ee1ca223ac4750e5111c6238872888f711ec394416382c61ca20b3c1670e51053e0a7872882a7054c394415582aa1ca221fc43f0e5105960b2872888d711ac394440f881e1ca220bc4170e511086210872888cf119c39443b5876a1ca2236c46d0e510ec61d88728888f111c394446f88de1ca2224c4490e51110e2218728888311043944445888a1ca21d5c3ab0e5117be320872882bb0574394446988d21ca22d6c64d0e51107620e87288963191c39444618c7a1ca222bc6450e51057e0af8728886b192c394441b88361ca2006c63b0c8e00321afc52710750d6e2e0853911590bf6170864904e2210a10ac271068d05ae2da85ef0be21e0a09bc5e306c2130208cc40307c1028e35f838d07161bb43ba817306be14942d68006802705cc22b85d4801b1c4c399800d0e52004c205814500120bf43c8832d043a0be435f83e711ba021c1ef80cb00be) (ReplayFast.packedGroup 6 0x14fc376421184221bb210cc2190dd9143629286ec8a0b14dc37644d58a6a1bb2266c53b0dd9082e10586ec831f063c3764195832a1bb2133c2670dd909a613486ec85d30ba437642f183fa0bc225bc3010b3512ae243895a83eb0c1c1a141a5890e06940fa817a888f104c22341eb83d61bb2223c3bd0f5a2872107c20f0dd90aae37f80290da9004e00986ec81d716b421b84470556188a03cc0eb00f203b224cc5c50b721b244b244858a6611041c74479901e1bb2237c2c5069111a639f8aeb0e9510ee497872a882b0924526426590ce1bb209ec2e104c9036e06d813c87f3185429988210fad0fde2f684b113f61abc1fb85150a6614d429186ed071e11041e8878287ef12c42f68a988733106c3b8439792021bb219fc9130dd907361de83c10ef20d8c56281cc85cb0b9437643218a621bb214bc5c308362c4a135c5cb096d088e1d88320838f071c19d83ab019a11ca110c4ff052d08061358934831b063437641c5890a001a012c201048e27c453c8327116a088c110817f038a13bc0124201848e0cb409c8a79116a05fc0f3c6650cf6197c0f34025804a08020c8c1910dd901d62ca8b5700df0ee403a805500de0ce640c81ba866b146c2b7413d827a1a4214ac4e9123100de21d80368187100c2e7829501850c864c08478863f0b8420a4303928e1bb2175c26b0dd90b761a382a585ba1bb2151c2eb0dd9099615c800f04fa0c042f9886d110a221c132886713b228e2132c8350c92003c15c830104fa17cc442888703361d54475876f0e660fdc3974227881e1eba00bc6d70e02005c35341f780522acc36d4179844e12aa0aec1d90046197433b414f829e0572074c98108f5039e0738b3301d103960c581cc809b0b9c02640ad86de03041f2406587b613341ea404d8e2602b4072890306d2019402689d9104901a62f382a480cb170c1ca8399132a0f5426a84cc809b0da40bc86490b8615040fb83db07aa0ef41e0842309aa05643718007009a014c03480651062125c19a889a83ef142c286836902f2182c32486c30532045408984d515160ce419f831f03ee21b439785b10b7a225c3db839f07f6108c1fc8365114a0e5c1b541798b861854375881e81cb023c04b800701261c4c36180ad0dda17cc31387d70a2a192439784e9073e02141b485750ada09242a287850e0209fc0bc8839090a06cc2f284c506c60ef407241798dce17cc18140ad8dda14142f986270fae12c438f84e9015a276438d85150f0102b62f987d709621c7c27486270a2a1bb405686110f021c6a056c5f30fae170c42b84b10e3e189c2a0838f077e02b407881790baa0f4c53786a50902126434186d5050609945a080f50f262d34221846f02220164190806905461f2a056c4690159141621a8b7c899b0ef421144978bf60a0c33f44158b86105224ac4d114c910e60d688f681770f041de80ba882b10d433543f1885204ac229420d877a178c10643e38a2e0f1626e848c86f72604239433b877a103c1eb433790ba0f52198c41b0f490bde22080ac85370bdc14d432580c61d8a18fc12b0f790c2e24082830b7d0bf63db899c85c713a459442b58aa618e2155c2611265027e04f86cc854f1a1c33241cb8be6072a06dc1af09f6036a152c27f10550a7e21a87d684bb190c323889308ed08f620f898e844b170c414421f881e29620edc227043e0c9a0ecc4a9095a08940d041d78bf6149c47d41d5801a29120e8c2bd0bca13d40d78711053e2b1456441cd89021fda0e5c5c105c506662f883bf04ad058620e8474825316b4449834881c7221c3fc40db85720c2c49187dd11fd0356241851281a7099c4a440b386c61312052c41d0d421c641ea4017814a1c9c2f380af057a105c0598a210d5606ac0d780d30fc6016400b813106ca2542069c02f02c603aa059c727082e02942f380af057a2b3c0598163054a1f8a052c8a10e4d00a639382bd0bce02bc3fa802905de1c9c0468029857a179c05787f50052001c14088af0fa20fc40d7841906ca0292014c27d015e0af401480e30012179c3f184150649029615e83f1082e02bc1e2808313f204a420a87bc808307f40cc403f8d92001a01ec2790515009e0148afe80230af40d387cb04be02ac18a82ac801f004406980cf001e009c0ec82b50b5e036c4464027801e004415e80d3019e036c05381cb0e3223e45914011807a07343ef86f7001e23ac15e835703aa029438c816103260054008818f01aa076c04d80ab0fba01640f18027054e0aac441803f063e0edc1c4838b08a6157c55b8638807f00fc3a687450de21ffc584874b0c921d2201fc0410dde1ce43a087ff007d073600782bd02da20643ee8189861623b20b0c1d5000d0296475835706ce07543ef86f7057a107c42a8aa3000e1f7440c403d857a00f42cc841f156a02940038301057a19a444c40a5857a2ad420f85030c9a003c0e681d70e3228841bd834d02de06240e880a5061a1e52052c2bd156a23ac05281610dee152449187eb047a15741c68126814b107c15e896d0126013c1378923014a0d04170845a83a323ac15e816503b62a8c049847b08e6013c22b845904de0e3449180590aba08f206cc45908e500f60e881d5007a097400388eb001e06240c585050ace0c7c37e875f066e003c0e681d7057a0c0459187e7069216842d780d9019a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec45841cf894a1afa0b4c0490751054e1df814f84fa1d62090c3530b4e0d3c1df885b071d042e00a81968213278c54c40fb887e0bf421740f581ea1afa06fc2b9124d03762e28878817707ac449864480e70f8c3954041859617c4020807185c20a7a020c2cb09622cf426a83bf0b86010452280710d4e10743d681990fb22b8c00386cb010a037c06e815313a61cec3c286d280e3089439980710962010438082f9017501c62588b3d09aa010452286e6808301042588a45167a106c28a84d500e21c6c261871480e312c459e84d50a2a291403882cb09622914039804101f6107413e810900d503ee20e83bf071201f407d84430d010426020841d0d4e12c417980bb86520b5c05d40fb883a273405b8001052d01c61e8872a80d7179437487ba808312c41658a4500e217c41c680fb017a170c1df8b3d0fae06643ec8ae30a2a13541d886cb144211c409a810b088610a44aa81690082015403581fb05b60bcc194871b030a1e043e481cf098e06bc0ef40fb859603ec21286a7096204241d8847b1302170c3d687d915c60c4c06680df0e6e001a084ca45033103ee25882cb148a08aa039c2cb087e0f0c2f380730d4e02bc20b83f280e701cc20782cb087e17c41e1842f0bce12c423a847107de053c08483b106ca15540da86150c26161c2d284bc80e702f4165843f0be20f0c21784b101f6103c23a807302d101c609084b105962914038823f0be22cf43eb84d50b1211dc221825f039e0cb409d86aa824301c425882cb148a17c435383bf083a1b2c12b407189620b2c2f887d70fca01c44c08229083a12c41658a450be2048416d8429045711c41d88198824316a42de8ae31331047e43286fe80e312c416585f1024201c408f812508e210bc2c485a70c1d01c603882e702d1048603887e5059617c4235833f0242097c0b48059058e0424115842f055a0f0c1e383a2839f113c25c41218fca047c090842f0b7a16bc0e782b0867f11ac25882cb148a04d411f832d0e361bfc49786d504be047c34040b982421f3c19d80b8859712c4165838f0a662cf2165c4b1104d0976176833f0f090896291868f090a0894258825d0d6a0b2a112c523044a11044df868e844b12c411283b50f1e0b2e2f686330c6a16842bd8804844b148c2f684b1044a18cc31a85af0aae0b2c02c83f7023e23c4217838e87ef12c423b42cb896211dc2f68225096218cc31a85570bc216843c1814f130201c403589fb100a1afc1fb84d50aee0b0c0f1887f0dbd089611285ed0962148c299838f0fae0b2c34045238a461a3e2f6868e8dcf1bfc432871a8dc72c2438d46df8da6219436f46cd814e039a364c3bd08220342363c353066211e2362c26112cd1b0e4798732883325a436d43f580da1cba1c1c419006a140c45b85e306c20fd41c14079805e01e457446c1886217561ea809381261afa116c9850d7d004e0b98769002617543bc8097008e18dc1ea814f003208b2174c2e90d7d1af6042833a8d770b2423e85c506a61f3404683c114851abe11c81de83a7074c51146ab85ce1afa346c2d70d7d198e51f86668c4b170c34641cd918213d423e862510e607322a6c40302b9149628a862a867f021c35f41e98be60cfa0d8c1b103d225aa1fec3fd165509962788810834717cc13240bb82761afa01dc03b00a602ea0afc15f0d7d06060c08663141e15340d142a385460a7c21a88210a4a185234ec5030765011615285c5140207b41418045122209a4108468f88c22a62346c2e516bd1a1e19088b08d070ef443d467f82ca150a1c2c267070919f62a1827d127107d617587330c860a4c0de80bd058a0a940fa467b9076164223cc18d08f10eae1d587fc825309c427f82b9160604a233bc1eb0421007610e88a301961e6400e82548ce302141ea452f88360ec42e284fd06a619f41988aeb10b60e3c1b3852f11590c0e13d870085370c84181849b167e00543ea40a181420a6a2c9c1511092201a282c505071d05461a28151100d07260e484ac890f00a438241c98dae067c3804025804a072219cc7e50b25078e19c81e283df121c0f785128cd713fc3a346618ef20f5a116c233045a083a32fc5d30939088643786ec8403088437641fd84021bb2013c0270dd901360fe804c81a7034c376425b84b61bb232ec81b0dd9196637d86ec885b07f4216402d805a1bb2327c8e30dd90f2e1e586ec800b07f400243cd879a1bb20e1c1c30dd90b3616686ec8c9b22fc376435186a21bb2323c6f30dd9191644e86ec8c6f1d4c376462b909a1bb2102c2050dd914ae29586ec895712ac376443d887a1bb2019c1fd0065113e0fe844e8c0f181c37646278c8a1bb217dc1fd05f5188e3a186ec84db09b4376460d8c561bb224fc49f0dd9182e36286ec82e705cc37645d38fda1bb22cdc9610dd9162e35e86ec81fb07f407e4575951a1bb22b7c1fd147115b64d786ec8abf2334376455d93861bb22a4c9b10dd9150e4d686ec8a8307f4483453f91221bb229ec8130dd914ee34786ec8a6f07f43ed404380861bb2103c2070dd907a60f486ec84b30964376404f83fa013a0f8c1f10dd907be0f786ec8a6b07f42a1420984121bb2294c5290dd9011e02386ec83db07b4376426384c61bb20cbc1fd032d09de0fe827683f707f40fd421384261bb2024c0490dd914c629e86ec8a4b) (q (ReplayFast.packedGroup 6 0x10ae04b8778836f0c6418981b6884b023c04b800685b30c4c1c441a18eea07b40d080f505b110561f8838a8723017c18983a485330a6429f412f877a1a0c1c880b5025e03c41e7440d862623a218ac31501de04ca202c25f0f150fde286825a86730cfc1c4426b8a8a09ac19242338b4616842d283330a260e241198059076a0ce423d42f187621b2c2818471024a032412f88e50efd040608082f0809f0404027404b8202012a07fc10101fd043608686be8223044435f411382261afa087c10f0d7d05360a686be8087010c35f4047808e1afa04bc0970d7d041608286be82b7056c35f415782ae1afa0acc1590d7d0bb617686be811f023c35f404980921afa077c0ef0d7d041e08386be87df186c31e43e18c36116a1e7c61b08a90f2e30d8450878f186c2b143c38c3615921d6c61b0ac10ea630d8458874b18e439943a38c5e1cca1c5c6330e650e26318873286ff18d4399437988921cca1b6c4570e650d862ac873286bf1134399431986321cca18dc31b0e650c461888732861f0c3c399434f8ab61cca183c3070e650c361868732867f155c39943338aa21cca192c5530e650c5e316873286270c5c39942ff8c861cca17ec63b0e650bde31f873285cf177439942b58bee1cca156c5f50e650a6e2ef8732852f1784399428788221eca139c5ed0e65071e20e81c684db17143e1405d8026017212bc4030cad036606c847a80b70a0412b40018002016a125c333055904862dc8120848b171414d4129801e04a2110c5c3044108a62eb891a821317cc08440a18bb60282022c18d008908962708414844710841114203831a197a052c5c301490806175820283f717ac31041db8bfa0eb201bc5fb006d07662e286c683af170c47741c184e61a720d8c18d0361036e15c80da83430a0c1e5401189fe00420c4c47f06bd061e133843c82e71714385416988fe0a5a0a4c48904510516190820082770aec0c440f38b861a82065c40d0e4901ee2d785a108ce28c202dc08d0d99007612286628027004c398805b0e5e075400e405b80f622ac3b683290d7e04d402d407b803a0bcc0658135027603cc2f986bf05ce075c308838f02922d3404b807a8197232406540f380261cc2065c01301950326220873281830a3428a8aaa803b0304395806d0e5e007406486bf12ae1cc2060c0c10e55035649786e4819702fc39840c98e56021c5a980c1817e007439840bf8c5613543978515078a18ac266872a815b1184399409d88a60fc402b81fb05b501ae2e2838b0ca9019e278847f0a9e12f202ec24700b9017e2fc8732804b05fc012402784ce13e4013403783e20352019c5ef0e65004e00e80090e56171401b80130e5e00cc297872500be1af439383e5013a02fc060832d06520db410e832480bf0074395803700261cbc2978725001200cc2e2828d05221e142ce817d044a135c03084a9095a0dbc1b581db03821a141d240338b8a0fec20684050e4a1c9c198835309fa0ef442d80dd071d004e00e872b00261034202872515d61c9a009c01d1212004c35f813b010e284c455832d11920a443cc821d030e19cc3324013801200dc00e872b0bfe0404009851b10162b6c30286090dae1ccc2f4843300661a2414981cd0cea13440ec4013806e002400e872b0b8a004c20d840f00b61c94393813509d20dac056832d051a15ac555405b8ed203cc0b987690c6e001a01bc01d0e5617143c8858d028a102c17986bf006e1cbc4f389630dae06440b9876900b6181c24f87d30d2e0e3a02dc5010f8a13d201bc00908161e440a2832d043a163435f805f0e4e0f9c01b84010e661c0444085f900b6092c29d405f8012102c0a2832d047e1e442c686bf003a1cac2ff8323077a2bac392805f0e6619041f6884b05f209e428a87010bce1d9403384c709fe0dbc01086d680cf17142cb839d08c60dac21b84d71682262c406405f8012102c0a2832d047e1e44179801d0e5617142ff805f09de135c36b860b0aa6194c019405f86de0dac010839d0dae13fc02f84df168e164202fc5450952154a00ec0090bfe0c8c1f1872f00be1e440a2840b065a08fc10e8aaf00d6019c39284e3003a0184248848d050e0fb42cf860105fd01ae179840b0e5e002405e872707ce0f941f084010e66026c21b87010bc2032415a85b700d5032600484cb095212b451b854b0cf20682033c40b0012104403384cb0f9212a4256848d146e05f42a2819b0a2a1b5c28185910b1e077c1ce864106f2118c2ef8a6280cf10441de84f707220d8440084370136118c064839d1259017e02f840d080a019c39240a380122502033c0090e4e0f8c397837f076224c426587c903061b5c13385030952187c246405f955e0f8c39782f70b3a09ec30287010a2a019c148817d03061b5c051813b11560cb40658799043a017c12a40a384ce1afc3ba80a304da15d4561406784f2021404382870d7e1dd424887c900ce138c326838f02d21c9217bc00907c61cbc55785ff051a0a2c1f6808702fa060c39986bf0dae099c3b480a30aea0bdc1c742df888a1cca16bc2df0d7d0b2e2db88d8809b021c02686be81b3118406c42c7877e10741eb4115822a1afa156c923065e0ed42cb4169869a05a214bc5290cb1095e05883bd0856109c04183cf0c5108c649d867b16e908ae118851284531d6c5a38766844b) (ReplayFast.packedGroup 6 0xce20782df050e02e423a402d85d6250a00bc72b0e26005c13980ad00822a643978515006600b4126807b0f6a1a9a03dc0410e5e107412684dd119204d44e2847a806701043978273015a1f5c03685d8802f1c4c00986a700f61cac050801700da1cbc019812301861c3a091c06d0e5e00cc0c28abb0a12138c19282230e49005e0508009002e1cc2061c26b05b1005e03d81bd0e560f8c39780330186048c1ef8016824700cc13381bd090e0bc409183810726143419742f18996153439240a18e562194398872b014200cc27b40a18e26107403d872b07c61cbc06180a105be1104221870706ca0cba061c41d05e10286397826706c61c9c050812307020e4c1fc8404814309ec26580a10e4a100c06180610435101636182e7064a13e4438875084470ec41114381864a13e42ca416382c6210a18dc7750636052c02c4223844610121b3c8650e550cae064838a82470c94323407b8dae1c4c22b872b00f61414398407b8e56048c39780330e5610744978701052e13bc16c8339064a26041b3838100f50b6e14b805f05b20c4c19582da88870ab419984428447015c1114505815a09cc0c184e5137901ee019807a87ef0cfc1fb850504b501ee23d84750e520ed41bc807b0672016227bc3e30e5d0b6602f82d88343017c0d044638636052c23181148673017c18c8338846f0bfc32741a785fe13dc0d38b57046d0b2e15c800f06020a9422380e311250abe15c836d016e06643ee83790357017c20840b7861a0db415c800f052e055444981ab0fd60abc165828108220b7c05b452386261ab21c2c2630cb90bc61c2803505e20e1a288c2bb0d8a02ac40b45018576259a081c247065a274c081891684470de411143818762108414b805f06260b641c5833f06660de4064877f070113be0578286856309f4158809b1639103613e840c894f16dc15684a70d21121613884f9020d08560af830705ae0852083c36d090904160af836d060e0b5c1a2401982b6053402c805f0b3607ac0a582d1050a041c08280070d6e006410744eb868a0c442af444784c60ae41a0443387160d1c1bc855e805b09cc056802c840f0b3422341a185060682088c0f508660444182820705a11386026828c89bf032420844d584c21fa218bc31708ed133617f837f06f21b12262c545063a0c92261c05f06fe0b4c1c5872d05cd0fc602f837f07120a6c1f840498092045225cc047000d12ce0ad8340896323d40778058894b173c4bb4485864a16545ab83b5046d119e0ad805885630a5c18982b086570bec157431b80be0c6c195414b80be0c640a5432b8eea03bc16a421b86561fbc10d832688c7010c02c44618e260294395884b0a2a153c3ff8036862b02ac18a445b861a0a5c1c4423785ce0c3c1fc823688b3004c359445586f21f720c7c047012e063c133820f059e044a21cc32507110f16009871686470b9c1b082ad04561312112c47d05ce25ec29a8361055a12ec2218362830319f404f800f0dca0a4c0c0822485cb09d417f8348853309f44594277846e0e241a4834f04ed08de19282ff07110666186836d0691052e0f582d2826f003c15c86b313d6237204fc09f09d21cfc26e875d09d61aec372409f89a213743ae847d098e13a439f809f09d61b9435980130e42052c072887308361de43be80d0813f13a439f84eb0dca13743ae84d108fa131c04f81370e961aec35985cd07fe004c39080db0eae1c3a04fc4e90e7e13ac37284dd0eba1aec359809f00261c8204fc6b309a213ac37284e90e7e13743ae84c703321acc0d7870f0352066c23e8873000e023c364809f0e95066626884eb0dca052c4fe416b88721bda071c27d0356038c58c414b84f623ac38740a58e6205ac052872a81e3170c0cc40a5814a03c40a5872e83331aac309414b801a18940c285f300261a9c2e182370c1e003428a814b0332104c24784e30e6903c6191856700da0fbc31240a580261a9c020841d0e5e1cac03680a50be603c2052c0130d4e03cc20e8007012a222c1ea80a505321e720b5c455083601040b5872f00261a9c0798599000e03c4036872a81e3170c17286230a56166c28a83bf01e20bcc04283c50f0a0a34384859d12de242a22ac45508af004c35344558e560c8c20f8455028208dc22b83bd10be1c04014884f0bce02bc461832905e6183222bc727046f172411b44558be6170c04987d90d56185c309814b07dd11463c6832700821fea227c00f02ca200c18086c4889b247c3874449857604ec3624445809e0c141da826e81bf09e406f444385be0a6c1d1444185be0a6c11342d9852e0b620f1c23b0786078c017830f86220c3c02c443d80660cbe1fc86c3071d0c264918309065e0ed41e1859488230a5c186838a87f30ad4156838e87670c1c1c440f9871e03e44ae412f882204ba1bec56f0a8212f2155c343068e1bdc16241e18c920fe20e2c2bf02b20d2a0d3c4f7076505ee21e84b3034e0af4537817b0e2a00d40f0850308821c7a0bdc4b3034e02545108293037a0aac1ef808d057a29bc1b4836308860df42f28691038a13140bd88d7158214441d644438966069c04a8a21057a0a5c18982ae888312cc53780e50dc620221bec293037a0aac46f88db0e3e0104008837d0e4110f62a484b2850f0ef4207829b05be0a1c4ce443380860442217c0931059))) (q (ReplayFast.packedGroup 6 0x684098872f0a2e0064024818f050a124c003817d008e0434167820e831f0b5416980f503e20e3a00cc30705d20062098c30705d20bfc09886450b62056c18d411582f600fc1748159012603fc0c78114846716c4119426982b2097e17482ff05d60c1c1a341a782f600fc39584cb09c602e40d386a9057e1b6212dc2e904b60704131869e84b707040ac84ea84430884398425985ce120c1b084bc844305ec01f82f704e608820d3c32505d6069a0e2c2e904c607120b5c2eb026102ee17b80ba81db00d427d816b01d909560a684668467017c1d9417b8e5601b402f803f0e5e0bfc395817b064a061422d822386060a2a10ac5b7056a1a6422941f388a60bec1c8416b953e1f740b541c186860d2c0ad830e83730b5c183805f052e0ae458c888504fa03bc25887dd096506ae138819985fe0c1c02f82d702620d1c2d887f902b60b4c1f884b103e615020bdc8c30e55054643086a68277017c18382d707660e2c1a28343024a2142098c2ff00be0c1c16b8339068e0e2c09284668247054418884d5061d047e19f809185760c3414b86f705ca04ec02c4073812625b201fc72b00e601b40d5872b033201cc0dc803f0e5e005c0d580910e560664039817b0e4209cc17e81c102460b9c27c8325074604c412f838116ae0ee401788d1023d070601f872f002e06ac395807304e60bf40c288d50dfe0a5c15e835704fa0c4c20a82da812301cc395806d0e5606ac0cc8073012206e643086a482f714744344091807e00d439781ab00e61cac0c280910e42147443286ff02f6107c4c188b8812300fc397827305fa02441738325024607041d1813106320162048c72b0996024403941ab833201cc01f80170e56231c0dc81ab042906e6397872b033201cc17e827308a20bcc461812283331cac0cc807307ea09cc17e80f0833301cc3958199037208565578458840f004c35141b9807e01cc39581ab955e230c432840d0e1d0666039872b155e1c82039c0bf00e5044e049838f01ea03fc089818f808e26620abc5c3040d01ce38980130e621c4c01f80170e5601cc0c786a702ae10c4434883f09160a2a0c7c6a70e5e06640c784310e5e20fc145817d03561c941118700835710c4004883f051605f40a0832d0f1a08743978267037a28fc12a872500c600d4281846503be0ffc0cd8727095a0e0a0c7c48d04ce06ac30082150e4a1c0415e818e8357123428a8267107e0a2c0be87750356086414281b884470af4069419983321a9a10dc11d04a9066624684070e5e099c0de80090332086c380836f02ba0af400d87768437180410ac009051106e6021831a8333101c1d081bd00120664380815d081902263368088835706843ba84b9043106662038a3f04360bd41ba8666831f107c01a850312922ad4360818190321c620abc72f0eea024c07f818f1331048e1738438806f0d8401b40ff81fe118a01fc1070dad00c60d08093083e00c42d485bd050a00fa018c0ff00620c6a059c5b9077a02ca083c7f10e5503fe0ab831a80ef01641bb8076816f0db4083845501fd005e05b801705c202dc00b836d017709cc3eb40b98e56137439740b7802e0db405c80bb061a0ae405b819904e21f741bc837f094e104205dc72b01761c3c4328123002e02e41b68384824702ec387872b002e02e415f86b302462a141b6886501ab098c10b40bb8172005c395812301760ae405b819904c609c40d5872e8177048c05c80170e560354397848506da02ec498838481770db413880ff057e02ec28e818081ab048c05c80170e5613741b680d515760e120d5c36d09ba059e11f81aa81ab059c26e82bf157602ee02f836d054a02ec32282d302aa16c419580d482cf13741b68167047e098c0d5c7dd06f20dfc2a2833482cf2ae410b407982ce107403c418187a21212083c36d00be0b5c10a838b0b62130a07fc15f05ae0d1a06ac36d00be0a9405d82d305a20a1407f4079857e01e205cc731002e0db439580b90a3a03541b386d3061a0614337872f020e0dfc4c18324820f0de4130848f098e132c08340d581aa02e636b80b9002e0db4147818103561cac00b80b9051e06041b6830d06f2157c4a9821683031cac05e801706da048c0c0837f0372224c23782eb125e1c320dcc545067e0d3c18e870c830302f41b683790192157c237889308da06041fb870c83030db41bc855f042e060c4224123860e005a05cc01706da1cac05c812303721a9c3878165061a0aec1a4818104461d9a0c0cb09030106e6091872b03721e2434f41b9824602e400b81b90da60aec050810484471b1426683790b0a11da0dcc0d5024702e400b836d02461a9c3878165052e0c3415d834904d2157c12c8299027702ac09d81b904fe2d12091c0b9002e0db439581230d460c341f186b104460554449833f08b60dfc2d185b5056a0ab4235846d07a60e3c1ca825a84471cac00b836d061a0f8c0fe86b0842f057c17483468247005c183816506da107423a816506da0de42af82dc81730d9c05c40d58f121caa05cc72b01720352061c2e7055a0d841c440b9802e0db4395843b0d3e0f8c0b2841d0e5e02e423a801706da1ca41bc80c9071e0ab4286833304660e243658216817305941b682a9061d02861b6816505760c341a482970a2210b402f827d102e0b6c26f80a701fd01ee173830f04ed) (q (ReplayFast.packedGroup 6 0x19ac00443478d0e00220e6c1cd00110d1635d8008848b091400443438756002219cc6c9001107660ec8008825304a400441b1836200220cac195001106460c88008866b1e9400440db81b60022198c499001105160a28008865f1964004432b893e0022101c203001106360c68008864711a40044321873200220d1c1a3001107a60f4800881a30344004431d8c1600220eac1d500110c2e18580088023004400441d183a20022072c0e50011072e0e5800886371a4c004431986620022188c39b00110bee3dc800885eb0f2400442f192fa0022176c7610011099613280088313062400442e5905e0022164c2c900110b7e1ad800885bb13d400442db8896002216cc47d00110b56431800885a30f3400442cf917a0022165c4f300110ace43a80088553263c004429986a2002214ac4f100110a3e4b58008851311e4004402b8056002213bca93001109ce458800884db1c74004426b8b8e002212fc5d30011061e0c3800884b709b4004424f9402002211fc607001108f63138008846f093c004417382e6002211ac651001108c64c58008844b1b4400442238b160022110c9d9001108565228008841f2634004420d90e60022102c53d0011002e00587c08403148400441f18a5200220f5c5270011071e25080088317062c0044193832600220e1c4fd00110706005851e835f14c400441a78a7200220c7c359001106161ae80088307126c0044181893a00220bdc481001105de23f800882af0c84004415389fe00220a8c52d0011052e2e08008827b0d4c004412b8f0e0022091c5c50011043611e8008820f04ac1e740f98d82180a069c8030abd033e1b682b509bd019600485c500c9031e00485c502a502e6004847d0b8a128c191898a816f0024173847d0b8a13c419083250d0e01ac11884bc8137002423e85c50135029600482e708fa13c403588710879028e004847d10ea13cc0be893e813712841ac8224802f0c1c05b400d95d60022005c4890013003439580a50e26005c00486a7001e1b5c0c187c90cf90026052800d0e26005c39580a300122ac439885c3072e04f4397800b0dad005e0528713002e1724395870101361a9c13d87f10dae02e41f68a6712e102e6380809b0d4e005c00489690e4e028c56380cf0e61026e00b80090e0225a439385c90e56028c006840b04f623741f6809b0b860e5c39780b914ce1a0c5948724814b002400b80a3158e0292000c00f0576104c3a780af0002031c0bb40cf801a055a05ecac70e95028e00480170e5602f42e48713014a033c04987f101461b5c13c827b0e020af4014891d0d35033e0a580bd801a1cac05e855d0172149424640bd8e561cc406980bd12961b5a05ec00d019e003c05e40d38e62033c39588eb0fe21b5a067c0170bd61c0400b85c9051102f615c82e90602041c2234077860a07f2004c72b0fe20022005c1830d710026004872b00160434004872b00161cc401ac43510f9009e2d4889713662962005caa7002d002636b872f001a005c3958267001217240a8841d0016009c1d88503006a0e1c1a68355017a070c003808d08c20e3c3ec8897053a229c07c8981099211cc03b8429040902f626587c902fa22540ef4027801605443978123004e02f400b87010dba1c9a05ec017083a17ac05e870105f2083205ec0170b920d9405e843711fa0be438040bd877a1074276899d0b42071a013c0090e25002e0a8841d001a1cbc13382bd0016140c01a80d3156a06041c3400b82a200a41ef82bd001a1074397826706c602f427c85e511a206bc013885900161b8415980cf0cc102f60148293017a005c2e482f10e550546004814b8d4e04c6009871280131cbc09181310b5a0afc006801704ce05941a482f3001210742f5895908e904c6091872f0d4e003409882cb0e0104c600b85c90b5a003454280d502be0bcc47e84370df211da091c72f00821cc208fc54503f501b602c81eb05a10036395806d001903b611a83ac801b03b400681510e5503b639580170ffe03b208ac44d0dc903b6397810d0e560614248872b098e132c27184e512f21cfc3728035083e09c415f80ed0a6e00544a4410781c60952006c017001a1ffc395400d820e0032087c3030f3d043600b80a50e2503be0268290801b03bc3978367001a25e438088eb0dc9003600b80a50e42003434640ef8e561cbc0c280ef1306145439882ed0c921852077c0170e5602943908983001a1454355861480e7023c0034047868e0b540778260807f10a4087401985fe048a00bc019007e08845588016807f006401f817b008e1cac1f18220808f1cbc17f825f029a056c02c833f05b20bac05e8130803308840bd803f002e1cac00c804703062aa40c18073012219bc358409185d20bfc17581c080e7060c44782e902b20c1c1008340808f011c3534049854a0c1c02f81bd05fe0bac26282ab071216c40a540478e56006401f82bb0306088a018c091023e015c22d821506fd006600c80310d4e08840bd803f002e1cac2188929046e1cba018c03f0d4e0afc36b4019844205ec01f80170e56011c12d82ff00621a7c13182e9060e00641a040318e5e145c0ac872f05d20124183803106821b6411f829480930564174856d012601cc1878049076e010c1374047844200fc0bd82e90e56069c08a869f04c60ae434a805f060e) (ReplayFast.packedGroup 6 0xacc085810c80cf004c209806680b701c4015802f00d60b9c009812305b209f4063831300be016c470861d01860e2c229809d015622ea038c02f00d60b9c09182d904fa031c02f85bf00e200f60b4832f035e0e3a015c02f011e01ac00982bb061a00ac20e80cf06da059406183490462175405080130576023c01e80d2805701ac017802b061a048c009800105760b9c16c827d018e017c2918817014e02ac0f98126805700ac017403d80260aec20f831b056606340ca820904161de41a080d1019a12d2017c02f00d6026c387805b007a0dda04dc05b0e5e202c36b803d80be0b9c09182d905ba083401e83750316026a02dc05f05ce004c09182d9064a0a5425d84bd007a016c1df835b00b206dc20f83e9074900f616c84bb0026048c1a2820d119e00f41b1408b90161b5a040c013083e0acc0be803794da0aa2017c73100d600bc009841d05ce0b6402c825f05b2004c173841d00b2048c197803704620a243bc80dd071d016609183bf03b60d6c11a8006805f01ac01780590e5e0b9c045871301021b3c36b408180be0b9c009812305b21dd40d08081065e026e3bc84088117048c16c82dd041a0644166828706b90166091831d053202da017c2e7002600bc0b2805880ff032423a405986da017c18382a5086500be02c801302460b6402f8307054a166c017808106c60cbc01ec45d11c100be01782e70026048c16c805f060e0a942cd8081065e01fc3bc817d007a16fa040c515035e07c43048431022501fe173812305b20cbc14380b880b3004c20f82cb056608ac0c68195077e001c04680d0805f0b9c009812305b20afc16e820d0322098c1ae81e503ba0efc15a802f035a06a42df830f00b21bdc003808100fe0d7c099406b8042022c04d873080b7048c16c829500d6016a04dc09b06ce004c20e808f0bca048c16c829506a2019c1b184c1097600140da857b0af203a204dc367011e048c04d80b5014a019e14a82d900d6023c2f28013024602bc1de83f3046a288421382fb071e065c0d98066816b023c00981230826029642583630a2a001204dc013027a107c07c831a811f0744009408b8e62004c01085e502460b64045841d10961454197827d00e205cc2df408b802600842e4812305b2212c28a832f04fa2b1c038809307ae10bc28c400584e60014136402b8cfa004a010c5c901161c02009c6a700261c4c010802b0136179416c830d05ee030c59e81a7011d027e0d380fa81370084353873100261c4c47586d7012e0c6c28a85b3004200ac04d81af03e200ac02f87e10042179409182d9108d026e16c832f0bca048c13e837f00e30efc3bc822303660634255838e80570084353802b0be6073436b80ef012d00ae35380210e62004c38988eb0dae00ac04b835100e2202c39740978e4a032c490402b80421a9c009871311d61b5c015840b12421c92047c0c7071d01c618d82b303b206bc0f8819506a9016e132838e80670a041de8033016227e40838082809b061404b80648067048c003808f00b60192015c31b0a2a1a2c010803306361454009802b0bca0b6442586e5018e052404f807080670acc18d80210bca048c16c81af03e206340ca8779029e0e3a015c0db10961c82010c12300421cc435387010b9e00ac02680ad025a00cc06587570e4d00ae010873100561a9c38080210e6202d44b48727025e1c94009871312f20b8c397404d816a0134351827b01361a7c3cf80be8137026c05186a905c61ac204dc2d905ba1a8c13d82df051a0214176404d816a026c05280bb01de013442040ef827a0b2c15982df031205f407740bb85ce081c026878505c61c0a026c013009a1c0c38a825d0175081e16c82dd041a0acc072817d0ef20a2c13c81ca814b1cbc051c2fd0429026e009809a80e309244e380a2805702fc09686a7005605f40528071025b0c6c18c82df01f707ac1c7402b80821a9c159802b00e22af4369870314961c32038c25900260b0a015c6a7056617cc09182dd00560b6c0f5823101f604b410380710dfd04b61b18259050a04b417c82c384f61382142c5f3078a097414f42598be6004c038871481f70efc20780fa81df21dc1c740a5840e03bc381409b83461c4a010c7011256008412c82850d4e17fc15987250196248436b80a501360b0a010c25905ce1c04353892b02460b6415983470e4a032c39784e906de008436b82dd059a0d74106828783b6001a12cc2590e010a1638086a702460b6420087270bc60ef412c805f0b7e0c2c1428ab1000e025c1a742598b9e0e9a0a9c1530e5d071e48f869e814b0acc17382d902460b741068b1b038e06a40c78779000e02941b1828707f201fc2df40a585ba0b9c16c80a506ea12ea04dc36d05660b74242809a8457064416c812304be060c11882ad06c208ac12c437f80be16fa05ac3fb0ee6267c1de80b506710dde48f86e486eb0b7416c812305b6071c285818f0a690d9e425851b0e5d0d661ac872e86bb048c0e3823f046100fe1df82d701ea00fc4d3435b8bfa0c2a1accb870b550d5e5aa820e86ab1de409e8123071e001c18c8ac7011e0f6a004ca7d00110d4e492800880d701ac00440dd81ba0022084c109001105a60b4800886a314bc004412182420022034c069001105260a48008869f2d64004406780ce0022022c04500110d3644f80088697)))) (q (q (ReplayFast.packedGroup 6 0x2600280450066002402982ff009a013c52886a680a71cfc55886a8809b055c00282b902a606440c3812b06560ee2022c03300120a5c0b5872e801300140198045009a1cbc17f82eb0012013c52880490d45013e3728ab10d3d00260ab812302a606440c3832b0b1e06041dc833f00121e9a026c0330e5e0244162815300190116002873f0d521cf43818ab103ea1b64005800c806700cc037804500fa000400283651566052c02688df12e61d22026c14b000a25cc39e404580e200ce029808100de00cc000800506ca2acc02188df017a000400283651566237c3a482d700d9010e00287248067010c1b880010ba200144cf83e700de0ef40298005024600cc03486d702fe0a44042826a80870004029806f0246001402187670a0e1ac4558804d0066108c022404d96aa013a022c04d00e5010e0298005008601bc03280050846055c026804500e7048c116406580ca055c0224065800a00ce02680730065013e0bd818d030100ce00085e7077a0d940268065000e063c5108033016227e402784290105014e1b8806f001e014a037c02100f601bc04780818002151c00284d30101023e00a802080df0afc03e806e81031744254406f800217cc002872f02a619240a8827103ae01bc1a6407b804201c6002899f000200143e2801585c20052021cac70e7e1acc52886e4801b0004138800505d2055c11e81910432061410880430f3600e40ef4005801a01c4002813d083e01ea03ec495000101ee00082bb001e17cc1708669096d01c6000800d083e0b240388841027a19c2038c1a300090036006831f00090036002800d00e100560f0872e801b003400085d10ee60f9a002c731002a01ec002403d82ca003c0404005800200f400282c900fa0594040c0a10a8501f6000803d05920d4439784d10b96072203dc015066204f403d803d15b607641ab81950ef20c8203dc03d06a21cba02dc0010b5a1744238847b086e05541308a110b29005601e8005083604f419082a90b720f040428099002a0304107403d8002016c01e82c90dca107c09e812305e2166415483350ef202144e98288807f107c09e803e80b700f40028331027a10c43048515126e083a01fc1c3048900f63988005006f2ac4353402f810a06fa002c005005e108402d402f800a00dc1b486b3005e1b9401e803f0e1d00f601e8000806f001403e807b02fe106c01b407d800a01ec040807d007f048c09e841b043e19a41e985b5060200fa040c07b00fa1b4c09e841b066d01f61a8872f0a36212c00b407b824604f420d81d907aa10ac1e9405985ae00640cc805f00b20cfc2be827501ee16ec2d4828303021c640c1400580ce001200cc2d700320bfc119805880db0aec00c8159099e0c040e783cb06820c541304067883e016e04982a880b3066417f830700be011e19e804680a70c0416b81b90572038c12a864b12fe0f82002c02f000a1cc402c817b027a003402980850182096a02cc13d001a1094029c30102460f6c13585af007f000416b888500fa05d201ec27b033e12941914005805e0014006803f038e1a8a002c13d02460ba401e818d05120014127403d884a04f401e404f82ee0e3a01ec12307b616e41df803d0ef100be0728425005d00fe0a18700805f039409e812305ea0f6c0c98778805b1dd407f402b815a21f2013c2bf0b5a09c41a1896705ca1112009c5ad0059001607a811102b60534182806c8003016c01585f30026048c01785e5011e00fc0138081000210740798041021208dc1ac84350e5e1c4c1d7800704fe06cc48580b30a8a0cb409a83270ae60bcc1ce82b701560362000c02f00b600140338001011e00ac38983af065a050401f86ab04490006015803f011e016c2f9801302460aec00082f70822114c092805300f50016015802f007e048c02d808f010217cc0138363000a0b8405a40058be6027c307800507dd009e009812305b2104c01388e0807f17942f9801302460efc48581cb0502029c003402f8056004c16c804f05ce00bc20e80ad00b20422017c04f0056028c017803f00b61c4c1d788b50056048c05786ab016b17cc30b8221034e0e3a057c04f00560b9c00983bf03962664053c095069d00be027802b010200bc1b182e705b20b7410682cf03521de44cc81ca813b048c217404f805602740968041007e00bc1b1804f00b61c4c1d787bf0e0100ee11b812307ae15c401d80e6814b02143c28700809f004c20e8237008203cc09182d905ba013c04f82db05aa1c6413b404f85ba004c20e8123071a1f6400383110352062c027409d80b600ac01f85f303aa0fbc078872f118e1c4a017c02f0055026e03f8108807f00ac01f807185ee21f2027c3ad045e038201fc02b00b617cc170829f005e00fc08784190da500fe01585f305c20a7c017897900b6004c16c834505ba08341b1894d034e07ac1db803f009e09bc182822505b20b74106805b005617cc07e8999062203b4169403f8126056440e803f046100be0098413077a08d4017406b8bb207a202dc0bf005500be16c85e307d500ae035802f005601c402d808f0e26019c1d7829305ce1cbc13e831300be026c196876d022e022c372805d027e0a84273409b8026107416c84c706b204f418d82b30baa0404169895f02de0df2033c08f05ce004c16c8325052a22a425d806706c6) (q (ReplayFast.packedGroup 6 0x1b9416483650e7e101c002870f03ee0af400dc8db0561001600289050f0a022400e40178e5e0754009c00b0e61003e00680030002002c0098721013a1c5c0ea83fd0e3d002e006800f0002002c26885cb002e00244f2890513ce04e425484ad095e151c0cf8880802f005c00580010f8a0056086800c80170034005800f805e024a005c00b07f61cbc00780d103860482007c4070e49002e005800f0006000426c8713048e0092007c0010b96002c26c8009001e0504194813f10d21e8c0bc811d054e0702007c0010016006c2e584d9001e007c58584a9095a0f9408c819d02360142007c72f001e0054393400f800200342e58123001d006e006872f007e1c92005c00b002f0ffc20380170db20ce436d40178002003420383ff02460b2441687348027000c00680010daa0b2438a400b8012002c00988e7116a167414581ff10d1004e004800b0026003400280010b96019c39284d7002e057200cc65b000a008a00bc00109ae172c51f824109520184028400b8012002c21881410f1a0cb42328063043a086c3d1400b80261cbc00a872700161b5c00084d702ae054c133836b073a1864114400b801a1cbc0ab803f0246002c36c8191030216ec01640158002003401f836502ae048c14d83bd082608d405487d907b2001c1188333055a07ba009c001001a048c2e88ac7001f10bc1f3400d800a1a9a004c0030e25001609880038012000c006800506da0aec14b803d027500160008009001a000c0028365001e005c00984410029004e0048003001e004a00ac16506da001400a80010e7e1b9426d874a802f0024001800d060e0afc0b2836d06921f741bc8160802b107404d400f800200240068003000a003c2b380150a0e022c380816506da09ec1458123083a01fc0be823f06560e3a00ac015060e000415f84d1002d005600082bf02ca0db4002836504c60d2400a830e801f003c00c801b021e1b4a00dc00f0032247c36b401982ca0db439781570246107403f8729071e0ccc156816903de2222007c16506da054c15f872f001e243200bc16506da059c1a44015888201e2009c02b0e1d0036004800300260abc002800d0dad004e00980030012005c162810480271c0454286a6801f09c41b6830f076a0c5c2ca40038002002400184d9001e004c5328015003200d43b34019800201040bf84d9123e1c3c1808501018a112200ac2a30ece0bac2d682a302ca005433f870e802b00043cb82a51265004e00780030012000400981bd002a05fc48f82910e5e02140b280050b5a1c04091841d058e0aec00c847510060ea200cc005082e113a00ac72f109614540b2800105d616b42e581fd00ee0bcc1da88cb03f5004e26c8a64801f000c002800d812e1a9a001c0010012000c00684950002172c397804100261b940a98271001e0afc4b3870f06060bcc145817d127a0772009c0010e5e16b40b2800500261ea436c840304ae10dc3918476802716b40a98271057e259c17980010b96212c28a811f0b1d0036004800d002600d400080051311004e0068adb0025003639786d70012054c00680410041004e00085cb0026151c26884a880271cbc36b82eb02ae00242d6800502a608f40c381910b1e0ed40008123030a0d2c01c86af0785000e00084950012000c009872700021cbc0028365082e027400a812315660ef41ee86d2802b054c01340138e4e1cbc00986d70012054c0068009008201340048005081e0ef400c8014801b16b40028129001a231200cc12307ba269200ac0010bd6001439284d70e46016a009c00100121cbc2d680410b96057c00986e50bd6103c23a82d701d5004e0af85ad02a60062006c0010612080412540038002002439785ad02ae0bac0018165001a1b6c0a98191001e0afc2c780150691003600081650e5e16b402085cb082e003437285eb054a01dc0758162801b00041758157000a0d940a981450322003c15f858f05ca02a41a481dd03c6001c09183bd0a1e2512001c0010e5e0bac00485ad000a0d9400180cb0f621a7c0a9814503220d0c0918227069610fc1c74003800200343978009000a004c39a86db09ae000a009c001001a0024397801309ae1b5c001c00105d6055c2d68153030e06442c78343073a0ed41b9801b040a077c15c879b047206ec10980030095004e2d680050d521b6404381870f0a0a341da80df0e05003639782eb001216b40af800d042e0ba418080128033048c20783bd15c611d4039843f02f6062c17d401583c6048c1a5400d8b5a061c1da8153038a0354491800c8013000400480050086101c3e24009802a00cc00480190e5e000418682bb001e0bfc0184019801200cc00c872f006e011408a8431107e1e7c36b40458066002400c82ff006e055c17580450e1e01243724045806610c441f828b02fa0c1c1528677055500de00082ff000a0afc0a98271006e01d419f86f680331cbc02282ff0032066416b85930b060162022c2690e5d00de00082ff000a0afc0a98271069201d419981e2801300cc002899f001200dc14b80450e5e011c359887f026e013a023c2ff0862239c48a86090bd2013c28a8411069a10dc22f4045806e0024397803305fe0a5c186805f03320b5c13e8047027500de0228037009b1acc542870e808b1cbc004803306061e7c0d586d68013011400484bf0ecd) (ReplayFast.packedGroup 4 0x48c163841d0f5a08dc1ea8019000e08c419382f300ba040424b4017801a00143978351001606f409182c7001210743d68237053a0f5444b8823000e08c400780170e6200040bf84d90206017200bc00d0402001420e81230362080c0f789810afe160423d400f8006003a005c00d0002001409182c700160104084872f002a0cec0568547002e1b6411486da802f0004006800502460b1c20e83d50462010408480ad07ae225c04f80f3046e001c0c581a5078e07e44a7400b8016159c00b86e5011600660068001000a048c163841d002a1eb411b88230a0e080c00340178002002c2688017000200341648725000a048c163841d0f5a08dc19d83d5112e001c24382310316100c1b58119034a0e7421b837a802f23540be8001001a09ec0028123058e172c20e87ad046e0f5444b8007046206940e9400b8dae00340028123083a002c0c581930cc1004e0f6819b051d003e160800d000a107409187ad067600ea005c72f02a600340028123058e10741a582fb0462286a002c00f0002005c00284d9001209441968139028e002c0bf84e7033a079a005c00b00d61cc2002c005001f005c0048141119202fc0094005801a024c0078017000a005400084d1049a0cb40a381390e4a101c1cf82430032199a002c00d0002005c007800b00d6))) (q (ReplayFast.packedGroup 3 0x2e00680010006002c42e800f0dca1c3c164872500520af4201801a801f00340008003010a002c148817d09a20a342ce8567011a02541a9812310a61814168851505e206042838725001e00a420185690451003e052800280171b5c006872f00060234042800b05de00443d5400b801a054c001808d012a0d4c0428123051a167430282910a2a05f40c0400380020034002841d02460b1c00581bd000617cc02080f30212005411b833b07aa0f5c44b8823001e02b42838007031e08c42d7809f030205bc0b68513078e08ec02a805702e20adc1dd80d701b1000e000800d00060024005801704a2159c26c81bd000a) (q (ReplayFast.packedGroup 1 0x5f42568013000d001636b800d000200240018085000a002c020872f0126094c26885cb0f0a0b24392800f049a1db41968179022e236c440400f817e) (ReplayFast.packedGroup 0 0x14001808513a600340018085012a0234002800109b2172c14682790522))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470728 : (runProg 6 (evenMask 217) (s2470728,get4 s2470728 0) p2470728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h58 h60 h64 h90 h93 h106 h110 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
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
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470728 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1097 u30 30) u150 150),Z2230,Z3166⟩,⟨(R u65 Z430 65),(R u121 Z1277 121),(R u121 Z2523 121),Z3613⟩,⟨Z652,(R u93 Z1580 93),Z2689,(R u33 Z4036 33)⟩,⟨Z877,Z1866,Z2891,Z877⟩⟩,⟨⟨Z161,(R u7 Z1143 7),Z2267,(R (R Z3233 u64 64) u191 191)⟩,⟨Z512,Z1373,Z2591,Z3941⟩,⟨(R u71 Z736 71),Z1604,Z2780,Z4077⟩,⟨(R (R Z938 u3 3) u17 17),Z2029,(R u121 Z2930 121),(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z285,Z1184,Z2411,Z3298⟩,⟨Z548,(R (R Z1442 u90 90) u124 124),Z2644,Z3968⟩,⟨Z774,Z1653,Z2802,Z4113⟩,⟨Z973,(R u121 (R u106 Z2100 106) 121),(R u121 Z2977 121),Z973⟩⟩,⟨⟨(R u7 Z341 7),Z1217,(R (R Z2458 u64 64) u176 176),Z3373⟩,⟨Z586,(R u93 Z1530 93),Z2660,Z3994⟩,⟨Z801,Z1799,(R Z2856 u103 103),Z4158⟩,⟨Z1020,(R (R (R Z2191 u35 35) u41 41) u171 171),(R u121 Z3038 121),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1115,Z2241,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2541,Z3745⟩,⟨Z681,Z1584,(R Z2699 u124 124),Z4044⟩,⟨Z891,(R u101 Z1891 101),Z2901,Z891⟩⟩,⟨⟨Z181,(R u71 Z1158 71),(R u101 Z2317 101),Z3252⟩,⟨Z523,Z1386,(R (R (R Z2615 u35 35) u49 49) u179 179),Z3948⟩,⟨(R u71 Z745 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2786,(R u33 Z4089 33)⟩,⟨Z947,Z2049,(R u121 Z2934 121),Z947⟩⟩,⟨⟨Z293,Z1195,Z2418,Z3305⟩,⟨(R (R Z571 u28 28) u140 140),(R u93 Z1474 93),Z2648,Z3975⟩,⟨Z780,Z1657,Z2813,Z4143⟩,⟨(R (R Z996 u28 28) u148 148),(R u106 Z2145 106),(R u60 (R u57 Z3000 57) 60),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z363 71),Z1222,Z2467,Z3386⟩,⟨Z596,Z1540,(R u60 Z2664 60),Z4000⟩,⟨Z805,Z1818,Z2862,Z4164⟩,⟨Z1050,Z2201,Z3105,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1124,(R u106 Z2251 106),Z3206⟩,⟨Z477,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3823⟩,⟨(R Z702 u110 110),Z1589,(R u101 Z2742 101),Z4049⟩,⟨Z903,(R u101 Z1932 101),Z2908,Z903⟩⟩,⟨⟨Z185,(R u71 Z1167 71),Z2345,Z3259⟩,⟨Z535,Z1390,(R (R (R Z2620 u35 35) u49 49) u179 179),Z3956⟩,⟨(R u71 Z751 71),Z1635,Z2792,(R u33 Z4099 33)⟩,⟨Z954,Z2054,(R u121 Z2938 121),Z954⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1200,(R Z2429 u103 103),(R Z3312 u124 124)⟩,⟨Z575,(R u93 Z1494 93),(R u60 Z2652 60),Z3980⟩,⟨Z790,Z1751,Z2834,Z4148⟩,⟨Z1002,(R u106 Z2159 106),(R u57 Z3010 57),Z1002⟩⟩,⟨⟨(R u71 Z368 71),Z1226,(R Z2482 u110 110),Z3469⟩,⟨Z629,(R Z1552 u90 90),Z2674,Z4009⟩,⟨(R u65 Z845 65),(R (R Z1843 u35 35) u164 164),(R (R Z2883 u64 64) u184 184),(R u65 Z845 65)⟩,⟨(R u93 Z1058 93),Z2218,(R u121 Z3137 121),(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1128,Z2258,(R Z3210 u110 110)⟩,⟨(R Z487 u90 90),(R (R Z1363 u28 28) u155 155),Z2579,Z3866⟩,⟨(R u7 Z722 7),(R u93 Z1594 93),Z2766,Z4072⟩,⟨(R Z915 u90 90),(R u101 Z1941 101),(R u57 Z2919 57),(R Z915 u90 90)⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1174 71),Z2388,Z3263⟩,⟨(R Z544 u67 67),Z1425,Z2639,Z3961⟩,⟨Z768,Z1642,Z2796,Z4108⟩,⟨(R Z966 u67 67),(R Z2059 u103 103),(R u121 Z2942 121),(R Z966 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1210,(R Z2434 u103 103),Z3352⟩,⟨Z579,(R u93 Z1498 93),(R u60 Z2656 60),Z3987⟩,⟨Z796,(R u106 Z1755 106),Z2843,Z4153⟩,⟨Z1012,(R u106 Z2167 106),(R u57 Z3014 57),Z1012⟩⟩,⟨⟨(R u65 Z415 65),Z1235,Z2486,Z3506⟩,⟨Z638,Z1560,Z2680,Z4013⟩,⟨(R u65 Z853 65),Z1851,Z2887,(R u65 Z853 65)⟩,⟨(R u93 Z1067 93),Z2222,(R u121 (R u93 Z3144 93) 121),(R u93 Z1067 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1105,(R u60 Z2231 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z436,(R u121 (R u93 Z1279 93) 121),(R u121 Z2525 121),Z3689⟩,⟨Z665,(R u93 Z1581 93),Z2692,Z4038⟩,⟨(R u26 Z879 26),Z1868,Z2892,(R u26 Z879 26)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u7 Z1146 7),(R Z2274 u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z519 u3 3) u9 9),Z1374,Z2592,Z3943⟩,⟨(R u71 Z739 71),Z1606,Z2781,Z4078⟩,⟨(R (R Z943 u3 3) u17 17),(R (R Z2034 u38 38) u39 39),(R u121 Z2931 121),(R (R Z943 u3 3) u17 17)⟩⟩,⟨⟨Z287,Z1186,Z2412,Z3299⟩,⟨Z553,(R (R Z1443 u90 90) u124 124),Z2645,Z3972⟩,⟨Z775,Z1654,Z2803,Z4140⟩,⟨(R (R Z991 u28 28) u148 148),(R u121 Z2102 121),(R u121 (R u106 Z2978 106) 121),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z344 7),Z1219,(R (R Z2460 u64 64) u176 176),Z3382⟩,⟨Z593,(R u93 Z1534 93),(R u60 Z2661 60),Z3995⟩,⟨Z802,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2857 u103 103),Z4160⟩,⟨Z1021,(R (R Z2193 u41 41) u171 171),(R u121 Z3039 121),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1120,(R u60 Z2242 60),Z3186⟩,⟨Z467,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2554,Z3754⟩,⟨Z690,Z1585,(R u101 Z2729 101),Z4045⟩,⟨Z894,(R u101 Z1892 101),Z2902,Z894⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R u101 Z2320 101),Z3253⟩,⟨Z525,Z1387,(R (R Z2616 u49 49) u179 179),Z3952⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2788,(R u33 Z4091 33)⟩,⟨Z948,Z2051,(R u121 Z2935 121),Z948⟩⟩,⟨⟨(R Z295 u69 69),Z1196,Z2420,Z3306⟩,⟨(R (R Z572 u28 28) u140 140),(R u93 Z1476 93),(R u60 Z2649 60),Z3976⟩,⟨Z785,Z1658,(R (R Z2830 u39 39) u53 53),Z4145⟩,⟨Z999,(R u106 Z2147 106),(R u60 (R u57 Z3001 57) 60),Z999⟩⟩,⟨⟨(R u71 Z365 71),Z1223,Z2468,Z3388⟩,⟨Z597,Z1541,(R u60 Z2665 60),Z4002⟩,⟨Z809,(R (R (R Z1839 u34 34) u35 35) u164 164),Z2875,Z4167⟩,⟨(R u93 Z1051 93),Z2205,(R u57 Z3106 57),(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1125,(R u106 Z2253 106),(R Z3207 u110 110)⟩,⟨(R u106 Z479 106),Z1341,(R (R (R Z2567 u34 34) u58 58) u178 178),Z3824⟩,⟨(R Z703 u110 110),(R u93 Z1590 93),Z2748,(R u33 Z4065 33)⟩,⟨Z906,(R u101 Z1934 101),Z2909,Z906⟩⟩,⟨⟨Z186,(R u71 Z1169 71),(R (R (R Z2351 u38 38) u42 42) u45 45),Z3260⟩,⟨Z538,Z1391,Z2626,Z3958⟩,⟨Z754,Z1636,Z2793,(R u33 Z4101 33)⟩,⟨Z958,Z2056,(R u121 Z2939 121),Z958⟩⟩,⟨⟨(R u71 Z320 71),Z1202,(R Z2430 u103 103),(R Z3313 u124 124)⟩,⟨Z576,(R u93 Z1495 93),Z2653,Z3982⟩,⟨Z791,(R u106 Z1752 106),Z2837,Z4149⟩,⟨Z1004,(R (R u106 Z2164 106) u110 110),(R u57 Z3011 57),Z1004⟩⟩,⟨⟨(R u71 Z369 71),Z1227,(R Z2483 u110 110),Z3489⟩,⟨(R u93 Z631 93),Z1553,Z2676,Z4010⟩,⟨(R u65 Z847 65),(R (R Z1844 u34 34) u164 164),(R (R Z2884 u64 64) u184 184),(R u65 Z847 65)⟩,⟨(R u93 Z1060 93),Z2219,(R u121 (R u93 Z3138 93) 121),(R u93 Z1060 93)⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1135 7),(R u106 Z2260 106),Z3211⟩,⟨Z493,(R (R Z1364 u28 28) u155 155),Z2588,Z3868⟩,⟨(R u7 Z723 7),(R u93 Z1595 93),Z2768,Z4073⟩,⟨Z917,(R Z1957 u110 110),(R u57 Z2922 57),Z917⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1175 71),Z2389,Z3292⟩,⟨(R Z545 u67 67),Z1426,Z2641,Z3963⟩,⟨Z770,Z1647,Z2797,Z4109⟩,⟨(R Z969 u67 67),(R Z2060 u103 103),(R u121 Z2943 121),(R Z969 u67 67)⟩⟩,⟨⟨Z334,Z1212,Z2435,Z3353⟩,⟨Z581,(R u93 Z1499 93),Z2657,Z3991⟩,⟨Z798,(R u106 Z1756 106),Z2850,Z4154⟩,⟨Z1017,(R (R u106 Z2168 106) u110 110),(R u57 Z3015 57),Z1017⟩⟩,⟨⟨(R u65 Z421 65),(R u57 (R u26 Z1239 26) 57),(R Z2487 u110 110),Z3519⟩,⟨(R u93 Z641 93),Z1562,Z2683,Z4015⟩,⟨Z859,Z1856,Z2888,Z859⟩,⟨(R Z1072 u69 69),Z2223,(R u121 (R u93 Z3149 93) 121),(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1110,(R u60 Z2233 60),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z440,(R u121 (R u93 Z1280 93) 121),(R u121 Z2529 121),Z3694⟩,⟨Z679,(R u93 Z1582 93),(R Z2694 u124 124),Z4042⟩,⟨(R u26 Z882 26),Z1869,Z2895,(R u26 Z882 26)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u7 Z1148 7),(R u101 Z2313 101),Z3244⟩,⟨Z520,Z1378,Z2593,Z3945⟩,⟨(R u71 Z740 71),Z1614,Z2783,(R u33 Z4079 33)⟩,⟨Z944,(R (R Z2035 u38 38) u39 39),(R u121 Z2932 121),Z944⟩⟩,⟨⟨Z288,Z1191,Z2414,Z3300⟩,⟨Z557,(R (R Z1444 u90 90) u124 124),Z2646,Z3973⟩,⟨Z777,Z1655,Z2806,Z4141⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 Z2106 121),(R u121 (R u106 Z2980 106) 121),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z361 71),Z1220,(R (R Z2461 u64 64) u176 176),Z3384⟩,⟨Z594,(R u93 Z1535 93),(R u60 Z2662 60),Z3997⟩,⟨Z803,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2858 u103 103),Z4161⟩,⟨Z1022,(R (R (R Z2194 u35 35) u41 41) u171 171),(R u121 Z3040 121),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1121,(R u60 Z2243 60),Z3199⟩,⟨(R u106 Z470 106),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3756⟩,⟨Z699,Z1586,(R u101 Z2736 101),Z4046⟩,⟨Z897,(R u101 Z1901 101),Z2906,Z897⟩⟩,⟨⟨Z183,(R u71 Z1163 71),(R u101 Z2322 101),Z3257⟩,⟨Z526,Z1388,(R (R (R Z2618 u35 35) u49 49) u179 179),Z3953⟩,⟨(R u71 Z748 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2790,(R u33 Z4093 33)⟩,⟨Z950,Z2052,(R u121 Z2936 121),Z950⟩⟩,⟨⟨(R Z296 u69 69),Z1197,Z2424,Z3310⟩,⟨Z573,(R u93 Z1489 93),Z2650,Z3978⟩,⟨Z787,(R u106 Z1749 106),(R (R Z2832 u39 39) u53 53),Z4146⟩,⟨Z1000,(R u106 Z2152 106),(R u60 (R u57 Z3002 57) 60),Z1000⟩⟩,⟨⟨(R u71 Z366 71),Z1224,Z2470,Z3415⟩,⟨Z598,Z1542,Z2666,(R u33 Z4003 33)⟩,⟨(R u65 Z840 65),(R (R (R Z1840 u34 34) u35 35) u164 164),(R (R Z2880 u64 64) u184 184),(R u65 Z840 65)⟩,⟨(R u93 Z1054 93),Z2214,(R u121 Z3132 121),(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1126,Z2254,(R Z3208 u110 110)⟩,⟨(R u106 Z481 106),Z1358,Z2568,Z3825⟩,⟨(R Z704 u110 110),(R u93 Z1591 93),Z2753,Z4067⟩,⟨Z909,(R u101 Z1937 101),Z2910,Z909⟩⟩,⟨⟨Z187,(R u71 Z1171 71),(R (R (R Z2354 u38 38) u42 42) u45 45),Z3261⟩,⟨(R Z540 u67 67),Z1392,Z2630,Z3959⟩,⟨Z758,Z1639,Z2794,Z4106⟩,⟨Z961,Z2057,(R u121 Z2940 121),Z961⟩⟩,⟨⟨(R u71 Z321 71),Z1205,(R Z2432 u103 103),(R Z3315 u124 124)⟩,⟨Z577,(R u93 Z1496 93),Z2654,Z3984⟩,⟨Z794,(R u106 Z1753 106),Z2839,Z4151⟩,⟨Z1006,(R (R u106 Z2165 106) u110 110),(R u57 Z3012 57),Z1006⟩⟩,⟨⟨(R u71 Z370 71),Z1228,(R Z2484 u110 110),Z3501⟩,⟨(R u93 Z635 93),Z1558,Z2677,Z4011⟩,⟨(R u65 Z849 65),Z1845,(R (R Z2885 u64 64) u184 184),(R u65 Z849 65)⟩,⟨Z1062,Z2220,(R u121 Z3142 121),Z1062⟩⟩⟩,⟨⟨⟨Z159,(R u7 Z1137 7),(R u106 Z2262 106),Z3231⟩,⟨Z500,(R (R Z1365 u28 28) u155 155),Z2589,Z3939⟩,⟨(R u7 Z725 7),Z1597,Z2771,Z4074⟩,⟨Z924,Z2011,(R u57 Z2925 57),Z924⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z1177,(R (R Z2408 u39 39) u45 45),Z3293⟩,⟨Z546,Z1428,Z2642,Z3965⟩,⟨Z771,Z1649,Z2798,Z4110⟩,⟨Z970,(R u121 (R u106 Z2093 106) 121),(R u121 Z2944 121),Z970⟩⟩,⟨⟨(R u7 Z339 7),Z1213,Z2439,Z3357⟩,⟨Z583,(R u93 Z1528 93),(R u60 Z2658 60),Z3992⟩,⟨Z799,(R u106 Z1758 106),(R Z2853 u103 103),Z4156⟩,⟨Z1018,(R (R u106 Z2169 106) u110 110),(R u121 Z3036 121),Z1018⟩⟩,⟨⟨(R u65 Z424 65),(R u121 (R u93 Z1274 93) 121),(R u121 Z2516 121),Z3545⟩,⟨(R u93 Z644 93),Z1563,Z2685,Z4016⟩,⟨Z864,Z1858,Z2889,Z864⟩,⟨Z1076,Z2228,(R u121 (R u93 Z3150 93) 121),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1112,(R u60 Z2240 60),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z452 26),(R u26 Z1296 26),(R u121 Z2532 121),Z3743⟩,⟨Z680,(R u93 Z1583 93),(R Z2698 u124 124),Z4043⟩,⟨(R (R Z887 u2 2) u17 17),Z1870,Z2897,(R (R Z887 u2 2) u17 17)⟩⟩,⟨⟨Z179,(R u7 Z1149 7),(R u101 Z2316 101),Z3247⟩,⟨Z522,Z1384,Z2594,(R u33 Z3946 33)⟩,⟨(R u71 Z742 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2784,(R u33 Z4087 33)⟩,⟨Z945,Z2048,(R u121 Z2933 121),Z945⟩⟩,⟨⟨Z290,Z1193,Z2415,Z3304⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1446 u90 90) u124 124),Z2647,Z3974⟩,⟨Z778,Z1656,Z2811,Z4142⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2109 121),Z2999,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z362 71),Z1221,Z2466,Z3385⟩,⟨Z595,(R u93 Z1536 93),Z2663,Z3998⟩,⟨Z804,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2859,Z4163⟩,⟨(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53),(R (R Z2195 u35 35) u171 171),(R u121 Z3041 121),(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1123,(R u106 Z2250 106),(R Z3205 u110 110)⟩,⟨(R u106 Z473 106),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3811⟩,⟨(R Z701 u110 110),Z1588,(R u101 Z2740 101),Z4048⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2907,Z902⟩⟩,⟨⟨Z184,(R u71 Z1165 71),(R Z2325 u110 110),Z3258⟩,⟨Z529,Z1389,(R (R Z2619 u35 35) u179 179),Z3954⟩,⟨(R u71 Z749 71),Z1634,Z2791,(R u33 Z4095 33)⟩,⟨Z952,Z2053,(R u121 Z2937 121),Z952⟩⟩,⟨⟨(R Z298 u69 69),Z1199,Z2427,(R Z3311 u124 124)⟩,⟨Z574,(R u93 Z1490 93),Z2651,Z3979⟩,⟨Z788,Z1750,Z2833,Z4147⟩,⟨Z1001,(R u106 Z2158 106),(R u60 (R u57 Z3003 57) 60),Z1001⟩⟩,⟨⟨(R u71 Z367 71),Z1225,Z2471,Z3427⟩,⟨(R u93 Z628 93),Z1546,(R u60 Z2667 60),Z4005⟩,⟨(R u65 Z843 65),(R (R (R Z1842 u34 34) u35 35) u164 164),(R (R Z2881 u64 64) u184 184),(R u65 Z843 65)⟩,⟨Z1056,Z2217,(R u121 Z3136 121),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1127,Z2256,(R Z3209 u110 110)⟩,⟨(R u106 Z484 106),(R (R Z1362 u28 28) u155 155),Z2578,Z3854⟩,⟨(R u7 Z713 7),(R u93 Z1592 93),Z2764,Z4071⟩,⟨(R Z911 u90 90),(R u101 Z1938 101),Z2911,(R Z911 u90 90)⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1172 71),Z2382,Z3262⟩,⟨(R Z541 u67 67),Z1393,Z2636,Z3960⟩,⟨Z764,Z1641,Z2795,Z4107⟩,⟨(R Z964 u67 67),(R Z2058 u103 103),(R u121 Z2941 121),(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z330 71),Z1209,(R Z2433 u103 103),(R Z3316 u124 124)⟩,⟨Z578,(R u93 Z1497 93),(R u60 Z2655 60),(R u33 Z3985 33)⟩,⟨Z795,Z1754,Z2841,Z4152⟩,⟨Z1009,(R (R u106 Z2166 106) u110 110),(R u57 Z3013 57),Z1009⟩⟩,⟨⟨Z386,Z1231,(R Z2485 u110 110),Z3505⟩,⟨(R u93 Z637 93),Z1559,Z2679,Z4012⟩,⟨(R u65 Z851 65),Z1846,Z2886,(R u65 Z851 65)⟩,⟨(R u93 Z1064 93),Z2221,(R u121 Z3143 121),(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨Z160,(R u7 Z1139 7),(R u106 Z2264 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z503,(R (R Z1366 u28 28) u155 155),Z2590,Z3940⟩,⟨(R u71 Z733 71),Z1598,(R (R Z2776 u38 38) u53 53),Z4075⟩,⟨Z926,Z2028,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),Z926⟩⟩,⟨⟨Z284,Z1182,Z2409,Z3294⟩,⟨Z547,Z1437,Z2643,(R u33 Z3966 33)⟩,⟨Z772,Z1652,Z2799,Z4112⟩,⟨Z971,(R u121 (R u106 Z2096 106) 121),(R u121 Z2945 121),Z971⟩⟩,⟨⟨(R u7 Z340 7),Z1215,(R (R Z2456 u64 64) u176 176),Z3372⟩,⟨Z584,(R u93 Z1529 93),Z2659,Z3993⟩,⟨Z800,(R Z1761 u97 97),(R Z2855 u103 103),Z4157⟩,⟨Z1019,Z2170,(R u121 Z3037 121),Z1019⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z1276 121),(R u121 Z2519 121),Z3610⟩,⟨(R Z647 u69 69),(R Z1579 u29 29),Z2686,Z4035⟩,⟨(R u26 Z875 26),Z1865,Z2890,(R u26 Z875 26)⟩,⟨Z1089,(R u60 Z2229 60),Z3158,Z1089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470728 ok2470728)
