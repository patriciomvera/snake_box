import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2475429 : Store4 := (node (node (node (node (node (lf 155653) (lf 102816082649251) (lf 123709890978005) (lf 3211631)) (node (lf 9731940489) (lf 12282290327) (lf 131407143297191) (lf 9731940489)) (node (lf 7969822186296669536392) (lf 1630279) (lf 140203773485287) (lf 7969822186296669536392)) (node (lf 2886000675) (lf 46734814781461) (lf 3326211) (lf 2886000675))) (node (node (lf 10000343173) (lf 1062944631225090188) (lf 12913153249393756520478) (lf 105564391079976)) (node (lf 10403111059) (lf 483373) (lf 57731139051561) (lf 10403111059)) (node (lf 87971266199692) (lf 119310502109321) (lf 1007667) (lf 87971266199692)) (node (lf 95119098552483) (lf 122060220711062) (lf 3244315) (lf 95119098552483))) (node (node (lf 40134926082057) (lf 26941055115281) (lf 436900846807679008) (lf 109963377180726)) (node (lf 47830433718291) (lf 17114292383) (lf 8255299691) (lf 47830433718291)) (node (lf 1302679) (lf 7315497029) (lf 7986667575) (lf 1302679)) (node (lf 56628540137507) (lf 6510288969) (lf 3211569) (lf 56628540137507))) (node (node (lf 11610988677) (lf 106114751733905) (lf 59930162520101) (lf 126457259802696)) (node (lf 963857191877664914) (lf 55530505183301) (lf 15906726061) (lf 963857191877664914)) (node (lf 106113677910169) (lf 14027432137) (lf 69826908110942) (lf 106113677910169)) (node (lf 468400752277372964) (lf 1008925627771322520) (lf 3195211) (lf 468400752277372964)))) (node (node (node (lf 1204357) (lf 3020251173) (lf 15101305045) (lf 3252619)) (node (lf 14026940553) (lf 101717107875993) (lf 127558852591782) (lf 14026940553)) (node (lf 1270064574955216914) (lf 179227241136199) (lf 1153052362330144976) (lf 1270064574955216914)) (node (lf 11476983971) (lf 414379549934518292) (lf 3211535) (lf 11476983971))) (node (node (lf 13221601413) (lf 7449485359) (lf 140202833862871) (lf 1409068)) (node (lf 46730922074117) (lf 12953542831) (lf 128108608659625) (lf 46730922074117)) (node (lf 120956615032972) (lf 8560262138234951729288) (lf 549504032302579762) (lf 120956615032972)) (node (lf 125905692598437) (lf 5973401685) (lf 3326241) (lf 125905692598437))) (node (node (lf 92919001325701) (lf 97318524526761) (lf 9445746397716005191888) (lf 109963645616186)) (node (lf 10256632915856673923090) (lf 1144019870683611294) (lf 15906726059) (lf 10256632915856673923090)) (node (lf 35736342749209) (lf 15906513101) (lf 1007675) (lf 35736342749209)) (node (lf 96218610196643) (lf 123709622509781) (lf 3277117) (lf 96218610196643))) (node (node (lf 1302673) (lf 3959873587) (lf 468429893160960036) (lf 126458065109076)) (node (lf 396334361072549908) (lf 55531042086981) (lf 15906480301) (lf 396334361072549908)) (node (lf 12953329817) (lf 15101206729) (lf 17249067201) (lf 12953329817)) (node (lf 128104447402149) (lf 14832853147) (lf 3342667) (lf 128104447402149)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 1826911) (lf 102264782405656)) (node (lf 1204243) (lf 101717040758936) (lf 7047274597) (lf 1204243)) (node (lf 12550627475) (lf 15436792007) (lf 1153052362061512880) (lf 12550627475)) (node (lf 55528088969251) (lf 4353854988144777773126) (lf 3326223) (lf 55528088969251))) (node (node (lf 7231862348606289805445) (lf 1433771) (lf 1144036915530088606) (lf 1638472)) (node (lf 117108257235091) (lf 12953510047) (lf 15638241481) (lf 117108257235091)) (node (lf 6375596059) (lf 1794253) (lf 974951) (lf 6375596059)) (node (lf 1368103) (lf 5973401673) (lf 3309861) (lf 1368103))) (node (node (lf 110511187435657) (lf 11879702697) (lf 9445746397715736690848) (lf 139650460008506)) (node (lf 100615582834835) (lf 12953526449) (lf 7315742821) (lf 100615582834835)) (node (lf 53328528744465) (lf 14832738445) (lf 893021) (lf 53328528744465)) (node (lf 127005338443943) (lf 123709622509721) (lf 3227973) (lf 127005338443943))) (node (node (lf 1187857) (lf 1499191) (lf 15906676933) (lf 126458199326806)) (node (lf 119307817394327) (lf 117111747322053) (lf 69826438324271) (lf 119307817394327)) (node (lf 15101075617) (lf 1008921229187940496) (lf 3162371) (lf 15101075617)) (node (lf 8560118005452542083208) (lf 53332555817045) (lf 3227987) (lf 8560118005452542083208)))) (node (node (node (lf 2483200005) (lf 792728653582860428) (lf 53332690001951) (lf 123155503644696)) (node (lf 5570224147) (lf 12550758555) (lf 7047274537) (lf 5570224147)) (node (lf 120409073868947) (lf 3837319124235667931144) (lf 974931) (lf 120409073868947)) (node (lf 55528088969221) (lf 122060287959238) (lf 3211543) (lf 55528088969221))) (node (node (lf 40134925950981) (lf 1958063) (lf 53332690051105) (lf 1867876)) (node (lf 14295408773) (lf 12550856879) (lf 1049465172316979368) (lf 14295408773)) (node (lf 14966595743) (lf 5436448837) (lf 8523800663) (lf 14966595743)) (node (lf 30239724216359) (lf 53332287332377) (lf 3309863) (lf 30239724216359))) (node (node (lf 900812294115631236) (lf 11879686313) (lf 6778806307) (lf 126456722931776)) (node (lf 118209782161559) (lf 17248559265) (lf 7315693613) (lf 118209782161559)) (node (lf 10625756950164884619280) (lf 53331750395977) (lf 572024230805094494) (lf 10625756950164884619280)) (node (lf 819750800968704162) (lf 119311307448473) (lf 3211591) (lf 819750800968704162))) (node (node (lf 3288604689) (lf 64874877435926) (lf 61029808136231) (lf 3288604689)) (node (lf 119309428007049) (lf 125908377182341) (lf 16040943847) (lf 119309428007049)) (node (lf 123708011454609) (lf 6107619411) (lf 3252619) (lf 123708011454609)) (node (lf 10994736874783114616866) (lf 6510321749) (lf 3211615) (lf 10994736874783114616866))))) (node (node (node (node (lf 286725) (lf 1053937981860438178) (lf 15101305051) (lf 3285391)) (node (lf 10805715085) (lf 101167352037526) (lf 130857454854342) (lf 10805715085)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 1144045712696983726) (lf 7969822190145161576584)) (node (lf 3615787041520735256611) (lf 414379549934633028) (lf 3350935) (lf 3615787041520735256611))) (node (node (lf 11074084997) (lf 1062946280693858444) (lf 123710025195735) (lf 109962437656616)) (node (lf 84672462880915) (lf 532525) (lf 7047028777) (lf 84672462880915)) (node (lf 990879889287708812) (lf 8560262142083443769540) (lf 811091) (lf 990879889287708812)) (node (lf 125905424130211) (lf 1777753) (lf 3277083) (lf 125905424130211))) (node (node (lf 9740205152083120300036) (lf 35737416572945) (lf 436899747296051232) (lf 116560447045686)) (node (lf 30238650343447) (lf 17114259631) (lf 7449960491) (lf 30238650343447)) (node (lf 14966579351) (lf 7315628109) (lf 1040507) (lf 14966579351)) (node (lf 56628540203047) (lf 53332287234073) (lf 3309873) (lf 56628540203047))) (node (node (lf 13758734477) (lf 12953460905) (lf 59930162274341) (lf 139651399532616)) (node (lf 963870386419851410) (lf 55531042054213) (lf 130307900350637) (lf 963870386419851410)) (node (lf 123705863954585) (lf 15101206733) (lf 17114718431) (lf 123705863954585)) (node (lf 468396903785332744) (lf 1794139) (lf 3244363) (lf 468396903785332744)))) (node (node (node (lf 1335429) (lf 3288703013) (lf 15101305037) (lf 3187075)) (node (lf 14027071633) (lf 106115288604825) (lf 1071984270166769830) (lf 14027071633)) (node (lf 1270064576834289691) (lf 127008023060679) (lf 1153052362330144944) (lf 1270064576834289691)) (node (lf 93469629776035) (lf 990910679573102740) (lf 3244303) (lf 93469629776035))) (node (node (lf 11074183301) (lf 7449468971) (lf 140202833862815) (lf 1490998)) (node (lf 1243006692703223812) (lf 12953542815) (lf 15638257865) (lf 1243006692703223812)) (node (lf 120957017686156) (lf 8560262142083443769480) (lf 1876181) (lf 120957017686156)) (node (lf 125905424130181) (lf 48934106603545) (lf 3178789) (lf 125905424130181))) (node (node (lf 110511187370117) (lf 106114751783085) (lf 8302034753247350751392) (lf 116560715481146)) (node (lf 10256777031044749778962) (lf 1581121) (lf 16040943787) (lf 10256777031044749778962)) (node (lf 53328528793625) (lf 14832738501) (lf 8523833451) (lf 53328528793625)) (node (lf 100616656707747) (lf 119311441764553) (lf 3326269) (lf 100616656707747))) (node (node (lf 1433745) (lf 3691405347) (lf 486444291670442020) (lf 139652204838996)) (node (lf 396334361072549896) (lf 55531042021381) (lf 130307497500845) (lf 396334361072549896)) (node (lf 15100813465) (lf 123709085524113) (lf 141304358772929) (lf 15100813465)) (node (lf 6789194545579406164104) (lf 14967070875) (lf 3178833) (lf 6789194545579406164104)))) (node (node (node (lf 1409359877) (lf 7315234829) (lf 53332690034775) (lf 109961363914776)) (node (lf 1543675923) (lf 105565532782744) (lf 57731273498697) (lf 1543675923)) (node (lf 14698111123) (lf 1646665) (lf 1153051262549885104) (lf 14698111123)) (node (lf 55528357404707) (lf 4353854988144777773078) (lf 3195157) (lf 55528357404707))) (node (node (lf 1122313) (lf 16040452267) (lf 1843297) (lf 1736788)) (node (lf 14295408787) (lf 17114341559) (lf 15638241449) (lf 14295408787)) (node (lf 6375596055) (lf 1925325) (lf 974935) (lf 6375596055)) (node (lf 25841275035683) (lf 48934106505241) (lf 3326245) (lf 25841275035683))) (node (node (lf 110512261177481) (lf 12953460911) (lf 9445746396616225063072) (lf 109964048269376)) (node (lf 118207768879251) (lf 12953526433) (lf 59930565189677) (lf 118207768879251)) (node (lf 53330676293657) (lf 15906480269) (lf 8188166236) (lf 53330676293657)) (node (lf 127005875314855) (lf 119311441666201) (lf 3260741) (lf 127005875314855))) (node (node (lf 2214731785) (lf 30239992635415) (lf 1062977070777794724) (lf 2214731785)) (node (lf 119307280507017) (lf 125907840344261) (lf 69826438291503) (lf 119307280507017)) (node (lf 106113677861009) (lf 5839167571) (lf 3187075) (lf 106113677861009)) (node (lf 8560118009301034123400) (lf 6510321755) (lf 3277139) (lf 8560118009301034123400)))) (node (node (node (lf 4630683653) (lf 1062946280693907620) (lf 69825498701855) (lf 1376296)) (node (lf 3025491222364862709779) (lf 12550750362) (lf 57731273269289) (lf 3025491222364862709779)) (node (lf 981886983952621714) (lf 3837319128084159971336) (lf 974899) (lf 981886983952621714)) (node (lf 55528357404677) (lf 122060287959190) (lf 3277079) (lf 55528357404677))) (node (node (lf 22541666230281) (lf 1450033) (lf 53332689952801) (lf 1884262)) (node (lf 954846693886673028) (lf 12550856863) (lf 1925227) (lf 954846693886673028)) (node (lf 10671579287) (lf 6241787981) (lf 8523800631) (lf 10671579287)) (node (lf 56628003282983) (lf 5973385289) (lf 3195179) (lf 56628003282983))) (node (node (lf 9731940485) (lf 106114751766673) (lf 6913024035) (lf 116561655005256)) (node (lf 100615985488019) (lf 1153027619828400288) (lf 7315497005) (lf 100615985488019)) (node (lf 10805829785) (lf 53331750395921) (lf 69827176611950) (lf 10805829785)) (node (lf 1035927981531652258) (lf 123709622395033) (lf 3227975) (lf 1035927981531652258))) (node (node (lf 5436088337) (lf 531454995955236886) (lf 4353927054535982596166) (lf 5436088337)) (node (lf 6789122479188201341064) (lf 954875284611965060) (lf 17114718443) (lf 6789122479188201341064)) (node (lf 1335331) (lf 5839151123) (lf 3260675) (lf 1335331)) (node (lf 102816082665643) (lf 6510321741) (lf 3277151) (lf 102816082665643))))) (node (node (node (node (lf 286739) (lf 1053944579064422562) (lf 14832853205) (lf 3309935)) (node (lf 14026940557) (lf 106115288719529) (lf 130857454854310) (lf 14026940557)) (node (lf 7969822190145161560200) (lf 179226167279687) (lf 15906709681) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 414379549934632980) (lf 3326217) (lf 11208532131))) (node (node (lf 13221568645) (lf 1433647) (lf 140202833862875) (lf 117659019165736)) (node (lf 1220629) (lf 173727132631084) (lf 15638257893) (lf 1220629)) (node (lf 120957017735316) (lf 7969930299079227113608) (lf 811059) (lf 120957017735316)) (node (lf 125905692565667) (lf 53332287348821) (lf 3326235) (lf 125905692565667))) (node (node (lf 84122371432581) (lf 11215841098488869093392) (lf 123710025212113) (lf 117659958689846)) (node (lf 47832447000599) (lf 17114259615) (lf 4501501009324950700074) (lf 47832447000599)) (node (lf 1826975) (lf 14027432133) (lf 1007723) (lf 1826975)) (node (lf 10846928735012546469922) (lf 6510288921) (lf 3195197) (lf 10846928735012546469922))) (node (node (lf 918828891648401540) (lf 11879653521) (lf 486445941139456068) (lf 117661971955796)) (node (lf 1253401) (lf 46734143692805) (lf 15906676941) (lf 1253401)) (node (lf 123708011454623) (lf 123709085556881) (lf 140754603065566) (lf 123708011454623)) (node (lf 468400752277372936) (lf 6376104027) (lf 3260747) (lf 468400752277372936)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 14832804045) (lf 3219847)) (node (lf 14027202705) (lf 105565532897448) (lf 130857387475110) (lf 14027202705)) (node (lf 10671579283) (lf 14362935495) (lf 1071986469257216176) (lf 10671579283)) (node (lf 1351717) (lf 1761367) (lf 3260687) (lf 1351717))) (node (node (lf 13221666949) (lf 7449468967) (lf 1144037465621479582) (lf 1523770)) (node (lf 1243039678052057092) (lf 17114341563) (lf 15638257833) (lf 1243039678052057092)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 1867988) (lf 6375612447)) (node (lf 125905692565637) (lf 6510288983) (lf 3227941) (lf 125905692565637))) (node (node (lf 110512261111941) (lf 11879702701) (lf 9445746397716005191840) (lf 117660227125306)) (node (lf 10256777044239291965458) (lf 4362477601) (lf 130857723322538) (lf 10256777044239291965458)) (node (lf 53330676293663) (lf 13758931085) (lf 8523833435) (lf 53330676293663)) (node (lf 127004935774371) (lf 119311441764505) (lf 3350935) (lf 127004935774371))) (node (node (lf 1433759) (lf 3691405331) (lf 486445941139210276) (lf 123159664394326)) (node (lf 396334361072533512) (lf 11953868503918762827780) (lf 1957999) (lf 396334361072533512)) (node (lf 12953329809) (lf 14027399313) (lf 17248821441) (lf 12953329809)) (node (lf 8560118009301034123428) (lf 122060556427418) (lf 3211601) (lf 8560118009301034123428)))) (node (node (node (lf 2483101701) (lf 97318390243469) (lf 69825498701915) (lf 116558433779736)) (node (lf 5570207763) (lf 1531963) (lf 57731273498665) (lf 5570207763)) (node (lf 14698373275) (lf 44535120437257) (lf 1007735) (lf 14698373275)) (node (lf 24741763391493) (lf 4353827965996922093590) (lf 3277077) (lf 24741763391493))) (node (node (lf 22541666164741) (lf 1433767) (lf 53332690051161) (lf 1753174)) (node (lf 10268876933) (lf 17114341551) (lf 128108474212521) (lf 10268876933)) (node (lf 423355959239458838) (lf 1925339) (lf 974903) (lf 423355959239458838)) (node (lf 30239321546787) (lf 53332287332425) (lf 3211559) (lf 30239321546787))) (node (node (lf 110512261243017) (lf 106114751766697) (lf 6913040483) (lf 117660629778496)) (node (lf 100615985504407) (lf 17248559289) (lf 7315742765) (lf 100615985504407)) (node (lf 53330676293649) (lf 8707854109071898083468) (lf 2089087) (lf 53330676293649)) (node (lf 127005875298467) (lf 123709622493385) (lf 3342661) (lf 127005875298467))) (node (node (lf 3288473609) (lf 30239925518358) (lf 1892455) (lf 3288473609)) (node (lf 119309428007061) (lf 117111478853765) (lf 1648378493627318318) (lf 119309428007061)) (node (lf 123705863905425) (lf 6107603027) (lf 3195139) (lf 123705863905425)) (node (lf 8560118009301034107016) (lf 6241869909) (lf 3342675) (lf 8560118009301034107016)))) (node (node (node (lf 4630814725) (lf 8707655931444491223180) (lf 69825364451415) (lf 100066832859176)) (node (lf 10134659219) (lf 4362559533) (lf 7047258185) (lf 10134659219)) (node (lf 10805797005) (lf 3837319128084159954952) (lf 1007715) (lf 10805797005)) (node (lf 10773096719422698307588) (lf 118761685827734) (lf 3326231) (lf 10773096719422698307588))) (node (node (lf 40133852274697) (lf 26941189365801) (lf 436900847076180048) (lf 2080894)) (node (lf 1237015) (lf 17114292407) (lf 7449976939) (lf 1237015)) (node (lf 1302683) (lf 7315529805) (lf 7986798679) (lf 1302683)) (node (lf 56628540153895) (lf 48933972287513) (lf 3326251) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 12953460909) (lf 1876069) (lf 117661166649416)) (node (lf 118209782145171) (lf 1613893) (lf 13429720636300764741676) (lf 118209782145171)) (node (lf 12953329823) (lf 53331750363153) (lf 69827176611934) (lf 12953329823)) (node (lf 1384489) (lf 1008925627905638600) (lf 3342663) (lf 1384489))) (node (node (lf 5436219409) (lf 64874877337622) (lf 4353927054535982596134) (lf 5436219409)) (node (lf 7969714099905612644488) (lf 1026932878649892996) (lf 17114718439) (lf 7969714099905612644488)) (node (lf 2617548835) (lf 12470404365078758055954) (lf 3285391) (lf 2617548835)) (node (lf 102815948431523) (lf 6241820749) (lf 3318163) (lf 102815948431523))))) (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 123709890928845) (lf 3342703)) (node (lf 11879456905) (lf 106115288719513) (lf 1071984270166769830) (lf 11879456905)) (node (lf 1269787) (lf 179227241021511) (lf 17248886993) (lf 1269787)) (node (lf 11476967587) (lf 396363501956268052) (lf 3162383) (lf 11476967587))) (node (node (lf 10000375941) (lf 3288719399) (lf 123710025195679) (lf 126455112319016)) (node (lf 46730922074131) (lf 12953542839) (lf 128108608659657) (lf 46730922074131)) (node (lf 120957017735308) (lf 8560226109437932765320) (lf 679987) (lf 120957017735308)) (node (lf 95119098552453) (lf 48934106603593) (lf 3178785) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 11215908654132681342992) (lf 141302345474257) (lf 105565599039546)) (node (lf 47832447049751) (lf 1144019870952046750) (lf 16040960235) (lf 47832447049751)) (node (lf 1318945) (lf 14832771277) (lf 1007707) (lf 1318945)) (node (lf 10847144907794660253730) (lf 5973286937) (lf 3244349) (lf 10847144907794660253730))) (node (node (lf 148437157003280) (lf 12953460881) (lf 486445941139456036) (lf 123159530176596)) (node (lf 18143619751945) (lf 55530236715013) (lf 15906676909) (lf 18143619751945)) (node (lf 10805780625) (lf 14027432081) (lf 17249067233) (lf 10805780625)) (node (lf 468400752277356552) (lf 14967087323) (lf 3293515) (lf 468400752277356552)))) (node (node (node (lf 10872832132) (lf 3020201997) (lf 1008927827197329612) (lf 1245208)) (node (lf 7674638256168252833928) (lf 105565532897432) (lf 1908841) (lf 7674638256168252833928)) (node (lf 12550660251) (lf 15436677319) (lf 1153052362329948336) (lf 12550660251)) (node (lf 24741763391523) (lf 52232641372183) (lf 3293455) (lf 24741763391523))) (node (node (lf 13221798021) (lf 11745452199) (lf 1144037465621446814) (lf 1572928)) (node (lf 10268876947) (lf 12953510063) (lf 128108608430249) (lf 10268876947)) (node (lf 2080595991) (lf 181426532859980) (lf 1040503) (lf 2080595991)) (node (lf 1026913085091496068) (lf 53332287348761) (lf 3260709) (lf 1026913085091496068))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 9445746397716005126304) (lf 123157785346106)) (node (lf 87421443301523) (lf 4362469408) (lf 1941613) (lf 87421443301523)) (node (lf 35736342700049) (lf 15906611405) (lf 8523833403) (lf 35736342700049)) (node (lf 100617059377319) (lf 123709622509769) (lf 3178821) (lf 100617059377319))) (node (node (lf 11678236816) (lf 3959840803) (lf 15638241445) (lf 125358687682646)) (node (lf 119307280507029) (lf 11953940561512800755716) (lf 69826438324327) (lf 119307280507029)) (node (lf 15100813457) (lf 15101206673) (lf 141304291655872) (lf 15100813457)) (node (lf 8560081976655523119240) (lf 1810525) (lf 3342673) (lf 8560081976655523119240)))) (node (node (node (lf 4630585349) (lf 130303739076749) (lf 69825498701911) (lf 117657945423896)) (node (lf 3422740499) (lf 549471593488007194) (lf 7047274569) (lf 3422740499)) (node (lf 102815008776339) (lf 3837319128084159971396) (lf 974947) (lf 102815008776339)) (node (lf 55528357437477) (lf 4353854988144777674774) (lf 3326229) (lf 55528357437477))) (node (node (lf 40133852209157) (lf 16040452263) (lf 53332690051153) (lf 1835104)) (node (lf 14295441557) (lf 17114341535) (lf 15638012073) (lf 14295441557)) (node (lf 1319071) (lf 15705260236) (lf 8523800679) (lf 1319071)) (node (lf 56627600613411) (lf 6510288981) (lf 3227943) (lf 56627600613411))) (node (node (lf 900803498022609028) (lf 97318390276241) (lf 7181475939) (lf 125357211287616)) (node (lf 118208171548823) (lf 17248559281) (lf 7315693645) (lf 118208171548823)) (node (lf 10625612834976808763408) (lf 1712209) (lf 69827243663455) (lf 10625612834976808763408)) (node (lf 127005875364007) (lf 123709622493337) (lf 3162439) (lf 127005875364007))) (node (node (lf 5435957257) (lf 64874877435942) (lf 61029808365639) (lf 5435957257)) (node (lf 119309428072601) (lf 125907571875973) (lf 1648386740300103726) (lf 119309428072601)) (node (lf 123708011454617) (lf 5704933395) (lf 3227907) (lf 123708011454617)) (node (lf 1400875) (lf 53332555767885) (lf 3277149) (lf 1400875)))) (node (node (node (lf 9463472261) (lf 1062946280693907596) (lf 69825364418591) (lf 102265856147496)) (node (lf 10403094675) (lf 532539) (lf 7047258153) (lf 10403094675)) (node (lf 14832279693) (lf 110514274869385) (lf 1007699) (lf 14832279693)) (node (lf 88255274378863047984037892) (lf 999917878962077846) (lf 3195163) (lf 88255274378863047984037892))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 436900847076180000) (lf 105565330604086)) (node (lf 30238247673875) (lf 17114292399) (lf 7449960547) (lf 30238247673875)) (node (lf 14966579355) (lf 6241755205) (lf 7986798647) (lf 14966579355)) (node (lf 30239724199971) (lf 5973385241) (lf 3178801) (lf 30239724199971))) (node (node (lf 11611021453) (lf 11879686289) (lf 59930162520133) (lf 125357748158536)) (node (lf 819742003801809042) (lf 46734412161093) (lf 15906726117) (lf 819742003801809042)) (node (lf 15100813471) (lf 1513254010118275088) (lf 69827176546398) (lf 15100813471)) (node (lf 22542605918217) (lf 977398781112287384) (lf 3162443) (lf 22542605918217))) (node (node (lf 2951695242168969035784) (lf 531454995955236886) (lf 4353900032388126785574) (lf 2951695242168969035784)) (node (lf 7969822190145161576596) (lf 1026937276964839556) (lf 16040911023) (lf 7969822190145161576596)) (node (lf 3422855203) (lf 1744981) (lf 3293443) (lf 3422855203)) (node (lf 129205167038635) (lf 12839366271999406669900) (lf 3178861) (lf 129205167038635))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199e33283ad0ccd 0x10641c9852704f1 0x149413b40c7818e 0x19d60de847d0ce7) (w 0x19de25681d303e5 0x19e60b7815f00dd 0x9142c3860b0b7d 0xa2c16d45bf80ce)) (q (w 0x1c2c185808cf7 0x15dc30485e28b03 0x9e233ec007065e 0x15e42bb467f817a) (w 0x16222bcc0070aef 0x1c03385750c1a 0x1a0e0cb84668d03 0x17c111468588aa))) (q (q (w 0x87c0c382048d0f 0x14fc33a46898446 0x1a2e0de82768ceb 0x1642346c18903b5) (w 0x17742c1c0670b06 0x198624c86608b23 0x97c11180850a25 0x4f41f6408589ce)) (q (w 0x1a4620885588d1f 0x382349c417087d 0x1782070c2830282 0x19c19785890c1a) (w 0x1a5e13185108d2b 0x18a234cc4b10c71 0x18342dd469b84b2 0xf6405881008b77)))) (q (q (q (w 0x6a425a81ee8203 0x167e306859e8d3b 0x9741b4856d0a25 0xd1417f469f89ce) (w 0x1ba1a2c32b0652 0x4dc037424f849e 0x1a8e155806e8d43 0x1a9622a849108d1)) (q (w 0xe72353c1cb0505 0x74c0f846a98616 0x1ab60d181f08d57 0x7d2357c23100dd) (w 0x1ba358c1f3030a 0x4dc35746b38492 0x105c2ae41378536 0x1a8e15486a28d5f))) (q (q (w 0xe2235ac1fd0535 0xb0403746b787f2 0x178419746b9857e 0x1af608880a28d77) (w 0x7ca35fc30b0741 0xaec03746c1846a 0x14ec13c46c38572 0x146c290855c8d8b)) (q (w 0x158428a855e8d8f 0xc6403b83168abf 0x1b261b983928ac3 0x1b2e25e84bf08c9) (w 0x7160ef817d0389 0x77e03a8073059d 0xcba366c45508cd 0x1ba2b9c5730bbe))))) (q (q (q (q (w 0xca2129c26704a6 0x1ba025c04b05ea 0x126c0f1425184a2 0x14fc34546cf837a) (w 0xc2c25384888d17 0x1b4e06c82828da3 0x81236ac13b0235 0x9da36bc22f0312)) (q (w 0x6c423f46d98372 0xcbc2be85e48db7 0x144a2f2c5f70afb 0x10407645f7896e) (w 0xed417183888dbb 0x11a42918386876b 0x1b5605086d48dbf 0xcba370c3730705))) (q (q (w 0xc0424145e38bc6 0x1b961b983848dc7 0x11ea09fc13f0235 0x162403346e788aa) (w 0x96c125806e8b13 0x1ba6181847e8497 0x1bae062854104f1 0x1a02376c4110741)) (q (w 0xe12377c0c3017e 0xc2c24146f18a3e 0x1bd602a83288de7 0x1a8614182350d41) (w 0xcba37bc35d0635 0x13f424145e98bd2 0x1bee05e83948df3 0x174237ec05503e5)))) (q (q (q (w 0x15c400345d18c12 0x59c09545718c16 0x150c2ae46ff80be 0x99402981f28e03) (w 0x74427f84848e07 0x1c160fe818a83a3 0xe6a265c4cb0405 0xb6a383c0bd0822)) (q (w 0xcd4207470984c2 0x1c361b983948e17 0x23a387c51f0705 0x3640814711809e) (w 0x1c5606c839a8e27 0xb1616182c500dd 0x188a127c261049d 0x125c31346618cc2))) (q (q (w 0x1ba313c6610946 0x1a42330c2b1055e 0xf9c1cc469189da 0x1c66276855a8e2f) (w 0x131e1a784c7066d 0x11ca38dc5110a26 0x144238ec34b069e 0x6a4239471f89da)) (q (w 0x148c1c084688e43 0xdcc1d483828703 0xce019832a8e47 0x143a392c4110ab9) (w 0x17c090472789d2 0x194420b864c8e53 0xea4336464d8c9e 0x105c380464f876e)))))) (q (q (q (q (q (w 0xedc1df86188ca3 0x6c4276848a8c33 0xe3e1c7847e8917 0xe7a2c6c6030b19) (w 0x96c351439f8616 0x156c276850a8cdb 0x1cb627387208e57 0x169a397c4ed0909)) (q (w 0x55c2c3c5870c16 0x6d40c145a780ce 0x161e2c380668307 0x1cc62b484fd0a15) (w 0xe0a399c4e708e5 0x107434a47358702 0xddc0654737883e 0xa4416d473986e6))) (q (q (w 0xd3c1a8821e8e77 0xea41df861686a3 0x1cfe20883988e7b 0x13d42f0860d0c01) (w 0x15dc2d045e1865e 0x1ba2bbc109000e 0x13723a0c25f049a 0xcbc2ef860b0bfe)) (q (w 0x177e2a1855289bb 0x11b22ffc52508cd 0xfe42a9474385c6 0x1d1e0de81e28e8b) (w 0x7aa3a4c5430e89 0x81410c474b808e 0x15d62ba80068e9b 0x1d323a7c0c504f5)))) (q (q (q (w 0x46c005802b066a 0x49c095809f0176 0xabc158866100be 0x16362c680668e9b) (w 0x11f237ac30b0de9 0x8cc265475188aa 0x193e32786668997 0x742333c22f0d19)) (q (w 0x12c434f41d1895a 0x1a7e13486c48d1b 0x12a362c4910d99 0x12a4390404b87b2) (w 0x1c0e25b87028d9b 0x1b92342c4950d09 0x150406347218752 0x15ee2bd8006818f))) (q (q (w 0x19a003c57f000d 0x163c033457f8b16 0xcbe2f3832e80cf 0xdf22c5c5f306f9) (w 0x17c41be458f8bea 0x175e30585d686fb 0x17122c9c60d0b25 0x18342ba45c58c1a)) (q (w 0x179e30686ba8aeb 0x16b22edc6090bb5 0x18242db45ad8c12 0xdf6304837c8b6f) (w 0x174a2d7c6030b5d 0x180c2bd45d38c06 0x1e2fe80068af7 0xcba033c5fd00cd))))) (q (q (q (q (w 0x17342c2432f8bfa 0x165e2e685968b0b 0x16922cec5cd0b39 0x17342d445a58b9a) (w 0x16ce2e685b28b53 0x172a2dec5cd0b79 0x7fc19b45cb8b9a 0x87c27083368b9b)) (q (w 0x178c26b819e8be3 0x67e2b885790b56 0x41407d83cd01c5 0x33c08b80a28ae3) (w 0x45e023808e819f 0x16ae028836d011d 0xa6614c82d7043d 0x38a16bc05f0431))) (q (q (w 0x9da071c13b0142 0x1644184413b8a76 0x6d40c781e28b23 0x17d617283888be7) (w 0x4222fec1b50ddd 0x6e42fe45a18b42 0x9a434f82770bfb 0x181427a46038a76)) (q (w 0x8ac261860980ce 0x182e2a7855b052e 0x26a306c3770709 0x78a04dc377017e) (w 0x54407646bb806a 0x106c34a47538076 0xb8c36f4755882a 0x125422a847e8dbf)))) (q (q (q (w 0x1aba3abc53f037a 0xd643aa46af8a72 0xb8c18e475986ba 0xd7c2b985ea8eb7) (w 0xc0427684828bd7 0xb6c158824a8ebb 0x1d8616a82828ebf 0x1d8e1ba83f10709)) (q (w 0x14a205dc00b0175 0xe060c884590702 0x153c3b2c41b0ab9 0xe0613783808ecf) (w 0xe12096c12d0ab9 0x3a23b4c37507ca 0xb3a0a4c1490266 0x10823b5c243029e))) (q (q (w 0xcfc1c3476d8ed2 0x740f34387870a 0xd041c4476f806a 0x1dce01a80ec8ee3) (w 0x1dd619d83390711 0x182c3bbc45b08fd 0xfc421f426f84de 0x1dee02081e28ef3)) (q (w 0x7923bec4c3052d 0x3b23bfc1e1002a 0x119a3c0c03b029e 0x52c09a47838322) (w 0x1e1637785890836 0x1b223c3c5350c55 0x18c1aa46c98a66 0x79c0be81e486ab))))))) (q (q (q (q (q (q (w 0x1e2e03080308f13 0x1e3601a819903cd 0x1e3e13b85fd04f1 0xc6a3c1c4590f05) (w 0x17941ff47918082 0x17961e3865a87ff 0x1e4e0a580c301d5 0x1c023cac3750705)) (q (w 0x170c1234797882a 0xe061c085808f33 0x18ba3cdc2690d15 0x334075479d853e) (w 0x152425e855a8f3f 0x6cc13747a18a5e 0x1a5418281090b02 0x1d4c1da837705d6))) (q (q (w 0x1d9c1c283890e42 0x17a42d283bf0a5e 0xe020d9c5e70bb2 0x17a40d980a70152) (w 0x1e220d9c52f09ba 0x19c2ba85c3048e 0x13cc305426f8b12 0x494083826f0ab6)) (q (w 0x2a4293815101ce 0xe0c22180a5014e 0x6cc1a0833d0712 0x1d9c2a987970f42) (w 0x18dc31e83f90a5e 0xa843ce856d0ad2 0x18cc1df8549053e 0x6ce134829681cf)))) (q (q (q (w 0x1212073c0e70c1d 0x39c316438183aa 0x178c22c857881cf 0x182e291847e8b87) (w 0x1e2613480c304f1 0x119236cc2690db1 0x8a42f047a388ae 0x8b411481e08f4b)) (q (w 0x1ea61bb85288f4f 0x16ee2dd860109e9 0x97416d874d0521 0x39c3ce82a10c52) (w 0x1806208870081cf 0x18b23a6c4570d05 0xc2c37c40e781ce 0x14bc34885088df3))) (q (q (w 0x18f437c86348d23 0x3a37cc52f0a66 0x184050862b03aa 0x180c368830b0742) (w 0x544208812b024a 0x10f405280a90c6a 0xcf41c487230886 0x1e843cb84dd0682)) (q (w 0x97427387310c7a 0x1d141fc82a10c52 0xefc31c86f90a92 0x18da301c6310c76) (w 0xa8431486310d1a 0x123c3ce86030c72 0x183c24c84a3093e 0xcda073c0e70c66))))) (q (q (q (q (w 0x39c316460389be 0x12fe25f852881cf 0xe0a1d5c3ab0dc9 0x762346c4650a46) (w 0x136434146e5846e 0xe443ae85588d07 0x105c2ac46f98a72 0x14ec2ae47318a72)) (q (w 0x7923d0c5430ebb 0xd9c39347ab837a 0x9b42ba472784be 0xdec33e47ad84d6) (w 0x134c3a647af86f2 0x1ec6290855a8e9b 0xc143d9c5db0bc5 0x94613282508f6b))) (q (q (w 0x1ede11781890405 0xb3a3dcc29f0c59 0xc0c23d47bb82a6 0x149c28c878e8f7b) (w 0x1efe291847a8a33 0x9da3e0c54d0d29 0xdcc1c847c38d8e 0x1f062a587c08f8b)) (q (w 0x119204ec09d01bd 0x14742a947c785ba 0x32604980c88f93 0x88c10c84c90409) (w 0x1f2e3e48464840b 0x9ea3e6c16d0cc1 0x2a42ba47cf8f5a 0xc0c38647d1814e)))) (q (q (q (w 0x1f5629383948fa7 0xc0c1ca852704f5 0x1f5e29f80c50766 0x1a023ecc14301bd) (w 0x142a3edc1b9036a 0xc0c1c847dd84b2 0x14ac1a682fa8fbf 0x6a436682230052)) (q (w 0x1b9437947e189ce 0xf2c1cc46d18da2 0x1f962a1855a8fc7 0x1f923f3c5430d5d) (w 0x57403747e989da 0x1fb627c86f28fd7 0x1aaa3f5c16d0fd5 0xf341ce46ab8512))) (q (q (w 0x34408047ef81b2 0x1fc613086608203 0x154a2e1c4570b85 0x8d40c546f18de2) (w 0xf0c07642358462 0x68c00747f38082 0x340d747f58356 0x75414147f78012)) (q (w 0x1fee0a987f28ff3 0x7d23fec05303e9 0x1d942c447ff80aa 0x8c410147658a76) (w 0x200e0d581f49003 0x13cc2ad4805809a 0xa8431448078a6e 0x202e0e982829013)))))) (q (q (q (q (q (w 0x203602682f7064d 0x7d2305c60b0729 0x95c023880f834e 0x7b401181f29023) (w 0xb6c15a87ea9027 0x5060a08282902b 0x105c357851f0721 0xb84173867c902f)) (q (w 0x124c22a86e885c3 0x206606e83a08dd3 0x3a40dc4a90911 0x1ed240ec0b90166) (w 0x1d2a3dac417082a 0x9843fe474b834e 0x206e0e9881a8ffb 0xa6a3dfc7bf0729))) (q (q (w 0x46400683351002 0xa6c0c382028233 0x6f43eb41878552 0x198e18186628faf) (w 0x3fa400c1ff0535 0xb220a3c0bd028e 0x2c4067481f8462 0x1fb625587ec819f)) (q (w 0x2012364c3a90d91 0x12d44064805896a 0x1d2e12b874a901b 0x1b4204dc26d0135) (w 0xa8431644a7894e 0x1efe29e87be8da3 0x26a40bc539102d 0x9643f0409b814e)))) (q (q (q (w 0x208608a83ec8fc3 0x7fc27084f90999 0x1cbe0d8872e9047 0x207e14d8145103d) (w 0x1a2a382c1a10e09 0x161c0ac48258d8e 0x161e24a868282b3 0x209e2c6859b0199)) (q (w 0x3aa414c0930199 0x7ec10c482b8126 0x18160338604905b 0x20be0a8803b01d5) (w 0xd2628883490a15 0x1ad2053c0a70c19 0xccc385460d822a 0x1c2e01f86f68d6b))) (q (q (w 0x17c2275c4eb066d 0x13322f8c21f09d2 0xb2411a8239042e 0x1ae414d813d0d86) (w 0x18c02f83370d46 0x183a10bc1fd0c1a 0x138c275423582a6 0x8d611a82ce89d7)) (q (w 0x1834418c7410be1 0x7f414d813d042e 0x69427582209067 0x133c0c68466834b) (w 0x1aca275c21f0432 0x73438246b384ae 0x20d6383855c8e0b 0x145e292851704ed))))) (q (q (q (q (w 0x7f410b81a50c71 0x146c13a41a58c1a 0x127c30d421784fa 0x9a409d42758c72) (w 0x9b405f827a8277 0x9f62aa82c884f7 0x4ea164c18d0d89 0x172c152460d837a)) (q (w 0x20e626c86c4906f 0x160a41dc1bd042d 0x344141483d82aa 0x6260c481d8907f) (w 0x7e090801f00b1 0x1662bd85950159 0x1e00385b10339 0x76621f833b0881))) (q (q (w 0x7ca2d8c4031041 0xe2a420c089011a 0x69c0f780250042 0x1f663ec83989087) (w 0x382422c0bd01d5 0x127c32f40e183aa 0xcfc18b48478946 0x12b427e84869093)) (q (w 0x17961df85e49097 0x1ba405c2891015 0x72c356484d80a2 0x213e0ea84888d5b) (w 0x1ba428c2510ced 0x13c037485382ce 0x215607f810501ae 0x1f723c5c0b50f15)))) (q (q (q (w 0x58403747dd895a 0x2c17d416182e6 0x2166157816090af 0xb742868357062d) (w 0x38600680e090b7 0x3dc350c1670d41 0x217606886bc81ef 0x217e05780b5001d)) (q (w 0x2142078c0f10d41 0x1222079c14101e6 0x7a350c1d3095a 0x3a00fc069027a) (w 0x1bc42e813d808a 0x75c0ea801f058e 0x364078828301f6 0x10fa00fc37f07ba))) (q (q (w 0x1cd41da40f1829a 0xa7431441d585c6 0x75431c41d78c5a 0xd2c018818d035a) (w 0x48435a83e9066e 0x1b0c314805b0dfe 0x3c25183f90546 0xe8c30d837f0c62)) (q (w 0xa8c314405b90ba 0x16c163c833053b 0x36407b801f01f2 0x3a00fc37f07ba) (w 0x3d405780b50ff2 0x16c00f87b880b7 0x7e1bf83dd01b2 0xf3402dc7e70c69)))))))) (q (q (q (q (q (q (q (w 0x7e00f863d0c66 0x1d8c1c3854b0bc5 0xdcc0a680c90d5e 0x179c2a586ae81ef) (w 0x3dc21f81d907e2 0x17642ee85db0b3a 0xdcc3648391060e 0xce43d940f7882e)) (q (w 0x10f42a5854d060e 0x105c35788170e46 0xd2e20b87c481f3 0x18f431a80f70c65) (w 0x7c18983d307b2 0x11d41d1827101ca 0xa0a00fc62f0c6e 0x3ce14481d301e6))) (q (q (w 0x7a07bc14104a1 0xa7c326401f81e6 0x105c36440f38e02 0xfa63a082228283) (w 0x1776088872900dd 0x76422082430bd5 0x166c064464d859e 0x5543e0858d070e)) (q (w 0xc0c2f040c9829a 0xb3c0ec864d047e 0x153427980c903b3 0x105c357855f0a96) (w 0x56c09040c986e6 0xc3c37687008c9b 0x18f402d80d907a6 0xfa200fc637003e)))) (q (q (q (w 0x72c007405b89ce 0x155c23e42838506 0x56c42943e98a3a 0x13c0b380fa8a3b) (w 0x1ad61e686348aaf 0x1bfe38084170c69 0x155c07d815b00dd 0x1572394c049016a)) (q (w 0x1d8e1c887358a3e 0x7ca3e0c1cf03d5 0x5f423f47c58502 0x1de620a877890a7) (w 0x217628683570885 0x7c37f86010735 0xe4c28f86ae803f 0x36431a8417075a))) (q (q (w 0x18ca00fc01f017a 0x11542c346ff816e 0x7e00f86368b0f 0x3a326c10f0c99) (w 0xb1e05a80af058e 0x1d8a430c36d0655 0x1fd435547638606 0x6b43c544a98952)) (q (w 0x7e00f863c8d57 0x1eb42c682430efd 0x106c06585990b36 0x19d413686c709e6) (w 0x1e2e0de868b1076 0x1fd632086230c4e 0x1894431c4990f15 0x3943fa83d30c8a))))) (q (q (q (q (w 0xe4c06486428c8b 0x205c363851f0d16 0x157a064c4170d5e 0x148413b834b08f2) (w 0x152c30446438eba 0x179a304c75d0abe 0x153407c85d907ee 0xd2c35783070a96)) (q (w 0xc1e3ac831681f3 0x209441d8517071d 0x5621c7c1bd0932 0x614372415980f6) (w 0x18ea0c2c4890906 0xe3407283f78f16 0x189c00f862b07ba 0x191632286708dcb))) (q (q (w 0x19a2338c0c901f1 0xf4c32286710192 0x7c07286e50626 0x165405540c98746) (w 0x6641bb857b8af6 0x7541da83830322 0x1b8c18b437785c6 0x13741ac82df094a)) (q (w 0x156c20a84ed097a 0x81c2a187450e02 0xb7e22e829d0c62 0x19161d180c90a5a) (w 0x18cc32284a30c61 0x11d407c86348c8b 0x18cc1e983a30626 0x32631780c90c8a)))) (q (q (q (w 0x1e821bbc3f906ed 0x34c35e4645882e 0x18dc064861a8cd3 0x19c601482fc8193) (w 0x1b8e31586450d69 0x1b9630e86450c49 0x18dc064801f0dc5 0x1e2e387855a8193)) (q (w 0x157a0a6c14d1079 0x152c2a6839103b2 0x76620b875d0a3e 0x18aa3fac0af0cd1) (w 0x13b42464817803e 0x9e40d885210ab6 0x2f4354483d842e 0x219631d830b107a))) (q (q (w 0xfda433c5990195 0x128c16f43f78c4e 0xe3407283f70c62 0x129c0d287b885bf) (w 0xb7c22e829d0c76 0x3941c688630c66 0x6941db8632834b 0x18c41bb8638834b)) (q (w 0x32443283b7108e 0x18cc072838d10c6 0x186c40b801f034a 0xb7e1168276834b) (w 0x105c364814703b1 0x18cc0798635058e 0x7c14680c90c9e 0x3ce30d81a5102e)))))) (q (q (q (q (q (w 0xc2c1cf80bd1079 0x11a425e82e0828f 0x9ac13685ff0ab6 0x1a7a0d2c5210a4a) (w 0xca20ecc54f106a 0x11fa163c345005e 0x1f42df43298602 0xdde3d88276868b)) (q (w 0x1d421cfc2270452 0x3cc31743f7837a 0x444400833681e7 0x17fe1c7886288d3) (w 0x85c13c826d0fb5 0xc0405e83c10e16 0xe641cd80110c62 0x104420d800f028e))) (q (q (w 0x1ee438087f51066 0x18ec2958275053a 0x51e31580e50bfe 0x9d613c87070e01) (w 0x3cc064801f028d 0xd6c2c140c98c36 0x3ce27a85e10c0e 0x157c220822d08f2)) (q (w 0x153413b80c70722 0x1d74290851f0a96 0x18d20a3c3ad082e 0x3241adc62b0c8a) (w 0x32631b862f003e 0x1e2a290c2491059 0x1634055822d0036 0x32c2cc859b0b26)))) (q (q (q (w 0x8b42c640cb8126 0x147c39c855b0b36 0x692065c0cb070a 0x6963188639093a) (w 0x3e620b864301f1 0x554167807d0885 0xc0c11686088a3f 0x31c1a5855f02aa)) (q (w 0xedc20b814701f2 0x110c1148344818f 0x106c07840f9859e 0xe0c175857a81e3) (w 0x51e293826b070a 0x32e13b80cb04f1 0x31e20b80c70f85 0x31c28f80f10195))) (q (q (w 0x12740ea40cb876e 0x12443734155876e 0x124355863883ab 0xe0c007814705ba) (w 0x149c13687f51066 0x3941fc80cb0f72 0x18d2065c62b053a 0xedc31580cb018e)) (q (w 0x18cc064801f0c5e 0x1b2c0cf8464818f 0x1494135826d034a 0x1d7420a82750ab6) (w 0xb7417a8631093a 0x18429580310c72 0x3c0088049034e 0x1ee414e86691066))))) (q (q (q (q (w 0x2dc2a181dd0546 0x31c37180c90c56 0x18bc00f835b003e 0x6840e681ee803f) (w 0x18f400f8636818f 0xf1430c8614803f 0x32e20a855c8193 0x1a1a07cc0f90ab5)) (q (w 0x17ba0a3c6c304be 0xc541af80430b0a 0x110c07680770eea 0x1432021c3b90712) (w 0x6dc3e8407789da 0x686258850c833f 0xa5a0d2c7ad0f1d 0x8cc344425f83ee))) (q (q (w 0x3e607880f88467 0x154a13ac4d70aa5 0x128c0f342eb89a2 0x3741cd43158082) (w 0xd2e2738512868b 0x1dca02dc1ad00b5 0xcf43aa454b8152 0x147c22184bd047e)) (q (w 0x15742ef855b0f76 0xfe42a181530772 0x54c1dc82a301f2 0xee601482fa81f3) (w 0x150c1fc80f90c1d 0x3e62aa82cb003e 0x153609d872f0ab5 0x1f7a07cc0f90c6d)))) (q (q (q (w 0x4122bdc373074e 0x4340514585809e 0x102c23440db81b6 0x1040f2410d8806) (w 0x17fe088800e8bdf 0x20cc095812500c2 0x186633c81268c13 0x17c4090810f0e81)) (q (w 0xcdc00781ff00c2 0x1824201840b021a 0x1ee4419816b10be 0x193e0b781368c87) (w 0x71a022c045011d 0x116428b85e70b6a 0x9d22dac4650f46 0x102c19b427587fa))) (q (q (w 0x1da434a46698c12 0x1eb413c46ab8292 0x62611781888d87 0x322117c34d0ce1) (w 0x14f437440c98866 0x15ee29e857a8ce3 0xfda364c3d30de9 0x14541f443f7892a)) (q (w 0x39e0ee80e687d3 0x1b221c7c539071d 0x14fc1fb4495895e 0x145624e874287ef) (w 0x4c409786c704f1 0x4c64268324825f 0xc9629d87b10dd5 0x119212fc10704bd))))))) (q (q (q (q (q (q (w 0x124432f453989ae 0xa7c308465f892e 0x1b26017800e8d8f 0x314192848b042d) (w 0x122e1738318864b 0xd561b184e906a9 0xe42231c4630631 0x1baa1c8c3e506f2)) (q (w 0x8bc1c546e38faa 0x153629d854c8dcf 0x85a371c0c50dc5 0x18c30c46e98362) (w 0x136c26a85e88deb 0x1cbe27284728e0f 0xa6a3a1c2690dd5 0xae433c47518992))) (q (q (w 0xebe1d786928ed3 0x9e40e181c10ddd 0x3e430a427984ee 0x14bc2aa82cb003e) (w 0x7c321829c803f 0xfd43ca401f8c1e 0x18ec18586348c2b 0x1a4e40f88208c87)) (q (w 0x1562397c2f30e5d 0xd341dc407780ee 0x96411187330773 0xa7425984e70352) (w 0x93430c47738c36 0xda40d04215842a 0x18243b4862a8343 0x3b407580a50bfa)))) (q (q (q (w 0x78c12182cd0a96 0x18c42518041062a 0x8542ad84ed0342 0x6b40078111021a) (w 0x150c27380f9031a 0x1ee4419852f077e 0x51c34941a1853a 0x3c2348111021a)) (q (w 0x12c439982f705e6 0x18ea0a3c83309ce 0x6c423c8215890e 0x13b4286823b03ca) (w 0xc641ab83010ab6 0x14bc39982dd063a 0xc7602084a309ce 0x17ec1fe83ab0ed9))) (q (q (w 0x1e040a4858d0d56 0x14bc1df80f90866 0x43432786088293 0x57c09043ab8222) (w 0x3c030805b021e 0x13bc0a480a50756 0x18ec40387010ab6 0x51c318831d094a)) (q (w 0xb2c2a188330342 0x1ee41df80f90aaa 0x51a0a4c52f053a 0x5243b9861b0352) (w 0xdfc16587b9053a 0x3e629780f90aaa 0x3e40a3c37f0a59 0x5260e4818a81f3))))) (q (q (q (q (w 0x14220c5c6090c51 0xc9a0d0c4e50962 0x150437141c980a6 0xc9e1b685f6863b) (w 0x11e02381a70061 0x43423482bf0de9 0x1f24233410d8222 0x4a404181248757)) (q (w 0x13241b283368107 0x95c343811705ae 0x19e435c81a700c2 0x3c03081a70a42) (w 0xcda08bc833021a 0xfd42f484bb06aa 0xe141c3858107de 0x1e3c28c826d04d6))) (q (q (w 0xefc31585350f02 0x4600880a5005a 0x7ec0ff86790cd1 0x3b400b8042805b) (w 0x912021c3f90712 0x85c36182270b82 0x12b40ed42458a6a 0x1af400788110e96)) (q (w 0x2940548245017a 0x18ac03882350086 0xafc15e86b9051e 0x81c1df82cb01ca) (w 0x7740a9829d1066 0x1043c940438c6e 0x17b42c4833906be 0x8fc28c81a50706)))) (q (q (q (w 0x8d43b5854b0886 0xfe4072862b0a6a 0x16c20d2c3bf02a6 0x11c40184245884a) (w 0x86411086b9010e 0x18400881ad005a 0x43408b800f0c36 0xdfc29682bd048a)) (q (w 0x10c008c29d1066 0x186c15e81a4805b 0x1ee40088637005a 0xb618484628023) (w 0x4607c80110c79 0x212a018c1a303d9 0xf403f404383a6 0x21e272851280ff))) (q (q (w 0x13da041c083026d 0xcfc23240f98c0a 0xc0c24b847e821b 0x12c443041178a66) (w 0x7b6259834a834b 0x1faa122c7030589 0xdb428842578552 0xbae2a282ea85af)) (q (w 0x17d21a5c49b0bdd 0x54407540a98152 0x15242944355807a 0xd962a7855a86bf) (w 0x188432c86850cad 0xbc61788336870b 0xde43d782e10a71 0x34c1ce437986f6)))))) (q (q (q (q (q (w 0xa41a682fe81a7 0x4fe1f5813e8053 0x45a041c1110105 0x1f40f342ff8a2e) (w 0xee0a8803b0886 0xc520f3c7a70ab5 0xc721a6c20d0422 0x16ec0fc437b8606)) (q (w 0x6d414b855b0986 0x14ec13485430276 0xe1e3f882da852f 0x177a1c4c2270b21) (w 0xfd61f783eb899e 0xfec22181510b05 0x105420d80f30bc2 0x1572079c4f50c0e))) (q (q (w 0x8c04744638a9e 0x151c1f985528047 0xc60e5803088d3 0x1a8a238c0491005) (w 0xb6a243c2db04ce 0xf4c38944bb8cda 0x15414581f48993 0x13de0a8844289eb)) (q (w 0x1466362801d08c9 0xc54367838903c5 0x1043a343898082 0x78403a81e28a73) (w 0x98c259851280eb 0x151626f85088a83 0x18ea252c4a50c75 0x11d418745478cee)))) (q (q (q (w 0x140e23a8502861f 0x18ea188c4750621 0x120c31d44fd89fa 0x1226244863a8907) (w 0x18ea242c4850c75 0x11d40ed448d891a 0x152e23a866683b7 0x12e2255c4ab0c75)) (q (w 0x12bc31d44b988ea 0x12b6256863a895f 0x18ea0e9c1d30c75 0x140431d44f989f2) (w 0x13fe27f863a8a03 0x18ea185c30b0c75 0x120431d41cd839a 0x1606354863a8903))) (q (q (w 0x189a2d8c6cd0c75 0x74431d45bb88ea 0xe061c0863a83a3 0x18ea2f6c6f90c75) (w 0x129c31d45ef8fda 0x17d6379863a894f 0x18ea2fdc7e10c75 0x1afc31d45fd8e0a)) (q (w 0x181e411863a8c0b 0x18ea30cc80b0c75 0x213c31d4495892a 0x189e428863a8c43) (w 0x18ea327c7dd0c75 0x1fe431d40e181c2 0x6160c2863a8caf 0x18ea254c4a90c75))))) (q (q (q (q (w 0x31c31d46598d42 0x199e40d863a818f 0x18ea192c3250c75 0x10c31d454d8a9a) (w 0xe1623a83848087 0x72223ac7d90739 0x10fa0e4c4b706da 0x1dda096c41b025a)) (q (w 0x65c28a463b860a 0x78c10581e48a2b 0x52610081488cd3 0xe02100c03d0ded) (w 0x31434f43818e32 0x19de06a806e8cdb 0xa1c16d82670cc1 0x1a1e02786608cf3))) (q (q (w 0x40a33cc8590cf1 0xf2c2c0410382c2 0x1a8625682148d27 0x34a354c4fd0ac9) (w 0xa2c37e40d38616 0xa1438186608d57 0x15418646bd83a6 0x10e14480430c4e)) (q (w 0xd7a0b9c1730b09 0x138c110435f84d2 0x12dc3ff422183fe 0x151e343854689c7) (w 0x110a03fc35d00fd 0x1e421acc35907f6 0x98c3554585878e 0x161625185848c4f)))) (q (q (q (w 0x18da355c30b0911 0x5c431b43d587aa 0x15ae2b5863682e3 0x18da1ebc3d70c6d) (w 0x5bc31b456d8ada 0x5ae0b5863682df 0x18da204c4090c6d 0x102c31b45678ace)) (q (w 0x101e20386368817 0x18da1b1c3630c6d 0x109431b44298852 0x109e2138636884b) (w 0x18da215c42b0c6d 0xda431b4445888a 0xdae1b5863686d3 0x18da1b7c36f0c6d))) (q (q (w 0xf6c31b4447888e 0xf3e1e7863687b7 0x18da1e8c3d10c6d 0x5dc31b43c98792) (w 0x1006200863682ef 0x18da201c4030c6d 0x59431b44238846 0x58e0b1863682cb)) (q (w 0x18da0afc15f0c6d 0x5d431b417982f2 0x114e229863682eb 0x18da224c4490c6d) (w 0x113c31b444d889a 0x112e2258636889f 0x10ba228c4510c6d 0x10cc216442f8866))))))))) (q (q (q (q (q (q (q (q (w 0xdc62198370885b 0xf82207c433081d 0x10cc1ee43e18866 0x10ce219856e87bb) (w 0x6822b7c4b30e59 0xa141c341a186c2 0xe1e29d846286c3 0x34a1b2c53b06c9)) (q (w 0xa2c0b940d387a6 0x118e25b862682e7 0x8021aac3c306a9 0xa2c2a342018786) (w 0x4be29d812e8a8f 0x1d8a24dc49b0a71 0x14ec0ec45398a6e 0x9e629f82788a77))) (q (q (w 0x14fe1ed817708a5 0x1bc12984ff0a21 0x114c09c81790c4f 0xda428941398892) (w 0x113404584488c6f 0x112618587e28117 0xc8a35fc2530e35 0x108c18585ef05e2)) (q (w 0x11fa178c36907aa 0x114a139c52504e6 0x17442f1432386c6 0x1512366c2ed0bdf) (w 0x12ac17844f989f2 0x189a178c30b0fc6 0x15162b6817902ca 0x1a8a028c0510cc1)))) (q (q (q (w 0x1442313c4bb02f2 0x14c0f746cf84a2 0x18de25b863680a7 0x1bba371c36f0cc1) (w 0x17cc0ca823d0482 0x6f4020849b0696 0x9061b78450847b 0x1ba24dc3690655)) (q (w 0x143a0b2c16502f2 0x14bc38045f38e82 0x8ce119821e8de7 0x120a2fbc2590bed) (w 0x5e41b046f5861a 0x105c29c46f78cc2 0x1c413c46f98762 0x1aa621286a884f3))) (q (q (w 0x1ef237ec16f00dd 0x3442544703892e 0x8b407c44a98c32 0x12dc1b4832c8e0b) (w 0x8b436580f8865b 0x19c423d85610266 0x1154171857b0e1a 0x120428640f98606)) (q (w 0x15ee0cc86ba8903 0x170c0c8826b0305 0x6d42ba41838af2 0x1eb43618277017e) (w 0x16642c980ac8b87 0x18ea2c9c093019a 0x30c2bf86ef0bb6 0x15b437b463b818a))))) (q (q (q (q (w 0x1b0e12187aa8d77 0x1bbe02a83d90209 0x10fc21e807b0b4d 0x1c4e2b684508def) (w 0x183a0b9c1730d45 0xda422947198dd6 0x734355471b87aa 0xb040b385dc839b)) (q (w 0x177605786b9057e 0x1ae60ba816300dd 0xcf61a0833d062d 0x3a1a0c7f10a8d) (w 0x1c44013852d0162 0xa04259850701f6 0x13c0f581f50396 0x216414482630cc2))) (q (q (w 0x7d620888188163 0x2c6058885906c1 0x3ea1b0c4b30c71 0x58614482af02c2) (w 0x412081c2af0205 0x1efa283c17707ae 0xd02296c60b0e0a 0x90433045478df2)) (q (w 0x141a305c1770ada 0x18d41448547016e 0xd0418787ef0c62 0x151e159863c8a0f) (w 0x1be435d45078a0e 0x1b4c15986650cd6 0x2c40f483410512 0x40a0f4c6310a0e)))) (q (q (q (w 0x12dc0f441038512 0xa243f886b083d3 0x35412787c48a0f 0x2c4144802b02c2) (w 0x2bc0b0466b83d2 0x141c335800f01a2 0x72c42f41e983d2 0x1aea0b0c28102c2)) (q (w 0x7a41bf846307ba 0xdbc229450782c2 0x15b421883e70cc2 0xac40bb82b30c16) (w 0x1b7c32e460b8a0e 0x504331465d8cde 0x414052865d0e1a 0x634159867905b2))) (q (q (w 0x7cc24783410a62 0x58414482b1049e 0xedc2838103017a 0x2c40d181e90c16) (w 0xac412781f3096e 0x4120a0c1610512 0x7a6283828902d2 0x5040f4802b001d)) (q (w 0x2c4283810301a2 0x1a1c14481610da6 0x72c07b80308057 0x73c03740318512) (w 0x3de024880e8163 0x2032081c2490f81 0x155a046c805011a 0xaec037814190be)))))) (q (q (q (q (q (w 0xa2406c86a70572 0x18ba0b0c29f0c5a 0x58631a81610056 0xa240eb82b90e51) (w 0x69c081872883af 0x40e144804903ae 0xa241418289107d 0x1541ee41038206)) (q (w 0x147442f80ff01f6 0x73c0b0838d0512 0x3a0ebc1030396 0x1ca440e806f01b6) (w 0x72c0eb82890282 0x199a06dc103039e 0xe3418686310fa6 0x2c40f841038a66))) (q (q (w 0xc4400781ab011a 0x15425a84a90d5a 0x5841c682890206 0x23606a80d1017a) (w 0x10c318849301f1 0x3541c68289048a 0xe9404686390a66 0xa0431e80db02c2)) (q (w 0x18cc06d80e5003e 0x7ac25e82c8811b 0xb14038804f0a5a 0x6c43df83970832) (w 0x10c12886710606 0x2f41c682890c62 0x155431c80db01aa 0x5841d68533091e)))) (q (q (q (w 0x72c42040b1896e 0xf64025832b001e 0x7ca07cc04f0512 0x18c433881b104ca) (w 0xe34144831101f2 0x58404680db01a2 0xe34021804f0c72 0x2c40b080db01aa)) (q (w 0x1cd41c9408d858a 0xeb429980db017a 0x584046863d082e 0xc4238800e811b) (w 0x12cc018c28904a2 0x36c06880d5011a 0x1541ed849a811b 0x2c429587728163))) (q (q (w 0x117404681dd06c2 0x5841c686190622 0x3541b0803081b7 0xc622e80db01a2) (w 0x2341eb816b0209 0xcc436a40d18512 0x8bc17e81230572 0x5ac20480ff0716)) (q (w 0x12402a83d70512 0x126068808d0062 0x1bc06a816301fd 0xa24068804f0092) (w 0x12605b808d07ae 0x7c31e808d0acd 0x18f2068c0e50092 0x394024801f058a))))) (q (q (q (q (w 0x41408f845281ab 0x36e0ba804f011e 0x1a9c00781b1107d 0xa2407780270ce2) (w 0x1bec07d402782c2 0xe9c18180db004e 0x23c01481c90c62 0x9441b783110a7a)) (q (w 0x18e41c682890086 0x18f40b0863306e6 0xc40728049003e 0x5d4027806901a2) (w 0x138a013c08d01aa 0x12dc058403184b2 0x264062837c8087 0xe9420b85ec8093))) (q (q (w 0x1c4330406986e6 0x26625781cc811b 0x6ec40383e90abd 0x12ac35540b189e6) (w 0x3561a1846481a3 0x15b40b884090e35 0x3be2b6863681b7 0x1dc207cc4a30ef5)) (q (w 0x9b43d4410387fa 0x4c00c81e2823f 0x5062db857e8027 0xbac2a984d70bd1) (w 0xb8401b831882c7 0x9dc184826b0af2 0x8b427985db04f6 0x1d5420a855b0bc6)))) (q (q (q (w 0xf0424e85350c8a 0x7e008801e8393 0xbb400d801701d9 0x4bc20d8134802f) (w 0x130425f412f8186 0x72e2918378826b 0x1d5c18285c30bb1 0x52c09741cd8a6a)) (q (w 0x52e3c687da825f 0x15320ebc0710d45 0x57c37e41e98a9e 0x7661e481d883d7) (w 0xe520f8c3f10705 0x1ec0754097812e 0xe0a01ec03d0636 0x974314407b874a))) (q (q (w 0x926008860e848b 0xef43ad42518c66 0x18a212cc0410942 0x1ccc314425d8ebe) (w 0x14bc20f855c8503 0xe2c17a800e8507 0x20cc40e86090106 0x18cc1e284088107)) (q (w 0xe8c04142b3877e 0xf1c31883bf0c66 0x20e3dc82b3053a 0xf1c31883c501b5) (w 0x20c31783bf0c66 0x1c8c00d80aa853b 0xa8c317401b8e42 0x18e424e86308157))))))) (q (q (q (q (q (q (w 0xb1635c84508567 0xb261ed83d504a1 0x224195c6b103b5 0xd241b8884100d6) (w 0x6a4314406b8a22 0x185c00886648113 0xd0e1b4853e8683 0x11421b0c2670a19)) (q (w 0xf6c2a2834307ce 0x1c2c2c1437986d2 0x13d21bec41b0782 0x18aa0d4c4b50352) (w 0xda41624027804e 0x75629881d4858b 0x18a2042c0850c51 0x1c3c13a439389ce))) (q (q (w 0x1c9c31442e985d2 0x6c42768376872b 0xdde18584890bea 0xe5e108820d03c1) (w 0x1e621d2c4990ce9 0x14ac319406780ce 0x1ce42ce85e8874f 0x1e40f243ad86ea)) (q (w 0x183a039c5a700e6 0x12c0074079853a 0x34c18584af0132 0x79610c86288097) (w 0xc920fdc1fb0c51 0x19a210cc31d0602 0x8f441d431d8082 0x11fc0628304847b)))) (q (q (q (w 0x15d42ec8517042e 0x6f413d8195031e 0xd431d883a831f 0x63c0f180750f4e) (w 0x6f424c83a5047a 0x96c314418f8a6a 0x6b60d68628832b 0x18a20d3c1a70c51)) (q (w 0x1384314423d89d2 0x88e111862884b7 0x18a210dc21b0c51 0x87c314406380c6) (w 0x87610e8628843f 0x80a1ecc6890c51 0x81c0324203840e 0x95612a862880cb))) (q (q (w 0x18a20fec1fd0c51 0x7fc314406180c2 0x936126862883ff 0x18a202ec05d0c51) (w 0x1a74314405f80be 0xfa63a0862887bb 0x18a21f8c2070995 0xa64314435186a2)) (q (w 0x92e12586288533 0x1eda20cc5cd0c51 0x814314448f840e 0x124e4088628840b) (w 0x61a08cc2070231 0x1d2c3144187840e 0x128627586288937 0x18a2254c5f10c51))))) (q (q (q (q (w 0x20cc31444bf9086 0x16e02d86288983 0x18a2265c8010c51 0x148431444e18ade) (w 0x11e023862889c7 0x18a20f6c1ed0c51 0x12ec31444e78bf6 0x13a632786288977)) (q (w 0x18a2275c6070c51 0x31c31445078bfa 0x14862d88628818f 0x18a2291c6b30c51) (w 0x8cc31442218442 0x14b62fb86288467 0x18a2299c6270c51 0x17cc314453f8bba))) (q (q (w 0x81e10388088a8b 0x18a2018c0310c51 0x20c431440f781ee 0x6a60d486288a9b) (w 0x88a2abc0950b15 0xdb438f455f831a 0x7ce19581f28adf 0xcae30980110cb5)) (q (w 0xfa412d81ff0439 0xd9e1b3840e843b 0x121e3518179090d 0x5941cc830f03a1) (w 0xf242008423089a 0xd8c04344018ada 0x7340de857a810f 0x1f3c2e041cd893e)))) (q (q (q (w 0x78401a82470c76 0x14d43d381e300ea 0xdc203ac499037a 0x91e288834900e2) (w 0x15a412282911029 0x9c40ee863d01ca 0xc5411380668693 0x972113c35d01f2)) (q (w 0xd0a1b8c28710b2 0x172c2f443438ada 0x264069800e8847 0x6a612a81a88133) (w 0xe441ff833b1091 0xffe2b684868723 0x16a243c28b0c35 0x19da2bfc0610c9a))) (q (q (w 0x1ae408280ff009e 0xfbc05b838a81ff 0x16c622a8658820b 0x1df22dbc6a90c79) (w 0x17e42cf85e70212 0x138a210c2690842 0x7ec2a641a7834e 0x115c269846689c7)) (q (w 0x15360bb867a89a7 0x143a213c4270d1d 0x214a133c36f04ce 0x14d40ec445b88b6) (w 0x167e2a1873083b3 0xd822e0c403089d 0xa9c316436186da 0x15bc2ad436d8542)))))) (q (q (q (q (q (w 0x8122b7c6a305a2 0x133c13341af835e 0x156c1f784ed0bbe 0xdbc0bc8725089e) (w 0x99e2a1852f0ada 0x170e1fe84db0aa5 0x1536131856d0a99 0xca214c4290c79)) (q (w 0x2f422080eb06ae 0x112418585810822 0x18f2019c3cb0956 0x24c41344418ace) (w 0x159e02087f301d6 0x18f2266c1ff0999 0xd9c02244fd89fa 0x48403783e9022a))) (q (q (w 0xd9e28e80610c9a 0x2443fa801b0c69 0x8941b3401b8c1e 0x6c007860f10be) (w 0x441fc85e90b2e 0x1ee415184c10c66 0x1474022806e8123 0xd5c11d863d057e)) (q (w 0x160c22182cf01e2 0x116030851f029a 0x894048851d0255 0x3c030864d008a) (w 0xfe42f485970036 0xa8c260885f076e 0x18cc008860f0f72 0x130442f857e8037)))) (q (q (q (w 0x4430787b90546 0xedc1fc82e90c72 0x194431e40458c66 0x183c3fa853f0c6a) (w 0xbac02d86388123 0xd9c0c5405b87f2 0x18432684e30a3a 0x6c1f184c110be)) (q (w 0x184022864d00b6 0x130442f8091001e 0x443dc82a30c1e 0xaf43dc401b8c66) (w 0x14bc3c380458c7a 0x14bc0f3401b8036 0x109431e405b8a9e 0x3c601f86c28123))) (q (q (w 0x1cba00fc01f0c65 0x994193414d8962 0x11e02e804683cf 0x2a20f6c69b03d9) (w 0x129427c40a9877a 0x3be13180ee8477 0x9ca132c3c70db9 0xdd40f842738a36)) (q (w 0xaf61ed82c483e3 0x1c0a07fc28901fd 0xff417442c58a7a 0xc9e2b6837885d3) (w 0x14621b3c3b10a71 0x128c1c4437988aa 0xef61e185668713 0x18f21e1c3cb0735))))) (q (q (q (q (w 0x158c31e43c78ad2 0x109627d863c87fb 0x18f2156c2ad0c79 0xad431e42c38586) (w 0xade15b863c856b 0x18f2160c2c10c79 0x140431e42bf857e 0x13e62b5863c89c7)) (q (w 0x18f2215c42b0c79 0x155421844fb8aca 0x14062aa85028863 0x10b2217c555085d) (w 0x1554219442d8aaa 0x140e0b781368867 0x170228cc25b0a89 0x57c037451b82de))) (q (q (w 0x23a045c44d0116 0x69c037816f06d6 0x1304007804d00c2 0x13608781110a46) (w 0xfb4213827d0121 0x140c093410f8806 0x43c20c80630816 0x136026829b0462)) (q (w 0x1ea031c1b104f5 0x444265407b86e6 0x50e0a1842c821f 0x10241c541a7873a) (w 0xecc18c4231816e 0x8bc09543738606 0x109e02f812a8767 0x10b620880bd0c09)))) (q (q (q (w 0xb5a093c05f024d 0x1b2c2f042d78956 0x1fdc08d44cb845a 0xb6a281c1210446) (w 0x49229cc28b02d2 0xa6c0b682030176 0xcd408a81190d46 0x1a4c0a184488a7b)) (q (w 0x14fe15b82528287 0xcda2a7c44109f5 0x1b3a2aac4410b6e 0x12b427d8445028a) (w 0xda42b68696828b 0xad40374445896e 0x7cc0278563856e 0x1bc2027c2390a02))) (q (q (w 0xeec3094239877e 0x10a427d45018bca 0xfbc346863289f7 0xb8c3194565899e) (w 0xdbc2b145658aca 0xeec319456788a2 0x159a2b2c4090aca 0x18c22b3c44102ee)) (q (w 0x51431145658aca 0x197c24e884709fa 0x51631c84410aca 0x137c1a78403066d) (w 0xd3c3014145828a 0x15a61a783368acb 0x5922b5c5470e75 0x10240144165856a)))))))) (q (q (q (q (q (q (q (w 0x158c15a85ab0262 0x10ac1ed816506d2 0x5942b583db0ace 0x12dc28285650882) (w 0xa60a284ab0622 0x12dc01482a30709 0x15940a284cf0956 0x96a014c56904b6)) (q (w 0xa4288853f0156 0x5141b484410ad2 0x131c22084fb0806 0x1432014c3f50806) (w 0x4c6014850b088e 0x143c1f3843107f9 0x3520b2c02908a2 0xc1c221859108ee))) (q (q (w 0x1b2c2c185e90eb2 0xc1e19c86cc81ab 0x4aa1c2c3b30461 0x20433043b38dce) (w 0xa1c05780fb0256 0x2d4095408190b2 0xccc20740b580c2 0xd1c011822281f7)) (q (w 0xc32011c05d069e 0x1f6a02ec48309f6 0x3140f183890916 0x30e02080bf0186) (w 0xc0c0db845b03c5 0x1da066c0cd0af2 0x1eca03bc3570876 0x161421e8309082a)))) (q (q (q (w 0x17643d6827683c7 0xc14339847e8667 0x12640de80130666 0x186c35780428027) (w 0x1c4a188c38d0622 0x5ac225433382ee 0xda42ae84110812 0xec41d486310c66)) (q (w 0xd1e35785310746 0x160c26b810d02c5 0x43620f841d0e6e 0x1dac225816b0c1d) (w 0xd3e00f82c90812 0xa41c4c171089d 0x18bc2b682450a1e 0x18e42c38369069e))) (q (q (w 0xd3e29887e509da 0xb840e580970a51 0x19c42b081b705ce 0x4341a786310606) (w 0x13bc2798411083a 0x126429887e50aba 0x25e31c84550d5e 0x25c0dbc34700f1)) (q (w 0x25c1d483a6812f 0xd1e2b686788397 0x1cdc19e833f0bbd 0xfe18d8317007e) (w 0x1cdc19e833b0bbd 0xfc0ac82cf0486 0x13cc27787e70606 0x12642ae841f0fca))))) (q (q (q (q (w 0xaec3dc403f8a62 0x1a641b4850d07d2 0xa8c1c9803f0c62 0x18ac27683470c5e) (w 0x3941c787e70fca 0x72c04b845d0a62 0x113c0148508807f 0x94431781710ada)) (q (w 0x117434c83690a56 0x1dbc06080cc82b3 0x178c03e803d0b32 0xdcc19c87370bce) (w 0x18c418185850082 0x13cc208841d02b2 0x1f942ae84ed09de 0x14c4141838f0fce))) (q (q (w 0x183c0e580970932 0xe4c42d403f807e 0x18bc15184e10d36 0x8c203ec4b30a9a) (w 0xb74171863307ae 0x18e422a810d0ac2 0x13b427784f300fa 0xc0c3f387e50aba)) (q (w 0x14c41888631092e 0xfe01f861b036e 0x1a8c315866d0c59 0xdbc31a860f0cc2) (w 0x113422783c907ae 0x1f629787010822 0x10a41eb87190c69 0x18ac227845304d2)))) (q (q (q (w 0xab42a3836f0c5a 0x8f419b40978ac6 0x17c03740cd84b6 0x6de0bc870882b3) (w 0xb6a0e5c7cd04b9 0x5b62b1819502da 0xdda0cac5350e9d 0x17c330425b8956)) (q (w 0x14056425d8446 0xe9427e40038006 0xd7422140ad89da 0xa428742bb82a2) (w 0xff42274311889e 0x5960b28452862f 0x95c08a81270d45 0xf5c05b83848637))) (q (q (w 0xdbc38843398812 0x8c0fe800e8677 0x454088840f06a2 0x8e02f812b0242) (w 0x1a8a0fec2bf00dd 0x56c0fe434f80be 0x10ac15e415b82ce 0xf1c16b856282cf)) (q (w 0xaf6160806e83fb 0x113407e842901c5 0xdbc012806f0586 0x113422982fd0856) (w 0x8bc09184410646 0x8c405b840902d6 0x110438d402587ae 0x5640954025804a)))))) (q (q (q (q (q (w 0xaf2071c2c1057e 0x13042ff40fd857e 0x10240b580248247 0x4aa012c1470c66) (w 0x10ac2a74159814a 0xb8c19583690a32 0x13ec1a0873d0dc2 0x100c2058337084a)) (q (w 0xaf6220837f07de 0x4ac04f8021001d 0x17c1b78127011e 0x130416080fd07d2) (w 0xafc363402181ce 0x840af816f00de 0x861bf8011057a 0x49c09580b90245))) (q (q (w 0xb04037805f02de 0x1ee2047c62d057e 0x49409580610246 0xaf626087b8813f) (w 0x27c05980b9001e 0x18e401086330812 0x1bc15f87b88043 0x18bc010815f02de)) (q (w 0x8630d80ab004a 0x13ea012c06d02cd 0x13f4274406d884a 0x2ce0b58338813f) (w 0x1bc02f836b0e21 0x5ac16082bf0a46 0x5ac02f833a8173 0x3f4316415f8d36)))) (q (q (q (w 0x57e128815f053e 0x18ba0b3c1750481 0x86055802102be 0x2ac204829f011d) (w 0x22a010c0210c5e 0x49c05780f5027e 0xcda045c05f0256 0x2b41b7808f8a32)) (q (w 0xa4404584030816 0x158c15a824b05b6 0x9c427c82ad056e 0x22e010861b02e2) (w 0x14641888091066d 0x3d6056836f072a 0xdbc0b3842902c9 0x5dc27c82b70ac6))) (q (q (w 0x18cc28a8630827f 0x94c09f83d707b6 0x18e401082b709b2 0x57c150861082bf) (w 0x22e0458021055a 0x4fe15b8253027d 0x18aa045c08b0c35 0x22c010815f8a8e)) (q (w 0x13e407a862a8117 0x158c01081790496 0x842a38021056e 0xdbc1ca808e81eb) (w 0x10ac27c856307fa 0x1892047c0210122 0x144c25c86eb079e 0x1144188802909fa))))) (q (q (q (q (w 0x5e41b78269089e 0x151c2b1861f0c3a 0x23c01084f9055a 0x22c01080f5048a) (w 0x3e428b8640811f 0x7f4186848d0362 0x127c26c86850d06 0x151c21483fd032e)) (q (w 0xc4207ac2b704a6 0x1a141b784fd04a6 0xadc2b1817901ea 0x18e401084d909f2) (w 0x187a045c08b011e 0x22c01082ad0542 0xa404b408b811e 0x1114287816507be))) (q (q (w 0xadc12784f906de 0x10a41fe856302f2 0x6dc010808b0516 0x842b184f90116) (w 0x25e2058336811f 0xc44227851b084a 0xadc12784f906de 0x842b181790116)) (q (w 0x6c3174021811e 0x16aa047c0210117 0x4f42b840f580be 0x3f402f81210222) (w 0x2dc15184c10582 0xa343dc860f02b6 0x23e317808f008a 0x2fc061819900b1)))) (q (q (q (w 0x4402087f301d6 0x4f61e28153093e 0xfec22b85ef002d 0x11a41d5846d08ce) (w 0xc1c3e54165878a 0x59e234844305d6 0xfbc19b81150251 0x88c10e8167047a)) (q (w 0x5941f4818d0332 0x54c0088783027a 0x59e1e282a3093e 0x127c02080c301d5) (w 0x12ac20981cc8187 0x63406186310bd6 0xfa41ab82230a1a 0x1544221843f015a))) (q (q (w 0x59c26784d109ae 0x3f4038805f103a 0x18ac3dc84c10582 0x54c15180110c66) (w 0x8431c8045078a 0x23e30d808f0c5e 0x1332061c15b01c5 0x1ac436440e389c6)) (q (w 0x11c091812082cf 0x1ee407e815b00be 0x18b2023c7cb05ba 0xfbc061c0b70186) (w 0x183c14f80b7008e 0xcdc21284cc808f 0x18b4061840d080a 0x183c02384cf053e))))))) (q (q (q (q (q (q (w 0x13ac19b40478036 0x18b4206840502b7 0x183c248829f0186 0x8431c801b008e) (w 0xcda023c62f011e 0x4a4061c40d080a 0x13ac24981238246 0x48a0bac05f095a)) (q (w 0x76c250849b03fe 0x17c0ba84550922 0x130407e881d057e 0x9c414f828f0c5a) (w 0x4431980e50d36 0x3f4022862a81fb 0x18bc023808f0c72 0x1b040f940458156))) (q (q (w 0x23e05b86ee808f 0x2ea07ec3c70cf1 0xab431640bb801a 0x1140bac2a10247) (w 0x6de29f81fc82f3 0x2f406286930c69 0x6de27e81b683e7 0x158c125805f0a05)) (q (w 0x5e402282ad056e 0x87612a853883ff 0x7f627e824503f9 0x13d211ec2790ac5) (w 0xf1c0b64241895e 0x183c243804482db 0x93e0bc804502da 0x7fc02f833507b1)))) (q (q (q (w 0xab42b182b505a2 0x18cc05b8179008a 0x7741d58155099e 0x18e4127849f0042) (w 0x158c02f85ab0c62 0x1140b48179048a 0xfe437f812a83ff 0x133c2af425387de)) (q (w 0x1524129855303fe 0xab42b1862d00be 0x5a40bc8021048a 0x151c14841ff808a) (w 0x93c0ee804503fe 0x7fe0bc804502da 0x140e081950b15 0x17542e985b3033a))) (q (q (w 0xde4232852905da 0x7f422a84910d8a 0x18c24241958c62 0x13f422b845905c2) (w 0x1b14233846d095a 0x97c0f24063893a 0x9142b1805f024e 0x654031818d05a6)) (q (w 0x11a42a983ef07f6 0x18ac13485490e8a 0xa14156862d0f0e 0x158a031c16d0c36) (w 0x8f20cac3c703ce 0x17c2b141e585ce 0x794352818d0446 0x133c04f81950c62))))) (q (q (q (q (w 0xab4316826900c6 0xf1c30d82850c56 0x57a031c16d048a 0x5e402280630692) (w 0x8601081ff0c72 0x2152022c0490bc5 0x11d2031c3cd03a2 0xc2c1e581430232)) (q (w 0x18d41e68172813f 0x18ac15086450c5a 0x18cc05b861b0056 0xe2a0a1c5430e8a) (w 0x157416e84170d6a 0x127c2ef83ef08da 0x18cc05b8143032e 0x18e426c852f0e8a))) (q (q (w 0x50e05580210a86 0x264120802f0929 0xbe31c84910566 0x18e4248809f0565) (w 0x8431586450c6a 0x57e27784c48133 0x42c0e183550f09 0x19f42d1827b017e)) (q (w 0x57c2be85e70d9a 0xde423281930412 0x150c3a284551072 0xfec1f9852f0542) (w 0x18e426c80210bbe 0x72405f835482e7 0x11642ae82e102f3 0x18e423384d308da)))) (q (q (q (w 0x19f20cac0210a5e 0x14bc31c855d02f2 0xd540a041798042 0x50613d80bf038e) (w 0x1a0203fc15100fd 0x115c26284f10282 0x83c104817900fe 0x6540c9819b0416)) (q (w 0x2640b9809f0c62 0x18ac322812f0c6a 0xfcc2a187450c66 0xa8431685df07f6) (w 0x840a1860f0a5e 0x18b4153863909b2 0x161204cc0ab0542 0x10dc2ed81650612))) (q (q (w 0x15742f184170872 0x65c24f86850e9a 0x177c1f983fb0132 0x18e426c852f0e8a) (w 0x50c30780210a86 0x27e13386a28133 0xa8431682a30c5e 0x178204cc0990042)) (q (w 0x50636c83650f2e 0x19f42d1810b0135 0x10b434f409b8afa 0x5a4047410b870e) (w 0x50e1df8218811f 0xe62047c28b011d 0x18ba0b2c717034e 0xb1a0b9c021003e)))))) (q (q (q (q (q (w 0xf4c01784550652 0x1914007863501a6 0x18ac07b86b10362 0x12dc02a84630062) (w 0x914010852f0c72 0xbe015828b0132 0xeb4003817d04fd 0xe0c08f80190a4e)) (q (w 0x135c315812d076a 0x5543a2846109a2 0xac017863105c6 0x14bc31c809901ca) (w 0xfe41db80210a86 0x7e40d9400782e6 0x42415284f30382 0x16f42e581d508fe))) (q (q (w 0x15740b187b50b4a 0x26422a84910f2e 0x8417485430a5e 0xbe1db863907f2) (w 0x1e5c085883702c5 0x150c29780990c6a 0x18e41fc80210c8a 0x4bc26880a7005e)) (q (w 0x8431c860f0bbe 0xbe31883f9076e 0x14343aa835709ed 0x1ed40ea84ed09e6) (w 0x133c26884d70aba 0x150c29786390e8a 0x34e1fc83b70042 0x183c06986bd0c55)))) (q (q (q (w 0x18c404c8245096e 0x7c0b98007005e 0x374315402f8042 0x1841cd81b3001e) (w 0x5ec2088109054a 0x172c31a819d0aba 0x640b185a50b66 0x7c403d81f7012a)) (q (w 0x86c09683b50706 0x1d140c684cf0446 0xc4c171815507c2 0x18e400f8007005e) (w 0xedc01085430a5e 0x2640b9824507f2 0x23434a40078c36 0x1e0038632805f))) (q (q (w 0x15b420383630271 0x23621386a280f7 0x1ec316840102b5 0x26401083c903b2) (w 0xc34192407b895a 0x84256807b0c6a 0x76404f862c80f7 0xdec31a40958042)) (q (w 0xa74318807b012a 0x36c30786bb0c56 0x15b404c821c80f7 0x1ee4317407b80f6) (w 0x34e3928344812b 0x196206dc2b903d5 0x18041cc40dd861a 0x84297830f0792))))) (q (q (q (q (w 0x426379802081ef 0x3b4060800305c1 0x77c01e85610b2a 0x1074086857d029e) (w 0xe442ef84d70212 0x201c18182c509de 0xa742a1862f0c62 0x1244010852f08aa)) (q (w 0x3dc001c6350c72 0x3a01ec60f06fe 0x141c20484bf01a6 0x264317829f0c5a) (w 0x74c010852f0a86 0x264256869b0792 0xf603d803d01ba 0x183c31a83250c55))) (q (q (w 0x306256830d0042 0x150c315873f0eb9 0x34e010830f0792 0x13b405e86e90909) (w 0x1d7420887e50736 0x8429785430c56 0x34e06984ad0792 0x304307837f0005)) (q (w 0xf603d803d01a6 0x157420880db0895 0x1024010852f0a86 0x34e03d862e8183) (w 0x34c14f80c10c59 0x30601e83d506d2 0xde41f2833f0d99 0x1434267855308ca)))) (q (q (q (w 0x1d743f284ed09de 0x115429785430c56 0x34e01086390922 0x26434d837f05e2) (w 0x37625b83690626 0x19b432380990099 0x13632a80210c7e 0x862069c37f01a5)) (q (w 0x183c31a862b0106 0x37402680d30107 0xc4c1b484b70182 0x26434d860f007a) (w 0x8c201ec02100f6 0x13bc086856105ba 0x150c181836708f6 0xec424e83d70a5e))) (q (q (w 0x852026c0210c72 0x73c02684ad09fe 0x194c05b80ff044a 0xe3418685b107ae) (w 0x1ec013863902c2 0xcb2026c03d04e2 0x154018810102ce 0x1a6c144804d096e)) (q (w 0xc601e83d70132 0x18d2026c0b30079 0x1b6c0f7403f807e 0x115424886a5031a) (w 0x33c0e8827c8167 0x31c007829f0c5a 0xb74018862f0166 0x1ec29780430602)))))))))) (q (q (q (q (w 0x1a6c25b86390042 0x15419682f50132 0x186c01e804d07ae 0x444030800e8063) (w 0x1f201ec1250256 0x8420481710ada 0x1ee041862e809b 0x207431680db0079)) (q (w 0x1f9203ec4090f3a 0x18ba041c52f09e6 0x17fc09b40b3809a 0xf41c5816f05ea) (w 0xf620484c1103a 0x30604c84c11039 0x9340fd81150951 0xecc11781eb0252))) (q (q (w 0x25401e80c10716 0xf602680990812 0x52a03ec0e100f9 0x85c075826d059a) (w 0x314375876b0506 0x18c4020807d0c56 0xf5414986350006 0x183c01e83a30792)) (q (w 0x150c026837f0132 0x18e424f80b303ba 0x252001c0310042 0xc05b816b0316) (w 0xe02680990812 0x1082018c4ed0a89 0x1a7c1c38365017e 0x18b4297866d0f12)))) (q (q (q (w 0xdbc17186a30c2a 0x104422283110c62 0xba43f2870109da 0x186c243860f00f2) (w 0x18ac122856d05b6 0x5c404c852f0c72 0x186a01ec0210a86 0x7c317803d0d76)) (q (w 0x192201ec0210006 0xd7a026c61104b2 0x17841ba861508be 0x1984315804d0db2) (w 0xda41b785010972 0x13b4098850f06ae 0xbac122856d0fca 0x39c1f780290aa6))) (w 0x2640ee852f0006 0x18e401e827502e2 0x26c0210a86 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15302565984),(3,125358553440296),(8,5704785945),(9,35667112095259898885251093),(11,802211744924353257518410235929),(13,14227873857),(15,14228119617),(16,1867902),(17,524943100433042791730879668268),(18,9445638276685834993760),(19,92919000735798),(20,15906611296),(21,106115154387097),(22,54168251868404479359304285120224337928),(23,58337422782167879000637470),(24,9445795929611163263020),(25,532378599608658535335627849753),(29,257520848017082000808675057681),(30,125350768713768),(31,963854441420636263),(33,905332388095271008),(34,262470492258868792372454694935),(35,70124486759219517795139687),(36,119989208389033215431745559),(37,7933059328927998353510),(38,8412584594604420759637),(39,39715433032384131882314864019211755623),(40,905329640255725705),(41,70125113921492577663877265),(44,378321061806227460),(45,4685941401522220113956),(46,77380034150460426097049696),(47,9731940396),(48,9463439404),(49,532378598981771012643516219494),(50,918813498284212269),(51,2361403943108284235792),(52,70122383560138450501558357),(53,42540123653067608339101475412367958113),(54,1153050711652548704),(57,257510872681758054504749842456),(58,2251602503416454389421705592602649),(59,4787223123837444722041542645784609),(61,70125593608903234035900518),(63,3578997139462407987212),(64,8117436687775868043411),(65,8523669551),(66,9445777926757928804396),(67,9445777926760680521824),(68,125905424130092),(69,14228652129),(70,8117436689975361044524),(71,959377234501902489),(72,122610244370528),(75,128657693294688),(76,1867821),(77,17614096571487242375470952712025350148),(78,819742003801809045),(79,106115422478432),(83,414379549934166035),(84,414377899861417989),(85,1572909),(86,131400095686697),(88,572014334193295401),(90,990879889220476972),(92,60755422279111141522931756),(93,116559172534421),(97,15705284821),(100,116558433886297),(101,572024230804987995),(102,15906586668),(104,118210990227558),(106,778590804321811292249427179810206433446799025403349680144),(113,8707921651516134178860),(115,8117522257818525302825),(119,1062960025931423840),(120,31435871668058053327265809),(121,2576140874392781290742434960359449),(122,7416383839136856023084),(124,328785315336847385),(125,1058467423098404961),(126,106115154255998),(129,490940743599890452),(130,972894630654976093),(133,7933005245046042615863),(135,129205166825516),(139,463924643527991334),(140,120409073803309),(145,12953043002),(147,990879889287684140),(150,38387896309796549945917471),(151,572010482681241625),(154,531485786106380338),(157,69822948237350),(158,2048763552401734609009089265737744),(159,972883632652796000),(160,2576158205553331286055836241551401),(161,70122383470058210811371545),(162,1067474621144481888),(163,1867861),(164,842269348928454819),(166,125907840344228),(172,120957017620501),(175,38387896264766051968630826),(177,1837535724955205722),(178,8154433776309922422881),(181,10805780576),(182,106115221143596),(184,12953329760),(186,12953042989),(187,106113677860960),(193,8052366703741283899272020667547652),(194,8560181062994285076582),(195,8633945524039564083245),(196,100067035119783),(197,990894733097336876),(199,463901001209159705),(207,118780762189245011514826773),(208,1153052361860161737),(210,8449581673792694001800),(212,8449514115398290841644),(214,125905155432492),(215,4624849956526351304797377614872620),(217,549471593823551514),(219,110513871634534),(226,10846928735012479344649),(229,1153027619828457516),(230,31133566484728744641896473),(233,100616656707686),(234,60480052568134),(235,12953542673),(237,819750800901554279),(241,1416241616779893615192824942443187785156599833),(244,1044904939383906359),(246,1153047412648255532),(249,7859218255004154667031),(250,968382783817932895),(256,3837359656632313913361),(257,1053937981793255469),(258,56221544649710708374732844),(259,483373),(267,3691298838),(269,1062946280492531756),(270,1153027618821578796),(271,1062946280492335148),(272,8671001141773501300780),(273,1062946280089681964),(275,1967594299905833852116760302698521),(281,72242025639121463295442988),(282,83569393803312),(284,486439342995349524),(285,1153050712592744550),(290,12953460780),(291,77380034150460429452451857),(292,10201243713),(293,106114751643692),(296,14228324417),(298,106114751733804),(299,12953542817),(301,7933005245047116709943),(302,8707732498136117313580),(306,328785314934104084),(311,17281262133322323365695502549050785796),(313,3837386676579804274711),(314,67076987985997),(317,531454995149824019),(320,1044961020786016300),(331,314467599763850286837285593114),(332,77682191642740258205958188),(342,12953542782),(345,15302459497),(349,3579082729848781873169),(350,10939277356),(356,119310501281857),(367,531485782616457263),(373,7181475932),(383,463918595274367014),(389,118210990497894),(391,13423403111),(392,77380034105428831225774176),(394,328789163828871193),(395,77380070989909778316116064),(397,990912327498293292),(398,3837251554846148182041),(403,70125778116882415158607968),(407,222658218901580),(409,8191327260608715497568),(414,4021858630813608386630),(417,990902431893364832),(419,106115154255968),(421,3800358068347996520473),(422,490932494578032665),(423,106115422593068),(426,436889297707253777),(428,436897547534540832),(429,117659959025761),(431,531478637602889783),(432,8781713156154645291153),(434,69826370822199),(436,14027399264),(438,12953509933),(439,14026940512),(440,1153027619761102892),(444,486445941273698309),(446,8295819996099162096197009821515817),(448,70124449780136036266852454),(451,69825297080375),(452,9445732885816805957728),(457,15906676780),(459,490949537008263206),(463,572022027553480751),(466,60480052191273),(471,4685909894469454659609),(473,68916889258320926084432020),(476,116561655931021),(478,16118633916873586934130557658840899600),(481,999917329072070806),(483,17248559230),(488,119311441272928),(492,71335257271255916770066476),(493,119310501748832),(494,69218419556781605782618156),(496,977397680794959969),(501,15905841244),(504,131403116462125),(507,495452590638030889),(511,106115422945376),(513,14832853088),(517,14832738400),(519,995415378645057633),(524,981896881503559724),(529,174279707279436),(530,16040943742),(532,122609975935072),(535,1004420375252033633),(537,141300130111585),(544,17248010336),(548,999917329072070758),(549,8191345279406278180960),(550,9445732885817342558304),(564,7248552027),(568,70126146975193350909665413),(576,71335183583371458252169318),(577,130857454583910),(578,130857454321766),(579,106115288473640),(580,127556637737062),(583,128654337433645),(594,15638241382),(595,69218936178212807294337126),(597,15638012006),(598,15637749862),(605,9445602263284059471916),(608,12550692908),(612,64987179224166896868991112),(613,274854124556255105468384968743),(622,4021867644610805334060),(624,125907236102188),(627,1031434277172854828),(628,9445804952204318916652),(629,129205166456876),(636,141300197212256),(637,1153052360919990368),(638,16040050790),(653,9445732885267049750624),(654,11678261401),(655,436899747295928337),(656,8707894634869057962028),(662,9445795929614049419308),(665,9445602263284058947628),(669,972895725535322167),(670,544759813796480006699877597229),(672,9445795941159391469737),(675,12953510014),(677,100067035111527),(682,1053954471447281760),(683,14757800630218742456341),(689,12953190526),(694,17248559200),(695,5192871323468699766100461106446454),(697,213862125879372),(698,216056316706820),(699,3320567072149536391172),(700,218255339962372),(701,3837377653436489867269),(702,220459195646028),(704,972895730502123622),(705,224853215133712),(706,360328107062009881),(708,215507366297616),(710,220455168622608),(711,15052948535398095282194),(713,25995004417929784556953604),(718,3350807),(719,69826371133527),(720,1783474932475453458),(723,2361390425161636970512),(724,3350817),(725,7416383839136856023180),(726,3252517),(727,3285285),(730,17946687566265440769844575520487227432),(733,109962437927015),(735,1807988108998335512592),(737,67075914178605),(738,3219773),(741,3350845),(744,3252549),(747,3187015),(749,3252551),(751,8523710556),(752,4095654622005155168302),(753,217710416576588),(756,224307486343244),(762,1071984269093052518),(774,572013781484757033),(778,50033685340228),(784,1044943977483362406),(801,110514274091094),(802,69825498636343),(811,828762947690086502),(816,12953510032),(828,140750441865369),(830,3911115109376611991556),(831,83021047193650),(837,56628540227625),(840,77379960363496781145694330),(842,3911115109377417396240),(845,11879653420),(847,69822948237334),(848,1071965574308085862),(849,12953542800),(850,56631627382820),(855,69827176439895),(859,436897548071370772),(863,77379812740001846789677214),(866,59380540940324),(870,32039855012065095822385156),(872,1523757),(874,119859250946199),(875,128655344099495),(876,531457195314110505),(881,114911918612576),(882,7896026211047369875496),(886,118210788769887),(888,486439343197167636),(889,1040478),(890,1071984269025935462),(891,240188780772721978633261137944),(892,572013784035156041),(896,8523792478),(899,224307687669805),(901,31435650374687562276347921),(906,999917878961954969),(910,1044961022464073892),(913,50583374045252),(914,122604070322294),(917,77379960363470937186582646),(929,47832715681817),(930,67077457846357),(932,69826236915797),(936,130307900006554),(937,3579064689608527872017),(938,38387305919409498479771664),(939,463926291654434857),(940,38387305919409498815537198),(942,69827176415287),(944,1157531219388579990),(946,118479416344720865891827728),(947,572022030372134943),(949,35736879570961),(951,3837233542096906035205),(956,4685909893919766388768),(959,468400752277372933),(961,486445941138989091),(963,1491063),(971,69826908004443),(973,56628808704041),(975,5638727773255976118991888419274760),(976,8523595831),(977,486447590608248900),(978,4095654622005155168305),(982,216057726263300),(986,38387305919409498479984711),(988,1523777),(989,53330676416537),(995,887268507200036962),(1003,3800421132487614603289),(1010,8523792494),(1011,8523620439),(1012,16040058998),(1013,12953436321),(1019,125355601207443),(1021,3578997148809330630676),(1022,70125113998062017867710609),(1027,69827176489007),(1033,8560118009301034123397),(1038,14295515285),(1042,572013783833567273),(1044,10256777044239291965461),(1045,3246771085906261729288),(1047,3579064689608527888401),(1058,680091924392255496),(1062,905319193217540233),(1067,954875284611965091),(1070,589330793883280211041428635680),(1075,14462634679850527547410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475429,get4 s2475429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xeec17186150995 0x104418883690c62 0x18341b2838709da 0x15b41b8862b0276) (w 0x127c13a862d048a 0x842a18639007a 0xf604c8171009a 0x1c0427684110621)) (q (w 0x15b4351836f0fca 0x5c42978099048a 0x7c317803d0042 0xc31980210006) (w 0x7e0a386328007 0x135c2e480cb0af9 0x18e42ef82eb054a 0x150c001852f0132))) (q (q (w 0xfbc0c5403d8042 0x2641658295007a 0x502026c0b702d2 0x177c175803d09ae) (w 0x18e400180210a5e 0xd94261814080f3 0x494083862d0366 0x13403c83ef07f6)) (q (w 0x842a181690a5e 0x7c16580b70006 0x95c046404d8c56 0x136026860e80fb) (w 0x18d2003c0070005 0x5a430d848700c6 0x843228007016e 0x183c026862b0006)))) (q (q (q (w 0x195c3fb8204800f 0x48420286d50236 0x1984158805f0256 0x2dc1538245055e) (w 0x2640b482870056 0x1e003801f0c1e 0x18b41e681650315 0x26400180210c6a)) (q (w 0x1d5c18080b702d2 0x8431586450f36 0x7c00386390006 0xc3c0b283b2809b) (w 0x186c31a808f079a 0x2dc0b480030042 0xc026862b0c8a 0x183c003801f0042))) (q (q (w 0x13bc1ac8754809b 0x1d9c3f287010b4e 0x16ac32d83c10106 0x914330807100be) (w 0xb2c0a380030c96 0xa9c01080070a6e 0x1e04c804d02d2 0x46c004800d035d)) (q (w 0x17c0958121080a 0x91415786610562 0xac1538007016e 0x183c026809902d2) (w 0x1f41f78078800f 0x2631682cb0132 0x115c2bb819908cd 0x2fc079829709a2))))) (q (q (q (q (w 0xe1c36c8797036a 0x2641b2813b0d3e 0xc097849f078a 0x36010852f0c72) (w 0x2440e84c10c59 0x260038099001a 0x6441f983fb0cf9 0x9ec07c84ef007a)) (q (w 0x6f41fb81cd0af6 0xb2c32280090c1a 0x1c31c8003093e 0x2631580210a5e) (w 0x3627580c300f9 0x4ec1c3822d01e5 0x8400183c506ca 0x18e4175803d0057))) (q (q (w 0x119c00e82ec809b 0x17442be84570f46 0x51c31c85c70b92 0x6cc02485a0803b) (w 0xac2618135017e 0x51c13483650d3e 0xc09785430a5e 0x13c43f2402b8042)) (q (w 0xc24100858d00c7 0x172400e85db0afa 0x14bc04c82a50b8e 0x84001812f0c8a) (w 0x6600c80ec803b 0x154400e4079802a 0x1341f9802b07f6 0x163c294401d8006)))) (q (q (q (w 0x11ac0ce800502fe 0x18e40a3809905da 0x1e82002c0210a5e 0x1f600180210872) (w 0x1f400b807908d5 0x16b42be8457000a 0x171c2e485cb0ba2 0xf140a38099054a)) (q (w 0xfec01086450a86 0xc02683f30056 0x1631c801d093a 0x126024855701d1) (w 0x18c2006c00d0c59 0x3405280e903e6 0x7424e855d0872 0x26402683f30056))) (q (q (w 0x18e42a183c50a5e 0xb2c00380210006 0x1a9400a80ea801b 0x51c182801704e6) (w 0x840018645078a 0x1a9200ac6390922 0x5417380370032 0x14a4135826d0af2)) (q (w 0x17442ed807d0092 0x14bc0a3857d0bc6 0x843228543078a 0xfec1f9863908aa) (w 0x16bc2e440158006 0xd940c0819d054a 0x57c362837908fa 0x14bc04c84d109de)))))) (q (q (q (q (q (w 0x124422a80210a86 0x1e5c02240198c72 0xf426b869f06be 0x115400c80150bbe) (w 0x14bc1658147001a 0xc31c80070012 0x2600f862b0042 0x17c09080a10ec1)) (q (w 0x198416c881d001e 0x74c25683811026 0x72c12a80210a5e 0x1f92006c099050a) (w 0x84297801989de 0xfcc1fd802e803b 0x18b400e80830ece 0x842978003054e))) (q (q (w 0xc3cb8020803f 0x7c2ef84d7005e 0x18b43b38083003a 0x18e430d800d054e) (w 0x842a180030a5e 0xd43cf400d8012 0x112431840018002 0xc242c2801f8c6a)) (q (w 0xc2088417086e 0x176c2ae802b8042 0x8429785430bc6 0xbe00183fb07e6) (w 0x104132882b0ae9 0x10e4015801f0bb2 0xc1e28411082e 0x119c0cc87010042)))) (q (q (q (w 0xbc26884570f06 0x842978639093e 0x176c01682268057 0x7c2f1804103c6) (w 0x2642088417082a 0x18e4001849f078a 0x4b426b855d0042 0xf14015855305d6)) (q (w 0x14bc31c80030a86 0x714422402b8042 0x11fc1e186a50376 0x51c3da863105da) (w 0x1154297849f078a 0x105c31a84110c72 0x3aa016c0210006 0xb402082650b26))) (q (q (w 0x166c2e785b90002 0x51c2be8573065e 0xc20d8417078a 0xc21c80018042) (w 0xfec00e870104e2 0x14bc165802b07e6 0x7600380030042 0x10543aa81510001)) (q (w 0x157413880030042 0x154c17584d70106 0x150c165802b003a 0x8429780070c72) (w 0x51c3198009001a 0x20bc41487528003 0xbac0b186950b3a 0x154c26b83c5025a))))) (q (q (q (q (w 0x8429780030a86 0x1fa427440078c72 0x10cc29780990c36 0x133c00080210006) (w 0x4002863e8013 0xcc12385be800b 0x8434d84ad00f6 0x51c31980030132)) (q (w 0x1f941cf84ed01ca 0x186c315812f046a 0x3941e2800502a6 0x8400184330a5e) (w 0xb3a002c0090002 0x10e43f285b50452 0xfec082875d05ba 0x12c15985df07e6))) (q (q (w 0x18ac3228635079a 0x51c319861b0c5e 0x150c001852f0c72 0x1430780210002) (w 0x1dfc0c140058012 0xb7c0dc822b04da 0x1e5c3d285e10bc6 0x14bc001849f0fca)) (q (w 0x18e426b84d10042 0x7a006c0050c56 0x1d743b58411027a 0x51c319862b0c8a) (w 0x7631c80210006 0x8fc12182dd01a9 0xf3400f82cf020a 0x104420d84350872)))) (q (q (q (w 0x19143f286f30c6a 0x11a400e860f0c56 0x18bc00685df0f06 0x51c3198005093e) (w 0x150c001852f0c72 0x18ba002c0210002 0xf0428f400d8002 0x142c25b85510c62)) (q (w 0x1bcc40384ed0eaa 0x186c006869b0fca 0xc219852f0132 0x134426780050a86) (w 0x84000863909ae 0x1d5407887b4803b 0xc31c8757104a 0x18bc31580210162))) (q (q (w 0x426884d7003a 0x7631c80050922 0x177c31580190029 0x1400e80210a5e) (w 0x177c3e38104802b 0x54307803f079a 0x842a181470c66 0x18e4002849108aa)) (q (w 0x2f41aa4005803a 0x66013861a802b 0x1054003823f0f75 0x54c2a883af087e) (w 0x1e0108003078a 0x18d420883cd0e29 0x150c00186af0de6 0x1c307801d8042))))))) (q (q (q (q (q (q (w 0x51c3198009000f 0x26006800504e2 0x1d6430d852d0c61 0x154421f844306ae) (w 0x183c1e28153100e 0x150c00184330132 0x3426884cf0042 0x6400086390012)) (q (w 0x1c006800504e2 0x9c40a38633001a 0x1abc31a4001800a 0x51c31982b30066) (w 0xc0a983c50a86 0x1e010800d0c1e 0x1abc3798411003d 0x2601085430006))) (q (q (w 0x1a842df83010401 0x106c27680030132 0x8d437987e50452 0xc010860f0a5e) (w 0x186c0e980070012 0x1400681470c66 0x8fc20d83bc800f 0x1abc11a876b0de6)) (q (w 0xc0a985430012 0x18cc00380210c1e 0x140068271028e 0x62c15c851c800f) (w 0x740024009816e 0x1e00381470c66 0x7542cf85d70609 0x1b3400b84ef0b9e)))) (q (q (q (w 0x8400183c5028e 0x542df40178c72 0x18d4208841b0742 0x26435782350de6) (w 0x8430785430006 0xc4c1878543100e 0xde422a8465002e 0xfcc1fd86390922)) (q (w 0xc0a980010bbe 0x1c010800d0c1e 0x3ac0498058802b 0x5402087fb0322) (w 0xfec1bc8465002e 0x54c36285df07e6 0x840a3860f078a 0x115400680010006))) (q (q (w 0xe31c80070922 0xa7c1f780090c59 0x26400680030bbe 0x1401081470c66) (w 0xe418c40018002 0x1622e80008007 0x2003c52b0001 0xbcc0004009896a)) (q (w 0x560428000801b 0x200bc4b30001 0x11cc00040198726 0x7e17c8000803b) (w 0xbba010c4e50001 0xbdc0004027800a 0xb625880008057 0x2017c46f0001))))) (q (q (q (q (w 0x68c00040338356 0xde26f8000806b 0x201cc3dd0001 0x1426e403d8502) (w 0xfe2708000800b 0x2022c1a10001 0x694000404983da 0x13627380008097)) (q (w 0x202cc4a50001 0x1c740004079894e 0x1f6238800080f7 0x2042c2210001) (w 0x1484000408d8476 0x24e0d48000811f 0x2044c0890001 0x21c0004095835a))) (q (q (w 0x2662a08000810f 0x10f2000c14d0001 0x14ec316407780ee 0xb543fe40a18c56) (w 0x1b5c04486a3002a 0x88c10d83b901a2 0x12b40448255011e 0x86a00ac335000e)) (q (w 0x3440c28189048a 0x88a058c4ab0616 0xf601e80b38772 0x28605883e10141) (w 0x2de00380150636 0x1b5c244831f0071 0x88c10d83b90636 0x12b40448255011e)))) (q (q (q (w 0x121205ec335000e 0x8cc10f8189005e 0x10bc1f6811d0446 0xc6c073815d0496) (w 0xcd405b80bd0dca 0xaa429e402f800e 0xbe01786d1000e 0x133c05bc7490c65)) (q (w 0x8a017c007005e 0x91435182ab013a 0x5405883e10736 0xf9c1ad8257000e) (w 0x540504023805e 0x561ad80070046 0xf841cd82ab01bd 0x14bc315825b000e))) (q (q (w 0xbc1f3811906b6 0xfac00a86d1002a 0x7a200ac02f07de 0xbea011c62b00b2) (w 0x18b2017c08f00fa 0x12c03740238046 0x160411b80d7109a 0x12ac2fa830b01a2)) (q (w 0xa2c017404b87a6 0xbe00384ad04aa 0xcf43b280630bd1 0x172c2ed83090e16) (w 0x2dc15285c70b8a 0x186c1db85430946 0x1c319862b0c62 0xf8c14a80638a5e)))))) (q (q (q (q (q (w 0x12c01780230596 0xd6c00a8331071a 0x7442b8202805f 0x1640c3829b0552) (w 0xcd41988007022a 0xbc1ad80230096 0x1c05b4015802a 0x5600a802f899e)) (q (w 0x23c10d800d0831 0x130403c808904aa 0x954059808e8097 0x18a037c0070112) (w 0x1bc165852f0f2e 0xe3400a804b052a 0x54066835b0046 0x9ac0df8276802b))) (q (q (w 0x1de2025c6950136 0x12e025841500ee 0x1fc054861b04c6 0x16412d8631069a) (w 0x1354109860f0c56 0x170c3a2812d041a 0x3242a1863307f2 0x5414a852f000e)) (q (w 0x2172031c0150da2 0x1f9403884ed02ae 0x39416582630d46 0x1c62978543025a) (w 0x128c0f081b906f9 0x176c18480710c36 0x15742f186310b52 0x1e5c02c825b0e0e)))) (q (q (q (w 0x83426a84db0422 0x18ac1db83f90e8a 0xe3429780070c66 0x8c03180150a86) (w 0x1c1c2d48070802b 0x150c29787450f2e 0x52011c3f9076e 0x22a00ac35b005e)) (q (w 0x5600a802f800e 0xf1c00c82450a15 0x540ba84fd00b2 0x1ec2074015805e) (w 0x4541a7812080c7 0xffc2b6856e80e3 0x543c384ad0a86 0x50c085863480ef))) (q (q (w 0x1e600386330c1e 0x12b403c86d10125 0x1de03b862b0c5a 0x10c34d848103dd) (w 0x22400c805506d2 0x18bc05580110c1e 0x1dc0038633095a 0x1de0db8043802a)) (q (w 0x183c14f80b90c59 0x18cc31780ab0022 0x540218077000e 0x1de00a809e8087) (w 0x1e631581e90c59 0x13203bc077095a 0x13602180770156 0x17203bc2490c5d))))) (q (q (q (q (w 0x13402ec4fd0882 0x10e00a84ad0086 0xda412280190a25 0xffc03c404d8ada) (w 0x12ac02180150522 0xc9c046809680f3 0x12ac2b6834306d2 0x1e600a807900f7)) (q (w 0x112c03ec403012d 0xda4275875d0822 0x1dc3dc854302d6 0x18bc055862b0592) (w 0x5403c80070c66 0x91400c872a80f3 0xa047c0590ada 0x150c047400385ca))) (q (q (w 0x26e04f86d0812f 0x25e3c38015012e 0x16400183010905 0x1eb409988668007) (w 0x6c413b821704da 0xe3437a409d890a 0x156c2768003013a 0x128c1dd80590eba)) (q (w 0x18c430d80110a86 0x18cc3c3862f0c56 0x10c03c8097000e 0x1640db805c8007) (w 0x2bc0074011802a 0x10e260818b016a 0x102c06680e3066d 0xa7c31680430806)))) (q (q (q (w 0x18bc055807702d6 0x5400386330022 0x133c03740038006 0x6401e40118bbe) (w 0x1c02c8245002b 0x1140468554807b 0x164220805d06d2 0xa64093404589fa)) (q (w 0x17625d86a300be 0x1be04884030899 0x7203cc2a7005d 0x1562015c02b012a) (w 0x1884276800f03ea 0x12ac31a86430bea 0x1b4403484cf0056 0x1e431985430e8a))) (q (q (w 0x14bc00380030956 0x1e600386328057 0xc5402d803b00cd 0x18c4251803d031a) (w 0x944307861b0c5a 0xfe409686d10022 0x1c064852f0a86 0xbc15380028023)) (q (w 0x16c008807880b7 0x23a008c02f0056 0x14bc31685430542 0x18bc0088003054e) (w 0x151c008c00704a2 0x114003808b0006 0xac03d40118022 0xf62015c1b70022)))))))) (q (q (q (q (q (q (w 0x28c089808101f6 0xabc007805f015e 0x91401e80950cc2 0x364153862d0542) (w 0x16403483810c6a 0x133c2a180070c66 0x4400185430e8a 0x14bc01580070c66)) (q (w 0x151c0088003068e 0x1f402140038006 0x1ee4151816b09d6 0x44001862f005e) (w 0x186c3cd862c8007 0x14a008c0030c56 0xaa435184c103b6 0xc00482550112))) (q (q (w 0x40c25e84228057 0x1c405286f1054a 0xedc14a82cb07c6 0x4207403d87f2) (w 0xdfc01e80cd00ba 0x40c680748003 0x183c30d83a504ae 0xa4418982cb0c56)) (q (w 0xa9c00180790056 0x14c247829a8003 0xcd400486a304c2 0xcc007402b822a) (w 0xae08c802b006a 0xaa40ed80530d45 0x8e201ec0030012 0x74267835302b2)))) (q (q (q (w 0x984351400d801a 0x150c2b7403d807a 0x1943fe82ad05aa 0x2ec3f5812b001a) (w 0x183c01e800b0292 0x24298837f07f2 0x241bf80630006 0xfc41b0400b8056)) (q (w 0x61c3a886a30536 0xd4004800f0222 0x186a005c00b0066 0xc315860f031e) (w 0x403c800b001b 0x19fc1ce4001854e 0x1c8c190831f0c6a 0x742a582dd0072))) (q (q (w 0x15243a284cf0436 0x24315862d04d2 0xc1fc85310112 0x403c801104aa) (w 0x1982005c0010da2 0x2404482850ffa 0xce122825c803b 0x19c2c4819f03c1)) (q (w 0x14c401d80830ece 0xc1fc8499076e 0x1dbc2ea8026806b 0x19c2c186b70206) (w 0x151c0418767006a 0x133c019818d0076 0x18b424c85490e8a 0xc4c165860f0c36))))) (q (q (q (q (w 0x14c41db83f9003a 0x2c00080790006 0x2c00086d08017 0x15413180468003) (w 0x2e001802d0516 0x1e5c00981030009 0xab427786450bbe 0x14c43158011074a)) (q (w 0xc1fc83b70c36 0x4e18980790126 0x5a412280f50cc1 0x4e00080130002) (w 0x177a005c00b0c35 0x760018499072e 0x18ac00881bd055a 0xc1fc800b03ba))) (q (q (w 0xa1c02884c88017 0x18d43f38546804f 0x4c0b4800b004e 0x132000c00100f2) (w 0x1b42004c61b0012 0xdc01083370056 0x430d800901de 0x2e016804c8013)) (q (w 0x2c0ee836d0019 0x1a42004c0010012 0x15b401683330052 0x150c1ed834306d2) (w 0xb401286be8017 0x1bc27c834306d2 0xf6c0b8800b09f2 0x7ba000c0010012)))) (q (q (q (w 0x86c02f854b00ae 0xfc0448223003e 0xc13180010032 0x22400b80148013) (w 0x3600082550017 0xc741a581d700cd 0xe940de812f09e6 0x18ac318860f0022)) (q (w 0x42dd82cb0c36 0xd342ef40138006 0x18c437c8634802b 0x1fc025401f8006) (w 0x81c10684d50426 0x5c131800b0b86 0x4bc05484cf0026 0x183c05b854307f2))) (q (q (w 0xdfc000862b0c62 0xc29b8079076e 0x104041826e8017 0xdfc165800d0c36) (w 0x2a40538543025a 0xfe429b84970576 0xedc00086310c1e 0x2c1b6800300f2)) (q (w 0x1cc1ac80048017 0x150c1fc812d0f2e 0x13cc27780030a6e 0x177c31583a5037a) (w 0x186c1fc8497076e 0x1bb437b40058006 0x1400f80d90106 0x39418782cb001a)))))) (q (q (q (q (q (w 0x18c41db812d06fe 0x14dc2a183f90002 0x5c01140058006 0x186c0de801c8027) (w 0x18b4153862b0026 0x177c26780050542 0x2c03c800307f2 0x26004800c800b)) (q (w 0x140b68291002e 0x42005c0050a8e 0x140ba400d855a 0x1094027400b8016) (w 0xa2c00b826300d6 0x3400183c70002 0x2c07e800b000a 0x19840044005800a))) (q (q (w 0x1241b78017043a 0x1404d861b0ada 0xa4429980108013 0x1b8c287400b800a) (w 0x150c298855b09da 0xc12280190ada 0x15b400481dd0016 0xd5c1c4400b800a)) (q (w 0x157423c84110b0a 0x18c42a185310ab6 0x5400183ef0002 0x183c2b6800b063a) (w 0x126400280010c62 0xc2005c0030012 0x1a8c15583a506de 0x641b880110c56)))) (q (q (q (w 0x3600181dd0ada 0x1c9422683ef0039 0x150c0bb853107a2 0xc31581bd0ada) (w 0x1a2c29281168023 0x18ac0de80110c6a 0x19e400180010c62 0x24002800d0ada)) (q (w 0xdbc28d40098016 0x10a40368563066e 0x1d0c31a400b89f2 0x151c31581230016) (w 0x183c00b8263010e 0x1400484f90c36 0x14440a283168017 0x42b1836f0132))) (q (q (w 0x18d2006c26309f2 0x18ac3eb80ad09f6 0x13e400186310c1e 0x400280090016) (w 0x32005c0090a8e 0xa006c177002e 0xf4409f401185fe 0x186c0de80110c6a)) (q (w 0x18ac0008631001a 0x1400580090006 0x18bc000c0090a8e 0x1c03b86328007) (w 0x401740058002 0x2d4042807c8013 0x1ee4007816b00c2 0x2600280090006))))) (q (q (w 0x260048095001d 0x2ac00482bd0005 0x1f409240098002 0x444087816b015e) (w 0xc00d80050f72 0x405580070012 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h3 h14 h26 h28 h30 h33 h56 h58 h60 h62 h64 h90 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u78 := (R (R (R Z3962 u14 14) u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475429 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1060,Z2356,Z3820⟩,⟨(R u71 Z361 71),(R u95 Z1384 95),Z2639,(R u71 Z361 71)⟩,⟨Z596,Z1765,Z2843,Z596⟩,⟨(R u1 Z823 1),Z2126,Z3327,(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1127 u94 94),(R Z2404 u39 39),Z3984⟩,⟨(R u65 Z424 65),(R u62 (R u30 Z1509 30) 62),Z2663,(R u65 Z424 65)⟩,⟨(R (R u78 Z699 78) u94 94),Z1859,(R u57 Z2925 57),(R (R u78 Z699 78) u94 94)⟩,⟨Z891,(R (R Z2222 u105 105) u123 123),Z3445,Z891⟩⟩,⟨⟨Z161,Z1194,(R (R Z2460 u64 64) u176 176),Z4038⟩,⟨Z497,(R u95 Z1595 95),(R u37 Z2714 37),Z497⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 Z1911 37),(R u57 Z3015 57),(R u95 (R u71 Z748 71) 95)⟩,⟨Z932,(R u60 Z2240 60),Z3546,Z932⟩⟩,⟨⟨(R u78 Z290 78),Z1225,Z2548,Z4109⟩,⟨(R Z541 u67 67),Z1724,(R u120 Z2783 120),(R Z541 u67 67)⟩,⟨Z790,(R u120 Z2049 120),(R (R (R Z3236 u31 31) u64 64) u191 191),Z790⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2275 u124 124),Z3663,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u30 Z1081 30),(R u78 Z2368 78),Z3854⟩,⟨(R u71 Z367 71),Z1428,(R (R Z2644 u113 113) u123 123),(R u71 Z367 71)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2906 120),(R (R Z621 u5 5) u14 14)⟩,⟨(R u65 Z849 65),(R (R Z2143 u58 58) u170 170),Z3384,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1139 7),Z2414,(R (R Z3999 u26 26) u90 90)⟩,⟨Z455,(R u95 Z1581 95),Z2677,Z455⟩,⟨(R (R u78 Z703 78) u94 94),Z1868,(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R u78 Z703 78) u94 94)⟩,⟨Z903,(R u60 Z2226 60),Z3475,Z903⟩⟩,⟨⟨Z181,Z1209,Z2482,Z4053⟩,⟨(R Z514 u3 3),(R u95 Z1604 95),(R u101 Z2736 101),(R Z514 u3 3)⟩,⟨Z764,(R u101 Z1934 101),(R u62 (R u57 Z3112 57) 62),Z764⟩,⟨Z944,Z2250,Z3602,Z944⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),(R (R Z2565 u58 58) u178 178),Z4135⟩,⟨(R (R Z569 u28 28) u140 140),Z1729,(R u120 Z2795 120),(R (R Z569 u28 28) u140 140)⟩,⟨(R u78 Z796 78),(R u120 Z2054 120),(R u120 Z3299 120),(R u78 Z796 78)⟩,⟨Z1000,(R u101 Z2311 101),Z3670,Z1000⟩⟩⟩,⟨⟨⟨Z35,(R u30 Z1094 30),Z2382,Z3944⟩,⟨Z387,(R (R Z1444 u90 90) u124 124),(R u60 Z2649 60),Z387⟩,⟨(R u78 Z631 78),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2910 120),(R u78 Z631 78)⟩,⟨Z868,(R Z2191 u171 171),Z3390,Z868⟩⟩,⟨⟨Z87,(R u95 (R u71 Z1169 71) 95),(R Z2434 u103 103),(R (R Z4022 u26 26) u90 90)⟩,⟨Z470,(R u95 Z1585 95),(R u120 Z2685 120),Z470⟩,⟨(R u7 Z720 7),(R u101 Z1891 101),(R u60 (R u57 Z3001 57) 60),(R u7 Z720 7)⟩,⟨Z917,(R u60 Z2231 60),Z3495,Z917⟩⟩,⟨⟨Z185,(R u120 Z1215 120),Z2486,Z4064⟩,⟨Z522,(R u95 Z1637 95),(R u62 Z2758 62),Z522⟩,⟨Z776,(R u101 Z1940 101),(R u62 (R u30 Z3178 30) 62),Z776⟩,⟨Z950,Z2256,Z3635,Z950⟩⟩,⟨⟨Z334,Z1341,(R u122 Z2584 122),Z4142⟩,⟨Z579,Z1749,Z2821,Z579⟩,⟨(R u78 Z800 78),(R Z2059 u103 103),Z3317,(R u78 Z800 78)⟩,⟨Z1020,Z2330,Z3701,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1123 u94 94),Z2389,Z3953⟩,⟨(R u1 Z402 1),(R u95 Z1487 95),(R u60 Z2656 60),(R u1 Z402 1)⟩,⟨Z644,(R Z1842 u164 164),(R u57 Z2921 57),Z644⟩,⟨Z880,(R (R Z2217 u105 105) u123 123),Z3424,Z880⟩⟩,⟨⟨Z157,(R u95 (R u71 Z1175 71) 95),Z2439,(R (R Z4028 u26 26) u90 90)⟩,⟨(R u78 Z484 78),(R u95 Z1590 95),(R Z2697 u124 124),(R u78 Z484 78)⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),(R u57 Z3011 57),(R u71 Z740 71)⟩,⟨Z922,Z2236,Z3505,Z922⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1221 120),(R u57 Z2497 57),Z4074⟩,⟨Z529,(R u95 Z1642 95),(R u62 Z2771 62),Z529⟩,⟨(R Z780 u14 14),Z2022,(R (R Z3232 u64 64) u191 191),(R Z780 u14 14)⟩,⟨(R Z964 u67 67),Z2264,Z3644,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2613,(R u7 Z342 7)⟩,⟨Z592,Z1758,(R u120 Z2833 120),Z592⟩,⟨Z804,(R u57 Z2076 57),Z3322,Z804⟩,⟨(R Z1046 u5 5),(R u62 Z2341 62),Z3752,(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1072 u69 69),(R u78 Z2359 78),Z3823⟩,⟨(R u71 Z362 71),(R (R Z1391 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),(R u71 Z362 71)⟩,⟨Z597,Z1773,(R Z2858 u103 103),Z597⟩,⟨(R Z833 u145 145),(R (R Z2138 u58 58) u170 170),Z3328,(R Z833 u145 145)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1128 u94 94),Z2409,Z3987⟩,⟨(R (R Z436 u89 89) u105 105),(R u62 (R u30 Z1515 30) 62),(R u60 Z2667 60),(R (R Z436 u89 89) u105 105)⟩,⟨(R u78 Z700 78),Z1865,(R u57 Z2926 57),(R u78 Z700 78)⟩,⟨Z894,Z2223,Z3446,Z894⟩⟩,⟨⟨(R Z164 u3 3),Z1199,(R (R Z2461 u64 64) u176 176),Z4041⟩,⟨Z499,(R u95 Z1597 95),(R u37 Z2716 37),Z499⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),(R u62 (R u57 Z3106 57) 62),(R u71 Z749 71)⟩,⟨Z935,Z2241,Z3550,Z935⟩⟩,⟨⟨(R u78 Z293 78),(R u120 Z1226 120),Z2560,Z4113⟩,⟨(R Z545 u67 67),Z1726,Z2786,(R Z545 u67 67)⟩,⟨Z791,(R u120 Z2051 120),(R u95 Z3257 95),Z791⟩,⟨(R (R Z994 u28 28) u148 148),Z2276,Z3665,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u30 Z1087 30),(R u78 Z2370 78),Z3866⟩,⟨(R u71 Z369 71),Z1437,(R Z2645 u123 123),(R u71 Z369 71)⟩,⟨(R (R Z623 u5 5) u14 14),Z1799,(R u120 Z2907 120),(R (R Z623 u5 5) u14 14)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2165 u105 105),Z3385,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1145 7),Z2418,(R (R Z4017 u26 26) u90 90)⟩,⟨(R (R Z461 u14 14) u26 26),(R u95 Z1582 95),(R u120 Z2679 120),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R u78 Z704 78) u94 94),Z1869,(R u122 (R u121 Z2980 121) 122),(R (R u78 Z704 78) u94 94)⟩,⟨Z906,Z2227,Z3488,Z906⟩⟩,⟨⟨Z182,Z1210,Z2483,Z4056⟩,⟨(R Z515 u3 3),Z1606,(R u101 Z2742 101),(R Z515 u3 3)⟩,⟨Z765,(R u101 Z1936 101),(R u57 Z3116 57),Z765⟩,⟨Z945,Z2251,Z3604,Z945⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1250 57),(R (R Z2566 u58 58) u178 178),Z4139⟩,⟨(R (R Z571 u28 28) u140 140),Z1732,Z2798,(R (R Z571 u28 28) u140 140)⟩,⟨(R u78 Z797 78),Z2055,Z3300,(R u78 Z797 78)⟩,⟨Z1017,(R u101 Z2317 101),Z3689,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u30 Z1096 30),Z2383,Z3948⟩,⟨(R u1 Z389 1),(R (R Z1446 u90 90) u124 124),Z2650,(R u1 Z389 1)⟩,⟨(R u78 Z632 78),Z1818,(R u120 Z2911 120),(R u78 Z632 78)⟩,⟨Z871,(R Z2193 u171 171),Z3413,Z871⟩⟩,⟨⟨Z141,(R u71 Z1171 71),Z2435,(R (R Z4025 u26 26) u90 90)⟩,⟨(R u78 Z473 78),(R u95 Z1586 95),(R u120 Z2686 120),(R u78 Z473 78)⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),(R u60 (R u57 Z3002 57) 60),(R u7 Z723 7)⟩,⟨Z918,Z2232,Z3496,Z918⟩⟩,⟨⟨Z186,(R u120 Z1217 120),Z2487,Z4067⟩,⟨Z523,(R u95 Z1638 95),Z2760,Z523⟩,⟨Z777,(R u101 Z1941 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z777⟩,⟨Z952,Z2258,Z3637,Z952⟩⟩,⟨⟨(R u7 Z339 7),Z1355,(R Z2590 u113 113),(R u7 Z339 7)⟩,⟨Z581,Z1750,Z2824,Z581⟩,⟨Z801,(R u57 Z2067 57),Z3318,Z801⟩,⟨Z1021,(R u62 Z2332 62),Z3703,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1124 u94 94),Z2392,(R (R Z3981 u26 26) u90 90)⟩,⟨(R Z410 u137 137),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2657,(R Z410 u137 137)⟩,⟨(R Z651 u69 69),(R Z1843 u164 164),(R u57 Z2922 57),(R Z651 u69 69)⟩,⟨Z883,(R (R Z2219 u105 105) u123 123),Z3427,Z883⟩⟩,⟨⟨Z158,Z1182,Z2444,(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z490 u90 90),(R u95 Z1591 95),Z2700,(R Z490 u90 90)⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),(R u57 Z3012 57),(R u71 Z742 71)⟩,⟨Z924,(R u60 Z2237 60),Z3519,Z924⟩⟩,⟨⟨(R u78 Z284 78),Z1222,(R u57 Z2503 57),Z4105⟩,⟨Z531,(R Z1658 u94 94),(R u62 Z2773 62),Z531⟩,⟨(R u78 Z785 78),Z2026,(R (R (R Z3233 u31 31) u64 64) u191 191),(R u78 Z785 78)⟩,⟨(R Z969 u67 67),Z2267,Z3645,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1365 u28 28) u155 155),(R Z2615 u179 179),(R u7 Z343 7)⟩,⟨Z593,(R Z1760 u97 97),(R u120 Z2834 120),Z593⟩,⟨Z811,(R u57 Z2080 57),Z3323,Z811⟩,⟨Z1051,(R u62 Z2343 62),Z3754,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1075 u69 69),(R u78 Z2362 78),Z3824⟩,⟨(R u71 Z364 71),Z1425,(R (R Z2642 u113 113) u123 123),(R u71 Z364 71)⟩,⟨Z598,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2898 120),Z598⟩,⟨(R u65 Z840 65),(R (R Z2140 u58 58) u170 170),Z3359,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z65 65),Z1129,Z2411,Z3991⟩,⟨Z440,(R u30 (R (R Z1521 u14 14) u26 26) 30),(R u120 Z2674 120),Z440⟩,⟨(R (R u78 Z701 78) u94 94),Z1866,(R u57 Z2927 57),(R (R u78 Z701 78) u94 94)⟩,⟨Z897,Z2224,Z3449,Z897⟩⟩,⟨⟨Z178,(R Z1205 u56 56),Z2463,Z4042⟩,⟨Z503,(R u95 Z1598 95),(R Z2722 u181 181),Z503⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 Z1932 101),(R u62 (R u57 Z3110 57) 62),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z938 u3 3),(R u60 Z2242 60),Z3599,(R Z938 u3 3)⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1227 120),(R (R Z2562 u58 58) u178 178),Z4132⟩,⟨Z546,Z1727,(R u120 Z2791 120),Z546⟩,⟨Z794,Z2052,(R (R Z3258 u123 123) u125 125),Z794⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z2278 37),Z3666,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u30 Z1091 30),(R u78 Z2373 78),Z3868⟩,⟨(R u71 Z370 71),(R (R Z1442 u90 90) u124 124),(R (R Z2646 u113 113) u123 123),(R u71 Z370 71)⟩,⟨(R u78 Z626 78),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2908 120),(R u78 Z626 78)⟩,⟨Z864,Z2170,Z3386,Z864⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),(R Z2432 u103 103),(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R Z465 u14 14) u26 26),(R u95 Z1583 95),(R u120 Z2680 120),(R (R Z465 u14 14) u26 26)⟩,⟨(R u7 Z714 7),Z1870,(R (R (R u122 (R Z2998 u90 90) 122) u124 124) u126 126),(R u7 Z714 7)⟩,⟨Z909,(R u60 Z2229 60),Z3491,Z909⟩⟩,⟨⟨Z183,(R u120 Z1212 120),Z2484,Z4057⟩,⟨(R Z519 u3 3),(R u30 Z1620 30),(R (R Z2748 u113 113) u125 125),(R Z519 u3 3)⟩,⟨Z768,(R u101 Z1938 101),(R u57 Z3117 57),Z768⟩,⟨Z947,Z2253,Z3613,Z947⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),(R (R Z2567 u58 58) u178 178),Z4140⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1734 u33 33),Z2806,(R (R Z572 u28 28) u140 140)⟩,⟨(R u78 Z798 78),(R u120 Z2056 120),(R u120 Z3310 120),(R u78 Z798 78)⟩,⟨Z1018,(R (R Z2325 u105 105) u125 125),Z3690,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1114,Z2385,Z3951⟩,⟨(R u1 Z396 1),Z1447,Z2651,(R u1 Z396 1)⟩,⟨(R u78 Z635 78),Z1831,(R u57 Z2919 57),(R u78 Z635 78)⟩,⟨Z876,(R Z2194 u171 171),Z3417,Z876⟩⟩,⟨⟨Z155,(R u95 (R u71 Z1172 71) 95),Z2436,(R (R Z4026 u26 26) u90 90)⟩,⟨(R u78 Z477 78),(R u95 Z1588 95),Z2689,(R u78 Z477 78)⟩,⟨(R (R Z728 u31 31) u143 143),(R u101 Z1901 101),(R u60 (R u57 Z3003 57) 60),(R (R Z728 u31 31) u143 143)⟩,⟨Z919,Z2234,Z3500,Z919⟩⟩,⟨⟨Z187,Z1219,(R u57 Z2490 57),Z4071⟩,⟨Z525,(R u95 Z1639 95),(R u62 Z2762 62),Z525⟩,⟨Z778,Z1957,Z3211,Z778⟩,⟨Z958,Z2260,Z3641,Z958⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2594,(R u7 Z340 7)⟩,⟨Z588,Z1753,(R (R Z2829 u39 39) u56 56),Z588⟩,⟨Z802,(R u57 Z2070 57),Z3319,Z802⟩,⟨Z1022,(R u62 Z2335 62),Z3706,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1125,Z2394,Z3982⟩,⟨(R u65 Z415 65),(R u30 Z1502 30),(R u60 Z2661 60),(R u65 Z415 65)⟩,⟨(R u78 Z680 78),(R Z1844 u164 164),(R u57 Z2923 57),(R u78 Z680 78)⟩,⟨(R Z885 u26 26),(R (R Z2220 u105 105) u123 123),Z3430,(R Z885 u26 26)⟩⟩,⟨⟨Z159,Z1183,(R (R Z2456 u64 64) u176 176),(R (R Z4033 u26 26) u90 90)⟩,⟨Z493,(R u95 Z1592 95),(R u37 Z2703 37),Z493⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 Z1908 37),(R u57 Z3013 57),(R u95 (R u71 Z745 71) 95)⟩,⟨Z926,Z2238,Z3525,Z926⟩⟩,⟨⟨Z285,(R u120 Z1223 120),Z2541,Z4106⟩,⟨Z535,Z1712,(R Z2776 u56 56),Z535⟩,⟨(R u78 Z787 78),Z2029,(R (R (R Z3234 u31 31) u64 64) u191 191),(R u78 Z787 78)⟩,⟨Z970,(R Z2270 u124 124),Z3651,Z970⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2616 u179 179),(R u7 Z344 7)⟩,⟨Z594,(R Z1761 u97 97),(R u120 Z2837 120),Z594⟩,⟨(R u1 Z814 1),(R Z2086 u33 33),Z3324,(R u1 Z814 1)⟩,⟨Z1054,(R u62 Z2346 62),Z3756,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,Z2366,Z3825⟩,⟨(R u71 Z366 71),Z1426,(R Z2643 u113 113),(R u71 Z366 71)⟩,⟨Z599,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2902 120),Z599⟩,⟨(R u65 Z843 65),(R (R Z2141 u58 58) u170 170),Z3382,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1135 7),Z2412,Z3994⟩,⟨Z444,(R u95 Z1580 95),Z2676,Z444⟩,⟨(R (R u78 Z702 78) u94 94),Z1867,(R u57 Z2928 57),(R (R u78 Z702 78) u94 94)⟩,⟨Z902,Z2225,Z3469,Z902⟩⟩,⟨⟨Z179,(R Z1206 u56 56),Z2475,Z4050⟩,⟨Z512,(R u95 Z1603 95),(R u101 Z2729 101),Z512⟩,⟨Z758,(R u101 Z1933 101),(R u62 (R u57 Z3111 57) 62),Z758⟩,⟨(R Z940 u3 3),(R u60 Z2243 60),Z3601,(R Z940 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 Z1228 120),(R (R Z2563 u58 58) u178 178),Z4133⟩,⟨Z557,Z1728,(R u120 Z2792 120),Z557⟩,⟨(R u78 Z795 78),(R u120 Z2053 120),(R u120 Z3298 120),(R u78 Z795 78)⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2304 101),Z3668,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u30 Z1093 30),(R Z2376 u126 126),(R (R Z3942 u26 26) u90 90)⟩,⟨Z386,(R (R Z1443 u90 90) u124 124),Z2647,Z386⟩,⟨(R u78 Z628 78),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2909 120),(R u78 Z628 78)⟩,⟨Z865,Z2188,Z3388,Z865⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),(R Z2433 u103 103),(R (R Z4019 u26 26) u90 90)⟩,⟨(R u78 Z467 78),(R u95 Z1584 95),Z2683,(R u78 Z467 78)⟩,⟨(R u7 Z716 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 (R u57 Z3000 57) 60),(R u7 Z716 7)⟩,⟨(R Z914 u90 90),Z2230,Z3493,(R Z914 u90 90)⟩⟩,⟨⟨Z184,Z1213,Z2485,Z4058⟩,⟨Z520,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2753,Z520⟩,⟨Z775,(R u101 Z1939 101),(R u57 Z3118 57),Z775⟩,⟨Z948,Z2254,Z3632,Z948⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1253 57),(R u122 Z2582 122),Z4141⟩,⟨Z576,(R Z1735 u33 33),Z2817,Z576⟩,⟨(R u78 Z799 78),(R u120 Z2057 120),(R (R Z3313 u124 124) u126 126),(R u78 Z799 78)⟩,⟨Z1019,Z2329,Z3696,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1121,Z2388,Z3952⟩,⟨(R u1 Z401 1),(R (R Z1473 u31 31) u157 157),(R u60 Z2655 60),(R u1 Z401 1)⟩,⟨Z637,(R Z1839 u164 164),(R u57 Z2920 57),Z637⟩,⟨Z877,(R Z2195 u171 171),Z3420,Z877⟩⟩,⟨⟨Z156,(R u71 Z1174 71),Z2437,(R (R Z4027 u26 26) u90 90)⟩,⟨(R u78 Z479 78),(R u95 Z1589 95),(R u120 Z2692 120),(R u78 Z479 78)⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3010 57),(R u95 (R u71 Z739 71) 95)⟩,⟨Z921,(R u60 Z2235 60),Z3501,Z921⟩⟩,⟨⟨(R Z189 u67 67),Z1220,(R u57 Z2493 57),Z4073⟩,⟨Z526,(R u95 Z1641 95),(R u62 Z2770 62),Z526⟩,⟨(R Z779 u14 14),Z2011,Z3225,(R Z779 u14 14)⟩,⟨Z961,Z2262,Z3642,Z961⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2606,(R u7 Z341 7)⟩,⟨Z591,Z1754,(R (R Z2830 u39 39) u56 56),Z591⟩,⟨Z803,(R u57 Z2074 57),Z3321,Z803⟩,⟨Z1023,Z2340,Z3746,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1126 u94 94),Z2401,Z3983⟩,⟨(R u65 Z418 65),(R u62 (R u30 Z1504 30) 62),(R u60 Z2662 60),(R u65 Z418 65)⟩,⟨(R u78 Z696 78),Z1848,(R u57 Z2924 57),(R u78 Z696 78)⟩,⟨Z887,(R Z2221 u123 123),Z3443,Z887⟩⟩,⟨⟨Z160,Z1187,(R (R Z2458 u64 64) u176 176),Z4035⟩,⟨Z496,(R u95 Z1594 95),(R u37 Z2712 37),Z496⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),(R u57 Z3014 57),(R u71 Z746 71)⟩,⟨Z928,(R u60 Z2239 60),Z3545,Z928⟩⟩,⟨⟨(R u78 Z287 78),(R u120 Z1224 120),Z2547,Z4108⟩,⟨(R Z540 u67 67),Z1723,(R u120 Z2780 120),(R Z540 u67 67)⟩,⟨(R u78 Z788 78),(R (R Z2034 u39 39) u56 56),(R (R (R Z3235 u31 31) u64 64) u191 191),(R u78 Z788 78)⟩,⟨Z973,(R Z2273 u124 124),Z3661,Z973⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1367 u31 31) u155 155),(R Z2618 u179 179),(R Z360 u136 136)⟩,⟨Z595,(R Z1763 u97 97),(R u120 Z2839 120),Z595⟩,⟨(R u1 Z819 1),Z2117,Z3325,(R u1 Z819 1)⟩,⟨Z1058,(R Z2351 u14 14),Z3810,Z1058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
