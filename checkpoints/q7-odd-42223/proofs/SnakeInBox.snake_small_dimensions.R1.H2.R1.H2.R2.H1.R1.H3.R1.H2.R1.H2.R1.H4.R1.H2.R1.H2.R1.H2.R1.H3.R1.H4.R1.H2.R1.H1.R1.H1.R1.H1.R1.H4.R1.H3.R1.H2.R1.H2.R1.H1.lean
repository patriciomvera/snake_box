import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2479892 : Store4 := (node (node (node (node (node (lf 155653) (lf 96218878664867) (lf 4501428942933745877018) (lf 3244303)) (node (lf 1433745) (lf 101716973658265) (lf 9445746397716005191888) (lf 3178861)) (node (lf 972878685320454294) (lf 56630687899719) (lf 128108608430249) (lf 116559507521576)) (node (lf 1335331) (lf 12396576851988690042896) (lf 2056439) (lf 13422420040))) (node (node (lf 2483200005) (lf 7449485359) (lf 6510321741) (lf 3211553)) (node (lf 14027071633) (lf 8523358271) (lf 15504007331) (lf 475143)) (node (lf 990879889489084556) (lf 468418346611146760) (lf 7315693645) (lf 15436447846)) (node (lf 10773348921001831055364) (lf 14698586323) (lf 17114783959) (lf 125358687682646))) (node (node (lf 1630343) (lf 1369129474381430800) (lf 69825498701915) (lf 3326257)) (node (lf 29138736029701) (lf 1597507) (lf 9003056068993060733092) (lf 15033491552)) (node (lf 14966595743) (lf 876623) (lf 17114718443) (lf 13422362682)) (node (lf 25841275035683) (lf 1098997070630109380) (lf 8188166236) (lf 25841275035683))) (node (node (lf 110512261243017) (lf 12148170899) (lf 9371954918371161129118) (lf 3244363)) (node (lf 118208171548823) (lf 55531042021381) (lf 1908841) (lf 10469531676)) (node (lf 53328528777233) (lf 15906480325) (lf 1071986469257216176) (lf 15033172032)) (node (lf 1384489) (lf 119311441764553) (lf 3162371) (lf 1384489)))) (node (node (node (lf 1204357) (lf 95119232770189) (lf 14832853147) (lf 3178773)) (node (lf 927837191354318982) (lf 4362559541) (lf 9445746397715736690848) (lf 3309935)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 1049465172316979368) (lf 126455112319016)) (node (lf 11476967587) (lf 123709085524113) (lf 2056419) (lf 125357748158536))) (node (node (lf 11074117765) (lf 7449600047) (lf 6241820701) (lf 3326241)) (node (lf 5570207763) (lf 8523341883) (lf 59930162520133) (lf 1597447)) (node (lf 1302559) (lf 119310502125705) (lf 130307900350637) (lf 13087703092)) (node (lf 125906229436579) (lf 1744981) (lf 1007707) (lf 126459138850916))) (node (node (lf 40134925950981) (lf 11879686289) (lf 69825498701855) (lf 3309885)) (node (lf 46732801122309) (lf 811075) (lf 61029808365639) (lf 92369177608216)) (node (lf 12819095703) (lf 1925325) (lf 17114718383) (lf 14362001466)) (node (lf 56628003282983) (lf 52232641372183) (lf 69827176546398) (lf 56628003282983))) (node (node (lf 95118293049477) (lf 101716973740197) (lf 53332689952801) (lf 3178833)) (node (lf 18143619768341) (lf 125907840344261) (lf 7047274569) (lf 123155772080156)) (node (lf 53330676293649) (lf 663631) (lf 1007715) (lf 13422362691)) (node (lf 468396903785332744) (lf 119311441666201) (lf 3252619) (lf 468396903785332744)))) (node (node (node (lf 1335431) (lf 1062946280693907620) (lf 1810525) (lf 3227927)) (node (lf 5435957257) (lf 532533) (lf 7181475939) (lf 3219847)) (node (lf 119857371898002) (lf 1646665) (lf 8255299691) (lf 1409091)) (node (lf 29139809902627) (lf 5839167571) (lf 1859763) (lf 15301640271))) (node (node (lf 1105927) (lf 12819226795) (lf 123709890928845) (lf 3211559)) (node (lf 945853788618670227) (lf 8523341855) (lf 486445941139456068) (lf 13422878792)) (node (lf 2080595991) (lf 128107668906181) (lf 130307497500845) (lf 116560312827956)) (node (lf 99517145063557) (lf 50583239802948) (lf 8523833403) (lf 99517145063557))) (node (node (lf 40134926082057) (lf 3557187619) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 1677910035) (lf 1859779) (lf 468430992672604198) (lf 10201194520)) (node (lf 18144022470681) (lf 1925339) (lf 17248936173) (lf 17046683706)) (node (lf 88859811084653856798556166) (lf 51682885550102) (lf 9445881521099734106334) (lf 88859811084653856798556166))) (node (node (lf 647185) (lf 134152566751396) (lf 53332488618016) (lf 3342673)) (node (lf 13745371906056) (lf 125908377247941) (lf 7047258153) (lf 98967321215016)) (node (lf 88521357631641) (lf 1712335) (lf 811059) (lf 14228676692)) (node (lf 8560118009301034123428) (lf 123709622395033) (lf 3326211) (lf 8560118009301034123428)))) (node (node (node (lf 1089541) (lf 1433647) (lf 51133398294557) (lf 3244315)) (node (lf 10805715085) (lf 1564735) (lf 15504023779) (lf 1409031)) (node (lf 88521223397517) (lf 44535120437257) (lf 16040943787) (lf 14228488276)) (node (lf 55528894308389) (lf 5839151123) (lf 16443547829) (lf 123159530176596))) (node (node (lf 581639) (lf 1450033) (lf 1008927827197329612) (lf 3326251)) (node (lf 46731190509587) (lf 4362592305) (lf 486445941139210276) (lf 14228185172)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 69826438291503) (lf 126455917625396)) (node (lf 125906229502117) (lf 121510599237829) (lf 17114816731) (lf 125906229502117))) (node (node (lf 110511187370117) (lf 417811) (lf 123710025162911) (lf 3260743)) (node (lf 5838659603) (lf 55531042054213) (lf 8781695141208057757862) (lf 11544002588)) (node (lf 53330676293663) (lf 6241787981) (lf 17248936113) (lf 647232)) (node (lf 783718705347707014) (lf 9076770979996205891734) (lf 9445881518900173848766) (lf 783718705347707014))) (node (node (lf 647215) (lf 4161159206) (lf 141302345474257) (lf 3211615)) (node (lf 101715631349897) (lf 7822338331541218279556) (lf 128108608659657) (lf 13087604776)) (node (lf 123705863938201) (lf 1712209) (lf 2056437) (lf 15033983072)) (node (lf 1400875) (lf 1008925627771322520) (lf 3227913) (lf 1400875))))) (node (node (node (node (lf 286739) (lf 129204361732267) (lf 14967087323) (lf 3260687)) (node (lf 1302663) (lf 12416614568) (lf 8302034753247350751392) (lf 3211631)) (node (lf 972878684850667656) (lf 98530627489893313900199942) (lf 15638241481) (lf 117659019165736)) (node (lf 2617548835) (lf 15101206733) (lf 2023651) (lf 116561655005256))) (node (node (lf 4630683653) (lf 7449468971) (lf 53332555702301) (lf 3244321)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 15772442787) (lf 1105978)) (node (lf 120957017759898) (lf 119310502125765) (lf 1639370194860933196) (lf 12080070708)) (node (lf 10773348927598900822020) (lf 14295916691) (lf 16577781975) (lf 126458199326806))) (node (node (lf 1122313) (lf 11879702701) (lf 53332690034719) (lf 3195197)) (node (lf 46730922074117) (lf 565315) (lf 9003074083391570215076) (lf 15301640199)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 16040943791) (lf 647226)) (node (lf 2751782947) (lf 1098999269653364932) (lf 2089087) (lf 2751782947))) (node (node (lf 6198790635083801870468) (lf 1482805) (lf 1843297) (lf 3260747)) (node (lf 711652314142883974) (lf 97926090784102505085681668) (lf 7047274597) (lf 109961632350236)) (node (lf 35736342700049) (lf 13758931085) (lf 1153052362329948336) (lf 15301640256)) (node (lf 26940786663433) (lf 119311441764505) (lf 3187075) (lf 26940786663433)))) (node (node (node (lf 1335429) (lf 97318390243469) (lf 14967070931) (lf 3227925)) (node (lf 1187857) (lf 532539) (lf 9445746396616225063072) (lf 3342703)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 1925227) (lf 12081004596)) (node (lf 11476983971) (lf 14027399313) (lf 2056403) (lf 126457259802696))) (node (node (lf 13221601413) (lf 11879702699) (lf 123709890978005) (lf 3178789)) (node (lf 5570224147) (lf 69823216705583) (lf 59930162520101) (lf 1105987)) (node (lf 2214846487) (lf 128106595147913) (lf 15906676941) (lf 109963242962996)) (node (lf 99517413531813) (lf 51132995625029) (lf 1007675) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 11879653521) (lf 69825364451415) (lf 3326269)) (node (lf 83417800140907063963435012) (lf 1614019) (lf 61029808136231) (lf 98966247473176)) (node (lf 14966579351) (lf 1794255) (lf 140203773485287) (lf 15033172026)) (node (lf 6912548903) (lf 51682885648454) (lf 69827176546366) (lf 6912548903))) (node (node (lf 112711552966797) (lf 101167217918116) (lf 53332622934096) (lf 3211601)) (node (lf 13745439023113) (lf 125908377215173) (lf 7047274537) (lf 125354795368476)) (node (lf 87045020344130017658339344) (lf 647239) (lf 1007699) (lf 13423370312)) (node (lf 468400752277372936) (lf 123709622493385) (lf 3260675) (lf 468400752277372936)))) (node (node (node (lf 1597587) (lf 1062946280693907596) (lf 53332555817045) (lf 3277079)) (node (lf 3288604689) (lf 532509) (lf 6778806307) (lf 10469212167)) (node (lf 1286173) (lf 44535120453701) (lf 7449960491) (lf 1597612)) (node (lf 55528088969251) (lf 6107603027) (lf 1728691) (lf 15435874383))) (node (node (lf 73735) (lf 16040452267) (lf 123709890928797) (lf 3227943)) (node (lf 15944596496403) (lf 12819218590) (lf 486445941139456036) (lf 1105999)) (node (lf 6375596059) (lf 8560262142083443769540) (lf 1957999) (lf 117659824472116)) (node (lf 125906229469349) (lf 50583239802900) (lf 8255266875) (lf 125906229469349))) (node (node (lf 79791760533807327459983364) (lf 3557187603) (lf 140202833862875) (lf 3260741)) (node (lf 47830433718291) (lf 1613893) (lf 495453140528185382) (lf 116558433779736)) (node (lf 53328528793629) (lf 1053962173398220994) (lf 16040960209) (lf 548928)) (node (lf 96218610196643) (lf 9076798002144061571270) (lf 9445881521099734106302) (lf 96218610196643))) (node (node (lf 385031) (lf 134152768102564) (lf 123710025212113) (lf 3227987)) (node (lf 17593863946248) (lf 117111747289221) (lf 57731139051561) (lf 11274764328)) (node (lf 123705863954589) (lf 1695943) (lf 679987) (lf 14362001475)) (node (lf 8560081976655523119240) (lf 1008925627905638600) (lf 3350935) (lf 8560081976655523119240)))) (node (node (node (lf 1409359877) (lf 3288719403) (lf 53332555767885) (lf 3277083)) (node (lf 10805715081) (lf 4362592315) (lf 15772459235) (lf 1409159)) (node (lf 121506840682651) (lf 468418346611163204) (lf 9224444023324234498218) (lf 14362706006)) (node (lf 55528088969221) (lf 6107586579) (lf 16443416757) (lf 125358553464916))) (node (node (lf 1122439) (lf 35737416622121) (lf 995415378645057692) (lf 3178801)) (node (lf 46732801122323) (lf 4362592289) (lf 9003074085041039229124) (lf 14362001415)) (node (lf 3468267126628559306774) (lf 8560262142083443753096) (lf 13503516619794991923246) (lf 524346)) (node (lf 125905692565637) (lf 9003002018649834406084) (lf 1007725) (lf 125905692565637))) (node (node (lf 110512261111941) (lf 3959840803) (lf 140202833862815) (lf 3342663)) (node (lf 5838725143) (lf 46734143692805) (lf 9076843046387410583718) (lf 98966515908636)) (node (lf 18143888220177) (lf 7315628109) (lf 17248919785) (lf 1695808)) (node (lf 1035920284480454790) (lf 9076798002144061472918) (lf 9408965512754617893054) (lf 1035920284480454790))) (node (node (lf 9961593105864873607174) (lf 4161159190) (lf 141302345474209) (lf 3244383)) (node (lf 119309428072601) (lf 8412634141899923931268) (lf 128108608659625) (lf 109962437656616)) (node (lf 123705863938193) (lf 53331750395977) (lf 2007267) (lf 15301640259)) (node (lf 32438747488291) (lf 1794139) (lf 3326217) (lf 32438747488291))))) (node (node (node (node (lf 9518817198302440767492) (lf 129204227498147) (lf 14832853203) (lf 3293455)) (node (lf 1433735) (lf 12416516248) (lf 9445746397716005191840) (lf 3244399)) (node (lf 972878685320454280) (lf 98531217785703672605851654) (lf 15638241449) (lf 123156577386536)) (node (lf 3422855203) (lf 14027432081) (lf 2023635) (lf 117661166649416))) (node (node (lf 4630814725) (lf 4228243495) (lf 6510321693) (lf 3277089)) (node (lf 1204243) (lf 4228341807) (lf 1876069) (lf 524295)) (node (lf 120956816408716) (lf 110514274869385) (lf 15906726117) (lf 12080119860)) (node (lf 99517145063587) (lf 14698602707) (lf 1040507) (lf 125359358771296))) (node (node (lf 22541666164741) (lf 11879702697) (lf 69825498701911) (lf 3244349)) (node (lf 46732801155093) (lf 581699) (lf 9003074085041038983332) (lf 15301927012)) (node (lf 12819095707) (lf 1695949) (lf 17114718439) (lf 1695802)) (node (lf 56627600613411) (lf 1098999269854716100) (lf 69827243663455) (lf 56627600613411))) (node (node (lf 7379454313395251101828) (lf 3557072917) (lf 53332690051153) (lf 3293515)) (node (lf 963857191810515078) (lf 97926681079912863791333380) (lf 57731273498697) (lf 116558702215196)) (node (lf 53328528744465) (lf 15906611405) (lf 1153052362061512880) (lf 15435874368)) (node (lf 26940786647049) (lf 123709622509769) (lf 3195139) (lf 26940786647049)))) (node (node (node (lf 1597573) (lf 130303739076749) (lf 14967070875) (lf 3277077)) (node (lf 2214731785) (lf 483381) (lf 1859683) (lf 3252619)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 7449976939) (lf 1409082)) (node (lf 8338730055520019054755) (lf 8265082710607389065360) (lf 2056371) (lf 14227767375))) (node (node (lf 13221798021) (lf 12819243183) (lf 123709890977949) (lf 3227941)) (node (lf 3025491222364862709779) (lf 69823216705567) (lf 59930430971941) (lf 1597575)) (node (lf 4228128799) (lf 119311039013061) (lf 15906676909) (lf 12080242740)) (node (lf 95119098552453) (lf 46734814781461) (lf 8523833451) (lf 95119098552453))) (node (node (lf 40133852274697) (lf 1466419) (lf 69825364418591) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 1630403) (lf 495453140528414790) (lf 10201022488)) (node (lf 14966841503) (lf 1925327) (lf 9372022478413690945710) (lf 15301640250)) (node (lf 6912532515) (lf 51682885648406) (lf 69827176415294) (lf 6912532515))) (node (node (lf 139271) (lf 134152768102578) (lf 53332622934048) (lf 3244369)) (node (lf 18143619751945) (lf 117111478853765) (lf 57731273269289) (lf 126454307012636)) (node (lf 87046200935750735069642768) (lf 778319) (lf 1007667) (lf 1597519)) (node (lf 468400752277356552) (lf 123709622493337) (lf 3285391) (lf 468400752277356552)))) (node (node (node (lf 1597603) (lf 1062944631225090188) (lf 6510321755) (lf 3326231)) (node (lf 5436088337) (lf 434205) (lf 7181492323) (lf 11274616839)) (node (lf 2214830101) (lf 40136939708425) (lf 16040960235) (lf 13423181896)) (node (lf 55528894275619) (lf 5704933395) (lf 9224480056518695862450) (lf 17046683727))) (node (node (lf 188423) (lf 16040452263) (lf 123709890863261) (lf 3195179)) (node (lf 29138736029715) (lf 17047216302) (lf 468429893160960036) (lf 1695879)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 69826438324327) (lf 123157382692916)) (node (lf 125905424130181) (lf 46734747664404) (lf 8255135803) (lf 125905424130181))) (node (node (lf 79791760605864921497911300) (lf 483379) (lf 123710025195679) (lf 3211591)) (node (lf 2080579607) (lf 46734412161093) (lf 9076870068535266394310) (lf 125354526933016)) (node (lf 35736342749209) (lf 1679437) (lf 16040960177) (lf 1597504)) (node (lf 127004935774371) (lf 8191327264458147414166) (lf 9445881521099733975230) (lf 127004935774371))) (node (node (lf 385055) (lf 3422871575) (lf 123710025179297) (lf 3277139)) (node (lf 17593863929864) (lf 125908377182341) (lf 7047028777) (lf 11274813480)) (node (lf 123705863954585) (lf 1827023) (lf 67076786634802) (lf 14362894422)) (node (lf 8560118005452542083208) (lf 1008925627905638552) (lf 3178761) (lf 8560118005452542083208)))) (node (node (node (lf 2483101701) (lf 3288719399) (lf 6510321749) (lf 3326235)) (node (lf 14026940553) (lf 4362592303) (lf 15369789603) (lf 12080021511)) (node (lf 121506572230797) (lf 468414498119122952) (lf 1941613) (lf 15033794656)) (node (lf 55528894275589) (lf 102157552558725185994768402) (lf 134705476960436) (lf 126458065109076))) (node (node (lf 1237127) (lf 35737416572945) (lf 1826911) (lf 3211569)) (node (lf 15944596496389) (lf 35738356162593) (lf 9003074085041039229092) (lf 14362402902)) (node (lf 10805829783) (lf 647245) (lf 13503584176538449985582) (lf 548922)) (node (lf 125906229436549) (lf 990910679573217476) (lf 1007709) (lf 125906229436549))) (node (node (lf 110511187435657) (lf 3959840787) (lf 140202699612375) (lf 3162443)) (node (lf 84023517438318590189256710) (lf 55530236715013) (lf 9076870068535266164902) (lf 10469457948)) (node (lf 35736342732825) (lf 14832771277) (lf 1153052362330144976) (lf 14227767360)) (node (lf 1035923583082487942) (lf 9076798001593970114710) (lf 17249067233) (lf 1035923583082487942))) (node (node (lf 1187975) (lf 3355754518) (lf 123709622460577) (lf 3277151)) (node (lf 119309428007049) (lf 8412670172895966150788) (lf 15638257865) (lf 11274936360)) (node (lf 123705863905425) (lf 53331750395921) (lf 2007251) (lf 15302418532)) (node (lf 1342130966160039970) (lf 6376104027) (lf 3162383) (lf 1342130966160039970))))) (node (node (node (node (lf 1106053) (lf 128654538793122) (lf 16846135515) (lf 3326223)) (node (lf 1433759) (lf 4501284809600976371738) (lf 9445746397716005126304) (lf 3285391)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 15638012073) (lf 125355600674856)) (node (lf 3615787041520735256611) (lf 15101206729) (lf 2023603) (lf 123158724870216))) (node (node (lf 13221568645) (lf 7449468967) (lf 6241820749) (lf 3293473)) (node (lf 1543675923) (lf 4228341791) (lf 57731139264549) (lf 1105984)) (node (lf 120957017759884) (lf 128107668906183) (lf 15906726061) (lf 12080144436)) (node (lf 99517413499043) (lf 14430134419) (lf 1007723) (lf 126458870415456))) (node (node (lf 40133852209157) (lf 11879686313) (lf 53332690001951) (lf 3277117)) (node (lf 46731190509573) (lf 680003) (lf 1892455) (lf 15435874311)) (node (lf 14966579355) (lf 1794253) (lf 16040911023) (lf 14227767354)) (node (lf 3154452519) (lf 1761367) (lf 69826438225983) (lf 3154452519))) (node (node (lf 95118293082253) (lf 29140413874196) (lf 53332690051105) (lf 3342667)) (node (lf 1253401) (lf 117111747322053) (lf 57731273498665) (lf 117658213859356)) (node (lf 53330676293657) (lf 8707854109071898083468) (lf 1153051262549885104) (lf 17046683712)) (node (lf 468400752277372964) (lf 123709622509721) (lf 3227907) (lf 468400752277372964)))) (node (node (node (lf 1204359) (lf 792728653582860428) (lf 9224371956933029675162) (lf 3211543)) (node (lf 3288473609) (lf 483357) (lf 6913040483) (lf 3187075)) (node (lf 120407060603027) (lf 8486466157489704943750) (lf 7449960547) (lf 1409088)) (node (lf 1351717) (lf 1728595) (lf 1859795) (lf 14362001487))) (node (node (lf 882795696314450053) (lf 11745452199) (lf 121510733455517) (lf 3309861)) (node (lf 10403111059) (lf 8523341871) (lf 59930162274341) (lf 13422362631)) (node (lf 6375612447) (lf 114912455598217) (lf 15906480301) (lf 13893009460)) (node (lf 125905692598437) (lf 51132995510293) (lf 8523833435) (lf 125905692598437))) (node (node (lf 40134926016521) (lf 434227) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 1237015) (lf 1728707) (lf 495453140528414758) (lf 10201071640)) (node (lf 1318945) (lf 1925315) (lf 16040960233) (lf 15435874362)) (node (lf 6912598055) (lf 47834259308566) (lf 69826371108926) (lf 6912598055))) (node (node (lf 385041) (lf 1098979476296319140) (lf 53332622835744) (lf 3293521)) (node (lf 17593863946260) (lf 125907571875973) (lf 7047258185) (lf 11544100904)) (node (lf 87046201075363972919820304) (lf 909391) (lf 811091) (lf 14227767363)) (node (lf 97318121824393) (lf 119311307448473) (lf 3293443) (lf 97318121824393)))) (node (node (node (lf 873787397950718084) (lf 1062946280693858444) (lf 6241869909) (lf 3195163)) (node (lf 5436219409) (lf 1423172670513905692) (lf 6913024035) (lf 11275395112)) (node (lf 6241361941) (lf 44535120453641) (lf 15906726059) (lf 1409103)) (node (lf 29139809902597) (lf 6107619411) (lf 16443547861) (lf 117661971955796))) (node (node (lf 319495) (lf 8781505959783715651750) (lf 121510330736797) (lf 3309867)) (node (lf 46730922074131) (lf 17047216286) (lf 486444291670442020) (lf 14227767303)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 69826438324271) (lf 125356405981236)) (node (lf 99517413499013) (lf 50583239688212) (lf 17114816747) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 417827) (lf 140202833862871) (lf 3227975)) (node (lf 5838675991) (lf 55530505183301) (lf 9076870068535266394278) (lf 92369446043676)) (node (lf 53328528793625) (lf 5436448837) (lf 17248936169) (lf 13422362688)) (node (lf 127005338443943) (lf 9076798002144061571222) (lf 9445881521099197104318) (lf 127005338443943))) (node (node (lf 647199) (lf 4228177943) (lf 141302345474265) (lf 3342675)) (node (lf 119309428007063) (lf 8412670172896167502018) (lf 15638257893) (lf 11274838056)) (node (lf 88521223381137) (lf 1958095) (lf 2023669) (lf 15033172035)) (node (lf 8560118009301034107016) (lf 977398781112287384) (lf 3211529) (lf 8560118009301034107016)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 53332555767837) (lf 3178785)) (node (lf 11879587985) (lf 4362592287) (lf 15772475619) (lf 12080701492)) (node (lf 87971467575436) (lf 468418346611163144) (lf 7315742821) (lf 15302230116)) (node (lf 10773132748219717271556) (lf 14430150867) (lf 17114783975) (lf 123159664394326))) (node (node (lf 1368199) (lf 1369121227842846736) (lf 53332690034775) (lf 3309873)) (node (lf 46731190542357) (lf 35738289045536) (lf 8707908163813707907236) (lf 15033171975)) (node (lf 12819112095) (lf 745551) (lf 16040943847) (lf 1597498)) (node (lf 1368103) (lf 1098999269854716114) (lf 893021) (lf 1368103))) (node (node (lf 110512261177481) (lf 12148170915) (lf 8265145767599913156766) (lf 3195211)) (node (lf 118207768879251) (lf 55531042086981) (lf 9076870067985174806694) (lf 10469507100)) (node (lf 53328528777241) (lf 14832738501) (lf 1153052362330144944) (lf 14362001472)) (node (lf 1035923583015338118) (lf 123709622509781) (lf 17249059040) (lf 1035923583015338118))) (node (node (lf 1302673) (lf 4161060886) (lf 141302345441441) (lf 3318163)) (node (lf 972865490711134344) (lf 1630279) (lf 15638257833) (lf 13892911144)) (node (lf 725166411895472272) (lf 53331750363153) (lf 2007219) (lf 15435874371)) (node (lf 1342130966965370923) (lf 6376087579) (lf 3211535) (lf 1342130966965370923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ea3d5c2eb0775 0xa7c3d6c3cd0ae6 0xf3a3d7c0db088e 0x15c413c47b181ae) (w 0x1ed60e584cf0f67 0xec21a7c34f002d 0x1d043a6874705b2 0x5ec0b980888f6f)) (q (w 0x6ac0dc85088f73 0x17f4347863a8f77 0x17c23dec07b047e 0x19822f8c0050be6) (w 0x141a185e70d1a 0x179a3e0c2df0f7f 0x17fa2f3c0050bd2 0x1403d85e50d22))) (q (q (w 0x1f0e14587408bd3 0x85c1098189040d 0x14b40dc84bc8313 0x1f1e0e582788f8b) (w 0x17ce03d85f30c0d 0x15c413e46078cb6 0x1a3c2fa47c9899e 0x1f2e03d80550bfa)) (q (w 0x1caa3e6c4eb0f15 0xe8c1df47cf8522 0x1f4e1cf83d28fa3 0x1f5621a842d06a5) (w 0xaca3ebc1cb099d 0xf5a3ecc40f028a 0x98413647db873e 0x1f7e16983c08fbb)))) (q (q (q (w 0xd0c2ff86910cbd 0xaa42e647e180f6 0x1f9614086f48fc7 0x1f9e39f86a3002d) (w 0xeea3f4c3a30161 0x138c25a47eb8b1e 0x1dc400b47ed891e 0x1fbe14087248ee3)) (q (w 0x183c31ac6910c69 0x1fce123870e8fe3 0xf5a30bc6910c2d 0xe441da47f58b42) (w 0x1fe62c783c08fef 0x2223fdc3a1077d 0x9e2116c22d027e 0xb3419b47fd849e))) (q (q (w 0x99a3ffc0170596 0x1fb43b14801849e 0x168c1ec48038eca 0x1a1c32c48058612) (w 0x6ac12381f68cb3 0x202615085ca900f 0x12ea405c1a704e1 0xa24386480d8932)) (q (w 0x204622285cc901f 0x1752409c2a90ecd 0xd0a40ac4570b42 0x127425e48178cbe) (w 0x206e1c783d69033 0x173240ec2a904f5 0x24418d481f8ada 0x10342304821863a))))) (q (q (q (q (w 0x143c2584823828e 0x23415f48258a1a 0x123c2594827811e 0x178c32e83429053) (w 0x16417683368bc7 0x149424d84ba866f 0x20b612280889057 0x126417584f90981)) (q (w 0x20c617883ba905f 0x20ce0e584ed03d1 0x20d627381cb03cd 0x20de01a803704f9) (w 0x9ae135857f04e5 0x168c18484f909b5 0x14407842738932 0x20ee0a181109073))) (q (q (w 0x9e241ec1cb09a1 0x85a152c1c7054a 0x6fc268483f80d6 0x17b43314841891e) (w 0x141c2b345ed8686 0x210e03581268cc7 0x57c422c05101e9 0x212616c83b6908f)) (q (w 0x212e25a856f0769 0x20ea426c41f1091 0x59c077483b815e 0x214623380ee909f) (w 0xec2429c48f0961 0x19841a148558722 0x215e17f84d48cc3 0x12f2423c0bf108d)))) (q (q (q (w 0x6e4138485989ee 0x21761c883b290b7 0x13320a3c1470221 0x17fc03d485f891e) (w 0x218606b80ee8bff 0x9ea431c30109a1 0x15cc1d9486581ae 0xb64429486784ce)) (q (w 0x21ae0cc880090d3 0x21b606a80d10bd1 0x1efa437c56b0765 0xf12438c495092e) (w 0xf021dec3bd0afa 0xf162cd826f0b26 0x1d42439c58f09bd 0x21de3b388758516))) (q (q (w 0x9f243cc37f063d 0x199c1a1487b849e 0x167c2a284d48ccf 0x17e634685f890fb) (w 0x12328c68d0ca1 0x17322f0c68f0bc2 0x10fc1e5487f8b4a 0x13f426b4397872e)) (q (w 0x22062bb857b0a8a 0x222441c28d0e75 0x126443e48858d46 0x222606783d6910f) (w 0x10e2445c5030975 0xe441e7488d86a2 0x13142bd84be911f 0x13162b583b0897f)))))) (q (q (q (q (q (w 0x22461bb83710ac9 0x16062ec85810bad 0x175e1c88301079d 0xcca2ecc7cd0df5) (w 0x1c223e6c2cb059a 0x17662ec84f509d2 0x224e1af835d0665 0x2256202840307a5)) (q (w 0x159c1b2851506a5 0x37c1eb48978aca 0x15bc1d684b49133 0x15042938562875b) (w 0x10ee089843a9137 0x227627e85450ac9 0x1cfe39f87d50db9 0x225a17ec2cb05f9))) (q (q (w 0x14bc2b147cd8f9a 0xa5414686dc8fab 0x1d442228748912f 0x93c3e3489f8e96) (w 0x228e1e484d09143 0xf6a301c6870c05 0xf6a452c5a30612 0x12fa1eac3d50b0a)) (q (w 0x187a1edc52d035e 0x5ac30fc5fd0d1e 0x70c0c348a780f6 0x12642d184de9153) (w 0x187e30f807a9157 0x1f82456c3ad0761 0x12fa457c44d0896 0x31443348b18a5a)))) (q (q (q (w 0xd741b285629167 0x157c23c8560916b 0x22163a2888488f3 0xfc4241c3870905) (w 0x197c3488682916f 0xad232fc3430a76 0x173215ac2b7010e 0x150c28d42b7887a)) (q (w 0x92412180889173 0x1a3c34085229177 0x49a291c3430cba 0x170232ec08900ce) (w 0x15c425946818b4a 0x27e04f822c917b 0x13c4116c2d90971 0x230616c831a917f))) (q (q (w 0x842461c41d0b81 0x2440f648c5840a 0x23260e581e8918f 0x12465c43d10fd) (w 0x35c13e45e58bca 0x180e301807a919b 0xf361c880d70799 0x233e2d1830909a9)) (q (w 0x23463a784e90e81 0x208a469c48f099d 0xb34186482386ea 0x76e01f81da861b) (w 0xc2a1bbc3770a99 0xb34187430b859a 0x117e1ba845e861f 0xbda17dc2cb05f5))))) (q (q (q (q (w 0xdd423042f78596 0x77e01f81de86eb 0x7720ecc03f03b1 0xf4071403f807e) (w 0x39601e80e481c7 0x18a0eec3710719 0xec03240638076 0xbe616582f880cb)) (q (w 0x20ba1b8c59b0fb9 0x16643e2438d8b2e 0x37601a80dc88c3 0xc12181c0390605) (w 0xe418343058072 0x14e0198052860f 0xb8a02ac03300a9 0xdb422742e38586))) (q (q (w 0x11461b68450889f 0xb9229dc36f0a75 0xda41c042e58586 0x14f61b7853c8703) (w 0x7421cec2c70739 0x95440e41d1806e 0x1f1627188288a9b 0x1cfa19bc3ef066d)) (q (w 0xcc3e5473f8e8a 0x207616488708f97 0x21b232fc36f0cbd 0x22443e64829806a) (w 0x17ae2f580048f9b 0x1ea002c5ef0009 0x17f403d45ef8c02 0x1ee302807a8bfb)))) (q (q (q (w 0xe721a1c6650685 0x19dc1ce46018cea 0xe76339839c8c0b 0x190a2fec68f0bf9) (w 0x1a442f246438d22 0x199634888168bcb 0x182a32bc68d0cad 0x1a34308460b8d1a)) (q (w 0x18b6346862c8c23 0xe72319c68d0c65 0x1a1c329439d8d1a 0x17ae34385ea8ca7) (w 0x189a337c67f0cdd 0x19fc00246278cfe 0x1ee33f807a800b 0x17ea1a1c67f0685))) (q (q (w 0x193430a45fb8c9a 0x1876326861c8c2b 0x18e2314c64d0c51 0x193432046398c9a) (w 0x192e326864a8c83 0x5a168c2d1002d 0xb3c00b42cb8596 0xb061608016859f)) (q (w 0x5a166c2cd002d 0x1db400b464d8d52 0x19d63b580168ce7 0x5a33bc713002d) (w 0x1df400b467f8df2 0x1a363ba80168d0f 0x5a347c729002d 0x1de400b46918eaa))))))) (q (q (q (q (q (q (w 0x4e0098352802f 0xd4a006c00d06a5 0x1ab41a94015802a 0xc0e162830286a7) (w 0xc1a182c2c50609 0xdac1814307858a 0xc161b583048607 0xc32183c36b060d)) (q (w 0xdcc185430d86e6 0xc3e1b9830e8617 0xb32160c6ab0581 0xc432642cd8082) (w 0xdce35986728063 0x19d21a9c6b506a5 0x1a6c33b464d8d62 0x19d634b867e8ce7))) (q (q (w 0x1a3233bc6c50d0d 0x1ae43b8467f8d7a 0x1a3634f868e8d0f 0x5a347c6a70d21) (w 0x14840d040178d82 0x17842f3862b0cc2 0x1a4616583c28343 0x136626c858309b9)) (q (w 0xf0a26ec24f04f5 0x130a2c1c57f0b26 0x124c2ba46978b2e 0x17b430085f10d37) (w 0x1a7e22084450cce 0x1aa61b283610785 0x94612882530bcd 0xc32355c5970f55)))) (q (q (q (w 0x1ab61ea83d70b46 0x1ac62a5849f0a35 0x1ace0a180af01c9 0x1ad63d284f10e09) (w 0x1ae62cf854b09a9 0x130425e836105f1 0xdac30383068d7b 0x1b0616d83b68c0f)) (q (w 0x422362c1c31051 0x71c36246198c32 0x5400987e68d8b 0x1c4e2c783d28df3) (w 0x7f2394c30909aa 0x1d5628980050c6e 0x1dae03d86890a75 0x172c14382230a26))) (q (q (w 0xf343a4476d8b62 0x4c006868e8ee3 0x343464775802a 0xeca346c0150026) (w 0x3440564779872a 0x59407a40ad872a 0x11243f0477d8096 0x42414347ab8882)) (q (w 0x180c31b861b03fa 0x3437c461b80f6 0x13cc16c884a8df3 0x139c24784d0902f) (w 0x195c182482f8396 0xdec3d5486d8bde 0x106c333487186fe 0xb6425a48918826))))) (q (q (q (q (w 0x2ec06487be91ab 0x1a36397868c91af 0x1cbe1c085e30cd1 0x236601a803301e1) (w 0x222a3bac75b0ee9 0xab42e642e985d2 0xe4c20983b2855b 0x5400986749117)) (q (w 0x15d237fc6ff001a 0x236e0c98493075a 0x23762d884490559 0x15d246dc25b11b5) (w 0x172246fc2c70592 0x5ba470c36f06da 0x4bc2e6461f8c3e 0x4dc15648e3825a))) (q (q (w 0xff41d942ad8b62 0x4dc07748e58726 0x58c15f48e782aa 0xab407748e9847a) (w 0x113a156c5b111c6 0xb0c1da48eb8cf2 0x239422748ed858e 0xaa443285cd11df)) (q (w 0x1f1c3b648f18b62 0x1db62d888e10552 0x23ce1b4836d08dd 0x193c12d869b05c9) (w 0xb9633385e30be2 0x1a6e16782d10b29 0x23d61ac8357076d 0x11c247bc28504d5)))) (q (q (q (w 0x110c23648f98702 0xd401980f291f7 0x23fe209846c91fb 0xafa480c25511bd) (w 0x7aa481c1ed01da 0x3d2482c1e7003a 0x12ca0b1c04b02c6 0xabc2ff49078326)) (q (w 0xf943af49098562 0x24361c384869217 0x243e025815b01e9 0x842488c383090d) (w 0x2dc3df49138406 0xa9e153827a922b 0x199a48bc06b06cd 0x12d42d985b505be))) (q (q (w 0x179c249819311b6 0x7aa2d9c5f30bde 0x7b22dac1ed0306 0x197248cc0450336) (w 0xc0c268465d88b6 0x9e4362827a9237 0x4240af88f0923b 0x11430b867d01ea)) (q (w 0x1db441485ff0c06 0x1734472854d01a2 0x9e40e381c30b62 0x16523b6c2550552) (w 0x23b43f048f1874a 0x13e425e48d991b2 0x124c48348ed8932 0x247e24887be920f)))))) (q (q (q (q (q (w 0x248616382c30761 0x248e1b4836d08d5 0x1d8c483891f0961 0xc7a48fc7530d4a) (w 0xab43b6492580a2 0x7b40c788f68edb 0x1db402580f50126 0x1db635287530eb2)) (q (w 0x247c493c1b911ed 0x1d6405b80c3075e 0x1fdc06982e4923f 0x1734022844f0722) (w 0xaac42280ef01ea 0x18a415688d902de 0x34e33286790cce 0x17743b3891f0ed9))) (q (q (w 0x107420b84270ec2 0x5be38785ab0b82 0x11c4235815708a1 0x199433586790702) (w 0x222c42e877d1092 0x814251851a8c53 0x1dd434785410b6e 0xe023bec10d0216)) (q (w 0x3cc33280510cd6 0x11b423881370886 0x30c05b85b302ae 0xe4c1d844438c52) (w 0x17c425786670b67 0x11c404b85b503da 0x864221804b02ca 0x1a4035877d0112)))) (q (q (q (w 0x30c093812300ce 0x177c2e18629016e 0x1a943a9875908c6 0x110e28e86a70eb6) (w 0x16d43bec09301e9 0x199c06985f10096 0xedc1c9839505c2 0x242c24140d38766)) (q (w 0xb6421e844b0eae 0x199c1c983b10802 0x236c09185f1020e 0x1d9c06980b70186) (w 0x148422187610bba 0x16fc49387630a3e 0xa3c38786df02de 0x1a943a987590b56))) (q (q (w 0x97c13840d38516 0x110e15485ca82df 0x902241c24103d5 0xaa414345b58c7e) (w 0x242e145875c8fef 0x7aa494c2550f8d 0x34c485492b8396 0xa2c146872481a7)) (q (w 0x1b3a069c0d3125b 0x9543fb492f8516 0xb840cd884a9263 0x34e069892e9267) (w 0xebc135818f0971 0x24de11487e0926b 0x1ac3f3810f0df1 0x1d14093812300d2))))) (q (q (q (q (w 0x1f9c03481269273 0x17fc29b86669277 0x247412c85e50be2 0x24f6150893311ce) (w 0x23a42e685cb126a 0x17743a882850542 0x107420b84270e96 0x1d0c39e86a10b82)) (q (w 0x24d636689070e76 0xecc01182df1229 0x16f42d385a90962 0x241c49a85690ad6) (w 0x1a8438689270e9a 0x1d1c36687430e7a 0x4d415f491581a6 0x61c07a80ef03c6))) (q (q (w 0x86446c81ff02aa 0x48c0858067110a 0x17c40c0893b024e 0xe5425786670c72) (w 0x24cc2b9856f0726 0x1a840b183b3076e 0x60638687430e7a 0x22142bd85791171)) (q (w 0x24ec130810b04da 0x9ac10481a71272 0x49c0918067050a 0x1cec14986dd0e1a) (w 0x18e648a851d01a6 0x1cea45cc27703d5 0x18e448ac7230522 0x210c3ba40d381a6)))) (q (q (q (w 0xbfc1ee463988a6 0x20e418f83a5019e 0x1d5c3ba85a100a2 0xde41c3838307ee) (w 0x18e631c8487090a 0x121c44d82430cb9 0x6e424d84c28487 0xb4c16c87630b32)) (q (w 0xe1c3ab80510642 0x18e4293824306f2 0x1d9a190c6a70eb6 0x1d8448f83210eda) (w 0x105c213870f0dbe 0x1704145828f083a 0x179a31cc5ab01a6 0x18e232ec6610926))) (q (q (w 0x7ec0c3476d8b7e 0x12bc2f381fb8382 0x24cc2b9856f072a 0x20e649083b3076e) (w 0x96c0c9849303f5 0x20e405b80c30bce 0xc843b041fb9242 0x248415687670c52)) (q (w 0x236c2f342ad8eb2 0x246415680b70643 0x1c3c35287e10482 0x1d6433386410cc2) (w 0x24c0f642ad9242 0x12c1db80f5095e 0x2dc06183208c53 0x19840fd82ad0c52)))))))) (q (q (q (q (q (q (q (w 0x7ee35287591242 0xab62a085b70ba1 0x10fc3b3875f0b42 0x10f448687610882) (w 0x1ac08387750802 0xb643ab81270246 0x7ec1fd83930762 0x249c3b1851f0a42)) (q (w 0xa2c14786df0e1e 0x16ac06986390eda 0xc862b784d083f7 0x100612a80d5054d) (w 0x12c2152c2550549 0x88432f46298922 0x89c11081e68c73 0x1db61ca85748c83))) (q (q (w 0x7ec485425d84ba 0x18d4341853a83f7 0x4ac09b846c9073 0x24b40fd892e9087) (w 0x226e0d388f683f7 0x221445d85430ac5 0x226c49c893b0216 0x1474093812300ce)) (q (w 0x107423885c106f2 0x1b343a286a302ce 0x1cec38682930dba 0x10f422b87709217) (w 0x142c44d89388ee3 0x1eea48cc1fb0e1a 0x8241c3855f0d62 0x90c2a085b70416)))) (q (q (q (w 0x24e409388f70a4e 0x34c44d87450d46 0x17c2121c1fb0dba 0x172c49e80b70186) (w 0x241c15088e910fe 0x246433382430ea2 0x1a842e08417084e 0x1d3439d87430e7a)) (q (w 0x1d1c36e870d124e 0x1eda121c1fb0d9a 0x158c0c78387075a 0x22ec10185430422) (w 0x24e449d810b110a 0x49c09180671136 0x148428e85bf0302 0x249c3a682430a3e))) (q (q (w 0x1a8c069890b0e96 0x1b7436687470e8a 0x7ec39d870d0526 0x1d3448387c081a7) (w 0xec405b80c3124e 0x169c2d485bb0766 0x1c34069856b0b7a 0x1d1c3a1873d0d42)) (q (w 0xed2069c1fb0d9a 0x34c48a4181872a 0x6e447640d383f6 0x1d9438785990a5a) (w 0x7ee14587630eae 0x11c41d883570701 0x1182121c167083a 0x13c40fd45438932))))) (q (q (q (q (w 0x7ee06984eb09ea 0x11842dec59104e1 0x24b2351c5990372 0x118438641fb83f6) (w 0x1f0648a84990f77 0x13ac0fd874d0e9e 0x34e06984e109e2 0x19ca0fdc50f0ae9)) (q (w 0x98412f81b9037a 0xec244dc26d04d6 0x1f9a476c4b10ade 0x9ac0db81a70fba) (w 0x242e14887230e1a 0x169448ac2a10b99 0x1fe62bd87f89233 0x92612483850fa9))) (q (q (w 0x13b441e85710f8d 0x95c12c85e4870b 0x20f632b86608fab 0x92c416491f8606) (w 0x20b60ce82668497 0x24be2f286550605 0x24d61c8839509a2 0x1c8a485c28b1215)) (q (w 0x24e614887238516 0x17ac09a861301b9 0xf0249dc27d04f2 0x164c1df493d87de) (w 0x33c21e86ac927f 0xe1618083849283 0x13324a1c167057d 0x106c46b49458602)))) (q (q (q (w 0x15cc48e48d78826 0x25260f280f4928f 0x17224a5c2ed0781 0x127c2ca494d8b5e) (w 0x254606783d4929f 0xf2a4a9c5af0fc1 0x16b44a949558722 0x255e2b485c092a7)) (q (w 0x85c1078517040d 0x25660d680690a2f 0x1f824adc9570961 0x1f824aec447087e) (w 0x22e4079495f86ae 0x2dc06185e49173 0x175a4b1c0f112c3 0x64c3df45d781ae))) (q (q (w 0x107423649658a3e 0x1f9a4b4c16712cf 0xf624b5c25f04c2 0x9f426880cf05fe) (w 0x71c0e185e892db 0x25be18083d08bd3 0x25c62f6867d08a1 0xf2a4b9c2470abd)) (q (w 0x23423743218642 0x17742e8408d8122 0x13dc443497588ae 0x1eee3dd8938910f) (w 0x234427787c10e99 0x9c23e0c4e10e82 0x6ac13548d192d6 0x25e6386893912ef)))))) (q (q (q (q (q (w 0x24e43dd85990b79 0x16c0eb81f292f7 0x6ac138896b12b2 0x202202dc1ab02de) (w 0x1d44299816f8b4a 0x15dc2bd888109ae 0x35c46787489013 0xa842e5827f0a66)) (q (w 0x166c3a348818b4a 0xbfc3a487b10722 0x1d442a2887d119e 0x15ec40481bf1102) (w 0x1d34271874f00b6 0x25e414086cd12f6 0x1f0427081ab048e 0x1c3414986dd1272))) (q (q (w 0x12643dd405b8e76 0x13ac278874f0e9a 0x138439d805b0de6 0x1eee123883e80b7) (w 0x1f0629f849f119d 0x179a2a1c4f70a85 0x4f40814809832a 0x193c171413d820a)) (q (w 0x45c238464f8bc2 0x124432e4881822a 0x18042d685748cbb 0x15bc25849798cc2) (w 0x2d4133497b876a 0x166c138425384a6 0x21be43785c092fb 0x23c2462c5271189)))) (q (q (q (w 0xbf2478c5b90b42 0x14fc26f42fd804e 0xc9c26f497f893e 0x984347498189ae) (w 0x17fc22485cc9307 0x19a41c049859212 0x6d60da81f6930f 0x7de15185390b95)) (q (w 0xf041df835f05f5 0x6940d882ce9313 0x6c42c9826e8363 0x53422f498b8746) (w 0x103a4c6c5d30ba2 0x16942e4498f885a 0x264e41183dc9323 0x1114408856b0795))) (q (q (w 0xb5c16e87be932b 0x1394247886285af 0x265e1bf846e90c7 0xdfe1bf816908e1) (w 0x266625081d509ad 0x247a185c0410615 0x12d248fc4450882 0x24a24cdc2dd033a)) (q (w 0x26c03249298536 0x4f609e80e48137 0x235624784e511a9 0xc3a186c0410619) (w 0x1d1437c430f8082 0x1ae624f86b88df3 0x1f02358c5b70d61 0xe4303474589fa))))) (q (q (q (q (w 0xba629582e88c0f 0x226a3e0c26104e1 0x126442c489b8b32 0x25d62d0897490b3) (w 0x2b2272c4e510d1 0x14bc3dd40ad84b2 0x21a600589588f77 0xefa327c2c30c9d)) (q (w 0xdb448f49598b36 0x1eae1b687aa923f 0x251a457c36d115d 0xdc2f44947858e) (w 0x25761b6895c8bd3 0xb5a438c36d10e1 0x15bc49a42d78586 0xb9616182e4926b))) (q (q (w 0x1be234fc36d0d3d 0x2b24cec5b70b72 0xb1448f40ad816e 0x267e0268878923f) (w 0x1a7a49ac2c71269 0x1fe425d469f91be 0x207c3e347f98b2e 0x65c0c885e691bf)) (q (w 0x65e1d388988323 0x84a44cc5250979 0x63c32049a18406 0x269603d86889347) (w 0x17224d3c04b01e5 0x85a4d4c5cd0452 0x160c13849ab80d2 0x26be0d48270935b)))) (q (q (q (w 0x25ea4d8c41d076d 0x83a4bdc4ef05b2 0x25c46349b38462 0x26d617a8582918f) (w 0x9aa4dbc201041d 0x26e64ab84b3031e 0x24ca3bcc0b70ef1 0x22f413349bb8186)) (q (w 0xd261a4888c84cf 0x21e2446c2a904f1 0x69c4be4879809e 0x59c14886ca937b) (w 0x169440846cb857e 0x1ce41488764937f 0x27061c887b08e73 0x22324e1c2910de1))) (q (q (w 0x34413e488d84aa 0x15dc13849c584b2 0x2726053827c938f 0xd144e5c28b0df1) (w 0xd161a5875b069a 0x26f21a5c1cb1119 0xf8c3e9434d84be 0x6b60d689aa8eb7)) (q (w 0x1f824d5c1cb04fd 0x1c4c26f49bd8126 0x27362cd826c8e27 0x61a0c5c18b03b1) (w 0xe8c16741d98926 0x14a4e7c1a9037a 0x64433049d18bf2 0x45c08a846c8323))))))) (q (q (q (q (q (q (w 0x216e2cc885a822f 0x3362f5860d0199 0x4924e9c22503cd 0xc041e549d580d2) (w 0x14317819e93af 0x11b41ac846e800b 0x18be101823686b3 0x47c09384090221)) (q (w 0x1ee61a287b893b3 0x22ea044c3450111 0xd1404f48bb868a 0x561a28014813f) (w 0x32009c3450025 0xd14125400d868a 0x11c41fe84508497 0xff620883bc868b))) (q (q (w 0xff24edc54509ad 0x1041ec49dd85a6 0x54326403d807a 0x24b6496873a8083) (w 0x21f24efc2630522 0x54165487d89fa 0xbc41a989e18026 0xe0423549e385ea)) (q (w 0x13d4278878893cb 0x1d74144874693cf 0x152c24f84de93d3 0x17602e808893d7) (w 0x3400980150ced 0x27be0bb808893db 0x27c62dc845d0ba1 0x26224b9c4ff12e5)))) (q (q (q (w 0x1a5a4f9c3c1004e 0x10e234bc2f50376 0x181c18f435f86be 0x165c17a83c093eb) (w 0x27e614686cc93ef 0x1722144c2890e91 0x18224fdc9a90cbe 0x32c46d86098bc2)) (q (w 0xb6e16d83b091b7 0x27f616c88ad1091 0x205c248849311ad 0x1c2a46bc4b513fa) (w 0x66446b470b901e 0x64c2f3480f85b2 0x21344fe80b9018e 0xd5c41e484d883e))) (q (q (w 0x11ac2d685af060a 0x1114408899510aa 0xe444786ba907b 0x26543b948d7806a) (w 0xdac43649ff858a 0x2806222895490db 0x265a501c9391259 0x16942e5499782c2)) (q (w 0x281e145874a940b 0x1b5a504c41d13f9 0xa4c3744a0b8526 0x6a40de868e8dd3) (w 0x27640a2811e941b 0xee01d805c93b3 0xd64237823d0e5d 0xa24399405d857e))))) (q (q (q (q (w 0x8ec180865e8513 0xdac15f835900ba 0x28460b8811e941f 0x11b2509c4c90ae9) (w 0x85a50ac87f0576 0x28662968a179176 0x285250dc41d1429 0x227e20e828b113e)) (q (w 0x133a50ac2930dcd 0xf722e2c5690b8a 0x28761c7856b056e 0x1a424f7c17113dd) (w 0x27a43984691859e 0x286e2228a1a93d3 0xe661cc80a7079d 0x11c247fc44111fd))) (q (q (w 0xa2c3a34a1f86f2 0xbac28183329443 0x289650387609447 0xada376c2930dd9) (w 0xe2c19c42b78b62 0xb41e0438b8a0e 0x216c3774a279312 0xe9c4c980b08ddf)) (q (w 0x6f40d486731327 0x19ce2cc885b04e2 0xa84339824d0f8d 0xf7415b86f28ce7) (w 0xa8433986ef0b26 0x19ce20e83b0856f 0x28a6301823d1209 0x37430786130faa)))) (q (q (q (w 0xdbc29c82c50892 0x134412c881f006a 0x1f1c4d587b50f66 0x28b62768a2b8396) (w 0x19ca517c2a101ce 0xa84339c2d9143a 0xadc51787010e0e 0x1bba15bc311061a)) (q (w 0x1c1a377c2a1145a 0xa84516870111aa 0x15dc138818f0dde 0xade07382b70b0e) (w 0x1bbe2cc8a0d04e1 0x1bd40e5888d0e75 0x19d215bc2b7141b 0xfca33ac1bd0352))) (q (q (w 0xa0c07b8311056e 0xa842ec8a2a856f 0xa845154a1d8df6 0xfa43818a2d89d6) (w 0x1d7a50ec0e7143a 0xadc50e875707d2 0x1c8642d8720856f 0x1d3c21e85b11229)) (q (w 0x28be2c3859307ba 0x15dc138818f1411 0x28bc39087a90ce6 0xa84186878b0bb2) (w 0x1d943d1879d07d2 0xade14180f7056e 0x173a339c44511bd 0x15b413c8a010996)))))) (q (q (q (q (q (w 0x111438082a1122a 0x132c15086728997 0x197a265ca0d056e 0x173c13c8721838e) (w 0x15b42d685af0836 0x1e741508915107a 0x1dfc3c987090eca 0x11141f983110996)) (q (w 0x17fa15bc2b7078e 0x199415f8641047a 0x124420d84670b96 0xb6425a89fd0ad2) (w 0x1c32265c4490882 0x1e4e42d87098516 0x283638f82d90e29 0x104438f89fd0e29))) (q (q (w 0x279c01481b7024e 0x2452014c271031e 0x283426584b50ad2 0x1a6438b87110e2a) (w 0xeca265c9e70e3e 0x1f541ca827b014e 0x132a34cc9210bca 0xa2c3a64711831e)) (q (w 0x1c7e0c78a090e2b 0x37428987f103f9 0xa9414385cb0386 0x9542d8888d0a9a) (w 0xe9c0588741020e 0x112438f864d014a 0xa438881a710fe 0x1c62014c27113ce)))) (q (q (q (w 0x186a326c271036e 0xa1c2e581c30a26 0x9542d8888d054a 0xbfc3a3810710f2) (w 0x2941d389930162 0x21fc34384410892 0x1e0c3268719034e 0x9c401486b70f1a)) (q (w 0xa64f385a30226 0x47c017840906bd 0x27f21afc069024e 0x11a423282bf03ca) (w 0x79616c831b063a 0xf7417f87150f86 0x279c2d1887f087a 0xfa4014857d1442))) (q (q (w 0xa607b80fb01ce 0x17e4029801b1265 0x5640b481c70bde 0x13c415f81e703da) (w 0x102617084b482b3 0x37413d85710faa 0x17bc2ff80a50c22 0x6dc0d384490cfe)) (q (w 0x8f411d871b10fe 0x1aec3c7818f02b2 0x1e5a234c4f10ee6 0x1daa014c029113e) (w 0x173c2d6883706de 0xa22fcc915103e 0xa615b82830f26 0x1c241af828b12d5))))) (q (q (q (q (w 0xa413480fd01f6 0x1992014c2a10506 0x16bc41e86550836 0x20441b583050b5a) (w 0x186e1e389ff1402 0xbfc29984fd09b1 0x9e41e585cf037e 0x111448a856d0ad6)) (q (w 0x9ec06c85e88c9b 0x193415b467f84f2 0xa8401483c707e6 0x19363c982828053) (w 0x172c113863303a1 0x124424987b30cc2 0x12d41ad84130ad2 0x1a1e16c84b913fa))) (q (q (w 0x841ca860b0195 0x110442483b10cc2 0x1074461851f0a42 0x98c089887f0b4a) (w 0x1c1c277868705b2 0x1bf437b87010542 0xadc073864d098e 0x1c0c1f486fb0506)) (q (w 0x21c418d460b8052 0x1c1c16c88250c9b 0x135c17f84e109ee 0x10f4299822707ba) (w 0x6fc2d889150b96 0x9342c982790de6 0x168c37d860b0b22 0xadc07b870307d2)))) (q (q (q (w 0x1c0415086950dee 0xc441f9460b8052 0xa8430583c70c36 0xadc26380290e02) (w 0x182e42d870e8053 0x64c0cd83950be1 0x27f41d884410cce 0x230c43f851f0a42)) (q (w 0x1d8c16c85a5083a 0x1a943a987590c16 0x1cea305c4f50eba 0x182e30586878552) (w 0x97434c850f1121 0x21e42f985e9130a 0x70c29984df05fe 0x237400c85cb037e))) (q (q (w 0x16c4154888d054a 0x98412f873b0d1e 0x1d5c27a860b0b22 0x1d4c3ac83e90b46) (w 0x14ea287c75d0d4a 0x173c2d68279038e 0x182e2228811103e 0xc1432b86850d0e)) (q (w 0xfcc3af83111402 0xa437a875d0a1e 0xa614182b7098e 0x183c3098a290bc9) (w 0x96409b853901ba 0x237c4d587b504ae 0xade15081cb0f8e 0x237c4d587b31145))))))))) (q (q (q (q (q (q (q (q (w 0x22ba287c1cb09d6 0x8ec2e5850d05be 0x15b445e84b5047a 0xa8413c87b303ce) (w 0x1a561508279103e 0x372014c0291449 0x17bc34c86110002 0x61bf88430bfe)) (q (w 0x1ce234cc1bb05f1 0xfcc1e380e71456 0x28743d146b78bb2 0x1c46339861a8def) (w 0x1bdc38886730f39 0x19ce35b831107d2 0xe542f5860d0195 0x21241d881930336))) (q (q (w 0x2032306c2d913fa 0x13dc42c83550d32 0x110428687370a46 0x21fc2e5860d0a3a) (w 0x1cac2d2841d1186 0x1a74393872d0e16 0x19cc08980e70522 0xb24470865c86ab)) (q (w 0x32420d84130ad2 0x21ac4fe84b50176 0xc6a0ccc19905b2 0xdec16a84f710ae) (w 0x1104299850d0a46 0x1694461887f0b96 0x1294393872d0e56 0xd542bd859d0522)))) (q (q (q (w 0xd5633983f30b46 0x27a41aa84f50f9d 0x131c30d828886ab 0x17e220dc3e90622) (w 0x1ebc02e81c702d2 0x24542d685af0ffa 0x1dbc3c68797088a 0xc441f4841b0e62)) (q (w 0x17633984c706aa 0x11c417f8879114d 0x143429988711156 0x230c43f85cb1086) (w 0x203c3b185a5083a 0x44c1f9875709ea 0x1d7435287530eb2 0x6fc450876509ba))) (q (q (w 0x182a1aac7fd038e 0x280418286570d0a 0xd5418883e90ebe 0x174392875d1142) (w 0x1074306405d81ce 0x1b1c3bf878b06ab 0xc41aa441b8f52 0x79438a40318cee)) (q (w 0x37c4c982ff10fe 0x7962d1889b04c2 0x69c0f282c10061 0x28ac20d84cb036e) (w 0x98c44d89e7078e 0x9ac0c780e70226 0x148422086648063 0x8f411d89850a3e))))) (q (q (q (q (w 0x5642d288c310fe 0x1abc3b487810f12 0x39c135818f0062 0xc61f98a211136) (w 0x226c3d0846904d5 0xfa418880e70e22 0x111448c41598062 0xfa40ac879703cb)) (q (w 0xa84014805d0062 0x1a3c0db870e8063 0x9ac3ee826d04be 0x16641aa876282b3) (w 0x1a943a984f502b2 0x1d7a0acc11304c6 0x5643ab83e9137e 0x1d7401480e700ba))) (q (q (w 0xc601886870062 0x1bd402ec28b0de5 0xec2018c03102b3 0x205c160c3ad0b7e) (w 0x1e1c27a82d9045a 0x6fc4c043f38f32 0x1e7c28786950f4e 0x1ad42bd857707d2)) (q (w 0x69c00b87dd07e6 0x9ac3d2818f036e 0x14cc14887351136 0xa42d285cb0e3a) (w 0xa843cc86bf0eee 0x5e01887610e0a 0x283a014c02b05f5 0xc60e385f902d2)))) (q (q (q (w 0xf8c1f9c28b0e91 0x16bc018827888d3 0x265440f85cf0b5a 0x143c018c7af1022) (w 0x11a422282a113fe 0x794381446987c6 0x11a600b83e308d2 0x132e3af8687137d)) (q (w 0x289400b83e308d2 0xd401b827e802f 0x1bb42a186ea88d3 0x1b8c27a8a2b0c1a) (w 0x286c50a86d907d2 0x1b8437282a1083a 0xa4c07386db0d26 0x5c5058017112e))) (q (q (w 0x9e41bd87208b3b 0x173c23585ad0b5e 0x17e62e688df103e 0xdec330884d0a45) (w 0x182e27a841f08e2 0x1b7c30dc28f0e75 0x1ba22cec0170b3a 0x16762ce8761002e)) (q (w 0xa8422283850061 0x1b5c37086e70dc6 0x16741f183ef0526 0x108c4a94031802e) (w 0x17e406d8279044e 0x1eb4408881f0b9e 0x218a06dc445132e 0x1a1c06d43858396)))))) (q (q (q (q (q (w 0x1bd436f875f0eae 0xc43ac87530d4a 0x16741f183ef002e 0xc437487608063) (w 0x14cc3894017802e 0x15b440f85cb087a 0x168c13f827b037e 0x36e11382788063)) (q (w 0x108e0a7823d057d 0xb6a2cec88d0e19 0x17fc13d87d50ae6 0x6234837f0002) (w 0xafc11e81e313e9 0x40f1c46708ca 0x61b681c70386 0xc216dc1b704e1))) (q (q (w 0x21cc4024031819e 0x6fc06785a30612 0x9e413d85330e9e 0x245440f85cf0b62) (w 0xc445244658542 0xa2c3a745f98612 0x78c49080008ce7 0x93442d4001838e)) (q (w 0x13d400082790b3a 0x1f0c2248a2d0542 0x78e1e380e71232 0x1194339843d0bf1) (w 0xf1c51682a103c6 0x268c30141e381ce 0xbfc2be887904e2 0x3741ea83d70c26)))) (q (q (q (w 0x15b412c80cf0b96 0xf1c000827904fe 0xdb421e82a108d2 0x241402940018892) (w 0x1bc0e385f503d6 0x147c32f85e30c72 0x169446185210b96 0x168c00087690f12)) (q (w 0x98c15089e70836 0x11041b683c7145a 0x164c444827a8003 0x17e4000441b849a) (w 0x19cc21e85a30836 0x39c51681e31232 0xf1c49c82a1002e 0x66c20440019442))) (q (q (w 0xf5417f84d083c7 0x72c4d58409819e 0x106a232c48f09ce 0x402e441b8b0e) (w 0x227c4df87968003 0x614980010542 0x201439d834b0ec9 0x1a9c1d380df0d5a)) (q (w 0x277c37787248b3b 0x11143af841b0b3a 0xd522fac87f087a 0x1d942fc87570332) (w 0x10f4222875f08ca 0x17d43b184f110fe 0x1d74352875301ce 0xd560e588d28333))))) (q (q (q (q (w 0x1bd400b86870331 0x71c4af41998002 0x9e40b081530762 0x11ac2b585ad0b5e) (w 0x107c2e6881f08da 0x26ac3d9840882a7 0x1d8a0b0c1cb09d6 0x182c37781151092)) (q (w 0xa542e587250a1a 0x65c3ab85a51186 0x5843b285a30bf2 0x1104222875f0836) (w 0x1d4c3ac8153087a 0x4563ae841f0d4a 0x134c3e482ff12a1 0x4520a9c1cb09d6))) (q (q (w 0x437a81990d0e 0x13cc3064001802e 0xe441ca80dc822b 0xa842878a2c8333) (w 0xd3e12f834e8813 0x107e07384090ce5 0x6e442d87c1069d 0x107c2d1803d0e12)) (q (w 0x10bc1e089f713c6 0xf61cf859b077e 0xc640283090061 0x106c4118a1106e9) (w 0x10bc0db806912fa 0x1c241cf859b077e 0xa8433980311312 0xe7c2cd80e70812)))) (q (q (q (w 0xa2c36e403d807a 0xa4c49c803d069f 0x9ec4a0887e807b 0x400b803c86eb) (w 0xdf42f9403d80ba 0xdf629d865f0d16 0xf601e81e507e5 0xdd445080310ec9)) (q (w 0xe7c343824f0d4e 0x1d942fc8a268063 0x106c0b086ef04e2 0xe7c43f843d0b3a) (w 0xc439286870b36 0x400b84cb0dea 0x25042e64001807a 0x13b41808320802f))) (q (q (w 0x13ac28782b68063 0x4512403d8542 0xdbc1b685ce8003 0x2ee05d818082c3) (w 0x5a415f809708e1 0x60627789fc82d3 0x25da0f2c4e310bd 0x6ac38742b78502)) (q (w 0x277c3f7872504d6 0x1c2415b89388643 0x1026000832106eb 0x181220fc59b1315) (w 0x98413744658be2 0xe344e783c08997 0x102443b438d85d6 0x16bc22085cc8813))))))) (q (q (q (q (q (q (w 0x9441ce85748a1b 0x1542fd86708a1f 0x24447a83190702 0x1561db847101ea) (w 0x133a2cec5330ac1 0x19c44f24225844a 0x6422d6c5f30f56 0x646062888b0ef2)) (q (w 0x15607a801f00a9 0x6222d7c7d51239 0xa2c36642338466 0x147450f85628b9b) (w 0x172c299841d1186 0x250c11c81670b4a 0x17c620485df0b9a 0x17022fac5210b81))) (q (q (w 0x13d40f645fb8a3e 0xa842f8460b80a2 0x183629685668be3 0x23da2f8c5c30be1) (w 0xac17c467183c2 0x19de0d4881885f3 0x19d22f8c5f1140d 0xe444eb46758366)) (q (w 0xb1416484cc8d0f 0x1be037816c8d27 0x7aa34ac5a30e51 0xb24258469980a2) (w 0xffc32f46af8586 0x4c00680408d6b 0x199431881d08083 0x12c431484930f66)))) (q (q (q (w 0x17d621385f48c63 0x18a425983af1291 0x170420b86390922 0x239446c46b78bea) (w 0x239c47546bf91ce 0x12c420b83af0cca 0x2182363c5f50b82 0x123c25886c7075e)) (q (w 0x16942e0853509c6 0x1b1e3ea827a875f 0xa20c5c22f0315 0x167c4f5402986c6) (w 0x1b5e2d089f0845f 0xe2a33bc5990ced 0xfbc4a5438b80be 0x1b6e01c886c8db3))) (q (q (w 0x34a1aac4e706a9 0xb2432e40d383c2 0xe362cb838c8593 0x16b21bec36f06f9) (w 0x13bc11644e79246 0x4c440f827a845b 0xec19a41318266 0x3400a869a8267)) (q (w 0x1cf42d889008b5b 0x1a6e29084b08cbb 0x1b8601c803709a1 0x1b8e27484e30f11) (w 0x1f9a372c37500b9 0x15c4c446e78516 0xb416546e980c2 0x1bb617a83bc8dd7))))) (q (q (q (q (w 0xc72377c49b1131 0x14bc48b46f785ba 0xa409347058706 0x16c400b854c8e17) (w 0xe4019831e802f 0x1c361d189888073 0x49a25dc52b0975 0x163c4ac47118056)) (q (w 0xd644c3846e8e27 0x1c660d5828486b3 0x9ec0e781cd1051 0x23ac4fd471b84f2) (w 0x201a38ec8e10cca 0x17c4369471f80c2 0x1eea369c5c30812 0x1d432f47218356))) (q (q (w 0xb14417471d8e3a 0x1bc15f403d807a 0x17b431c865f0c4a 0x1be0b0844b089a) (w 0x1c72162c4170b65 0x1aba225c5cb00de 0xb1422589210b7e 0x17d443f82d9104a)) (q (w 0x17fa225c5a50b96 0x10443ea88b70846 0x14dc2e081e30aea 0x1134037851f0922) (w 0x16942e585f50722 0x112c3a0887f087a 0x584234803d0516 0x17e43a4846309e2)))) (q (q (q (w 0xfc443f843d0ce6 0xf4145844b0e82 0x118c278816108d2 0x16fc42a877280df) (w 0xb0c3bf86af0bf2 0x112c3a083f100de 0x118c43f828b087a 0x13c40b08469007a)) (q (w 0xf62e686d30526 0xf4037c6e50b99 0x158201ec7150542 0x1c7a0b0c3870a0e) (w 0x2882211c2810a0e 0xd8c17c403d807a 0x784073892685f3 0x1a8c384444b8e12))) (q (q (w 0x1134282805c889b 0x2174477444b8896 0x180c35f867d084e 0x17c4231816311ce) (w 0x24e20b1c5a511c2 0x6dc50b444b8896 0x9c2003c00700d2 0x259425845b38af2)) (q (w 0x17e616282c9096a 0x23da312c7c50d6d 0x39c47b46b7836e 0x1b4e17f882e8d7f) (w 0x13f423b874f066a 0x172c29984790ac6 0x19c10580630542 0x39c069811f041a)))))) (q (q (q (q (q (w 0xe1c16987090752 0x2942fc82d90e82 0x17d4379805b1376 0x1694470873d0d42) (w 0x17c4145844b0e9a 0x494104823680c7 0x13f423d82b503b6 0x189428e85610ac6)) (q (w 0xa842e582bf0a66 0x53c0b987b91176 0xe1c35f818f00c6 0x2942fc82d90e82) (w 0x26ec35b87e7001e 0x17c42e180e70de6 0x16c35088e10e12 0x112c3a685f50e7a))) (q (q (w 0x18e49c828b0b4a 0x27540d685270e7d 0x149c0b041ad848e 0x91c208873f0f6e) (w 0x1ee431786f882c3 0x6fc0b08123081e 0x33c13d827f0ae6 0x3c2bc857d0162)) (q (w 0x6b44b587e704e2 0x21fc2e5843d0a66 0x91c3dd82a1056a 0x170c1d480630356) (w 0x1c2449c844b0be2 0x1afa031c28b0b4a 0x22ec4db40b1834e 0x232c20741618f72)))) (q (q (q (w 0x9c42bc857d0542 0x76e4db87b8835b 0x231439f81ad0029 0x97c05882470f76) (w 0x24e42f88063034e 0x58a031c28b0e12 0x21fc2e589030c82 0x85c25782a10472)) (q (w 0x170428585270bf2 0x104439f811d0ef2 0x1a8447087090be2 0x18c2d285f50e7a) (w 0x16c225874d1376 0x1afc49c40b18516 0xcac1ea874882c7 0x22c0518477115e))) (q (q (w 0x11e42b1843d0c82 0x146443f85cb110a 0x149c10982a10406 0x34c39f811d0a16) (w 0x18c38483a901ce 0x17e416c8741070e 0x1a842fa805b1376 0x1d342d288e10e7a)) (q (w 0x22e2f8828b0896 0x1c1437c85271341 0x22c08d81190f72 0x42c45d85f905a6) (w 0x3c05280af021e 0x58c0c781b70fce 0x238438489390be2 0x16942fa873d0d42))))) (q (q (q (q (w 0x1d3437989bb00c6 0x22e145805b0896 0x34c0b9811902c1 0x22c00881a70162) (w 0x17c41d480e70de6 0x18c14587091272 0x1be429389128117 0x3c087810b0112)) (q (w 0x3e03480670fce 0x12cc2ba81850009 0x6431882c90756 0x43c0a787e7075e) (w 0x1cfc37c8417024e 0x86428e85270d02 0x2b40078517042e 0x118c150887f0b96))) (q (q (w 0x1a8447082630be2 0x1d342fa873d00b6 0x41c2d2844b0516 0x1eec12381e100c6) (w 0x1c2449c808b0356 0x8040e9818c801f 0x49c2bd80670112 0x97c00881ab04e2)) (q (w 0x91c4628015021a 0x76a056c1ab0f76 0x231439f80ad0232 0x6ac123800f0022) (w 0x17c414580630116 0xa4c1a787091272 0x18e2d288e0801f 0x762045c2c90969)))) (q (q (q (w 0x1aec3f040ad83fe 0x59c47940af8ee6 0xa642ee88148163 0x5cc0bd88848217) (w 0x1cfc2eb8741121a 0x167c2a485410e9e 0x10f42ee85d50b02 0xa4c086c6dd079a)) (q (w 0xa2c08582990e92 0x213c4b086788217 0xfec13b81cd08a2 0x1ac24786f9099e) (w 0x11343a781890e9a 0x14cc2a285490a82 0x176c2ab85510ab2 0x3c1e385a10baa))) (q (q (w 0xa7c39e86a10532 0x46636e8709087a 0xbfc02183350e81 0x1ec407982d30626) (w 0x1d241c880d710aa 0xde41d480e707ea 0xa4c02d81190087 0x59c20e847112d2)) (q (w 0x42e145810b0e96 0xdac08cc9550f1d 0x3e00788748237 0x1c84142410b8216) (w 0x1c2448586dd023b 0xa2c2bc899d0526 0x42e007810b01ce 0x24e2057c78f015d)))))))) (q (q (q (q (q (q (q (w 0xdb408d410b8216 0x58e00985ac82c3 0x58a0c6c3930765 0x1c64136416386a6) (w 0x10d448841ad84e2 0x58e2e8854102c6 0x12120e9c3a5131d 0x58a0ecc90d07ee)) (q (w 0xacc3dc814503a6 0x115c2d089750a92 0x74e1988566828b 0x26aa0edc9570965) (w 0x1541db41ff81ae 0x18f411f4055883a 0x82613f86c7043a 0x82e08588e91239))) (q (q (w 0xa2c3b885dd0ba9 0x16840868748841b 0x4361458113041a 0x23420a2c5dd0289) (w 0x15243ec420d8516 0xab42e886f90e7e 0x8de08985dd0f76 0x8fe3b881ab0afa)) (q (w 0x21a213bc28b021a 0x9dc10680691366 0x6ac08582bf0472 0x10140ec420d821a) (w 0x17740a2823702c6 0x39c3e087e70022 0x25ac3b881ab0752 0x4403489d88023)))) (q (q (q (w 0x8340a7823f0f82 0x46145810d0356 0x6ac0088587138d 0xfe4184874e8023) (w 0x164c20d871b07ba 0x1d0c39e80e7049a 0x1d3c42081f2821b 0xbfc18483270652)) (q (w 0x1d343fa83dd07f2 0x434138885b0afa 0x30c2d08209019e 0x10f411c80550086) (w 0x25a415f816908e2 0x443a58167083a 0xea407381e10356 0x16c39e86a10216))) (q (q (w 0x26ac3a740118516 0x17741c38829113a 0x1cf415f82390476 0xeca021c8e90e86) (w 0x17a4208827f01d2 0x39c0a7815501a6 0x42c47489470752 0x1d2a086c20b04b2)) (q (w 0x1d0408680430486 0x95c2fa85f905b2 0x251c335856d04b2 0x1d344dd85af0416) (w 0x1bcc48588e90b32 0x1d0c02d8011050a 0x39c14586a10e7a 0x4638489390216))))) (q (q (q (q (w 0x44021c293069d 0x242c073811c8023 0x15e4145899d0086 0x4600887091272) (w 0x42e0c480670111 0x2022007c011001d 0x278c25d4011833a 0x6bc17588b0821b)) (q (w 0x269429e411d8a0e 0x13a4268414586de 0x16dc4a741558602 0x626384870e82c7) (w 0x676442828b0d4d 0x9b20ecc02d04e1 0x1c220f9c59b0b06 0xdc434742098372))) (q (q (w 0x7cc0d4802d0412 0x4940b881108413 0xd1c1b881270223 0xb4104802905f6) (w 0x40a016c26b03e6 0x14143064125827a 0x7ce2cf89da827b 0x1d9a104c5a70bf5)) (q (w 0x97c34740018002 0x83612f880a8417 0x14cc2a283550ec9 0x1d940df81f2846f) (w 0x8fe276869883e7 0x1952121c0c30d81 0x1b6c182804b12c6 0x70c0e581c70272)))) (q (q (q (w 0xf3c1e6827d10ca 0x3ca09cc0d70722 0x25ba026c04d02ca 0x16ac2ba4277887a) (w 0xad62d884428567 0x278200bc2a9002d 0x372182c2ed05ce 0xc9e13e8279026a)) (q (w 0xdec2f28049063d 0x12643c87e10bfe 0xc7e1d380df07b1 0x81a0a3c40d028d) (w 0x1a410b82150456 0x98412f868f0312 0x1fb43b2432984e2 0x1f0406f818f100a))) (q (q (w 0xb4c36c834d0d1e 0x1c3c2cd839f0782 0xf8c1e082eb0ec6 0x37e4ef87250b36) (w 0x254114812d0289 0x11b423587c904fe 0xf640e5843d019e 0x42e185a10fa6)) (q (w 0x7843528765061a 0x1d5c27a83e308c6 0x4b607080fe8003 0x1ac4101800713de) (w 0x9c2e081890a3a 0x97c39d868f0b56 0x1a9c204816304c2 0x42d183c108c6)))))) (q (q (q (q (q (w 0x10bc3ba850b01be 0xf8c1df8411086e 0x64ef87250b36 0x8543b2818b12fd) (w 0xc2c0c4851d070a 0x252c2e087630eae 0x1bac2d582f50056 0x98412f873b0d1e)) (q (w 0x1d7c0f086a70b0e 0x10bc3ba84110782 0xae2cd83bf086e 0x25f206fc59f02c5) (w 0x24da0b1c803031e 0x134c22387b306f6 0x55443c83970636 0xbac3ab83010062))) (q (q (w 0x1d9427581cb02c6 0x1dd4285802b01be 0xf0421b842f05a6 0x1a943ac8753077e) (w 0x1d7c4ef87250b36 0x8a406c80488057 0x125c24a87b304fa 0xe5c26984470ae2)) (q (w 0x72c180803102aa 0x1264385403189ea 0xf0c016859501f6 0xfbc2cd842f0b72) (w 0x3ec09340498b3e 0x10dc1e1802d06c6 0x146a0b1c3ef0b36 0x8bc4c6818b0ab6)))) (q (q (q (w 0x16dc24f854b0d72 0x1a3a117c59f0eea 0x98412f80fb0e22 0x10bc02483c3005a) (w 0xc43b28163045e 0xac1f787570616 0x1d4c000875f0812 0x118c0f086a50eb2)) (q (w 0x64ef87250b36 0x166c1a682db0d1d 0x438783a30b26 0x74a000c9df0e4a) (w 0xae1df83c3065a 0x6dc34782850fb9 0x4387834d11ee 0x277c39281e10b36))) (q (q (w 0x17d416c85f88003 0x118c2048926805b 0x11c404b81ec8093 0x259a025c1650096) (w 0x107427387ab02ae 0x172c10f89d2812f 0x12bc02580970c82 0x17d4104802d0bf2)) (q (w 0x1243b184f11376 0x169420486cf0ef2 0x1a943ac87530ece 0x118c4ef872503c2) (w 0x126000875d083a 0x222c33680ed11f1 0x7b40e087bf0bce 0x25e025877903ce))))) (q (q (q (q (w 0x3b4445885d12e1 0xa5a0b1c46b08e2 0x179c321818704b6 0x58c1c0866d0cd6) (w 0x25c10d821d03d2 0x1074025877900ea 0x19bc0ab88f880eb 0x25e31d863f0bfa)) (q (w 0x58e238815702c5 0x222c2fe80ed11f5 0x58c1c0872f0cd2 0x1d404b824103da) (w 0x17e425484af0096 0x1d620e84f10ef2 0x1b3c03a89270ec5 0x44c35287590ea6))) (q (q (w 0x1c94000875d03c2 0x1d602485c313be 0xd7a04bc5030d45 0x1640db800702e2) (w 0x79c41a81f2800f 0xfec4de847080b3 0x23142b0877506f2 0x1d643a98239107e)) (q (w 0x9742fc40ed8d4a 0x58e2d584ab095e 0x231409482010215 0x16411c80ed0422) (w 0x15ec152823702c6 0x1d4c0d3820d0e76 0x107435286a70eb2 0x1d8c27880490a3a)))) (q (q (q (w 0x1d744ef8725012e 0x274431140598002 0x24c2f4816b03d2 0xde42358471025e) (w 0x1d643a982370ac2 0xe5c3af40ed8472 0x13643df82ff0612 0x20d40df81c30eca)) (q (w 0x12bc11b80ed03ce 0x16434780a50bf2 0x44c35287590ea6 0x1c0738049083a) (w 0x1d8c27884630a3a 0x277c3928757012e 0x1a12003c0010eba 0x7a429e808f13a2))) (q (q (w 0x1660e588350c82 0x64c25789350761 0x1d941aa81cb00b2 0x1d8c278800709fa) (w 0x1a9403a80e7012e 0x1c94000875d083a 0x1d5c02485c313be 0x12604b8762800f)) (q (w 0xb840cd88ad1095 0x13c4000875d083a 0x164290800680b3 0x277c39280490a3e) (w 0xd2408840078eae 0x9c034835f06a2 0x164434784c30652 0x1f04338885b041a))))))) (q (q (q (q (q (q (w 0x423185990372 0x452024c9df0e4a 0x16620e811301ce 0x26ec2dd87790059) (w 0x1243b180590d9e 0x1d643a9800709ea 0x1d7420e89df0d4a 0x1e0c4851d0002)) (q (w 0x1d7446185ab0e75 0x32000c0070002 0x7f2003c5250a56 0x1d92016c1c31072) (w 0x87430340498ce6 0x1d60ad89a680b3 0x25e208851d0d01 0x108423881650be5))) (q (q (w 0x1104224837d0cbe 0x1f8a076c53b0d16 0x10542e0410b8b62 0xa6413d41118b52) (w 0xe7c1f183be822b 0x4be02b81b48253 0x4120b1c0110cc1 0x30441641058772)) (q (w 0x20cc02c81e88183 0x232202cc0510c16 0x1f40ce418780a2 0x7a203ec0850106) (w 0x632041c1e7011e 0x13dc0244085882e 0x636263830c811f 0xc3a0cec4c706ed)))) (q (q (q (w 0x126402441a7898e 0x70624f8048836b 0x1220e9c5450091 0x136c02441e789aa) (w 0x7ce26b804883db 0x122100c4d90091 0x131c0ef421b89be 0xfe263803e83bf)) (q (w 0x12210ec4fd0091 0x131c284422f89f2 0x8e62808048846f 0x122120c4fb0091) (w 0x168c024425b89fe 0xa162cf804884ff 0x122186c4a10091 0x152c024430f8a7e))) (q (q (w 0xcae2a380488653 0x122184c3090091 0x75c02441d583aa 0x9ce139804883af) (w 0x1762196c89d0091 0x221c0244331898e 0xd3e3a280488693 0x1221a9c8cf0091)) (q (w 0x2294024435f8a86 0xdc643e804886c7 0x1221bbc9730091 0x2664024437b871a) (w 0xe0634a804886fb 0xf4a024c0df0091 0x238c23640df87c2 0x1f4044438d8892))))) (q (q (q (q (w 0xe5e03e88ba8113 0x1ab204fc07d013d 0x1f416743a580fa 0xe9e03e87fe859f) (w 0xb2a168c07d05a1 0x1f412542cb80fa 0x6c603e81b08497 0x28621d5c07d0d21)) (q (w 0x1f420f43af80fa 0xdee03e837a878f 0x5a1eac07d0dd5 0x1f4182401780fa) (w 0x2ec06482c880fb 0x32606b854c8177 0x3d4078815b1051 0xc1612d820082b7))) (q (q (w 0xc7a1ecc1d30ba1 0x23c44f143f58612 0xfee114853c87ef 0xaca202c6d70615) (w 0x195448d42b384aa 0xc5441741c5838a 0x9940d143159066 0x1fb20d1c5e10c56)) (q (w 0x58c2914315862a 0xdac1b784cc82c7 0x103620e89228813 0xa343a1441b8f1a) (w 0xdb41b583ca883f 0x111e20e846a8887 0x112e1e5856f0811 0x1e52226c4f51249)))) (q (q (q (w 0xc240f6447780c6 0x341b941ed84fe 0x289223cc0150026 0xfb451243eb87d6) (w 0x5ee0bd8a2487db 0x28920bcc1791449 0x177451244338866 0x10d621a8a24892b)) (q (w 0x2892218c4311449 0x115c51243838706 0x114e2298a2488af 0x289222ac4551449) (w 0x1164512445b88b6 0x11ce2398a2488b3 0x28921c3c3871449 0x11f451243898712))) (q (q (w 0xfc61f88a2488fb 0x28921f2c3e51449 0x11fc51243e787ce 0xf7e1ef8a2488ff) (w 0x289223ac4751449 0x11ec512442b8856 0x10b62168a2488f7 0x28920bac1751449)) (q (w 0x5f4512417382e6 0x122e2458a2482fb 0x2892240c4811449 0x121c5124485890a) (w 0x12262448a24890f 0x77222fc46308bd 0x118c21c41dd88c6 0xfe623183f88873)))))) (q (q (q (q (q (w 0xf6a231c4630bbd 0xfa41fa43db8a0a 0x4361a3810c87eb 0x1b420c3c4ed030d) (w 0x2c61f783eb0162 0xda41a3c4ef1181 0xe1c2b3449986d6 0xdb41b5844a893f)) (q (w 0x121405084808897 0x37e18480de8143 0xf421bdc3eb06f5 0x128636883d181ae) (w 0xdac1ef83ed0f1e 0xe3c3ef44a986da 0xdac1b483cb0636 0x107c396859b06da))) (q (q (w 0x131e25484ef0977 0x133e1c184310901 0x11da26ac39f077d 0x13542158479055a) (w 0x1c426380af04fe 0xcfc19e807900ee 0x1cb42cd84cf0682 0x1e043c884a9083e)) (q (w 0x27c2c0847680e3 0x10ac23c87cd061e 0x8741c384810912 0x1c625484cf00e2) (w 0x138c03bc48f0811 0x1c63c8807100f3 0x1204415842b08f1 0x133c1c382eb0a06)))) (q (q (q (w 0x1c603885970952 0x2be1d0842b12b1 0x1684274844b0f1d 0x2bc23c82ad050a) (w 0x12a426780630f2a 0xdca038c0710f02 0x1c439640af8352 0x278c1ed4071883e)) (q (w 0x18c3ca84530e12 0x6cc37780710eb2 0x165c282841f0e5a 0xdac1b4844c8353) (w 0xc2c2258348855b 0x18c3ca84570f1e 0x6a437e84f50622 0x102c1dd41a980e2))) (q (q (w 0x1fac174433d8806 0x20ac19e84790862 0x165c1f582eb0a06 0xba40d4878085d3) (w 0xdac1e841a980e2 0xe5c38b42e986da 0x1e5422d8077065a 0x6a43c8838700c6)) (q (w 0x12ec3c0407780e2 0x128203bc78f00ee 0xdac3c7807707da 0x115c23b407786da) (w 0x80203bc07100ee 0x11e20f7c56503de 0xcac187808908aa 0xccc19c82e703de))))) (q (q (w 0xe1c1f580710716 0x11e4218848a83df 0xc94044833d0282 0x17e1f5807100be) (w 0xcec03e84030ff5 0x166c038832b00be 0x8060f7838707d6 0x115402f807d0675)) (w 0x8042b2824b048a 0xe1c1f5859b00e2 0x5f83de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,86318172864553),(2,163423802697231364241838096388),(3,130307497607301),(6,128657491853445),(7,5704785945),(8,119989614136321549866778630),(9,128657491853459),(10,128657491853475),(11,7969961829224554684475),(20,125357748953229),(21,633899053296965304949021417648),(22,33551602663442039668285479),(24,255044967753998781119707029510),(28,57179973951495),(29,905319193217540233),(30,1026937271796375576),(31,95668787273831),(32,1053962173263970376),(33,1278017),(36,9408938485107660308582),(37,31435650392684366317953041),(38,436889297707253777),(41,9740205143287027277828),(42,3579051178260359749652),(44,2109583546532046639790623922790416),(45,860218),(46,11274821672),(47,42540042523433123368518318221890945103),(49,1040463),(50,900812294115631236),(55,4362403864),(56,1153043564692504655),(58,184663529318694929),(59,1153038609575313487),(60,6913040463),(61,14942214005766452543494),(62,1053962173867958469),(65,468396903785332753),(66,6107602964),(68,11678236816),(69,17282012691426659095524608977703845892),(70,53332622319625),(71,15638241382),(75,15906611327),(77,900812295256481924),(79,12819243169),(80,9445732885817342435424),(86,6044420535704043279741769153282083),(87,8449424028011036966991),(88,977398230617284673),(93,16783511628190224033852181723044028422),(96,454892702778204165),(100,69824827318297),(102,1703885830509216145507382959587332),(105,990908476992716841),(109,61027056500783),(110,10256777031044749778962),(111,74357129229059453252870246),(113,86871620378770),(114,117658348609682),(118,172881887584466242222178481758607906119686),(130,66801010733993954571919496),(133,8523595835),(134,73753109117679898526916813),(136,7248552027),(138,12818202646),(139,53332622417941),(140,963822003008692294),(141,117654053101647),(142,1031441426146500777),(146,7969957311328122192008),(148,1098999269787607193),(150,7969961801734012739720),(151,70126146975193350909665413),(152,69823149367323),(153,534852968530387177594783252633),(156,215427259165951390382534369286),(158,9445764404414980137129),(162,38085258972452033805811718),(163,14966546578),(169,8191327264451435749417),(170,463924643527991334),(172,1376296),(173,1582191371073917398047554474672132),(176,14361993295),(177,18112881600840249774432610274504753158),(180,436899745752399889),(183,8523726913),(185,88521357631584),(186,88521357598816),(188,88521223381088),(189,88521223315552),(190,88520954880096),(192,454914145604149284),(195,463910896545333273),(196,172),(197,11476992167),(198,13423403111),(200,1182071540368334500109677942478795286432129030),(203,9076798002144061104275),(204,10256772556582583205911),(206,1144045712696524903),(208,148380726074083323128878091581093799051268),(209,247607956498311891749125013508),(211,14362927207),(212,1153047412983201871),(214,1098977826827509912),(216,950359038520238226),(218,15369789542),(224,15772442726),(226,970576426671518795110937862179),(232,10847144907794660253730),(233,17114718310),(234,92919941062758),(235,96218610196582),(236,1098986623121899653),(237,486445941139406884),(238,941364485729419361),(239,95668720124007),(241,3837377684775725506565),(242,60480052568134),(243,9076870068534930620518),(246,8560307181928007909478),(249,9076870068534930358374),(251,572024229798092847),(253,549500184615862322),(255,463918594536054809),(260,7181475932),(261,815249948643721280),(262,134152566710435),(269,9076870065234516426854),(270,15638012006),(274,4058752127208773902383),(278,486444290798067748),(279,128108474212454),(281,72242025639115965536231564),(283,1049464070926041191),(284,128106594902118),(287,3800358068347996520473),(288,128108473950310),(289,414377899861417989),(292,1153052360249286801),(293,11879653534),(296,14647012061241271173124),(297,29139474259987),(301,15637749862),(302,549493036313698323),(307,3984965149811403948052),(309,12349513892),(313,1031442525658071142),(315,1004359347591520278),(319,16577650790),(322,17114783846),(324,117659824472129),(338,3959808041),(339,32438948716566),(342,43435608580121),(345,6577340475),(346,8523726907),(347,99517413531801),(352,32947065962176272769777685),(354,6107603012),(356,250093812170447533423001124868),(357,108312768168068),(358,109412279795844),(359,116009349562500),(360,124805442584708),(363,2150185509078721673959301611405318),(365,1098977826827509893),(369,11953868503918762827780),(370,1360489751789420792851608668341622488193613828),(372,5839118361),(379,1026937276964864197),(380,116561655931021),(381,1026932878649892996),(382,1026937276964839561),(385,179226167279687),(386,1071965574308085862),(387,179227241136199),(388,118210990497894),(389,14362935495),(390,15235047526),(391,16040943718),(394,463926291855646756),(399,9076770979995400216723),(400,11342651456),(403,10256777042040805589010),(404,140203773485158),(405,16040452198),(408,109962437927015),(411,8560248627436069265541),(417,14942340130748496445506),(418,866596112242180292797012377630),(419,454910296977907782),(420,140203102093414),(421,69825901060137),(422,117110136479907),(423,129207046316134),(425,8781695138458540515430),(426,60480052568105),(428,14315110302044345597968),(431,125906229502054),(433,8191327264457543041126),(440,1148542163283918950),(441,89070240825423),(442,11342651457),(443,9445804952204587901030),(445,8449568162992670687328),(446,9076870068531105128550),(447,436899746289295377),(448,71939646556238516089069670),(449,14027432032),(450,463926292795433001),(451,14027399264),(452,114912455172192),(454,572024229395660831),(459,11879686302),(460,47833453600787),(462,14647120165776485146642),(466,8191327264458147430550),(467,70125667436400930001584260),(469,9003002016997143888004),(470,3837377677628765667349),(471,1031419433430794380),(478,120960776315076),(482,7969952814327645249700),(483,959382731456159913),(486,51682885672985),(490,108312969625746),(492,9445881521099733975142),(493,125907236135081),(495,119311441764448),(498,119311441666144),(499,119311441272928),(501,119311307448416),(502,119311307055200),(504,119310501748832),(505,14362001473),(506,9076766468696171503718),(507,5172618634400957297853993127026866),(508,977397680794959969),(509,1648386740300103743),(510,118761551593565),(512,3959676953),(514,9445881514500852089031),(518,6510256207),(525,14227873871),(527,647221),(529,905323042515001497),(533,121510733455456),(534,121510732996704),(536,121510330736736),(537,121510330343520),(538,121509793472608),(540,995415378645057633),(541,995415378645057565),(545,5839142991),(547,53332622876752),(551,12913153249393756520478),(552,12913288357382577635358),(553,140202699612256),(555,140202699579488),(556,122609976205408),(557,140202699120736),(559,1004422578033639521),(560,1044961022799421613),(561,17249058913),(562,1825629815405912092242252031639556),(564,507911),(569,122610379268192),(570,122610110439520),(571,2080847),(573,141302076547168),(574,119311038685280),(575,141301808111712),(576,9445732885817342951520),(577,752698978318211617057430175752),(578,9445732885817342558304),(579,9445732885816805687392),(580,9445732883617782431840),(581,9445723876418527690848),(586,17249067104),(588,55531042103369),(591,9445795942808189010016),(607,1062977070777794724),(610,67626139820100),(613,1098979476296204435),(615,9445732883618118344800),(622,4161183766),(626,486445391383535689),(627,172881056634402425068398018199786461724678),(646,69825498669118),(647,540388671385284996306840201641253796888580),(651,6494037635399687618700),(669,1648378493627318318),(678,8523309078),(704,1153061708313116862),(705,120960574849203),(718,1062977069368344687),(729,138000857448612),(730,1819489437118480400),(734,134155653783716),(738,4686026994657910317094),(742,10201079832),(753,14352044320389790793794),(754,14499438098204019703812),(755,14647012050793696116740),(756,193138594917351635189179219972),(757,14794586003383372529668),(758,14794766178158820032578),(759,14610172612439680614406),(761,15089787958356128956422),(762,67076987985997),(764,141574247866755143292279379746247659274244),(766,14351918195407746891782),(767,14462598659850004201478),(768,14757800630218742456338),(769,14794640053176776130566),(770,15052948535398095282194),(771,3763523139640452431888),(772,10219793473103403728900),(776,3252503),(778,3350807),(779,3219739),(780,14610226646838981910546),(781,524317),(782,3350811),(783,1947304459941199242945950717706246),(787,3318049),(788,486447590608248900),(790,3252517),(792,1204381815134998452524159677858376845160202280),(793,3252519),(794,3219755),(796,33551602663466231138893873),(800,499956736397221924),(801,3219773),(805,3350845),(806,172881056776391677436787119654297764478982),(807,207996898847158477818741964804),(808,3252549),(809,3285317),(811,3252551),(812,3285319),(814,1040451),(815,33551602663466231138893870),(816,14610298737421724516418),(817,9445795929614049476777),(818,14499618272979467206722),(819,15053020595190753755202),(824,99516809412649),(826,1031423831544315944),(827,1062977070777671843),(831,1764762774113387491315339862605828),(832,8523710556),(835,463922444504834121),(838,1053962173263806516),(841,60480119693379),(843,8707894651364685750405),(845,468429893161033796),(847,1416263395516071695166875080784786096824303620),(852,1099008615502201037),(853,8449599696438547857609),(855,59380608049219),(857,14362566807),(858,274854729019137883487955435547),(862,604184865318429938479321612420),(866,193138594917351632440735694852),(869,6641512467009475428400),(873,109408320004137),(876,9002970490153102155909),(880,57181517660167),(881,125357748199527),(882,10268188712),(883,89070240825409),(884,604183655912936430036950655113),(886,1031445275444158597),(887,1099007517265797284),(891,3837377671030823256069),(892,128657491853370),(895,1053962173263708200),(902,73752887684684622135976068),(905,1022438076189417653),(906,15301640257),(913,12080128052),(919,262470492148165809933201719312),(938,274842637694672190667149590532),(941,9076798001594171441305),(950,549493036313624595),(954,128657491853376),(956,50583239335955),(958,220690126978818056),(981,2576128492272046993798200480104454),(983,53332152950815),(984,47834259308569),(986,495453140528119849),(990,23575861470592067547824134),(991,2150158270771006118228631549427716),(993,13422362689),(994,59380540940324),(995,56629009989673),(996,495453140527923222),(997,193140408490553001469529890820),(1000,1098999269854716051),(1001,9076798002144061595846),(1002,1769950940862922756),(1003,495453140528414761),(1005,9076798002144061595798),(1008,2150158270771006118235229424582662),(1010,833265447134036008),(1011,89070240825402),(1012,959364587500781715),(1014,56631627382820),(1017,11879653440),(1019,4686022466315714117658),(1020,8707908163813036957892),(1021,1098999270056067285),(1022,4161183782),(1024,3557064724),(1033,139642272211003),(1037,9076798002144061079635),(1038,255045572327589054522597621764),(1040,468414498119122961),(1042,499958389490360388),(1043,35738288791561),(1044,193138595101796555179694358532),(1045,1099007517265797316),(1047,56631627399209),(1048,73752924596188818204934349),(1051,409607),(1053,14631002263),(1057,53332488216599),(1058,328785314934104084),(1059,3579051196402905620505),(1060,454914145604149268),(1061,3837377677627759034388),(1064,3579096243393221804052),(1065,486445941273698372),(1066,50583374045252),(1069,125906229543085),(1070,50583374045204),(1073,463926292795432998),(1074,47832916967449),(1075,414377898519330836),(1079,59379802611732),(1080,2576128492272047016320048250077190),(1083,2080894),(1085,3557081110),(1087,8523595838),(1088,53331682893845),(1089,524341),(1093,53332421550100),(1094,8523309094),(1095,47834460635158),(1097,8560284664479895593158),(1098,9076793500193768792262),(1107,1582186419313723367543556622385158),(1108,3615787041520936583203),(1110,31435797966661147397750805),(1113,414377898519330841),(1114,1153052361323290800),(1116,31434395815928970195705864),(1119,3984951630217771032612),(1123,468418894219214865),(1126,47832111562777),(1129,495453140528439334),(1130,463926292661215268),(1131,14361993223),(1133,91300739161183510249520637217661886982470729730146308),(1135,572013783833624617),(1140,292768063391211537),(1142,3984965149814021595204),(1147,99517077946520),(1150,2147688455),(1151,572010485097603104),(1154,468400752277372933),(1155,486445941138989091),(1156,14462819353826145992710),(1157,16376070209),(1159,184663529318678545),(1162,69827176415297),(1167,38387305919409498479984711),(1168,6174711875),(1169,6510313551),(1172,56629211389993),(1173,468430989316923400),(1174,1474624),(1175,212947450041573385342862540804),(1176,572024226845114394),(1177,3837377677625946963973),(1180,1474625),(1181,1744450649112204177523799582883844),(1182,9002970490153102508185),(1183,1098999269854716083),(1186,4058752127208774099017),(1190,69826371108955),(1194,51682885673030),(1197,486445941139406916),(1198,2150175607069896720337866078683142),(1205,99517815881786),(1206,4990007617582793113798049062600742),(1212,4460688068078809726915169061851819083729092626),(1213,486444290798067732),(1214,117110136520868),(1217,815249949717463104),(1220,73752887684684622807498884),(1224,8523726942),(1229,3837377684774920298501),(1231,3837359656632313913361),(1236,69827176415279),(1237,56629009915926),(1238,9003002016999425876132),(1239,1099004215307944099),(1240,53332018757652),(1242,1031445275242553477),(1244,6789217030038277103708),(1245,3837377677625947004933),(1247,69825498636350),(1248,47834460635161),(1249,98967321321512),(1250,2550341651),(1252,27490341003283),(1253,128657491853377),(1254,117110337872050),(1262,118761550749765),(1263,53),(1265,1053968221517553861),(1267,125357748199465),(1270,1053967671761666148),(1273,73752887684684622807498889),(1275,1031443076219551877),(1276,10200981528),(1281,180),(1282,8523726910),(1289,4501505510174121058354),(1296,14227767361),(1297,8449581680390435315910),(1299,73752887684684622807498917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479892,get4 s2479892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1594125845b08ed 0x1e041c3805f061e 0x13c427784e30dfa 0x6a43c8807709c2) (w 0x107c396405f80e2 0xfda02fc05f00e3 0x1261cf8049036a 0x1de03184950f29)) (q (w 0x97c1b9405f80be 0xc2c1a441a984c2 0x1e042cb84e90092 0x1e540d4831b05d6) (w 0xbac17a878100c6 0x1261b5836905a6 0xe3c1cf83cb0f1d 0xda423584110786))) (q (q (w 0x6a602f836d06d6 0x12603885970092 0x107c396859b0351 0xefc1c7844283df) (w 0xdc41a983230f1e 0x1e0420881d3043a 0x264418d846b0f2a 0xdbc1b5836900f2)) (q (w 0x1243c8805f06da 0x8062cd81ef05a6 0xb3c03e830f06f9 0xbb42c283a30742) (w 0xefc058875885eb 0xbd4491859b0822 0x13bc27186fd0f02 0x17c10084e109e2)))) (q (q (q (w 0x1c40f780490f22 0xd3c44a807c8163 0xf84389827f0612 0x2c4024879100f2) (w 0x2c42bd81a900e2 0x1f44208892280e3 0x1b4202fc05f07de 0xc341b9805f05d2)) (q (w 0x1e3c0f782ed00f2 0x15ec024879100e2 0xb4c18d405f8162 0x17c3c084ef0352) (w 0x1243c880b10af6 0x106c024c36b06d2 0xe22038c07700bf 0x22401d8339088e))) (q (q (w 0xdb41b4836301c2 0xfa418480490f1a 0xec1c4833880ef 0x17c1f484590112) (w 0x6d41a9823500ee 0x1de117830904e6 0x46203cc1b30995 0x1e341b6836b00ee)) (q (w 0x3c3ac40778092 0x1dc36880490f1a 0xd24202800680ef 0x12f4031879503a6) (w 0x1c412081b30d7a 0x1cb42cc8049036a 0x2ba003c077083e 0x23c26040af837a))))) (q (q (q (q (w 0x115c1698197015e 0xa140b0831b07ce 0xab402f87950da2 0x6d41b5836900c6) (w 0x1cb42cc80490f1a 0x1c37e84f5083e 0x1e32003c0770f02 0xcca031c0490932)) (q (w 0xdb408d830907ca 0xe1c10e80490f1a 0x74c23b407780be 0x1c603883610aba) (w 0xdac19c83090231 0x23e024878d06da 0xbf404783e50231 0xdb41b5807105ee))) (q (q (w 0x1c600380490f1a 0x1c410e80630f01 0x17e003879100be 0x18e00380630f21) (w 0x17c03180770f01 0x1e34206838680bf 0x1e0202fc05f0092 0xdac1b4805f068e)) (q (w 0x1c3c880490f1a 0x13ac0e584d2800f 0x3c37286d080bf 0x17c3ac80490f1a) (w 0x1e003836f06d6 0x1262b8827502a9 0x17e2b8827509a1 0x1f2a031c3830915)))) (q (q (q (w 0x1c4144071800e 0x23e003881c80ef 0x17ba057c0070341 0x1c33040b1800e) (w 0x46600386c481c3 0x1ea08dc0070bf9 0x1c2ff407b800e 0x586003860282ab)) (q (w 0x199a0cbc0070be5 0x1c33241a1800e 0x6d600385ec8353 0xd0a0dec0070bc5) (w 0x1c17241ef800e 0x8be00387e08403 0x187a11ac0071211 0x1c2f44241800e))) (q (q (w 0x9d600382d684e7 0x229a156c00712f1 0x1c33f42d7800e 0xb2600382c885cb) (w 0x1ef20c8c0070321 0x1c31842e9800e 0x22e003808a85eb 0x17e217bc0070f7d)) (q (w 0x1c39742fd800e 0xc600380308647 0x2ea076c00701d9 0x1c0ad40bb800e) (w 0x1e003816282b7 0x58e171865101c1 0x37e13f839f01bd 0x19f2192c28507b1)))))) (q (q (q (q (q (w 0x10ac355432d8cb2 0x28843ae43398742 0x92e1258564867b 0x158a19fc507093d) (w 0x35c3e44341872e 0x22521a1c1cb09d6 0x84a1a3c27f0612 0x91c33142138466)) (q (w 0xc9622983248467 0x1e21a4c4e91289 0x77a03cc5990502 0x15c09781f5048a) (w 0x2e0d982810016 0x4dc11388250289 0x223c43184cd1042 0xc0424782d90d0e))) (q (q (w 0x64c12b88a880af 0x9ca097c5e70592 0x46405980f302a2 0x24aa059c1c302b6) (w 0x2542354119847a 0x1f94367409588da 0x56e222899082a3 0x26fc15482a10e75)) (q (w 0x600086de8367 0x77e04a82d708d9 0x122a0fac0430dbd 0xb5e1f58245870e) (w 0x75618681d503d9 0x2220f6c3a3059d 0x117a0bac17d02ea 0x138c469417d8806)))) (q (q (q (w 0x50e0a1840e861b 0xd3e05580d70739 0xfac1bd81a71445 0x8e40ea4361870e) (w 0x7dc2e285ce83ab 0x72629c81c90546 0xefa151c35b0961 0x1db21adc39f07be)) (q (w 0x13ac3eb436384b2 0xd8e1b182fc86d3 0x7a21b5c2591391 0xbf200dc01b0042) (w 0x15bc1ca836d8d36 0x169c2d480e086df 0x7660ec82fa86e3 0x7621b9c57f127d))) (q (q (w 0x2c20ecc3c30d52 0x2f4059437b8c66 0x1004152827d0482 0x2ce07980f104aa) (w 0x8242e085210341 0x9d4023831c817b 0x9e418382570bce 0x89c29c8657138a)) (q (w 0xabc22085cb01c2 0x90627781b30f56 0x122201ec00f0079 0x7c07a409f813e) (w 0x4ea00fc2e30046 0x4c606a81310892 0x18d42f280110159 0x1ff409a81550162))))) (q (q (q (q (w 0x36a056c24f10f6 0x14440fd40db853a 0x7ee1f583388277 0xce63f985070abd) (w 0x3961d1839f01c9 0x4c60ab82b10261 0x76c25984210591 0x25f20abc265016a)) (q (w 0xf0c2c183a30362 0x40404d81028363 0x40630783268137 0x40e1c984190761) (w 0x8920edc3df002d 0xe4c17b42258452 0xec2158c3b1072a 0x11044a643898826))) (q (q (w 0xe761ef87d28717 0x139a0edc39f03b5 0xec21d1c0951352 0x13cc16c89bb06de) (w 0x26a404a81548777 0x215401180ca82ab 0x10444ad40cb90ba 0xf2e1e083bf05a6)) (q (w 0xf4639b84ef0e55 0x6221ecc1750911 0x11840c441af835e 0x101600786d487ef) (w 0x5400680130599 0xf661c383d8859b 0x17d2204c52d0311 0x622205c2df098a)))) (q (q (q (w 0xa3c36641b98372 0xd4e10e8352881b 0x1602207c5cd0d9d 0x622209c49508ae) (w 0x97c4d742498492 0x106e42d81888833 0x87c03b441f84c2 0x3ac074801b1172)) (q (w 0x8fc482892e80ef 0x3a415c876281d3 0x1f24269849701ae 0x1b0c4e283690f6a) (w 0x72c27583550ef6 0x1ec2da423f881e 0x211400d81a28887 0xaf442240938126))) (q (q (w 0x61c04980770886 0x35401a81cb09d6 0x6c3be4077843e 0x196c2f28197008a) (w 0x35403b83030caa 0x72c01a80e9043e 0x134c3da849709d6 0x27143e4869306d2)) (q (w 0x8fc25281cb09d6 0x1162078343081e 0x11ba03bc61b0001 0xcb41814093868a) (w 0x464048804f0126 0xc5c15c81ea81d3 0x19f432d80930606 0xaec0748161032e))))))) (q (q (q (q (q (q (w 0x4d401a81cb09d6 0x1f24269829d0542 0x13ac3da80770396 0x179c04680b08127) (w 0xd62046c90503d6 0x23411e82bd0236 0x24c01880d90792 0x4d424b8077053a)) (q (w 0xda426987b5006a 0x72c27587c90d26 0x24e27587b4811b 0x1d7a058c30109a5) (w 0x1c8c39240d987e6 0xb14213808e81d3 0x15c441b836b0762 0xe441b483b50036))) (q (q (w 0xb4c19e81cb09d6 0xe1c28183610666 0x280c06c81a7011a 0x2c43e18756811f) (w 0x23a058c4eb0396 0x23402280b107e2 0x1c543b1408f81b2 0x23e04783550163)) (q (w 0x54a08dc29b1025 0x115c0a9413587ce 0x114046808f07ce 0x23409a808e82a7) (w 0x17243a84045808a 0x10f40a983690ad2 0x24c0a9811b008a 0x95408d87c6808b)))) (q (q (q (w 0xe445098954811b 0x104c2c0875f087a 0x682047c533092a 0x24e1c981990c2a) (w 0xa642d5808f0119 0x11412a89290f8e 0x168422b83d6811b 0x1d743af839f07be)) (q (w 0x33c49486cf01ae 0x46c0e5825504fa 0x23e04682550f8e 0xcbc04e802700c9) (w 0x10cc24583bd01fe 0x1b7c0bc849507da 0x9f406781e10eba 0x23c08d828f04aa))) (q (q (w 0x72c3e38929011a 0x24a4000408d84aa 0x252046c08d051e 0x18440b0867b08a2) (w 0x222c1d981990c26 0xb2c1e0408f90ba 0x75419b83a6813b 0xfd418480610472)) (q (w 0x83c0c4406184fe 0x4d615b81888237 0x54e20e88ad1361 0x1f1c06d829f0289) (w 0x6ac0c44187808a 0x68e12381888333 0x6220d5c1bb0311 0x14bc0c441b7836e))))) (q (q (q (q (w 0x75629381888377 0x622107c2170311 0x14c40c442118422 0x1ae0358188842f) (w 0x62210ac2150311 0x14a40c4406980d2 0x8161028188843f 0x622101c2030311)) (q (w 0xe5c0c4406780ce 0x8fe28b81888473 0x622123c34d0311 0x108c0c4429b875e) (w 0xaf616d8188856f 0x62208ec11d0311 0x6b40c442db87b6 0x8361068188835b))) (q (q (w 0x62209ec13d0311 0xd7c0c4431786ee 0xcbe34b8188865b 0x622109c2130311) (w 0xd040c442338466 0xcce20287628313 0xeaa0f6c1b703d9 0x9c219bc261036e)) (q (w 0xf0c0f6c20d03da 0x59411a43418b06 0xcce199879a8687 0x2e61ca80b90765) (w 0xa9e12a8843054d 0xbf627882d905f9 0x146a1a2c5050ddd 0x1802102c4a3040a)))) (q (q (q (w 0x10243fc40a98152 0x4de09b8450869b 0x41acc2950e49 0x289c014820e86bf) (w 0xd864fb86d90782 0x55400388b30d3d 0x384128838d0352 0x2b40e6853a800f)) (q (w 0x25403d85e50d12 0x11041c5822902aa 0x1e1c680070a1a 0x1ee14b864b0341) (w 0x372056c1a3067d 0x4ac0b680530062 0x26ac00782bf104e 0x188430785f704b2))) (q (q (w 0x24140f587c70faa 0x392018c1cb09d6 0xdba029c06500fe 0x10740a983b10336) (w 0x1fe2cd81ac80cb 0x7d206ec5990831 0x5e40fa40e58866 0x54e0f786368257)) (q (w 0x9ba0b6c32510ed 0x1fda0bcc5990cea 0x185c0d481090a26 0x7be12a844f0cf2) (w 0x7ca114c0010de9 0x161c2c881d704b6 0x3c38041d78656 0xb8410042518dea)))))) (q (q (q (q (q (w 0xcaa100c2d905be 0x8de2b38563046e 0xc962cb84311061 0x7d2021c4330085) (w 0xa54114432b885e 0x62e0c5851a867f 0x7d21b4c21f065d 0x16342d94127824e)) (q (w 0xfb421583be86df 0xdcc0f643778742 0x7b21cbc59b077e 0xe862cd81ed8b26) (w 0x21da030c3ef00c1 0x163c19243a788ae 0x288c41582cd021a 0xfac17583870a06))) (q (q (w 0x21da086c59703f6 0xdc43d41fb892a 0xaac2e54035806a 0x272a155c5b10c82) (w 0x21da10bc217043e 0x85c197421f88a6 0x1d5210bc00f1442 0x13c08c43258446)) (q (w 0xf601e8a20809f 0x4a208cc27f07e9 0x126c1b441298b36 0x4f60d1813c84ff) (w 0xe22005c5050015 0xb1c049432f8726 0xb1e1f883d88127 0x58a1a0c59b0681)))) (q (q (q (w 0x109c20541638586 0x7662cd81d88587 0xac202cc4f500b1 0xe340aa42b19242) (w 0xda61f087da82ab 0x21da1c4c5a110ed 0x16e443b43ab8b6e 0xa161428876875f)) (q (w 0x21da0e9c1d310ed 0x152443b43b58a82 0xf5e22e88768793 0x21da194c32910ed) (w 0x160443b43d988b6 0xf862e9887687b7 0x21da1f9c5d510ed 0x176c43b43f58ba2))) (q (q (w 0x6762e1819c880b 0x7d2205c5c308c5 0x10dc0fa410f821e 0x1ae03581f48827) (w 0x7d20bbc17703e9 0x19c0fa406980d2 0x5c60b881f480cf 0x7d220cc42d03e9)) (q (w 0x5ec0fa4423886a 0x5ce0b981f482f7 0x7d2091c12303e9 0x47c0fa41218242) (w 0x44e089817e823f 0x2220bfc6af05e9 0x123c1a441f58792 0x62217ac53303a6))))) (q (q (q (q (w 0x21943af442d83aa 0x1cec244825507ca 0x121a09fc299027e 0x222217c17b0832) (w 0x27043af443382e6 0xc7217fc2ff0612 0x19c05140eb81d6 0x3140c8886680cf)) (q (w 0x31607283bc8147 0xe920c8c32b0ff5 0xf7c1c483a706d2 0x52c0a1431d873e) (w 0xeac16681e68287 0x52e1428589075e 0xda61d783ab13d9 0x92a1d2c9cb0ee9))) (q (q (w 0xfd41f08473029a 0x9aa0a6c25b050a 0x1a040e9424b8332 0x1044125803f077b) (w 0x15c37d403f8a3a 0x235c02287070e06 0xcf434081d30662 0x14cc1f683e707e2)) (q (w 0x122420183a480af 0xd9428e841100ae 0x10242a985150aa2 0x7c60cc81f080af) (w 0x153c0ba803f00ae 0x1a041e4403f8aaa 0xfe28e8411007e 0xf4364835503a5)))) (q (q (q (w 0xef202bc533001e 0xccc02b86f5008a 0x10441d2842b067a 0x145429983650a3a) (w 0x74a02bc03f0812 0xccc2998681061a 0x7c40df83a50856 0x1474208803f00ae)) (q (w 0x155428a854f06ca 0x2fc1db403f8812 0x1b3c05f886e80af 0x10ac20c833d0526) (w 0xd9428e8411074a 0xa4c39d41f18a2a 0x10441de424b851e 0x11437f430d8a3a))) (q (q (w 0xd94186824b0832 0x7c414085150a66 0xb3c04e403f807e 0x166c00680150026) (w 0xe72006c42b07da 0x1be200ac3a70712 0x10ac1b281d5051e 0xe241fa409d81ca)) (q (w 0xa5420c41f1874e 0x1044476833c8503 0xb6419e42cf8a3a 0x102167c09d059e) (w 0x1caa186c3af0756 0x145401f80410502 0x1d02198c2cf06ca 0x1040b6848f0566)))))))) (q (q (q (q (q (q (q (w 0x7c43c287830722 0x7ec1b2830d0662 0x1060ea809d059e 0x74c0a5814d0df5) (w 0x138437184ef13ce 0x1060fd83650082 0xd940b681d513d9 0xdc42e0414b83f6)) (q (w 0x12413c81cd0bce 0xf3c1cc83db0532 0x52c3438301087a 0xe4442a802305aa) (w 0x10440f887a110ba 0x1dec36181fb0a3a 0xda404e879b0f12 0x1cda011c3650082))) (q (q (w 0x145401f89ed0502 0x10241b280410046 0xf6c0a480e28047 0xe241e983dd07ce) (w 0x10600982cd074e 0x1260ea83650749 0x1d7a04ec15d01c9 0xa4c49640e38526)) (q (w 0x9b20a4c0490832 0xfc4244833501f2 0x215416981ad070e 0x15dc071833d0292) (w 0x5b41fa81a70b0e 0x100c203842b0832 0x8c0fd84110092 0xebc1d580408047)))) (q (q (q (w 0x8c020c1f10b16 0x220a011c1fb06ca 0x14541b2868d1396 0x24b2024c023007e) (w 0x10641498023007e 0x1c32011c0970092 0xa409340098012 0x1260728396807f)) (q (w 0x25e12f81a504e1 0xa8a071c3611311 0x193423886070992 0x20940cb81a110e2) (w 0xa423f81268293 0x49a0a5c3c3077e 0x62c10d414d80d2 0x57614283290756))) (q (q (w 0x8fc28e885303ad 0x5b60d1825f041e 0x13bc01483d505a6 0x1d342c182ed0e82) (w 0x97c13086e7136a 0x24e4379800f067a 0x160c1ea828b0ce2 0x3c19e80e704c2)) (q (w 0x2720c5c93904be 0x276007833d02ce 0x3cc3d88679026d 0x58c18c83130352) (w 0x256c238846d06ae 0x1d3439e805b0086 0x16942d385a90b76 0x1044007833d0516))))) (q (q (q (q (w 0x62c00c856b013a 0x24e412f82610dce 0x1a40d1820e8033 0x642e082930a3a) (w 0x6dc47b818b0822 0x39c12f82610dce 0xa4c19540199272 0x62c2c88019042e)) (q (w 0x24e412f82610dce 0x9ca00cc00f067a 0x35c0f480590dee 0x16602880d101aa) (w 0xc9a02dc38d0745 0x195432d87d50c2a 0x15c424b893a813b 0x6c04e830309a2))) (q (q (w 0x6e27581cb06d6 0x2760448239046d 0xbda06ac29907e5 0xfac0a541378386) (w 0x166c02480e503da 0x104c03581268297 0x62e0a3812280d7 0x3941a083eb007d)) (q (w 0x1140e9403f8092 0x110402d41978a66 0x10e20d2c5a5082a 0x6b618483471126) (w 0x6de29980450651 0x1ea10bc3d9058d 0x82416f85a90b56 0xf8203dc95b0b82)))) (q (q (q (w 0xb241b780a7022a 0x63c0cd82850ae2 0x8b44bd84e50962 0xdb208ac2d909e2) (w 0x86e2b7839503c6 0xec421385bf0229 0x13c40cb82c50436 0x1d4c352811585b2)) (q (w 0xe9c359421b83f6 0x1d5a07fc48501fe 0x62210dc6f50436 0x122401183d9032e) (w 0x86c1f883870916 0x1c9401f833d03f6 0x1bd409580b113be 0xbec01380fe8437))) (q (q (w 0xa409081fb00c6 0xfb406280e50256 0x9c0fd82d6804f 0x18e45f87c2804f) (w 0x13c416c82c11095 0x18e05880630f86 0xa2c3a086a10229 0x7ec05884f10d5e)) (q (w 0x235c2df82b0818b 0x65c0f885210a3e 0xdbc06284af03f6 0x18c0c7819b0326) (w 0x222031c0b11272 0x6241e4803b00ce 0x122401183d90472 0x18c1f883870916)))))) (q (q (q (q (q (w 0xee10d812b03f6 0x2ec0de862b033d 0x12c431480210926 0xb64277897b0972) (w 0xec02e821a80c7 0x39409580268077 0xee01d833d004f 0x1dd2033c1d90139)) (q (w 0xf2421681890376 0x1204044809d843e 0xe1c1f5817302f6 0x2ee07281fb05ae) (w 0x6241ec813f07b5 0x215416c8757070e 0xeac1da81f10ebe 0x10642118023074a))) (q (q (w 0x31636781fb0822 0x30c116852105f9 0x1a9416c884b016e 0x2de27886cf0ea6) (w 0x30e06283a901a5 0x159428e87c50439 0x8e404483c90312 0xe1c061817302f6)) (q (w 0x2de0fd80b70eae 0x211421380a705f9 0x30c0a783bb01e6 0x1b3c3a986a500a2) (w 0x4e2053c0b70336 0xebc0f8875f04aa 0x10b439d81bb074a 0x5ec04483c90312)))) (q (q (q (w 0x1d5c1c380d302e6 0x1a941d480c5014e 0x29e0fd86cf0ea6 0x5cc0bd833700cd) (w 0xe8410688f708fa 0x166c1cb80bb007e 0x1c94053833d01ca 0xec05881fb13be)) (q (w 0x29e00785cc80cf 0xcdc0ec81f50311 0xfac23e817302f6 0xfc1d0820d11ee) (w 0x7ec072859b072e 0x29c19e8939016f 0x942033c03b00ce 0x1b2414886f1016e))) (q (q (w 0xee03386f50076 0x22d2033c3f10489 0xebc21d835d013e 0xec0cb81f107b6) (w 0x85a04fc3e7074e 0x69c09940b7810e 0x2dc0c483c903a6 0x1d5c1f88023070e)) (q (w 0x1d7c42a82d305b2 0xcf421480b1013e 0xf24020409f8076 0x120424281750706) (w 0x5d2020c3a707ce 0x19c05b8481013a 0xb643ab83f1070e 0x27c020875f10aa))))) (q (q (q (q (w 0xec19e84290162 0x6dc0f8404183f6 0x5421882cd0756 0x562cd83770252) (w 0xe14033c1c102b9 0x2763af87570616 0x2741c380b70859 0x10c40068023076a)) (q (w 0xec1ac8041002a 0xfb41cb40158162 0xec1ac8041002a 0x33c40d401583f6) (w 0x12240a780ef0766 0x1a941dd8757070e 0xf9442e875f0ea6 0x1d4c35283bb0eae))) (q (q (w 0x21743af83a70712 0x10621480bf03f6 0xed41ec84730859 0xa1414c81fe813b) (w 0xed404e83f507b6 0x10c421583a50756 0x2cc39d409d8d9e 0x35c3a986a500a2)) (q (w 0x6240dd83a4813f 0x12040a0821f085a 0x1d5c1f5838705ae 0x35c0cb8075013e) (w 0xcf43af809d0d9e 0x2c400a86cf0082 0x9241d240758076 0xed40f8409d885a)))) (q (q (q (w 0x284089409f8756 0xebc2158143090a 0xf7c267809f074a 0x2861d3831d073e) (w 0xec020833d00ea 0x5605880150d9e 0xe9403e81bb06cd 0x87c04c809d076a)) (q (w 0xb5c1c381410226 0x560fd80148083 0x5401dc2930075 0x36218800c802b) (w 0x5600a803b0de9 0x87c2178433090d 0x7540dd83c90eea 0x1d63f2826a8077))) (q (q (w 0x23b4162842700c5 0x9e2031c2d909de 0x142b982990306 0xec41b783f30116) (w 0xe9c16287790486 0x16fc42a875f0712 0x1d4c35280630a42 0x66403a86cf04c6)) (q (w 0xcf416c84ef03c2 0x1594011803a800b 0x1d5c2838387015a 0x2c43f9892d000a) (w 0xa54002c1fb002a 0x6a40c181008077 0x15cc06383ad015e 0x40c05c851f0a42))))))) (q (q (q (q (q (q (w 0x39c03183b1076e 0xb6442a87530d4a 0x1b3a031c4ef0852 0x78416c806300ae) (w 0xf943af40578852 0x2fc10f885d0902 0x7540dd86cf0eea 0xe1c05682b70046)) (q (w 0x5405880570eae 0x1c9419e80050852 0xc12002c1fb0076 0xa640df83db04ee) (w 0x11d406a88648077 0x1b3c3af824d0b0e 0x9c401f814b06de 0x166c02483ed07be))) (q (q (w 0x544968199000a 0x49423d809e807f 0xdcc374800d020a 0xf14265826f078e) (w 0x540f083ed0fca 0xec466400d8b36 0x35c39d825510ca 0xc44185875f05ea)) (q (w 0x8c02084808077 0x1d5c1f58387015a 0x1b3c0fd80a10076 0x66400280b1001a) (w 0x1601f8015125a 0x141ba80a70679 0xa4c013400d802a 0x142e68005001a)))) (q (q (q (w 0x3403f8722802b 0x5400c829101ce 0x24e419f4005800a 0x8a2006c0e9000a) (w 0x182406540158c36 0x1ebc172825704b2 0x54002402388d2 0x6b40c58380802b)) (q (w 0x9e1f4821d0232 0x6c11d8843011d 0x1d2401380311356 0x1a840cb81690046) (w 0x6fc041401b8e82 0xdbc4ae81f3031e 0x9c20287490b12 0x10f43508285043a))) (q (q (w 0x51404881ea8047 0x11c401180450396 0xa7c15c82bb08da 0x1d0400d8299053a) (w 0x1a8403282e105b2 0x248410482930b9a 0x13c40cb828b0586 0xcf4002841d04c6)) (q (w 0x3400a805d0162 0x8e14981768037 0xcec19a86d30439 0x512013c0fb01f2) (w 0x1140b489ab1086 0x1584202821d0532 0x242c28e85770af2 0x8e410c80271372))))) (q (q (q (q (w 0xb640b887410112 0x65c032829305a6 0xa2c49080230d42 0x10f423883790412) (w 0x53c20e84f108da 0x1449c828b0d9a 0x5400d80b1067a 0xa142ca401b82b2)) (q (w 0x1d02011c48d091e 0xf2c248827507de 0x12cc48384b90222 0x19c00940278d42) (w 0x1ac18587e9021e 0x2407d83e301ee 0x260588311062a 0x4c25a83ab0045))) (q (q (w 0x24f40c882d305ce 0x1474004874107de 0x63c3f380a5004e 0x13c40028271057a) (w 0x91c2cd81ed0162 0x49c1dc802e8013 0x4b2009c0fb01fa 0x57411c830b02e2)) (q (w 0xdfc37c820f030e 0x1044209851d0a3e 0x6441cb83cb13e6 0x1a436c87410026) (w 0x1644126826912d6 0xa2c48586a10012 0x2c400281ed09e2 0x1ac17d40098b36)))) (q (q (q (w 0xf0c4e682bd01f6 0xe5c1f7859b03da 0xcdc07d826a8027 0xfbc0148013024e) (w 0x166c0f683970786 0xa4c0044013848e 0x173400680150036 0x2600a805d002a)) (q (w 0xb0c042890f0645 0x11c410480bf108e 0x332006c42502be 0x3cc06880590336) (w 0x3c1488051108a 0x6e0b388fd09e2 0x64073807f1271 0x54007c00f067a))) (q (q (w 0x74c1a940098012 0x24b40cc8074802b 0x3aa011c1e10d9e 0xe2413e896d060e) (w 0x1d7c1c781830caa 0xec415884ab0352 0x90c1fc82c510aa 0xc4416c81811092)) (q (w 0xb0c07387530d4a 0x9e19e841d0412 0xbe04b898304e1 0x4240f283fb050d) (w 0x1954341861d0606 0xacc1c981a90342 0x1d4c3af8015091e 0x563ab82550b56)))))) (q (q (q (q (q (w 0xf3442a843f0401 0xbc2bd80150722 0x16ac12a82a7004e 0x84403481f90e76) (w 0x1de4104851d041e 0x1d4c352807b0586 0x220c3928199083a 0x16f200ac33d0fe6)) (q (w 0x1d5c17f81e70af6 0x138c277828503a6 0x1c940cc801509c2 0x15200ac33d1106) (w 0xcf400a815f017e 0x14058800903c2 0x9e0ab8266802b 0xc6209832b0749))) (q (q (w 0xd041d283d702f9 0x8c416981bb080a 0x83c04383c90406 0x1a411f816d0236) (w 0xdbc106802f0b0e 0x186c2cd819900fe 0x8fa01dc7f301ce 0x1fc01781d700d2)) (q (w 0xdf430d859b0332 0x1384271828503a6 0x543f9892d0076 0x14058802301ce) (w 0x4d42e640058012 0x3c00280091272 0xb4c4d64005800a 0x123c3e284b1031e)))) (q (q (q (w 0x3e16c80648013 0x5620982f30681 0xdea011c2af00e1 0x271406881d1009a) (w 0xad4286865e8077 0x21fa01fc2a9054a 0x76c3af4041846a 0xde411940458192)) (q (w 0x1434084710a3a 0x14cc5024051883a 0x6940d48339046a 0xb0c28e851f02ca) (w 0x14058868100a2 0x1a943a98757083a 0xf4190840f0816 0x192c14b4051800a))) (q (q (w 0x1d7c1c780bd002e 0x15c42a83b1065e 0x14418882d907f2 0x1bd43a983211106) (w 0x142d280b1007a 0x171c13d4017883a 0x38448f834f03ca 0x82429081a500b6)) (q (w 0x2c424785750d02 0x14612780050b4a 0x14d406888511321 0x12c40ca81630c9e) (w 0x10842df87c502ae 0x123c2718051082a 0x14058824f0182 0x754187831680a3))))) (q (q (q (q (w 0x116022873a80ab 0x3a202bc01900fd 0x103a02cc24b0092 0x92c02483eb008a) (w 0x24b2022c92d000a 0x92c07280450026 0x11402b840e808b 0x126022829101d2)) (q (w 0x12400989390089 0x186a022c24b01ca 0x1260028045007a 0x21417b81a90389) (w 0x31c499405790ba 0xad406881ee80c7 0x324200854d0216 0x1d4c20b873b00cf))) (q (q (w 0x103c05882c30b4a 0x1401e86f5026a 0x24c2035c0450092 0x19e085806707fe) (w 0x147410881f90e76 0x6643a9806b0b82 0x2c416185a50fe6 0xf437a8135081e)) (q (w 0x1ae0028049008a 0x1ac022803d1259 0x70c192406b800a 0x223415a806701a2) (w 0x1a943a980490a9a 0xf439d85b11376 0x1ac27880450586 0x19e002840f0162)))) (q (q (q (w 0x12ac257825d06d9 0xb449840718336 0xb6002888d056a 0x147c002806b0b4a) (w 0x4ac09181070162 0xaac046804900ce 0x14022803d0e76 0x1d6058806b09e2)) (q (w 0xad408586b50059 0xaac28f85f5000a 0x1d4c35285a500e2 0x13c40028045007a) (w 0x15a016c0b100d6 0x23540f1825d11b6 0x1d4208802d091e 0x1d4c278804900e2))) (q (q (w 0x17d403380e70d4a 0x2c428f85a500d6 0x14022803d0e76 0x12ac2578362805b) (w 0xb202bc4f10336 0x54c0fe402d93be 0xa9415a89310a26 0x17d400285a50ea6)) (q (w 0x1a0420b89070b4a 0x1cec058800509e2 0x1a042088123020e 0x1ac022803d005a) (w 0x1402480670256 0x5aa016c045067a 0x189c22088ff012a 0xf43238649036a))))))))) (q (q (q (q (q (q (q (w 0xb420e80050752 0xa5c1a5803e808b 0x147c1d4803d008a 0xe3449086810a42) (w 0x1405885a5083a 0x231c191403f805a 0x1408b88810882 0x4dc13e4045805a)) (q (w 0xecc2b98093106e 0x11602289211116 0x5e1d480170059 0x2e4257838d0089) (w 0x1484031800f00ca 0x1a9427886810a3e 0x2c407382290ea6 0x142d283a9007a))) (q (q (w 0x5c0f0802d083a 0x1262208154808b 0xfe00b89f9007d 0x1eac32582ab052d) (w 0x69402d804b017a 0xf4051800f00ae 0x148428f85a50752 0x1449084f10d02)) (q (w 0x5c016841d0162 0x18f419781a8801f 0x1cc0f48483095e 0x3c019803700da) (w 0x147c1d4803d007e 0x248427886810a42 0x10740588005002e 0x34206800f805a)))) (q (q (q (w 0x10740588921001e 0x360228017005a 0x191c32180490369 0x1a0410482970a42) (w 0x142d2802d0162 0xb2432784b0801f 0x8a00bc00d0162 0x3bc26e80f102ca)) (q (w 0x1400b802381a2 0x17ac1564017805a 0x5e0ca80168067 0x6a4077834309b9) (w 0x1c0d280b501a2 0x169434082090a42 0xb412780c1051a 0x9a01bc0b1000a))) (q (q (w 0x10842df8157002e 0x3040988037082a 0x93c00280b1005a 0xec15784dc802f) (w 0xb4002800301a2 0x8242908006806f 0xb414685a50d02 0xca003c0b1000a)) (q (w 0x9c16481950022 0x1c20a84210b7e 0x6cc0068017006e 0xb412780c10262) (w 0x94a008c0b1000a 0x3043408007095a 0x5e0588005049e 0x12dc156865305c5))))) (q (q (q (q (w 0x200405a82c90a1e 0x93c06081b3001a 0x9e0588005005a 0x129c2ba802308c9) (w 0x34013819504ca 0x30409881b30b4a 0x13bc002802d049e 0x105421085bf0162)) (q (w 0x460168011002e 0xe6c02681cf045d 0x1c29080d1138a 0x30409886810412) (w 0x123c2ba800d00a2 0x142d280b1005a 0x14d42e44007849e 0x1340e78467045e))) (q (q (w 0x119406889c501de 0x16fc3e28157032a 0x15d400384150842 0x4424784e300a2) (w 0x6cc098824f0182 0xb42d280b1001a 0x3b2003c035000a 0xad4446810b044e)) (q (w 0x3c008c005005a 0xb8a007c0b10412 0x124431484b3004a 0x19143238651036a) (w 0x186200bc00d0162 0x4ec0688931069e 0xad42a680110a26 0x4c42d2800d04aa)))) (q (q (q (w 0x2812008c005005a 0x267c0b082350a6e 0x5c32b81b5060e 0xa5c32286470c86) (w 0x1401681310366 0x8601080f4802f 0x16fc00b4023803a 0x3c20a80110842)) (q (w 0x18142ba4017805a 0x12dc0cf8003030a 0xe058800d05c6 0x140b284670081) (w 0x8c25b4025805a 0x12440018025003e 0x192c328862d036a 0xa5c32286470c86))) (q (q (w 0x140d985a5001a 0x3c20a80110842 0x2c400b84ef005a 0xd3c05480ee8007) (w 0x1fb400e80f2801f 0x34181801f00be 0x138c002802d0366 0x843f640118162)) (q (w 0x179c00882dd008e 0x3c2ba825704b2 0x6a43288657004a 0x169400681b501c2) (w 0x2c424780050366 0x3e0168421082a 0x1caa008c32b0df1 0x1200bc73301be)))))) (q (q (q (q (q (w 0xa4109401d8cba 0x166c1d081b10056 0x56c4c8843d002e 0x1540d183170a66) (w 0x14006833d005a 0x3419e80550062 0x90200fc51d02b2 0x38432b8307133e)) (q (w 0x56c2e4838b0072 0xc5c2b3853306f2 0x169401681a304b6 0x56405884ef000a) (w 0x147c2908007003e 0x1c9200fc51d0162 0xc5c09a853302de 0x14016840b02b2))) (q (q (w 0x147400f840f13be 0x7e002802d0816 0xe00386a50005 0xc00c807f01d1) (w 0x3419e80e7000e 0x88415f4003803e 0xb4c2338a0502fe 0x105421083fd122a)) (q (w 0xf8c03083d10d02 0x1c9415081b30e66 0x3419e8159026a 0x142d2802d0162) (w 0x7c001840f13be 0x964482812e8007 0x38406d81c70446 0x281428686390cbe)))) (q (q (q (w 0xb427882a108d2 0x2c4290851f000a 0x7e01680030002 0x23a421e801b002d) (w 0x1fc15081b3122a 0x3419e80e70032 0x6e0588005005a 0x8ec11e82d30291)) (q (w 0xf8c00b82bf07fa 0x1ccc21e844908ce 0xa840d98a0510fe 0x6c20780130d3a) (w 0x241c14881110822 0x13c4000801f0d02 0x2c4006833d0006 0xe00285a5005a))) (q (q (w 0x6640178069041d 0x8a439287f30b36 0x1474006833d005a 0x1b2c0b482e88027) (w 0x1fc150800f0262 0x1b8400981f70032 0x3419e80e7000e 0x123c00285a5005a)) (q (w 0x2c428f800309c6 0x1eac2df8168802f 0x1a74150887f03ee 0xb40ac8013026a) (w 0x148428f80030b4a 0x1400b840f0162 0x79448f89908027 0xb43ab83390a66))))) (q (q (q (q (w 0x148428f851d000a 0x2ac232401b8162 0x1ff426e850d039a 0x1401681b3001a) (w 0x1d6c2bb80e2803f 0x7c11281df087a 0xc444cd818d071a 0x15d41cf83e30036)) (q (w 0x1fcc0d9824f0ebe 0xd42df82910452 0xcf400b840f0026 0x1694016840b001a) (w 0xc271848f000a 0x247a009c0b10a3a 0x20bc46f87ab009e 0x72401680b10542))) (q (q (w 0x43708017800a 0xb428f85210026 0x2c400184e3091e 0x1a0420880088027) (w 0x3419e87250b36 0x2605884e3000a 0xa8400785351409 0x64340807f0d3a)) (q (w 0x14006833d01ce 0x1bc00180130012 0x2600980030012 0x1d7c25883e313b9) (w 0xa44340840f0366 0x3419e8009000e 0x138c247802d000a 0x1e00980b10006)))) (q (q (q (w 0x1b841aa8535002d 0x1c00086810842 0xc24784e30026 0x7401680050162) (w 0x2001c61b0003 0xcb4000c0030526 0x26d400a80108007 0x107c06e87e704fe)) (q (w 0x2002c0010836 0xbac00040078b2e 0x362cc80008013 0x2007c5050001) (w 0xfdc00040118812 0x5624e80008027 0x200bc4bf0001 0x12f4000401b8986))) (q (q (w 0x7e1788000803b 0x2010c2ef0001 0x278c00040238a06 0x9e4fb8000804b) (w 0x2014c29b0001 0x1bb4000402b8cee 0xbe08e8000805b 0x2018c2db0001)) (q (w 0x1e40004033827a 0x2e0058000806b 0x201bc1b90001 0x6bc00040398836) (w 0xf60d580008077 0x201fc34d0001 0x107c000404182f2 0x11e06e8000808b))))))) (q (q (q (q (q (w 0x2024c3450001 0x14c04d4001821a 0xb400383bf024a 0xe0018a02805b) (w 0x5a025c03711ed 0x5c1658021007a 0xdc00880230056 0x5415e82d0802f)) (q (w 0x56022800d0b22 0xfbc0048023007d 0x774040819c8013 0xbc00f80490abe) (w 0xcc018803b0346 0xc00780070022 0x24b400a8012803f 0x12c4964013801e))) (q (q (w 0x8649c80138026 0x4c01c80190b99 0x6607380138042 0x270a010c01f0de9) (w 0x7e2058021003e 0x941da83ab0409 0xc7c0c883c10596 0xe241cf83e3004e)) (q (w 0x240c68011000e 0x1f0a010c0030026 0xd22004c0130012 0xc6c24683790b3a) (w 0xc401d82d3003a 0x13a4008800f0346 0x244e180030602 0x7c01080070512)))) (q (q (q (w 0x264968293125a 0x26004893906bd 0xd4005820b0081 0xc00981510dea) (w 0x4d402e400b8032 0x2e00480130016 0x234002401980ee 0x2c00c82930006)) (q (w 0x12401240058012 0xfb4003803f0076 0xb2004c013000a 0xfb400387d106b6) (w 0x22005c013000a 0x140038377001e 0x1e49689c30026 0x1c0f082830015))) (q (q (w 0x24b402180050002 0x98c02c4001800a 0x4c000800507da 0xa002c33d0003) (w 0x417c4003831a 0x1e0b880128003 0xf7406c88550009 0xd4420881471076)) (q (w 0x1c103814d023e 0x854014820f0456 0xc00082d30596 0x11c00880170036) (w 0x164c2c38015008a 0x280c01b800d04e2 0xe39d828f0003 0x182930001))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h22 h27 h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h96 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479892 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1050,(R Z2299 u173 173),Z3385⟩,⟨(R u71 Z321 71),Z1434,Z2482,Z3810⟩,⟨(R Z595 u74 74),Z1773,Z2683,Z3990⟩,⟨Z811,(R Z2034 u56 56),(R u121 Z2935 121),Z4103⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1139 7),(R u62 Z2343 62),Z3470⟩,⟨(R u71 Z369 71),(R u27 Z1560 27),(R u121 Z2529 121),(R Z3907 u93 93)⟩,⟨(R Z700 u74 74),(R (R Z1844 u44 44) u164 164),(R u62 Z2770 62),(R Z4012 u22 22)⟩,⟨(R Z887 u22 22),(R u121 Z2096 121),(R u121 Z3037 121),Z4141⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1206 u22 22) u56 56),Z2385,Z3551⟩,⟨Z454,Z1659,Z2591,Z3926⟩,⟨(R u71 Z740 71),(R u37 Z1880 37),(R u120 Z2834 120),(R Z4053 u93 93)⟩,⟨Z918,(R Z2167 u74 74),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z918⟩⟩,⟨⟨Z187,(R u121 Z1271 121),Z2432,Z3665⟩,⟨Z526,Z1732,Z2647,Z3966⟩,⟨Z773,(R u101 Z1937 101),(R u120 Z2908 120),(R Z4072 u96 96)⟩,⟨Z970,Z2251,Z3317,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1108,(R u101 Z2311 101),Z3412⟩,⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1501 30),Z2486,Z3824⟩,⟨(R Z621 u5 5),Z1799,(R Z2697 u124 124),Z3994⟩,⟨(R u65 Z843 65),Z2055,(R u121 Z2939 121),Z4108⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1149 7),(R u62 Z2348 62),Z3475⟩,⟨(R u1 Z396 1),(R u27 Z1566 27),Z2547,Z3912⟩,⟨Z705,Z1853,Z2786,Z4021⟩,⟨Z899,Z2117,(R u62 (R u57 Z3111 57) 62),Z4153⟩⟩,⟨⟨Z157,(R u120 Z1224 120),Z2392,Z3603⟩,⟨Z460,(R u37 (R u1 Z1678 1) 37),Z2606,Z3940⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),(R u120 Z2841 120),(R Z4057 u93 93)⟩,⟨Z924,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191),Z924⟩⟩,⟨⟨Z290,Z1316,Z2444,Z3689⟩,⟨Z547,Z1750,(R u60 Z2655 60),Z3973⟩,⟨Z778,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z4079⟩,⟨(R (R Z994 u28 28) u148 148),Z2258,Z3322,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1124 u94 94),Z2329,Z3425⟩,⟨(R u7 Z341 7),(R u62 (R u30 Z1513 30) 62),(R u57 Z2493 57),Z3868⟩,⟨(R (R Z651 u69 69) u93 93),Z1818,(R u37 Z2714 37),(R Z4003 u22 22)⟩,⟨Z866,(R u57 Z2067 57),(R u121 Z2943 121),Z4120⟩⟩,⟨⟨Z88,(R u71 Z1169 71),Z2366,Z3500⟩,⟨(R Z436 u74 74),(R u27 Z1572 27),(R (R Z2562 u58 58) u178 178),Z3916⟩,⟨(R u7 Z716 7),Z1858,Z2798,Z4025⟩,⟨Z904,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z904⟩⟩,⟨⟨Z161,(R u57 Z1244 57),Z2408,Z3635⟩,⟨(R u27 Z496 27),(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u59 59) u179 179),Z3949⟩,⟨Z759,(R u101 Z1901 101),(R u120 Z2887 120),(R Z4064 u93 93)⟩,⟨Z940,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3258,Z940⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1339 u74 74) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1755,(R u60 Z2662 60),Z3981⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57),Z4086⟩,⟨Z1018,Z2267,Z3327,Z1018⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2336,Z3445⟩,⟨(R u71 Z362 71),Z1553,(R u121 Z2516 121),(R Z3901 u22 22)⟩,⟨Z680,Z1831,(R u101 Z2742 101),(R Z4008 u22 22)⟩,⟨Z879,(R u57 Z2080 57),(R u121 Z2981 121),Z4133⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,(R Z2376 u126 126),Z3525⟩,⟨Z447,(R u30 Z1608 30),(R (R Z2567 u58 58) u178 178),Z3922⟩,⟨(R u7 Z725 7),Z1869,Z2824,Z4029⟩,⟨Z908,Z2154,(R u121 Z3143 121),Z908⟩⟩,⟨⟨Z182,(R u57 (R u27 Z1251 27) 57),Z2415,Z3647⟩,⟨(R u27 Z509 27),Z1726,Z2643,(R Z3961 u22 22)⟩,⟨Z768,(R u37 Z1907 37),(R u120 Z2894 120),(R Z4068 u96 96)⟩,⟨(R Z964 u91 91),Z2220,Z3262,(R Z964 u91 91)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2475,Z3752⟩,⟨Z589,Z1760,Z2676,Z3986⟩,⟨Z797,Z2011,(R u121 Z2931 121),Z4090⟩,⟨Z1023,(R Z2275 u124 124),Z3353,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1053,(R u101 Z2304 101),Z3386⟩,⟨(R u71 Z327 71),(R (R (R Z1442 u91 91) u96 96) u124 124),Z2483,Z3820⟩,⟨(R Z596 u74 74),Z1787,(R u120 Z2685 120),Z3991⟩,⟨(R u1 Z814 1),(R u120 Z2051 120),(R u121 Z2936 121),Z4105⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1145 7),Z2344,Z3471⟩,⟨Z386,Z1562,(R u121 Z2532 121),(R Z3908 u93 93)⟩,⟨(R (R Z701 u74 74) u94 94),Z1846,(R (R Z2776 u22 22) u56 56),(R Z4018 u93 93)⟩,⟨(R Z889 u22 22),(R u121 Z2100 121),(R u121 Z3039 121),Z4142⟩⟩,⟨⟨Z141,(R u120 Z1212 120),Z2386,Z3599⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),Z2592,Z3927⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u120 Z2836 120),(R Z4054 u93 93)⟩,⟨(R u27 Z919 27),(R Z2168 u74 74),Z3211,(R u27 Z919 27)⟩⟩,⟨⟨Z188,Z1288,Z2435,Z3666⟩,⟨(R Z540 u91 91),Z1734,(R u60 Z2649 60),Z3968⟩,⟨Z775,(R u101 Z1938 101),(R u120 Z2909 120),(R Z4073 u96 96)⟩,⟨Z976,Z2253,Z3318,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1114,(R u101 Z2313 101),Z3415⟩,⟨Z334,(R u62 (R u30 Z1504 30) 62),Z2487,Z3825⟩,⟨Z626,Z1813,Z2700,(R Z3999 u22 22)⟩,⟨(R u65 Z849 65),(R u120 Z2056 120),(R u121 Z2940 121),Z4109⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1158 71),Z2356,Z3488⟩,⟨(R u1 Z402 1),Z1568,Z2548,Z3913⟩,⟨(R u7 Z710 7),Z1854,(R u120 Z2791 120),Z4022⟩,⟨Z901,Z2122,(R u62 (R u57 Z3112 57) 62),Z901⟩⟩,⟨⟨Z158,(R u120 Z1227 120),Z2394,Z3604⟩,⟨Z461,(R u101 (R u65 Z1692 65) 101),Z2613,Z3942⟩,⟨(R u71 Z749 71),(R u101 Z1895 101),Z2843,(R Z4058 u93 93)⟩,⟨(R u27 Z926 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u27 Z926 27)⟩⟩,⟨⟨Z293,(R (R Z1335 u74 74) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨Z548,Z1752,(R u60 Z2656 60),Z3974⟩,⟨Z779,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),Z4080⟩,⟨(R (R Z995 u28 28) u148 148),Z2260,Z3323,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1126 u94 94),Z2330,Z3427⟩,⟨(R u7 Z342 7),(R u62 (R u30 Z1516 30) 62),(R u57 Z2497 57),Z3897⟩,⟨Z652,Z1819,(R u37 Z2716 37),(R Z4004 u22 22)⟩,⟨Z868,(R u57 Z2070 57),(R u121 Z2944 121),Z4122⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1171 71),Z2368,Z3501⟩,⟨Z441,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R Z2563 u58 58) u178 178),Z3919⟩,⟨(R u7 Z720 7),Z1865,Z2806,Z4026⟩,⟨Z905,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3123 57),Z905⟩⟩,⟨⟨Z163,(R u57 Z1245 57),Z2411,Z3637⟩,⟨Z497,Z1712,(R (R Z2619 u59 59) u179 179),Z3951⟩,⟨Z762,(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120),(R Z4065 u96 96)⟩,⟨Z944,Z2217,Z3259,Z944⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z1340 u74 74) u94 94),Z2463,Z3701⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1756,Z2663,(R Z3983 u93 93)⟩,⟨Z788,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z4087⟩,⟨Z1019,(R Z2270 u124 124),Z3328,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1132 7),Z2340,Z3446⟩,⟨(R u71 Z365 71),(R u27 Z1554 27),(R u121 Z2519 121),(R Z3902 u22 22)⟩,⟨Z682,(R (R Z1839 u44 44) u164 164),Z2748,(R Z4009 u22 22)⟩,⟨Z880,(R u57 Z2083 57),(R u121 Z2982 121),Z4134⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1187,(R Z2380 u126 126),Z3545⟩,⟨Z450,(R u30 Z1609 30),Z2588,Z3923⟩,⟨(R Z728 u143 143),Z1870,(R Z2829 u56 56),(R (R Z4050 u93 93) u96 96)⟩,⟨Z909,Z2164,(R u62 (R u30 Z3167 30) 62),Z909⟩⟩,⟨⟨Z183,(R u57 Z1253 57),Z2418,Z3651⟩,⟨(R u27 Z512 27),Z1727,Z2644,Z3962⟩,⟨Z769,(R u37 Z1913 37),(R u120 Z2896 120),(R Z4069 u96 96)⟩,⟨(R Z967 u91 91),Z2221,Z3263,(R Z967 u91 91)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2477,Z3753⟩,⟨Z591,Z1761,Z2677,Z3987⟩,⟨Z799,Z2022,(R u121 Z2932 121),Z4091⟩,⟨Z1034,Z2276,Z3359,Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1056,(R u101 Z2307 101),Z3388⟩,⟨(R u71 Z328 71),(R (R (R Z1445 u91 91) u96 96) u124 124),Z2484,Z3821⟩,⟨(R Z598 u74 74),Z1788,(R u120 Z2686 120),Z3992⟩,⟨(R u1 Z819 1),(R u120 Z2053 120),(R u121 Z2937 121),Z4106⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1146 7),(R u62 Z2345 62),Z3472⟩,⟨Z387,(R u27 Z1564 27),Z2541,(R Z3909 u96 96)⟩,⟨(R (R Z703 u74 74) u94 94),Z1848,(R u120 Z2780 120),(R Z4019 u96 96)⟩,⟨Z892,(R u121 Z2102 121),(R u62 (R u57 Z3106 57) 62),Z4147⟩⟩,⟨⟨Z155,(R u120 Z1215 120),Z2388,Z3601⟩,⟨Z456,(R u37 (R u1 Z1672 1) 37),Z2593,Z3928⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),(R u120 Z2837 120),(R Z4055 u93 93)⟩,⟨Z921,(R Z2169 u74 74),Z3225,Z921⟩⟩,⟨⟨Z190,(R u30 Z1305 30),Z2437,Z3668⟩,⟨(R Z545 u91 91),Z1735,Z2650,Z3971⟩,⟨Z776,(R u101 Z1939 101),(R u120 Z2910 120),(R Z4074 u96 96)⟩,⟨Z982,Z2254,Z3319,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1121,(R u101 Z2317 101),Z3417⟩,⟨(R u7 Z339 7),(R u62 (R u30 Z1507 30) 62),Z2488,Z3854⟩,⟨Z629,Z1814,(R u37 Z2703 37),(R (R Z4001 u22 22) u93 93)⟩,⟨Z859,Z2059,(R u121 Z2941 121),Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),Z2359,Z3491⟩,⟨(R Z410 u137 137),Z1569,Z2554,Z3914⟩,⟨(R u7 Z713 7),Z1855,(R u120 Z2792 120),Z4023⟩,⟨Z902,Z2126,(R u57 Z3116 57),Z902⟩⟩,⟨⟨Z159,Z1235,Z2401,Z3613⟩,⟨Z465,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179),(R Z3944 u93 93)⟩,⟨(R u71 Z751 71),(R u101 Z1896 101),Z2858,(R Z4059 u93 93)⟩,⟨(R u27 Z932 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u27 Z932 27)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1337 u74 74) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3691⟩,⟨Z557,Z1753,Z2657,Z3975⟩,⟨Z780,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z4083⟩,⟨(R (R Z996 u28 28) u148 148),Z2262,Z3324,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1127 u94 94),(R u62 Z2332 62),Z3430⟩,⟨(R u7 Z343 7),(R u62 (R u30 Z1519 30) 62),(R u57 Z2499 57),Z3899⟩,⟨(R u30 Z664 30),Z1822,(R u101 Z2729 101),(R Z4005 u22 22)⟩,⟨Z873,(R u57 Z2074 57),(R u121 Z2945 121),Z4130⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),Z2370,Z3519⟩,⟨Z443,(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R Z2565 u58 58) u178 178),Z3920⟩,⟨(R u7 Z722 7),Z1866,Z2817,Z4027⟩,⟨Z906,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3124 57),Z906⟩⟩,⟨⟨Z164,(R u57 (R u27 Z1248 27) 57),Z2412,Z3644⟩,⟨(R u27 Z499 27),Z1723,Z2641,Z3954⟩,⟨Z764,Z1905,(R u120 Z2889 120),(R Z4066 u96 96)⟩,⟨Z947,Z2218,Z3260,Z947⟩⟩,⟨⟨(R u7 Z314 7),(R u27 Z1355 27),Z2468,Z3703⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1758,(R u60 Z2667 60),(R Z3984 u96 96)⟩,⟨Z791,(R u101 (R u71 Z1999 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4088⟩,⟨Z1020,(R Z2272 u124 124),Z3351,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1135 7),(R u62 Z2341 62),Z3449⟩,⟨(R u71 Z367 71),(R u27 Z1558 27),(R u121 Z2523 121),Z3903⟩,⟨Z687,(R (R Z1842 u44 44) u164 164),Z2753,(R Z4010 u22 22)⟩,⟨Z884,Z2086,(R (R Z2998 u124 124) u126 126),Z4135⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1199,Z2382,Z3546⟩,⟨Z451,Z1614,Z2589,Z3924⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),(R Z2830 u56 56),(R Z4051 u93 93)⟩,⟨Z910,(R Z2165 u74 74),(R u62 (R u30 Z3168 30) 62),Z910⟩⟩,⟨⟨Z185,(R u57 Z1254 57),Z2420,Z3661⟩,⟨Z515,Z1728,Z2645,(R Z3964 u93 93)⟩,⟨Z770,(R u101 Z1933 101),(R u120 Z2906 120),(R Z4070 u96 96)⟩,⟨(R Z968 u91 91),Z2222,(R u120 Z3298 120),(R Z968 u91 91)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2479,Z3754⟩,⟨Z592,Z1763,(R u120 Z2679 120),Z3988⟩,⟨Z802,Z2026,(R u121 Z2933 121),Z4092⟩,⟨(R (R Z1046 u5 5) u22 22),(R u37 Z2278 37),Z3382,(R (R Z1046 u5 5) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1075 u69 69) u93 93),(R u101 Z2310 101),Z3390⟩,⟨(R u71 Z330 71),(R Z1473 u157 157),Z2485,Z3823⟩,⟨Z599,Z1791,(R u120 Z2692 120),Z3993⟩,⟨(R Z833 u145 145),(R u120 Z2054 120),(R u121 Z2938 121),Z4107⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1148 7),(R u62 Z2346 62),Z3473⟩,⟨(R u1 Z389 1),(R u27 Z1565 27),Z2545,(R Z3910 u96 96)⟩,⟨(R (R Z704 u74 74) u94 94),Z1852,(R u120 Z2783 120),Z4020⟩,⟨Z895,(R u121 Z2106 121),(R u62 (R u57 Z3110 57) 62),Z4148⟩⟩,⟨⟨Z156,(R u120 Z1221 120),Z2389,Z3602⟩,⟨Z458,(R u37 (R u1 Z1677 1) 37),Z2594,Z3929⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R u120 Z2839 120),(R Z4056 u93 93)⟩,⟨(R u27 Z922 27),Z2170,Z3231,(R u27 Z922 27)⟩⟩,⟨⟨Z287,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3670⟩,⟨Z546,Z1749,Z2651,Z3972⟩,⟨Z777,Z1957,(R u120 Z2911 120),(R Z4078 u96 96)⟩,⟨(R (R Z992 u28 28) u148 148),Z2256,Z3321,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1123 u94 94),Z2325,Z3424⟩,⟨(R u7 Z340 7),(R u62 (R u30 Z1510 30) 62),(R u57 Z2490 57),Z3866⟩,⟨Z632,Z1817,(R u37 Z2712 37),(R (R Z4002 u22 22) u96 96)⟩,⟨Z864,Z2064,(R u121 Z2942 121),Z4116⟩⟩,⟨⟨(R Z87 u74 74),(R u71 Z1167 71),Z2362,Z3495⟩,⟨(R u65 Z424 65),(R u27 Z1571 27),Z2560,Z3915⟩,⟨(R u7 Z714 7),Z1857,(R u120 Z2795 120),Z4024⟩,⟨Z903,Z2135,(R u57 Z3117 57),Z903⟩⟩,⟨⟨Z160,(R u57 (R u27 Z1239 27) 57),Z2404,Z3632⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u59 59) u179 179),(R Z3945 u96 96)⟩,⟨Z758,(R u101 Z1899 101),(R u120 Z2886 120),(R Z4060 u93 93)⟩,⟨(R u27 Z935 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u27 Z935 27)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1338 u74 74),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3694⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1754,(R u60 Z2661 60),(R Z3980 u22 22)⟩,⟨Z782,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z4085⟩,⟨Z1002,Z2264,Z3325,Z1002⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1128 u94 94),(R u62 Z2335 62),Z3443⟩,⟨(R u7 Z344 7),(R u30 (R Z1521 u22 22) 30),(R u57 Z2503 57),Z3900⟩,⟨(R u30 Z671 30),Z1825,(R u101 Z2736 101),(R Z4006 u22 22)⟩,⟨Z878,(R u57 Z2076 57),(R u121 Z2980 121),Z4132⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1177,Z2373,Z3524⟩,⟨Z444,(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z2566 u58 58) u178 178),Z3921⟩,⟨(R u7 Z723 7),Z1868,Z2821,Z4028⟩,⟨Z907,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3142 121),Z907⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1250 27) 57),Z2414,Z3645⟩,⟨(R u27 Z503 27),Z1724,Z2642,Z3960⟩,⟨Z765,(R u37 Z1906 37),(R u120 Z2890 120),(R Z4067 u96 96)⟩,⟨Z950,Z2219,Z3261,Z950⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1358 27),Z2473,Z3706⟩,⟨Z582,Z1759,(R u120 Z2674 120),Z3985⟩,⟨Z795,(R u101 (R u71 Z2000 71) 101),(R u121 Z2930 121),Z4089⟩,⟨Z1022,(R Z2273 u124 124),Z3352,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1137 7),Z2342,Z3469⟩,⟨(R u71 Z368 71),(R u27 Z1559 27),(R u121 Z2525 121),Z3904⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1843 u44 44) u164 164),(R u62 Z2758 62),(R Z4011 u22 22)⟩,⟨(R Z885 u22 22),(R u121 Z2093 121),(R u121 Z3036 121),Z4140⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1205 u22 22) u56 56),Z2383,Z3550⟩,⟨Z453,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3925⟩,⟨(R u71 Z739 71),(R u37 Z1879 37),(R u120 Z2833 120),(R Z4052 u93 93)⟩,⟨Z917,(R Z2166 u74 74),(R u62 (R u30 Z3178 30) 62),Z917⟩⟩,⟨⟨Z186,(R u121 Z1270 121),Z2430,Z3663⟩,⟨Z523,Z1729,Z2646,(R Z3965 u96 96)⟩,⟨Z771,(R u101 Z1936 101),(R u120 Z2907 120),(R Z4071 u96 96)⟩,⟨(R Z969 u91 91),Z2250,(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z969 u91 91)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2480,Z3756⟩,⟨(R Z594 u74 74),Z1765,(R u120 Z2680 120),Z3989⟩,⟨(R Z805 u96 96),Z2029,(R u121 Z2934 121),Z4093⟩,⟨(R (R Z1047 u5 5) u22 22),(R u37 Z2291 37),Z3384,(R (R Z1047 u5 5) u22 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
