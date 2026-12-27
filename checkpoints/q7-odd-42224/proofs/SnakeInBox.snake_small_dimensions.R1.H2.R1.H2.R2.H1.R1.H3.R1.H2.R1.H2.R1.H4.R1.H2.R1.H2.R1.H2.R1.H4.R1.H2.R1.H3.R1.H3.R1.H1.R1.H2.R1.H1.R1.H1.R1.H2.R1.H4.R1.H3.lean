import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2423886 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318121824421) (lf 1008925627905540248) (lf 1491079)) (node (lf 918828892453707908) (lf 4026941460) (lf 6913024035) (lf 11275305000)) (node (lf 118208171548823) (lf 117111747289221) (lf 8389501029) (lf 1695870)) (node (lf 10805829789) (lf 101553310987325458780586000) (lf 3211535) (lf 10805829789))) (node (node (lf 2483101701) (lf 33538393350187) (lf 68725718556749) (lf 15301927012)) (node (lf 3288473609) (lf 1400987) (lf 1892455) (lf 1597622)) (node (lf 7969822190145161576596) (lf 44535120437257) (lf 8523735147) (lf 15301836900)) (node (lf 11476967587) (lf 414379549934518292) (lf 3326269) (lf 11476967587))) (node (node (lf 188423) (lf 3288719399) (lf 53332690034719) (lf 117657945423896)) (node (lf 84672462880915) (lf 17248542897) (lf 7047274569) (lf 14228676692)) (node (lf 121506840682651) (lf 1679555) (lf 974899) (lf 121506840682651)) (node (lf 6778298373) (lf 122060220711062) (lf 3293515) (lf 6778298373))) (node (node (lf 84122371432581) (lf 3288702993) (lf 436899747296051232) (lf 125354795368476)) (node (lf 86321931657363) (lf 1613893) (lf 128108608659625) (lf 123158724870216)) (node (lf 6375858207) (lf 8707854109071898083468) (lf 69826438225983) (lf 6375858207)) (node (lf 127004935774371) (lf 6510288969) (lf 3228003) (lf 127004935774371)))) (node (node (node (lf 9518817198302440767492) (lf 97318121808009) (lf 1810525) (lf 1597575)) (node (lf 385031) (lf 855785096552431766) (lf 59930162274341) (lf 13087637548)) (node (lf 118209782210711) (lf 8412670172895966150788) (lf 8389500973) (lf 126458065109076)) (node (lf 10805813401) (lf 1008921229322190992) (lf 3211543) (lf 10805813401))) (node (node (lf 10000343173) (lf 59927477723173) (lf 105181121531399715726917660) (lf 1106044)) (node (lf 11879456909) (lf 8389107741) (lf 4353900032388126785574) (lf 14362787926)) (node (lf 1269787) (lf 3837319128084159954952) (lf 69826438324327) (lf 1032316)) (node (lf 2751766563) (lf 118761551593620) (lf 3178821) (lf 2751766563))) (node (node (lf 1237127) (lf 4228243495) (lf 69825364451415) (lf 10201579544)) (node (lf 1946329107) (lf 140750240546992) (lf 57731273269289) (lf 15033983072)) (node (lf 121506840682645) (lf 6241787981) (lf 64877763379250) (lf 121506840682645)) (node (lf 95119098552453) (lf 48934106603545) (lf 3342673) (lf 95119098552453))) (node (node (lf 110512261111941) (lf 11879702701) (lf 141302345441489) (lf 94569274638376)) (node (lf 117108525703317) (lf 55530236715013) (lf 128108541542568) (lf 14227767375)) (node (lf 14966579355) (lf 778319) (lf 2105568) (lf 14966579355)) (node (lf 127005338427555) (lf 123709622509781) (lf 3252619) (lf 127005338427555)))) (node (node (node (lf 1597573) (lf 8560118009301034123400) (lf 51133398294557) (lf 1695879)) (node (lf 1695889) (lf 104465886920854) (lf 486445941139210276) (lf 116559775957036)) (node (lf 396334361072549908) (lf 98531217785703672605851654) (lf 68726792233005) (lf 125358687682646)) (node (lf 123705863905425) (lf 6107619411) (lf 3326241) (lf 123705863905425))) (node (node (lf 11074117765) (lf 130303739125901) (lf 123709890863261) (lf 92369177608216)) (node (lf 1204243) (lf 174826577051678) (lf 1071984270166769830) (lf 1491068)) (node (lf 10537361555) (lf 7969930299079227113608) (lf 7449976913) (lf 10537361555)) (node (lf 3020234789) (lf 4353854988144777773126) (lf 3342661) (lf 3020234789))) (node (node (lf 22541129293829) (lf 11745452199) (lf 123710025162911) (lf 10469531676)) (node (lf 1946361877) (lf 140749837828256) (lf 7047258185) (lf 15436636262)) (node (lf 990879889489084564) (lf 7315628109) (lf 8523800679) (lf 990879889489084564)) (node (lf 774711505958748292) (lf 48934106505241) (lf 3195229) (lf 774711505958748292))) (node (node (lf 110512261243017) (lf 11879686289) (lf 9445746397716005191840) (lf 109962437656616)) (node (lf 954846693886673028) (lf 97926681079912863791333380) (lf 7315742819) (lf 15033172047)) (node (lf 1318945) (lf 1827023) (lf 3227907) (lf 1318945)) (node (lf 8486285992611741450374) (lf 123709622509721) (lf 10201653272) (lf 8486285992611741450374)))) (node (node (node (lf 1597587) (lf 11745468587) (lf 53332555767837) (lf 14362402902)) (node (lf 1695919) (lf 12416524441) (lf 129757943210148) (lf 126455380754476)) (node (lf 88520954929289) (lf 8486430125394151096454) (lf 15906668716) (lf 126458870415456)) (node (lf 2617548835) (lf 51132995510293) (lf 3195179) (lf 2617548835))) (node (node (lf 13221798021) (lf 1062946280693907596) (lf 123160135041180) (lf 13087473688)) (node (lf 3025491222364862709779) (lf 12819292335) (lf 7047274597) (lf 1695811)) (node (lf 33537319477269) (lf 630851) (lf 60480119504944) (lf 33537319477269)) (node (lf 6778331173) (lf 122060287959238) (lf 3162443) (lf 6778331173))) (node (node (lf 40133852274697) (lf 3288719405) (lf 53332690051105) (lf 13892812828)) (node (lf 5704458261) (lf 680003) (lf 860201) (lf 1597566)) (node (lf 2214846487) (lf 15906480325) (lf 8389492828) (lf 2214846487)) (node (lf 56628003282983) (lf 53332287332377) (lf 3244383) (lf 56628003282983))) (node (node (lf 95118293049477) (lf 417811) (lf 6913040483) (lf 117659019165736)) (node (lf 47830836387863) (lf 125908377215173) (lf 8389501035) (lf 15435874383)) (node (lf 53328528777241) (lf 6510223433) (lf 3326211) (lf 53328528777241)) (node (lf 468400752277372964) (lf 119311307448473) (lf 11275395112) (lf 468400752277372964))))) (node (node (node (node (lf 155653) (lf 92919941079177) (lf 1008925627771322520) (lf 548871)) (node (lf 139271) (lf 3355738132) (lf 106993846205060452603936802) (lf 11275321384)) (node (lf 118209782161559) (lf 125907840311429) (lf 7315693645) (lf 117661971955796)) (node (lf 10805829785) (lf 123709085556937) (lf 3244303) (lf 10805829785))) (node (node (lf 4630585349) (lf 33538393350181) (lf 68725718556701) (lf 15435874311)) (node (lf 5435957257) (lf 12752076954) (lf 61029808365639) (lf 13423263816)) (node (lf 7969822186296669536392) (lf 3837319128084159971396) (lf 8523735143) (lf 15301853284)) (node (lf 11476983971) (lf 121510599237781) (lf 3277119) (lf 11476983971))) (node (node (lf 319495) (lf 4228259887) (lf 69825498701911) (lf 123155503644696)) (node (lf 1220629) (lf 12416589985) (lf 7047274537) (lf 14362001475)) (node (lf 121506572230805) (lf 13826097346) (lf 811091) (lf 121506572230805)) (node (lf 95119098552483) (lf 1777753) (lf 3342667) (lf 95119098552483))) (node (node (lf 92918464454789) (lf 3288670225) (lf 141302345490653) (lf 126454307012636)) (node (lf 117108257235091) (lf 55530505183301) (lf 128108608430249) (lf 125357748158536)) (node (lf 12819112095) (lf 1695823) (lf 69826908110942) (lf 12819112095)) (node (lf 100617059377319) (lf 53332287234073) (lf 3309923) (lf 100617059377319)))) (node (node (node (lf 1106053) (lf 128104984289445) (lf 53332555817045) (lf 13422362631)) (node (lf 9961593105864873607174) (lf 104465954168998) (lf 486445941139456068) (lf 109962706092076)) (node (lf 7895918115861830975622) (lf 1630279) (lf 7315497005) (lf 14228095060)) (node (lf 10805813393) (lf 5839167571) (lf 3227927) (lf 10805813393))) (node (node (lf 11074084997) (lf 97318390292645) (lf 105181121517887267174711324) (lf 1032199)) (node (lf 10805715081) (lf 68723570745373) (lf 4353927054535982366758) (lf 15033876576)) (node (lf 1270031589472165906) (lf 128107132035269) (lf 69826438291503) (lf 1270031589472165906)) (node (lf 55528088969251) (lf 120960574849172) (lf 3195205) (lf 55528088969251))) (node (node (lf 1368199) (lf 7449468967) (lf 69825364418591) (lf 92369446043676)) (node (lf 46731190509587) (lf 140750240546976) (lf 860261) (lf 15301640259)) (node (lf 121506840682637) (lf 7315529805) (lf 1040503) (lf 121506840682637)) (node (lf 125905692598437) (lf 53332287348809) (lf 3227987) (lf 125905692598437))) (node (node (lf 92919001391241) (lf 11879702697) (lf 141302345441441) (lf 12215189544)) (node (lf 117108257235077) (lf 55531042086981) (lf 128108541313192) (lf 14228774996)) (node (lf 12819095703) (lf 909391) (lf 3162371) (lf 12819095703)) (node (lf 127005875298467) (lf 119311441764553) (lf 3187075) (lf 127005875298467)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 68725718605853) (lf 14227767303)) (node (lf 1302663) (lf 12416639145) (lf 128108474179749) (lf 117659287601196)) (node (lf 396330512580509704) (lf 98531217821735768159698950) (lf 110016824868412175078228012) (lf 14362312790)) (node (lf 15100813465) (lf 102157552558725185994768402) (lf 3211559) (lf 15100813465))) (node (node (lf 13221601413) (lf 130304007577765) (lf 121510330736797) (lf 94568200896536)) (node (lf 1812111379) (lf 1564855) (lf 127558852591782) (lf 1491070)) (node (lf 86871888846994) (lf 8560226109437932765320) (lf 7449976881) (lf 86871888846994)) (node (lf 24741763391493) (lf 4353854988144777773078) (lf 3211591) (lf 24741763391493))) (node (node (lf 22541666164741) (lf 16040452263) (lf 123160269275294) (lf 13087506460)) (node (lf 46731190542357) (lf 1597507) (lf 7047258153) (lf 1015875)) (node (lf 990879889489084556) (lf 14832771277) (lf 8523800663) (lf 990879889489084556)) (node (lf 1026913085091496068) (lf 5973401625) (lf 3244381) (lf 1026913085091496068))) (node (node (lf 6198790635083801870468) (lf 11879653521) (lf 9445746397716005126304) (lf 11274936360)) (node (lf 954848892909928580) (lf 97926681115943859833552900) (lf 495455339820105770) (lf 15034081376)) (node (lf 18144022470681) (lf 1958095) (lf 3252619) (lf 18144022470681)) (node (lf 8486322024707295297670) (lf 119311441666201) (lf 10469212167) (lf 8486322024707295297670)))) (node (node (node (lf 1597603) (lf 11611234467) (lf 68725987057741) (lf 15033171975)) (node (lf 927837191354318982) (lf 101717040758936) (lf 127558718357668) (lf 11543740460)) (node (lf 119307817394327) (lf 8486466157489704943750) (lf 15906472108) (lf 15033401440)) (node (lf 2886000675) (lf 414379549934633028) (lf 3178801) (lf 2886000675))) (node (node (lf 7231862348606289805445) (lf 1062944631225090188) (lf 121510263619740) (lf 109961363914776)) (node (lf 10134659219) (lf 12819292319) (lf 7047274597) (lf 1597519)) (node (lf 51131384602653) (lf 745539) (lf 59380607877168) (lf 51131384602653)) (node (lf 55528088969221) (lf 999917878962077846) (lf 3195211) (lf 55528088969221))) (node (node (lf 40134926016521) (lf 3288719401) (lf 436900847076180048) (lf 116558702215196)) (node (lf 1946329093) (lf 811075) (lf 7047028777) (lf 13893173320)) (node (lf 4228128799) (lf 13758931085) (lf 8389492796) (lf 4228128799)) (node (lf 10846892702916925472774) (lf 5973385289) (lf 3277151) (lf 10846892702916925472774))) (node (node (lf 112711552966797) (lf 4094058533) (lf 7181475939) (lf 123156577386536)) (node (lf 10256777031044682629126) (lf 117111478853765) (lf 7315742765) (lf 15436734566)) (node (lf 53328528777233) (lf 53331750363153) (lf 3350935) (lf 53328528777233)) (node (lf 468396903785332744) (lf 123709622395033) (lf 11543085063) (lf 468396903785332744))))) (node (node (node (node (lf 548869) (lf 128104447402149) (lf 6376104027) (lf 1597447)) (node (lf 385041) (lf 4026826772) (lf 1876069) (lf 12215222316)) (node (lf 100615985488019) (lf 125908377182341) (lf 7315693613) (lf 123159530176596)) (node (lf 15100813471) (lf 123709085524113) (lf 3260687) (lf 15100813471))) (node (node (lf 4630683653) (lf 59926672416805) (lf 68725718491165) (lf 15436144742)) (node (lf 5436088337) (lf 4094009373) (lf 4353927054535982596166) (lf 1695926)) (node (lf 7969822190145161576584) (lf 3837319124235667931144) (lf 7449927727) (lf 15436054630)) (node (lf 93469629776035) (lf 120960776315076) (lf 3309887) (lf 93469629776035))) (node (node (lf 581639) (lf 7449485359) (lf 53332690001951) (lf 126454038577176)) (node (lf 1677893651) (lf 17248493745) (lf 7047274569) (lf 14362894422)) (node (lf 121506572230797) (lf 1679437) (lf 811059) (lf 121506572230797)) (node (lf 125905424130211) (lf 53332287348821) (lf 3178833) (lf 125905424130211))) (node (node (lf 92919001325701) (lf 11215841098488869093392) (lf 141302345474265) (lf 10469998620)) (node (lf 117108525670547) (lf 55531042054213) (lf 128108474212521) (lf 13422788680)) (node (lf 10671579287) (lf 663631) (lf 69826908110910) (lf 10671579287)) (node (lf 127005875314855) (lf 6510288921) (lf 3178861) (lf 127005875314855)))) (node (node (node (lf 1204357) (lf 6789194545579406164104) (lf 68725987057755) (lf 13422878792)) (node (lf 1302673) (lf 104465954168982) (lf 486445941139456036) (lf 11543371820)) (node (lf 1253401) (lf 56630687899719) (lf 68726792429645) (lf 14228111444)) (node (lf 15100813469) (lf 6107603027) (lf 3195163) (lf 15100813469))) (node (node (lf 13221568645) (lf 97318390292621) (lf 123709890928845) (lf 1106046)) (node (lf 14026940553) (lf 1423205656064000028) (lf 130857454854342) (lf 15302312036)) (node (lf 87421711769747) (lf 128107668906181) (lf 16040902862) (lf 87421711769747)) (node (lf 3020202019) (lf 990910679573102740) (lf 3227973) (lf 3020202019))) (node (node (lf 1630343) (lf 7449600047) (lf 105784551419033653416149022) (lf 94568469331996)) (node (lf 5704425491) (lf 140750240481440) (lf 7047258185) (lf 15302418532)) (node (lf 121506572181645) (lf 6241755205) (lf 974951) (lf 121506572181645)) (node (lf 125905424130181) (lf 6510288983) (lf 3342675) (lf 125905424130181))) (node (node (lf 110511187435657) (lf 11879686313) (lf 9445746397716005191888) (lf 11274838056)) (node (lf 117108525670533) (lf 55531042021381) (lf 128108407095464) (lf 14362001487)) (node (lf 14966579351) (lf 1712335) (lf 3187075) (lf 14966579351)) (node (lf 127005875364007) (lf 119311441764505) (lf 3219847) (lf 127005875364007)))) (node (node (node (lf 1335431) (lf 1342097980676988962) (lf 53332555767885) (lf 14228185172)) (node (lf 1433759) (lf 12416639129) (lf 130307497435301) (lf 123156845821996)) (node (lf 396334361072549896) (lf 127008023060679) (lf 130307497500845) (lf 14362329174)) (node (lf 15100813457) (lf 1744981) (lf 3227943) (lf 15100813457))) (node (node (lf 11074183301) (lf 792728653582860428) (lf 123160135106764) (lf 12215058456)) (node (lf 5570207763) (lf 1564847) (lf 130857387475110) (lf 13422362691)) (node (lf 1286173) (lf 8560262138234951729288) (lf 60480388137040) (lf 1286173)) (node (lf 55528357437477) (lf 4353827965996922093590) (lf 3227975) (lf 55528357437477))) (node (node (lf 40133852209157) (lf 8781505959783715651750) (lf 1843297) (lf 109961632350236)) (node (lf 1677893637) (lf 565315) (lf 57731139051561) (lf 1597564)) (node (lf 990878240020267148) (lf 15906513101) (lf 7986798679) (lf 990878240020267148)) (node (lf 1368103) (lf 53332287332425) (lf 3277149) (lf 1368103))) (node (node (lf 7379454313395251101828) (lf 797232803100295312) (lf 9445746397715736690848) (lf 13892911144)) (node (lf 1237015) (lf 117111747322053) (lf 1941613) (lf 15301640271)) (node (lf 53328528793625) (lf 5436448841) (lf 3285391) (lf 53328528793625)) (node (lf 1384489) (lf 123709622493385) (lf 10470088732) (lf 1384489)))) (node (node (node (lf 873787397950718084) (lf 95669055742114) (lf 53332555702301) (lf 15033491552)) (node (lf 1187857) (lf 12819194011) (lf 129757741613220) (lf 11543756844)) (node (lf 101715094446217) (lf 1646665) (lf 1957999) (lf 15033417824)) (node (lf 3615787041520735256611) (lf 414379549934632980) (lf 3244349) (lf 3615787041520735256611))) (node (node (lf 1105927) (lf 1062946280693858444) (lf 1826911) (lf 13892780056)) (node (lf 10403094675) (lf 12819292335) (lf 57731273498697) (lf 1695939)) (node (lf 88521223397525) (lf 12175328519692063703106) (lf 974947) (lf 88521223397525)) (node (lf 3020201989) (lf 122060287959190) (lf 3244363) (lf 3020201989))) (node (node (lf 40134926082057) (lf 26941055115281) (lf 436900847076180000) (lf 117658213859356)) (node (lf 5704491029) (lf 1614019) (lf 7047028777) (lf 116561655005256)) (node (lf 6375612447) (lf 15906611405) (lf 8389361724) (lf 6375612447)) (node (lf 10847144907794593103878) (lf 48933972287513) (lf 3318163) (lf 10847144907794593103878))) (node (node (lf 918820095555379332) (lf 4093943829) (lf 6778806307) (lf 125355600674856)) (node (lf 100615582834835) (lf 125907571875973) (lf 68726792478821) (lf 1695868)) (node (lf 53328528744465) (lf 5436416017) (lf 3326217) (lf 53328528744465)) (node (lf 468400752277372936) (lf 1008925627905638600) (lf 11543830572) (lf 468400752277372936))))) (node (node (node (node (lf 548883) (lf 97318121824393) (lf 423388948615282714) (lf 1105987)) (node (lf 253959) (lf 105015642742935) (lf 55531981545509) (lf 11543273516)) (node (lf 118209782145171) (lf 8412634141899923931268) (lf 8389501005) (lf 125358553464916)) (node (lf 88521223381137) (lf 941365585509941392) (lf 3326223) (lf 88521223381137))) (node (node (lf 4630814725) (lf 59927477755949) (lf 105180088500219139439820828) (lf 1015815)) (node (lf 5436219409) (lf 8389107757) (lf 4353927054535982596134) (lf 14228570196)) (node (lf 7969822190145161560200) (lf 3837319128084159971336) (lf 8523735087) (lf 15436071014)) (node (lf 1351717) (lf 120960776315028) (lf 3350935) (lf 1351717))) (node (node (lf 1122439) (lf 4228243499) (lf 69825498701855) (lf 10201563160)) (node (lf 46730922074131) (lf 104465954111648) (lf 7047274537) (lf 15033172035)) (node (lf 88521223348365) (lf 5436448837) (lf 679987) (lf 88521223348365)) (node (lf 125905692565667) (lf 5973401685) (lf 3244369) (lf 125905692565667))) (node (node (lf 110511187370117) (lf 97318524526761) (lf 141302345474257) (lf 10470015004)) (node (lf 86321931657349) (lf 46734143692805) (lf 128108541542600) (lf 13422805064)) (node (lf 12819095707) (lf 647239) (lf 69826907979838) (lf 12819095707)) (node (lf 100617059360931) (lf 5973286937) (lf 3285391) (lf 100617059360931)))) (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 68725718605909) (lf 1695751)) (node (lf 1433745) (lf 101167352037526) (lf 468429893160960036) (lf 13892943916)) (node (lf 3246771085906328846344) (lf 98530627489893313900199942) (lf 68726792429613) (lf 123159664394326)) (node (lf 10805780625) (lf 5704933395) (lf 3178785) (lf 10805780625))) (node (node (lf 10000375941) (lf 95119232770189) (lf 123709890928797) (lf 85772107743256)) (node (lf 7674638256168252833928) (lf 1564735) (lf 130857454854310) (lf 15436529766)) (node (lf 10671595675) (lf 8560262142083443769540) (lf 16040706222) (lf 10671595675)) (node (lf 6778298403) (lf 1761367) (lf 3293509) (lf 6778298403))) (node (node (lf 1122313) (lf 11879702695) (lf 105785658228184424664121374) (lf 12215091228)) (node (lf 15944596496389) (lf 1153025970560958624) (lf 7047258153) (lf 15435874371)) (node (lf 720662262378037388) (lf 7315497029) (lf 974935) (lf 720662262378037388)) (node (lf 125905692565637) (lf 5973401673) (lf 3178845) (lf 125905692565637))) (node (node (lf 110512261177481) (lf 97318390276241) (lf 8302034753247350751392) (lf 13087604776)) (node (lf 702645114753925252) (lf 97926090784102505085681668) (lf 7449976939) (lf 14362992726)) (node (lf 8191210140627843104918) (lf 1695943) (lf 3195139) (lf 8191210140627843104918)) (node (lf 6715398561535624495238) (lf 123709622509769) (lf 10200743943) (lf 6715398561535624495238)))) (node (node (node (lf 1335443) (lf 96218878664867) (lf 68725987057749) (lf 14362001415)) (node (lf 1695903) (lf 101717107875993) (lf 129757943210180) (lf 125355869110316)) (node (lf 396334361072533512) (lf 7896134315035445444742) (lf 15906668748) (lf 125359358771296)) (node (lf 1335331) (lf 51132995625029) (lf 3309863) (lf 1335331))) (node (node (lf 13221666949) (lf 1062946280693907620) (lf 123160135106716) (lf 10201096216)) (node (lf 5570224147) (lf 1564831) (lf 1908841) (lf 13423370312)) (node (lf 18143888236565) (lf 8560262142083443769480) (lf 60480388137008) (lf 18143888236565)) (node (lf 2751766533) (lf 4353854988144777674774) (lf 3342663) (lf 2751766533))) (node (node (lf 22541666230281) (lf 1450033) (lf 53332690051153) (lf 10469629980)) (node (lf 46730922074117) (lf 581699) (lf 860233) (lf 1032259)) (node (lf 990879889489035404) (lf 14832738501) (lf 68726792364093) (lf 990879889489035404)) (node (lf 56627600613411) (lf 6510288981) (lf 3211615) (lf 56627600613411))) (node (node (lf 95118293082253) (lf 417827) (lf 9445746396616225063072) (lf 116559507521576)) (node (lf 47830433718291) (lf 125907840344261) (lf 7315742821) (lf 15302516836)) (node (lf 18143888220177) (lf 6510223437) (lf 3293443) (lf 18143888220177)) (node (lf 26940786663433) (lf 123709622493337) (lf 11274616839) (lf 26940786663433)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 68725987057693) (lf 15301640199)) (node (lf 2214731785) (lf 1564827) (lf 1062977070777794724) (lf 1491011)) (node (lf 6789122479188201341064) (lf 40136939708425) (lf 7449960551) (lf 126459138850916)) (node (lf 11208532131) (lf 396363501956268052) (lf 3309885) (lf 11208532131))) (node (node (lf 73735) (lf 1433647) (lf 69825498701915) (lf 116558433779736)) (node (lf 10403111059) (lf 17248542905) (lf 860263) (lf 14227767363)) (node (lf 88521223397517) (lf 1695949) (lf 974931) (lf 88521223397517)) (node (lf 6778363941) (lf 118761685827734) (lf 3260747) (lf 6778363941))) (node (node (lf 79791760533807327459983364) (lf 3288703017) (lf 436900846807679008) (lf 123155772080156)) (node (lf 5704425477) (lf 1630403) (lf 128108608659657) (lf 117661166649416)) (node (lf 4228112407) (lf 14832738445) (lf 68726725247036) (lf 4228112407)) (node (lf 100616656707747) (lf 5973385241) (lf 3342687) (lf 100616656707747))) (node (node (lf 918828891648401540) (lf 4026941476) (lf 7181492323) (lf 126455112319016)) (node (lf 100615985504407) (lf 125908377247941) (lf 68726792478765) (lf 1032271)) (node (lf 10625756950164884652048) (lf 6510223377) (lf 3162383) (lf 10625756950164884652048)) (node (lf 468400752277356552) (lf 977398781112287384) (lf 1490951) (lf 468400752277356552))))))
set_option maxRecDepth 524288 in
private def p2423886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52603781491087012c02482b3052105260a4806e90770364140482b89f2163a3bac0d90fcd05261ca82b3086a0d7420487ab034e05241638293052a20bc3ba80c30fcd1dd60a4843506be0d7411c87ab03420d4c403882b10a61dd40e94825843600723bac23d00562092037c84900dd163e3f3839d036e06a41c7838d0e6515fe22584490e8d01be406806f0d0905260c58149105505362bf808a80df01bc3ba8395104e10dc204814d04da163c2018847053620ec024804d0c3a18342f880d906f21f4422d8619087a0eea41dc27104d2026c0c0883a8bd703d43d3458f8eea18041ca881904e209a421b8827100e163c422414d80de1dd41ca85eb08060534024804d0c3a17c406c87e907160efc30c414d872a10dc0a688070b1e20ac0c58077058e053c14d843502621ffc1ae87ab039200722f5c06f0eea18042f5477587b60f5c37045eb872a10dc0a68819100e163c3ba8077086a053c1a98131104a01841ae801d043608e22c7c395104e210c3ae44d189a219c22bfc57f0bd6163a429c14f047a04c43c8406f909201ba428c0d90af71f9c1ce81b703520e3c1c680090ab215e427c85070af5213e3f3839d0742156401381a9071e0e342838732909b09c4134818d01361d7409782a3045a1d040a78019002203c2425c6090e811e0e3c186cc90932124204883d0c9d1ed615487b490931a843528740907b0aa42ae4837867e10ea037c80d107a1a141ca8827086e211c0378849030220dc134860101352126423883704da0a6c41dc569059520de423806f0c0220da037c395086e062c138807700de20ea423c82f072a209c42186010eb9210e1ca8437031609c403b814d029e10d41ae8730907b203441e8684907f137c24b483d872a206441f883d108609a43008395104e201c21b884581361fb609782a3043608b43f6814e908718041ca8819107e20f43ba47958f2a022a420c5e70b0920fe41e8601072a209c3ae483d872a10dc40c827100da01dc41dc0af06a610d2037c18b00de20e614d82c6906f0e5421b882f029a20ae21b8827105605040c0809b04320a8a0a6c409018605343f381a7106b08f4419c4f50ab120c62a586b2905f0f5c1ef8642905b06e434b4775900e10dc41580e10286039c3ba801c905720ac1ae84349057209c21b843506be053c414c7730471209e19f8434904b02bc1af80770875208e06c862e90430aa43fb481f85320b4240ec4f5093d206e0e5849a8ecf0a3414580ff0ecd20660c48193086d205e01a80f28e4f152c393481585760ae404d4813837e06c433e48118cde1d04325475784e61d5a407c103024920362048802901701ac057480987160ed2403c341086920161bc853a90070a9c2ae480181ea10f41de47ff8386086c11a47fd843606923fdc13102a11fe60378210830f01dc0c381568ad717ac2b580088b5b17a42d6475b85261d6a3fbc0dd0fcb1f9414045c38b860cf23fac1b9099e07fa3f9c37b064d1fc606c81168fdf03d408847ed81ce038400e47eb80e20cd23f4c41707391f9e14187e58a8e0e723f1c1d503f91f8615b87df825e0a8a2cdc27104d2026a132c2650b36022a3eec3e30f991efe1f187be8b03160404547db88f212923ecc07b04751f5e08181228fab079414547c789761f1a3e9c41907391f461c5839c8f9f034c3df47cd86f211823e5c5bd0679133617284cd09211f2602781fe8f87037420c87c28f8f11e4282848c8f8b123c2a1839e8f870f5417283a08f83040c14647bf82f21eea3dec2e107410f761ee87bb80ba045a393c54d0e4d1ee627084988f6f03641cf47b581ba0a023d9c0d905051ec608c820c8f5f077c14545d585fe12720d9c1b303fd16fe2ea8575867a15d42df47ad83aa12a23d5c07b04791ea617a83eb07491e9e02e83e702251e9626d8379064d1e8e081828e8f430c5426f84b28ee3154c3b8479f85460594099479d81b20a123cdc2a704fd1e661ae83428f2f063c1398299059d1e562c285e70b451e4e280855a8f23073c0e3801c8f1f0bfc1d2478d85f2137c24d478b81fe026a2dcc0eb0751019e03382fb066915b62b685b906791e2623c848c8f0f17b42b7478586fe14ea3c1c2dd09391e061c583b28eff151c1cf477d88a2026a3b9c2190ee51dee17c84968ef3148c29a4777862a0f023bac21b054516ee2dd833c86131af41844773825e026a19bc41707410c2619b84e5061115ee19e857b0b851d7615a875c8ee3110c2b3476f84ce026a23bc38308ed1db6108819f04251dae20b84608ed30acc146476783c6026a184c33f06da0dbc18483308ecb0c541df476385f2126a3b0c1df051d1d7e00e82dd05be0cd23aec2b701351d6e0f182b905111d6613581e304210cde1b6836f066d1d5e135809a8eab141429d475388f212ec2474751862a12ca2c6c5ed0b191d3e28284cb09211d361fc80e302451d2e20c83d7074116662f685988d831b0400e474987160f1c1cf474781160cf42c085ed0b751d1621783a68e87110c22e474188620d0a39fc3d30dbd1cf603b823c8b6f16dc2c3c08b0af6161a39dc1b104fd1ce6170839e8e6f06e413f47358012022c2b785ed0b0115ce00485730ae11cce004833d0ae217a42de459b8afe17ac2cd4731853a08e220ec377083a1182397c3cd07ca1902396c2f907491cae26584bf0e3d) (ReplayFast.packedGroup 6 0x17321a1c611068500f601e85a685bf013416f42d38c0e0b4a18dc36f06350c5e1b7831686330dbc18c45cb8c22172a189c36706250c461b38310861f0d9c187431385ae0c4a188c2d706210c3e16b830e868718241a1401b80360d0a008c0110685006600c8342803b1b2400e466f8daa007231cc6390039194e350801c8c0b1b1400e45ed8da200722f4c6530039178e366801c8bc31b6400e45dd8cde00722e8c6890039173635b801c8b971af400e45a78c0a007216fc2df00390b4e169801c86830d0400e42dd85ba00722bcc5a70af116862d385a08b23169c2c8457d8b4e15f219ec5dd067900262ee80088b5f17742d745838bd2160a1c9c5e9072516562f485948b1717a42c545b58bd216d22ddc5ed0b7510de2f684368b8317b42e845ab8bda16aa241c5e30905160e2f084828727172c1c945778b9a0e4a19ec5c10679022e2c1808a801315dc00445798af200223b3c2970ecd0f561ea87ce8eb30f1c3e8465787be1fc2033c3f900cd16f625d87888b130a4c3ac41dd808607720edc04303b50e4e16c839289070b6c24142f185aa0bc2226c3690899113e1b4844e85e70b5417942ef85aa0bba02fc03f00bd0c4e022831286230114188430f808a0c3a1c0c365070103ee02080fa80eb011c03a4073808e01ca1c3c36d070d0e261b683888217012408541f1809607c20f7c04b03dd07ce02581f288a70dc4229430785ba0c1a296c3730a5914be1b9852e86370b7c18d431785be0c5a18cc2df063110d61b8836d086905262918479094d01be03781490b120f7c3be862e8b131df42c482b3058e0a4c0a4806f0c96199c2a5862f01b2195c32885f30b791bd618a84ac829305242c4c06f0efa193a2bdc3150fd515c6420808a86af00243c385888587105c2bd418788462082037c06f06ae18f406c83df0d72183c1b182c305660b1c14986750e02152c37a84d90ae2161427c81868b7b13642b8858509f21e0c0c3c557030e0a0414285bd0d7709e413b81b70ae516162b2853704b616122b8c0d90a42149c29185710bd216f44278187881e061a2b8c0d90ae2165435d854704f209dc3db800903ba014c01381fa8d7717842b88283036e06a40dc80090906179e1c785488b0b158c29b816104c615be3ca82b0887700d40784357858601bc005839505660d5c16380190022181435d8639052603c41ef866f02ae054403b812f01360a8411f86d90a96136421d85650ac6058415885a30bce1614045805704c61fc4052853888771474291825503da1b42161c6a5058510de2b78008858701bc0058395086e0b1c14d86a105861e640e481c3045e007409882a2886f1fb43ae406f80de0524352443588de1bca0c3c421067901be0a4806e8127148c2b2406f801601bc16382990876061c27a86a10cd610d421b84d902ae069c0618093050620443564187830e0d543508342830f01dc0c3811d015d10ee350843a80df002c037473188aa15a2037c75d00ee061c03781530186038439884f5104a19ac03b806f034e0a0c35085450f22136424686ac9053105c1eb87e6904b202c0e583550a2d206620b855c90231514246480d820e0a321abc2c3086a1e62161c2c3086a0d5a3f6c07700de1e660ab8153006a04c4078477d884620f23bac48d0ee71514141474185520a02346c4170ab10d5e1ab815702a604c4078834300520d54057443b887610d44148152887701dc0c3823901c2039c412443786ae10d603d834286af054c3b9823485871eac1a140938a2a0d0a037c153053a08d2005c80d00de002c049864d04630aa4204855c81271a3c34487410ad20acc3478231012619a4149827304d60b2c0c087ec8127024c34786890e82102431980d907be1a3434385fb072a10d41a2882a8463102415980930c661a3c344839505920b34149818d0cd2118c0d381b90d2e1e6421a83570939024e159839510320a54165400b80de024c118826d00160e5421b826904e20acc41b843b068a0b0c3be82c50fda1dd440388108587061416187ec90230f1c1ef8640900f0424146477d872a10dc41b823104d209c4005826d08760d4c3be83450eeb102441087748efb0f0c1e383df08ea19042f8877c8eeb0e5441b8437081217cc3288657102218bc1ef80d91055002e118827104d20e5441b8819052a002c159809b01fe163e14a828c86bf0d741af8238846308c41ca840908760d741af823d034e118c41e862e88c70f7c3ba4231872a20640a4c29500270acc163400b80260124005804701e6047a049c06f029210240c6823104da0acc12b80930cea1bd426c86b90c1e0dbc1b1837108120a5416584650ab2141c27c855d08c6163c1e386ef0f93040c1dd4463818609f40b7c7c9024d024e425823101260a541ca884c81270634118826904e20acc1ca82cb08ca118c3f6809302de21323f6c09b0092012c144416f81fe05bc0a181208463063420482b3058e0a4c14a82310deb0d8c30786b90c7a19d41ef88508463102437a83df01b21f9c0d382310fd91e0e283858e846305140d3813505461d04408823103721e0a3f6c40910691bd631c8740845701c4093414980de0524421826904e20e54413809b030220541368807081204bc3f087ed0f3208ac116882f086a053c1a2835701861274422867d0c3e1b2c37a882b90561562422c5010ab1)) (q (ReplayFast.packedGroup 6 0x6c00c85dc915b130418688ad0769245e159828a8ea307942718750912f110c21f8896922b0804163490b89ca125a451c90b114620521cfc1af073d0c5e02683169227078c15e828a92230874146490b85920b2c13588dc91ff041c1e0437b86f60ca2447c2e305d21cca147c0f51011012e28281bf0b790126024804b051d0bf644783b480d301a417e8332843b02fc47f41df85660a2c0f181df121609b4139821d0c31243e29187e884270734109490d878a105c221855908b614c43f4490b91ba0b1a484c2c704aa2372483c2b30591241628085bc9207111c2b341498aa20522480c5010d1923fe0b2810a91fb035402a811691f707ac14748f980ea04923b9c12100520492370c4230e1d135637086430e0a19ec38b84d50ee523de06e80d10c7d1cfe32c873e91eb01741f181168eb303743ac48f3837209e4062828289fb13f42ad450f8a1e06fc408879a90f7143c15381bf0996231a1cfc48910f60e341cf48f186f2116a445c47b111523be29184a691db03f43a648eb82060fb41df48e9883e0aa4280855e9187107c41e4413882615722d4c2a9050a09fc06480db04ee15742b9855b08261094461456b8ad616a417748e78552156a3f8c7f10759239614b80ff02491cde2a2873691c7032414048e1835e15ca46fc1b9092123760c581810135236e05080a30a75207e0c4881e91230c5444848d98146027c22f48d78a8a129a0ccc19904fd235627f855a889f175c22748d382fa0452468c1a709350f6606c83d8919f10342ae48cd8aba156c1a888cb881a1f2a464c581011610dc31c80c50501231e408827e918b14043c4c1b90f11230e27e87ca8ee70b943b948c1899e06e40fc45538892154c2918562917f13e42ad48bd8a4e14843a346bb850a1aec140420f805200d410748bb86f213043bc48b983aa12aa02dc05b06fa1f6e260830d064d12e625c85510a461f6a0a4c4b9029122de0f58290916b0de422f48b3836207fa458c30d095522be1c583b090b313dc42c48ad8a861292455c0eb075200b409145b985f616e23c8c37f0f211efe06887be91530c3425248a785e216c62bc85b0914b0de426d85389147062c13982d09143097c3d2477381b21dca44fc3f9075122761fb83a6913714fc1c5838f095210dc2d9830e912b094444a489983820a0a44ac1a304391dce0dc87731129225e18785b50f9522560dc848e8b6f129c25281d90b6d2006088880108b916de2db830e91270e941d38037060d033e02980cf022d1e2e14a881505160a340f6878a9123040c1df473581f203dc39a482b8886116a3f4c5530886158a129c553076220ac2b141ef84a607ba3e8c5090ab51c3e1e487d087b30f643f446e18dc20c54387473d84e21cf2125c24b048a07e21eec7a702b20f72447c543095122360fc81d50515222e3e5847d0ae506ee17681bb0f89222607d8114864b0174192480787ce1b722dfc2c7100e166a213c5bf084d221e21088858a0e1562441c2d905aa0e6a0d5c47d03551ef627a85570f7a127205cc38f0171220626f84988e73030c39c41b380a606ca43fc053037607fa43ec179022121ee28184f70912170c2bc838f018e0e7a43cc6fd0036004400c85fc8c1b1bac306425d84ba07fa0bbc05702ee045a3c0c54f0f0121de12b82cc90eb06e4141487383721dd20d5c1ab091921c60af811082f705ec230486f834e07e2436c1f9004207f22cfc05d03f51106220845c86930d241a383a0801300242cf486b869e0e82434c25b00ba0de40fe824b0a71009e029802703fd219e1ce834d073d21962c981dc827704ec1ce486390be1132430c2d905aa0e7a42fc38d080a0e72203c38d081610fc203485d87160e3c1abc35701f505760ad815d0acd05360a6817e90b70dac1b4856290af19d442b48598a061f2a42bc011003600642e84855887a214e29185510ac521460b28152909f13dc23d848c909b0e34205839c857f0a3c15f82909097148427b8536907f0bdc41f460d80221832424c1750221211e16882cb0576166a420c1d5106f03d4148473f80221cfa416c1b1105920d6020803f022520ae185851d09591f4e1ec80d30fa5209625684b31043094c29747f185c2123a3f6c25f0a0a20123f5c2e5091d1f7e28e8536812715440494311811616d418847cf887e111c3a347cd80ae05f408b47a580ba136c0ff479980a607ea3c3c0110f0d1e561c7839c899b1414266479186ee1d1a3c3c019003617323c1c05d0f491cfe00d80190bc51b6602e83e30f49183600d860c8dab176c22646d186ce16dc189408d811a09d2366c07704691b261598295058e166c07f828c8d8b09b414c82c68d830c1401c851704791af637983e50c791ade21980188d131a2437946a18c920f9438e4689879a1bba337c64907ce1b9a320c6410e7e18ea320c3cf07ce1902329c3e507c218ea31cc27704f215ca314c62906be08e41ad83aa8c530d741ac83aa8c43152c39381eb0bb91876182849c80c7018c057426984d209c430cc75d0fbe026a30ac64b03721982306c0190be9182616e83aa8c0f086410d85cb013501f6019807c8c0b0f843e6401d8c3a00722fec6290cdd17c62f886388bf3180432945f58c2a1b022f6c6190c0917a631285ec8bc717d42f445e18c42178a2eec62d0bc117462fc85dc8b9b17f42e845a78c1a) (ReplayFast.packedGroup 6 0x221c1ec8557082e068c379818d00de054c160822d05450f661ef86fd0d72183c1b1855908c60e7427c8897071a1f2a1e9c6fd07b2141c2ae841f01621ae4307889707a5107e20486fd117e01f435c8363067e1f2c4668413081e1bcc39f86eb031a03940a843d380fa1bf4042855d07b2141c45f86b90c1e0dbc1b1837104fe0a142a380c30d4a030447f80f501fa1bbc31e83d301aa0ecc31c84050f950f662ad86fc85d3141c212855e8267136435c860f06c61f2c3a38897049207e2042c36f06e21a942a7877680fb021404b8133017a0cfc39f807d0dfa0aa437e855d0812107c21186f3113a1baa042c0850d49026637e850907b1021615987010dfa0ba4098807d09b207d435c860f06c602640488189052a0b2c163856904ae09d422a828d02061bbc23286fb0a46024c42985850a720584224850709f20cf42b685a50b8a0ac4042824911620e02232c4d9051607540f581fd0b96013c03c80e7024e11940ab42e98a961c0203ec6fd09b218f435c860f067e1b041ec807d0d1e069c2ac855b05521cfc09887ef0dee23cc0f481ab0eea0d3406a80d905d215aa360c6fd0c7a01f4284868f0a021bdc19f81a70fde04c439f82a90ff90f6637e832d854e156a03ec6fd00fa1a3c0a2c2a70fa101f637e863d09b20cfc380854b05420a7c0fa860f00fa095c491823709ea156c154873f026204fc03c85cb058e069414d81eb0b0a148c37d407d8dfa1364150860f0122249c11d87370a021bdc24c849d006601f40988145027e172c0cb81a503aa07f4436805d0db6220417c832d0df61bac21a86c107b11cde37e84d9067e1c042ad85370552148c39f86fb026201e439b85cb03d61a92493c4d90e020dbc19f84f50a2e14dc29186fb0e6e20940ea84df0dd207f2491c25704be08d43474909852a0624163413b92460a1209cc1390275067623e819c920f03d41db483983620a123fec0d105091fbe0e781c70b9519ce33986bc8f930dbc1b883e907711dde47f86ee8edf184404b80910b96181c0e182368e6f0dbc1b984b48dd3017436d467386de0dc41e186728d130acc16541a388120db41b8833f0d1a108c0d186f28ce71f2434446198526241a26ac2f9065d068e39f818d08e504760a98157026203b42e54015867e064c0c486f3083e1cfa004c1a3001214b4159811c8013002400a821b0ede24a41348235034e1354356411d84361dbc00a8269046a067c00d823906aa0d7c0a1800f002e242412a861911ba02bc0ab811d01e1135648286ae84df06e438f41a382861dbc10d8015001e005c13481a304de1b2400d80f106be055a137c21b002a050c00482690346005403786a68347005410d826903c21dbc4948143047213d40d187e10012065c0b8818d0312237422982b504aa006c151851d068a135410e829104dd13561d786730e0a190c26a80d907820ee407a83c3022119ce11c84f50ce608d40d3823909ea1ba4346863e8dd31a34383868d0dd2184c35f84cf0ab2103439b80d5018a15e442785c28e6f23d436e83150e6e0f0c1dc47378fde1dda137c26f0d5519ce346867684df1a3438687e90e0500260a1801504361dbc4948197026a09a43ff8235034e08e427a821f0e16189c36987210d02134c41c88df0a8a1cdc1768283055a03340044143828609bc15986b084df005410d876f125209bc0f086731256050c3fe81a5034e08e427a84d90ab21024159875d0316055c06182830d5a151441c488f8a021dd23fec76f002a086c0cf82690469050e00a821b04de006c15181e104d2050a3b7c07b003507860f087fc8ce7005410d82690d0217dc10d89290cfa19cc1ca8197047208d427a81a70996156420488390922213c2a2834d0506030c0128157031a062433d8631081a0314447856a84df086c00a8269124e006c03d821b054604bc1378143828618a2137c0150ffe09bc3b7414381d204f40a14839847208d427a81a70919050e10d82a3025e00542cd883904360a8c0978015003601ec2cd82cd047208d42b48359033e050c14883e90439249e493821b125224ac11a81a705661abc35889050d5924ae00a821b04d124a60e386cd047517560e385150ba9249e00a80770eb91b3628a801a82870e940a183a889b7133c26d86e283d3140424841a3833e068c0f486cd0c31249617d80ed0751248e06d8638873f036444c839f05051e5606b81ba818f031c3ca492184c6096c3e749198a62149c230845b02fa1f3a469c43f0ac614c422d42e989b201743d281fb0b7a12440d5825b05d2219621b8864918b0ad415148bd8ace09342b1489b843208d244bc1b7035215ca3fec1c30ff91fce02b88d28d830b643f9430186021b021f1c05907c5216e16b88968f0f0b643c344b186de0dcc258458590b616123f9c54311351fb626d87ec8d8300cc36043e387c61fca447c2d5111d1e461b588bc86cb0d943c8473580821cd22bfc3690afd21a626d88688f9f0da43e7489786d2225a0efc29303bd228e14988a290bb130c462456b85aa15aa3c3c04110b901a627280688f030f1c3c046d1808a1b42310c62110610c6e347878680fb0d6c03e404d809a0c6a18cc04d06311fae0ab815100f204c42ee44bd8e02004448c41f1834607c2055c479097a1faa03ac0ab00e9247e0568072923b0be41d4491b85d2070424749198e02))) (q (q (ReplayFast.packedGroup 6 0xfa44188015085e1d143738037018603943d38621106d18462a087408c1f152c25e46078022006400d85ec8b97152c39445c58032004400d801c87ab0f54372459b825e0db4037414383622282087c14301b2152c08781a30e45043e0a1854b0e3a0f7c06c854f0a9a043c2cd86e6821f1c9c1ef810e8b7f069c0fd41d1802207422d9c30505fe16ae1a185a58032006c16e459b90d2166c3c145a18032006c00885e88a7f03440d141438a96043429e871d0d421c3439488c30cce14fc39181b909a6068c28780c30d3a123c17083ab02860dbc21980110bb914fe2a587291186199c386854f0e2a1c9c08684850a7e1b9c02e84dd0a9e15341bc88690f060ca418982e10b6616ac2cd80c301aa0eac1798409069e15622cdc7cd11ea05d4368410f89be043a2ccc2fb075914fe17c84df07d60c5419a832f124a247a298c01b0b4d13ce0e58698822b057c08a447381860b8423944d583aa12c6157828888e710241d6446f902620b43344015885e081a004c015001111ae00a8756886b00543664143802a050a0efc01503bd107e00a88a287ff005446e43d3802a1e2a1b9c0150b7d0dc600a884680230054008436f802a1ada00cc01500310db600a859a84d30054134401b802a006a1b1c0150d910d7e00a8814867f00543b34333802a1d7204dc01501350c7e34e82a70e510c2606c81a2860701ec11a835f006a055a110c515039e0c0c24f4037874a00dc1d34215802a1d5c16081090511081e1f5872c8347150443a419b81ea1da20bdc4cf091904ce385811d8cca10cc43c410f8a7e150406c87b705060b844684097814614e2048c37f02f5005600a86fc80d31684156404f8526245a00ac701002a0db41b880970ad204740278193067e1bac005846f07e20fec37786db0266024437d404f867e1bac04b8569021e11ac03486ef0716047400a819b09ca18f41ef836f06da068c06c87b705c20ccc027811301ea1a941598289040e0b1a087c11d002a066c272836f06da0cbc170833f0dd601a4377838b0c7a0f7c3db406986de005408e836d033601a431e833f0dd60f7c04b856906e20fbc1dd830901ea013c20f8171031a043c069865883370cfc375811d012e15a422a854b0d720d8c36d84d7110e0c7c23583ff075e0dcc20783d30df6148c049885302c211342eb85990b7622fc27c847f0a6e13cc25382430442066c10a4373802a18442ac850908da1a3a18fc63d067e1bac04b8569083e063432c80d308460c7c38786ee863f0cfc20f811d002a0dbc1b88373077603d418f86fb09c212b220fc6eb012e15a422a800b08690c7e291854b0c7a0cfc37583df09ae025c2b48171031a1964069842307420e740878543063e129219fc11d012e15a419f841f0db60f4c37d81330f921bba20fc01506de0db427284d4867f047404b856907d20fd437786db0266107a08ec0970ad20054308836d06e20cfc37b85170a02156c2ac82a705521024347865904da0634237806f0dd60fa41fa86ef0db604cc37d81e1023a01e43b780e50ff511b6136806e88cb0aa43c943d981b21b8204bc1a30a96005404b85450d4a0acc14581d503ca1bec25f88ee812f025c00587b50cb211941ec863c88cb025c00a836d06e2062423986f30d1a1424347826d103d0f6604b87b50cb2068c2a580150c220f7c41d82a70d1e09b403782c902e2063415786f30aca1a34298876a8347068c00a4097802a1bac04b81a385261a9204bc1a30dde0f6437b836f06e21f2404b83b90de60fac36d837907a61bec29180930a720abc12b82c8883f0f4c37d43d989960054352850f0c3209b434741a3802a068c37d83d30dee1e4c153868f04da186435243d3802a024627080910d49068e09986db0a460db41b887e90de60fd42368409085e157415486588267148c25f854b002a0f3c18688ad0956024c07a81d5055e1a9404cc2930511005600a8674812f0dbc1b984b7097e12b437d4091802a19d40f284b0810b0c341d8407d8a0e157a00ac6a5002a01f437e8611012e024419f82b3010a1cfc15480990ab6157434784f50a02108c37b86eb05461fbc24e83050c0d0216159801500fa1bf4308809701220a8c04c868f0c0e01e40d1818d010a04cc0aa87ef0812156428086f6834701f437e814f02a603b400586ea8267026434786110122025c00a82b300fa0a8c30380790dfa02140aa8409104e156427a85010c3a1bda042c6730de618440488097002a0acc03e82a301321a3c30386fd01ce03b431e86eb082e221c0638132802b02c403e86fd09b21ae43078363067e0f4c154873f0346005437b85010372237c0d58559091a213c1a684090a8a0544141818d004a1bcc2b988ca802b068c19f86fd07a601f4154873f016200542ac8507010a1bac0058151031218f4099c0d907b102160d1807d0182021407e86a4810b068c19f86fd07a601f406080f50e0200542ac84f90a0e0aa439f8085016200340fa86b90c1e024431e8073083e054421786f30d7a1fcc46989190aca158c0b089210265107e1b7836d02e2063437986bd0c0a117436d844305f20cc41f586ee802b068c19f86fd07a60aa439f807d081205440b88015031a18f437986bd082e1bac06083ab01ea0be4374811483471bf419f83d300fa0a9c34782a90e7e02c430880c301c2039431e86eb0016) (ReplayFast.packedGroup 6 0x9bc37e867f07fe1fac09f82668d9f062414c807107e6049a357c59b0e3e23a439245ab811620e43a3459b85861c240aa830682370dcc08d875a85871abc33f85ab0cc61c940aa86f90d9e189431187730d320b0c06c86450312166c0a842c387ae0b0a357c6af0b56012433147f782a20b1c0b2846a8b5710641eb87f705521c920aac5ab02aa1c9241cc7ad109d0556384841702aa157241bc7910ac5203e1f9880e906304f43f5482d85a20b2c13883328b5716ac34c81450e49209e15288388b5716ac33188c30e4916ae07680e50b55168621985a08dfb00240a885c90df9207e14c874c86df0dbc0a8481b85662422109c06504251f1e03d85a087270ffc3f58219027e08e2197c015072506b63e381ad01aa0cba40ac40d0ab106ce12f81b28e6f108c42242ab8556156a370c2d105960aec23545e98e4a0a9c15486990cc6063421780090b9217a407286e08b9301e439b43518fd6054a0aac3510cfe189415382a90d32198c00485a100f620540d381c90b9217a438480e5026210cc0aa481580f609b43d58267046a0d741ff82a102a513ce1a8867f0b66156c27a850909e612723ecc4f50ab50d4640d862506a20a9c15486990cc620542d0807b104e1c2440f85c907fe069c10c87d8904f168400485b3086612741d581cf01ca17a22e4c2a90cc60a9c34c85a100f6189440f8189031a19142e48718903f002c0378153054209a21a8c81b0df21b3c311855b0aba10241a8881f04fe0a1413b80c3060e1c2406f84f90dd9207e40d855b09ea07d40d38499093a168417b84ea90371c9440d871f0a021c9240dc71f09a609bc2ac87e3091a102417085450506030c1cc83ab0e11205628a85a0902715141404809886a1272230c17d00ae118405381fe900f13c42a44773882e200a3b3c0c50af91bb637586ec8ec30f1c3b34241886e15ac2c9805d0f4a07ec12081dc876701c41f68297020623ac3b083b302451d7646a875d0d821f2a2b8c25b04c615c23a6c2d10592063c19945a58ee623e217dc2fb05ea16922d7c2f90e9a12721a1c3430036004400c82dd0749165e17785af0b2d149629281d909551ff613181fc8ff706c40fc46218c42123a3f8c26304b61d1a2e3c5ad0b8d1fbe00486328e8b002403d80790032182228fc51f0e891fae1ff821911891f8e26581e88f93145400c47c791aa2332180c19f051504560ad8114816b02d42a4403b80f20c0401d47b78a021c1a3dac4330b8906b631c8281018a06b23d6c1c111c11e2e20a840b07321d6235cc4150d711e0e25f84a68eef0e341ce476f8cca10c438d476b82b621c2376c6c10e651b0e37686c28ecf153c45746c38d86185c3a3475d884214442af407d884201f23acc6fb091d1d5e00486848b5700242f44573835a0cd606f832f837a0a120d6c5730c7206b43cd40ad806e0e9417a85aa80e70be419a832f015a01cc01587628e9b069c142474588fe1292260c4c1098619c23a0c1d502911cde07681568e4f011401f8326875b0394076801c806700cc1d6471d880a0e441d8471589ca1d8a2ccc0eb0b311c3e01c82dc8e0316cc1d2406181d60182339c0e501da17c2254c045008612a216dc2d505b619cc36546fd826217a22bdc4e30af51bee16d888a88ef0a5423b4215858a085237bc55511591bce00487ea8af70fcc2bd4311808a0c422dcc3f90b711bbe1f588908d1f138440d435b88aa1a3a019c35b00651bae066857d84f20a0202fc05f0afa0e02298c019002214c2245c2d505b6122a370c1310dc20542374c5df08991b86218801886eb0dd42bf46db80d6049a366c30b0f591b2616b82db09491b06207855c8ac30d9c262830d0ac212aa35ec1b50f8d0ef608383bc8b930364414459d8492129a2bec57d0b910ab62ce82ac872718e41c985488d730bac1d046b7882a0ddc23046a58c7209fa350c43f0acd0b6616c82d50d7e1edc31b44d5869a1352347c3e5105e18fa33ac1a90f0d15e60d3881c8aef15e42bb46738996123a133c26711350f2e22183cb11e1196622183cd08b90c1e2d983aa806700cc183463d910e1e4226ac351092107be25984ad033e07ba1d9c74d01d60b7a1b3c4c5061a241c26a415f82be0eca09dc367027518b622183b28c430d3c2b5461d886e164c0ed44d58762150c2b384d5095107c612881f08c3310643ac46118c1e1a4a0d1c041008a0eda023c0470345183e22187808277225c09d436784f2238a188c3670621172e02080451012185a09dc13b04fd15060f682bd052114fe08183ed11d622ac16f43098022006c18440158a960054324854f0e2a20c429ec103052a1da223bc18f0306046c04d81ed05110fbe18281cf09390dce0c7818301350c2600c85f083bf004400c801b0bc101860308126834701b404d410f87be201a024c2930092077a00ac01510621c9c0f2804e802b152c3418015021e152c3918309034610bc29f86668613152c00a872306121c320d1c54b0a9e1c541f484d30372068c29e80c30fe100562e5810f0a9620c41b980150e1a036400586110cce063415983ef0dce017426e87a701ea0b3414882570fc50fbe2a5854f0e2a0fbc23b860e86e7152c2a78715106218b42a080150e1a03643da82810cce0c7c0c6806f05660b141b940158a9620c430c86670566005230cc54101a21d0200ac54f0e2a)) (q (ReplayFast.packedGroup 6 0x17722e7c1f903aa12ba028c26300a207fa1c0c4c511510d9e2848536855714241554321879e110c1b341b5899614140da825f03fe124429d88db00460c841c04483862e12b20cac185032a00ea19ec42b0ada173a05ac0150db61aec31c833d0e0a120c05a473582060a540c9812500da0ccc3e045ad81a2209a177c2ef06d316b436d402186d200820c3c369030d06b61b481ac8b570da42d546ed86d21bb22b8c3690ae11cce1b4875c8e570da442c471b86d21fc238bc3690f151c161b487328dff0da43ac46fb86d21bea2b7c3690add0e7e1b4839e84cb0da413245a986d216a237ec36911991bd61b488c88de30da439a45b786d216da0a6c36902991b861b48746884f0da4213433d86d20cf22b6c3690ad915d61b485748b770da42dd45c386d2170a2c3c3690b0d16061b485808db70da43e5408b86d2022a366c4190fcd1b1e17b890a844f135c338409586f2148c45d82270a71023604a808c8d5704d407741d1803607422ecc38506610c3e1b485d90bae16d42dd830f0a3d1a960c981208d2b137c3bd467b862a1bd22b0c5510ac10d9e2a883668cbf1544395461d8086187230dc2990d55171e1fc8776810b15540424525898614922ccc2990db513ce0c786e084df0a541374475852613ca22ac3f90b310ff622a83fc88071154201443988aa10e2200c45508010e2622a838888a71154229401d88ea0072238c471003906460c8801c832b065400e4185830a00720c9c19300390fa61f4801c87e30fc400e43fb87f60072233c467003911a6234801c870b0e1400e445188a20072216c42d003910c6218801c87070e0c00e442f885e00721fbc3f7003906360c6801c87eb0fd400e404f83ca013a1b5c315096505560e5815486d31bfc1b4836b075b00542b140218ece0f9400a86ef01a205e41408117050a09dc010836f06ae110c3b888d9117a15ba1b7c76b12050b0e05d82910d9a0efa0e9c017001e03ba0c3c1b90b51060e2048832803b060c2e386950e360b0c154865f00120eb430d867b005a074c00e81870ad20dba016c2690b9206041c9802d075519ee38d82c30552197c3da81828c37060c3da86fc85871c6c2e3867b0de21b1c30d86a50586197a352c1830d2a1c6c00483ad0d491bf60c1869500120eb418346a58ab613d42ae840904d21bf41c981568c870f443ed45c58d76225c06f86a48ad306041e983631135061e34a807b0f19060e382871b0d2a15a40c181870cbe002c13485c5031201ba2e2c5c70cf6136434a87050c860a6c06c82b3059a0e4c2e284f50a2a21cc38b41878e361df438241838e361c142b48695030620bc3d081870cbd1e8638c818107a60d8c15a82c88f1b1a54004807900320072355c37303c61ec43ad45c78d561a54149826d056615a4164436f82620dba1c0c34705de171c1c046db831e1b6a3b2c18f06e11a563b286948eef0be40388715038a07341af80e307511d960a2871a84d309a41b1822d025e0d423a7c1bf0e9d1d7e20f82c68eaf0ccc150475186e604921d9c3b3063223aa114c25f0ff5088e11482230a6d1d3614c82c1083e1d1607f82888e57148c25f830d117212c228cc0ff0075060e38c851903060d8a370c273101513ce27986e084df13cc137411b89e6046a392c4f30fed1c7e27988308e3313cc416470f89e6207a1c9c4f307250d4627983508e1313cc3f546fd89e61d1217dc4f305f51826279870e8a3313cc3a6446d89e611b223bc4f30c110dce279837288d713cc23b421589e6085220fc4f308d50ffe279841e87a713cc1ff437189e60f4a1b6c4f306e10d8e279836c85bb13cc16e435f89e61d7a134c4f304d10d062798340867f13cc1b1406f89e601ba199c4f306bd0a86279833e813713cc199403b89e6026a016c4f301da0c1401c802d0a320db401d414189e604bc0a0836d05420c0a37cc7570c9d0d5e020835682bb111c0ae845c8deb0fac1dc46ef81a221f2357c25f0a6d12c629186f701ea12c404941558f72055234cc7d502a907be0f781548d1f1bbc0aa45418a820552344c8fb02a911de23b81548af71a3c0aa44a18af605520f8c4a103e119fe3a8815483c307840aa46638dea0552322c82502a918b645b815484a7094c0aa43d387a60552312c83f02a9188e3c681548c031e840aa45e98eca05520f6c1ed02a907ae0f58154862b0c540aa41e583ca0552270c4e102a9138e271815489bf137c0aa41f3894207ca25ac4b502a912be2578154896712cc0aa44ad895a0552296c4a10a590136250804c89d3128427444e78942139a18cc4a1063113ae25084ea8b430b34165826d0535103e20787768b37132c29c450f81aa2262279c8430c0106b615381ac864f0a5434442c3882622fc193415585861c240aa87190c4a1c94005877d0cc606340a2869900de1f1c1b6812f06a10c9e174813b0f950b0e0aa87190e4a17a43c984f30e3d09be0388103101e1d6c1b941e9879a18b204fc09f064d05560aa81e90e4a0aa400586630b421c22133c37f04c614ea0f4c72510321c240aa88c30b42198a0aac7250b361c7c133815504fa1e4a0aac59b0e561c7c13385010a1e1a6440a82c30e121abc33181550df2188c0f48559091a009420d86fb0dfa03140c4864484cf0b0c384859b0e561abc331871f02aa1c94280871f0c4a143c3ba8699034e) (ReplayFast.packedGroup 6 0x1b634d86930c6606841ca83d90c9a06340e1891102a100e6054802f034e068434385fb00260fec39a81930cd21a4c2a7869b0d3a136404e82c704ae023401c8275049e0a2407e816f015200bc01a83010b9900e61c583fb011e01b401c8739024d027615783330ace159404e8449089618f2054c1a107860f7c1eb8190805f0acc017828b051a225405f82a2805f0a2c14688950f3e0a2c44a828d04a20b1c12781a1072a070c07a81d5005e19a405c80c302ae05440548165007500be16380130e4a107c078802f10a102e612b84d903ea068400a86870bf621b40fc846f03521a6c20782a30d3a04a4443826b0ab6161413d852101721c12135c4f90f7a1bb2128c1a101ea05c413582510f3e062431980d9022109ae1b983d3032a18cc377864c84cb068407a81030c21068615981a0808f0794271804682db0fac0b64255869e0d2c194422f87ea0fa4108c4ed090508362fd820b8126148c4298161041506860d086908417161429b85350486029e05382648343068434e4209802a1612102c6990e820a2a0d0c2050cd21a6c34385fb06360d1409d864d0866082406180e9034218ca104c4d9060e0eac34b82e10a02237a0d0c5fb0d0e0814334869b06360d1409d864d09b200540d0869708de223a0d0c31b086613642fd82ff060e039407685cd0342127424d84f50b0a148c26f862d0bd61a2a0d0c0e501da1734086831b086606840cf87e10522042c07a87a90f4e1a2a102c69b002a004c14986330d320a2c25f852303aa012432682a901a2204c253420385520ba409dc2a9082604ec45f86da83930fa41d241998ece187413b819883871a44005869a83230f1c1ed86330d261cd4345416d862a17a408c83b882370b8440e411982da114a07fc0e501da0d02070c2b5029902061e8830d0e3a0ed404285bb01f2113a035c38b078a110c129406787ee1a92031c2c705921cc40ca404785260aec199841f0ff100e601d804703221764092830b051d004e106801304120a5c03581190ae5004e14b80630f4600e41068013038603d407e808100ce038401a85ed0c1e1772070c0130b321d5a033c013009e018c14b820b083e08340d080670a320ae4296825480cf018c14b820b083e083401c801300cd0206009803900c60a5c105841f041a064c0938067838603f41ca881b102d004e08d8063052e082c20f801280c70acc14b820d03c60dcc48a4039852e02042c48373045e019c01c85f501fa080c09282b3051208341008297009e1f04167870301c209ac2b040398102019c2c48373041a013c14b81cd006a00c4101851901fe040c20f803b0422018c143879708d200e41fe4067845e083402782970766019c10281cd006a072410180f501fe107c10881d504de12c4388426f85421a2c371887b097908be1068297033e1db420f820b85761d12102c20504e61d5a102c067040a0fdc14b821103aa1b5402783b30bda169c14b82a101ea15a4101420580ce1b5402783b30b120dcc14b81c311ca03d420f876d0422169c2f681d50541019e02783b3009a1b542c48373052e0fe403388e506be107c3b64081809e083414b820b040a09bc272804d007211541fc88ed01020cc411782f50566063c1a842f586660e243d78340845f013c137804d07f20cc40c9838507060ccc26284670685070e14b861a81030a5c476820d0416182419582f5038602040c7875681030a5c11780e9010213cc1aa44b180961a4a22ac20509ca1c1c10681a7009e24143854039809a00e401a81c909620fe422a87090b320cc41a9838889631c1c0258690840b0834102804f096219cc38f820d009e139c2fa4673852e03f4159828889631b5439984b10de61772258c7330daa013c18c88eb0ce6083425884e70bd912c6027820d040a0a5c1e784b089cf07142734733809e083438fc1cd09cd1c260c983f7024d19ce10686dd0daa1bcc2d381cd0ce51bce10681c50ce51b5607e80e3040519ce273804e8c371d6c3a84203852e1d6c1b9811e80d7083414b820300d60ccc144426b80e20fec092420d841a11d4135861a898b0a5c16788e5083d0a861e7830d098a153417e420d841a078c33982a1041a078c1b98297024a01ac3ab467386e60a5c07f82870ebd14661b982970b321464090457380d60d5619982c6841b0a5c3a68355041912f637283cf09790a8608d8297002609cc16082a08ad30c64475856881c3243c38680e10c32199a2b4c0e30bda169c19085dc8ac31f041e182890e6207541fb870d0dba1c0c2b08092897b1ca4372865f0e25128e38580eb0bf90d5603583330c360b1a1a8c297058d0c7e2b9873284570fec11543038c5e1fbc339426b84d60dca15bc3f90e5905060a0845c853b110c2a183b109461fa2117c07107f2049a0a0c0a508b502be2ba86d4805b0aa418f866700530504134802d0e3e12f4004807b02a604c409785dd006a0c0c014823d04320d54057803a805b050400486f30e12063409f81310ad217740e787230e5200b4480870c828305041ae84bc82830504117873d01360adc151822d06a108be14e8141054608bc1a84141897a002409881410bb90ade3d584bc856b015c3fe429d8012026c03b82b507a60adc1b18351053a04c42ee830309790d461a884bd08661ca4005870c83e7093c0f945738dd615ca070c0e701c2)))) (q (q (q (ReplayFast.packedGroup 6 0x10240a280eb0d2a01f431783e50be6199c0ae811b034e072c0e781c70c96178c26387cd03ee0a0c19b864f0a8a0b0c32e411b8072196c0a2808f01d709c439f40c7828a10e401c865b05f20ea41f5865d04e218944878666811f0be424e407d8072196c17c889f0072196c17c80eb01c609d42f1406d86f20f8419440398072031c027864e807319943338887018e19442f9864b09b201f408d862f07be0364207835d0db616540478873041200e4293806c86bb13e42908208807300e436d411b8cca051408d83590c9d0b1616285a4823719943338887002a19442f983d703ae1a3448684f90cba1b6c08d864b011e18bc29e864e82371994480866110320a9c39880c704da13843878823023501f637586c100fa22fc2e286da86b3064c14b435587be03643ce88730aae1f9a1a9c1a904ee09fa063c6650ca217cc14483530cca153432885f3043205c41aa862f07be199c1ac8195082e11743ee868d097e1adc06384f910b50d661a9866504320d5431780d902e20f7c08880f50eb6193a1aac35304da064c398870e86a71994333864f06a618bc29e8297032619740b8841707ae1d0a1a9c6650cce192c26386510be60f7c06c840f0a46082427c8887011e1b6a0fbc2b30c9d052625d854d0a460524128818503b2166c3bc826303ee13dc2818093022a1b821a8c28311be11cc2ac433788860cdc3b8434f8eca0a5a19fc6a1087e0cde45e856e84eb071c13a414d82b20532198c0130d510cae26488a884a717bc2ff80130bed032e1c780cb0739048e42784910f8a123c281871708fa048a126c3c90892094a10fc35906ba0e92015c24d0055027610f809c805300a4015431f87de00aa0e8c21f03a105560aa802a863715ec01541e183c200aa180c5a100550bfe2e4802a85eb1c6401542f38f9200aa004c00900550886110802a859f10d401542bb8baa00aa15cc6c500550ad61b1802a854318a40154297867e00aa037c06f00550a363ff802a80ef01dc0154217842e00aa116c22d005508ce119802a80f301e4015421b843600aa136c26d005501fe10f807e847708ec0154239847200aa03dc07b005509c628a802a846f08dc015423d847a00aa0e7c1cf00550976138802a80af015c12e4289854e0c7a10cc46d0055007600e847106a60e1a0b6c219005504ae1f283e107ae18d435386a30b720f8435183d70d4e0f3435483e50c6a05b433586b1118604ac327418389ca171a0b6c2890d6205b41eb86a707c21a8c1f2863510ba060c356428983ea05b41eb86a707c21a8c1f2863507860a242fc80e305190a3e0dc875285130f5c35383cd0d520f8435183e50c6a0f0c1478207123a102406180e90c9e209c35882890ab90a3e0fa84e902d90a3648e84e882db0f5c35383cd0d520f840b686a285130aa437c4235846a00aa09bc0130a7a19e2095c0e90d9d02ce21f854b080e05740a0884d08ba163409b80b302550a1e2b685e50a25049e01583630599049609280bb024d025e131809684eb2024015426f8e261b94103870a84d704842b741bb81be06ea134c3330591011e023869884cb0fd439642458a76091429a425190a6093e261852306f20dfc1bb8443088e16dc23f87cf10b61492126c00b0d1a09a427a839300dd08561fa81df01570bec05541c7838e00aa00dc01b0022006416f41cb839600aa106c05303fd08060f6803a83cb1dbc43c415f89ae2012052c44502bd027e052809e83af1034469881481af106c44240c7818e148c0c2851f094a024c2558543090209240ae839d07360d9406b8535069e1c120a0c8bd028216020e6c48103ae23ba0e2c36d0055060e15b81830ef5070e16a836905e506861868085076e0e4407c86e08323004c4758678830b10fc2b1417588160e6a091c39b071e0e343824121849a167208dc3d7082e20a40d3855902360cda03ac12100ea048a0b7c2610f0905960e287148253142c29a410584be1d52062c84d0e0902fe13e80c50ab2123420d86fa81731e4441b84570a6902ae21683a481530fa41d340a782ea110204ec51b093900ae0158684811b14dc0538534805f069c018402b8d0e17ec0d080a900560a4c14a86690c66036434d840f011a023c017842110d5023e06c86bb0aae118c0638896811b0684054802b052a18cc06c80150d36103c14986690d0e17ec2ac84210d3a1364104855b10e6083429085270db6165401c806d84ee09ec31c81dd0f3100e600a82830352225c2c185e6805f13e436d402b856600ac345806d0c66004c33484dd0072064c054802f034e0b1c12b888c80db043401c802b0d1602a401781a703420e54046869b011e0b1c12b87a50cd2080420f8289042a041421d806c811f068401c80a9005e069c0c6864d0846118a046c2cb0592061412b841f0f4a19a201cc69d0ed200e413286328073245c0ea80a9005e0acc180876901ea00ac34581a70342183c349880d0b9a00c433481e5039a02ac34b403189ba167a015c1a100620acc0158693007218cc34e84430f0203d42c7402b856602a4017880d0602173401a802b011a00e4319408d87e61f5a01cc031015200bc0d381a101b220a434d4031856602a40178039060220342e68031006a06841ca869b03861df4145828d0c9a09440ab403980720234054802f006a06841ca80f101761da2046c0390566) (ReplayFast.packedGroup 6 0xbe6331882106d50b4616882c90316026a172c0b70221008631386d30042191a161c913023d08260dc83550a0221143f1884f0582205420d804500021b64104413f827e0a8a160c501102a132c3ba80d504690ab62fb82930bfd0a7e2f7814e851b01ec1b0427b82e209161a58878842b06e410a417581d61a02067c8f310e60a0c06787bf0a8a09dc310416b8c720ab20b1c26d05dd047e0c08336818b106406980cb018901b60b58163023d01661eb84cb05ca0de40ba806d0646016418986d10b6a1cac1224235918e02fc3ba421587ae037436641df8996005a0cfc2950389053e154814e832b005413d8548829f053c2d481af0382104c27e8705019215f20a7c4250a1a157a093c01709b6134200bc721002e230c390801705521ab409387d1027b0a4c159810b12260652093c67d0e42005c365861f0405005e00b81450e41005e0938731002d049e0a7818b030200ec15a8127013605b4151813f027a08e41508516829f049c0a7819f053d053e16681df056a086c0a741df824e0d1c0cfc25103bd049e00b8707031a1c82085c26d05260b1a00bc2c305821c1c063804b024e0d9c1a3801704360a8c09781df042a0ad403d82c7051a08d411c829b033e0be408582be868f0d1c07280ed0bc10d9e160870706c7031c1fb835f80920e9a161c2c10e0e031c025829f81360a7c16142c18096049c390800b00de0ad41608025825e00921a3c15102ae04c41a341278096077c03d828b02a60a7c097812686bb0f9437780d1002a10643e987e702ba19d21a8c3e501b21ecc231822d04ee09e420a88a68697094403d8156868f01e42f04269897e148c1b341c5838a06040c582b504d10cde0c5803a86570f3441542ff80ba01b2109c6190e15039e03c80e702ad07e60098681052a0bf412f81b103f2075448b420f8dca0f840f9c6b10337004c149864703361bba007c00f041e07cc10942fd89ae1b9426c8681097e011c35840338066055a102c2930566081217cc3e9026902ae1fa80ab10f1043e08783db0c750bbe14c80e905a10b0e03b8152845b1dfc141402582a608b4151401f804a007c036429d81ca0e9a10fc4f50a12072c24c414f825e0a8a09ac21f1125046608c83be81bf0a1413f80df04ee1c12079c13501e500e60a7803882a7054c01c428b886200e20c0c181007101de03b80388297052c01c407980f200e2073c0e7007103b60768038827b04f401c4147828e00e20c5c18b00710396072803880f701ec01c4251886600e2097c12f007104b60968038827f04fc01c4131826200e20d1c1b906a106860d181a0828305740a0424f8aa2094203ac551049d0036006807482ab15540aa426589b21aba11bc5510539085e2aa8380841b15343c1420b8aaa0caa036c4d700d902f60e380bc84130b541774105899e04120e6c551039905d61c6817483d3153c0f441f787ce1eea058c1c70161011e149804683e30fec39a40ff87ce03fa03ac0e300e9036e28384268193036c064870483cf0d1c1a58490807f00fc02181fa83a70ed4361418d918600aa059c40b016500ae015803882af055c01c415182a200e2004c2a9054e00e40c6800905fe00642d340ff8a620f0c08783e50dca078c21681d305520a9c01c818d00f6002407f815683c710b43c741d38f261b8a0d2c8110f65062629c836706f21b920b9c8b30d01055618682fc80eb03f403a411b87d6247207dc2f904e903be25086a881d7004c35840e9831200e2040c90f0cf1018e487871280ab04840b0808c809303a401c402d82fa236c08b40298e5200a403186b30d061cc446183ff007100a6394802d00521e4c39140298052018c07586490e5200b400a80490cde22fc3b386e70d061b5c31580d108260ba4140855d050a1b6c2a3858b0c72156c0de88fd00aa13d40aa81730226020407d404980c603ac3248729005a1a0c077872309ca012401c80d10efa1c3417c855b0af20a12024c0630d06012435940ef805a1e4a075c0630d06004c35940c7885e00e2058c1e7042e0692031c06300531ca401c81450051018e031872880fb0f5c06e884c80c71b5c31582028097063401cc039028a199201cc6650c9e01f402586150c96198426580390cb619442f9885d0a021f8c42281ab02f60acc1a6854506a20a0c01280630c5e11ac14b406391e610dc2b5859300621e9412d81dc809707dc03e86610c9e013c149804b051609b40f1806280fb01f4332408f855e024a03ec0eb0a0e13e427a808f097e051400a807d0072196c32885f30cce024c42982af087a058432783590c5e03bc32581cd018e069c0e781c70bc602c408d865d08921c6c106870482370fa41de40ef839609b4149823702da018a075c08f097e051400a85f30416199a047c01500fa00e432d85b30e7e10b40e4830704ca1c0418b865507ee1914270864b028a09c418f849d01de069c047407d828a03ac03e80c78072196c05ec5b3093901f60fb8145038e073c2f1807d0c9e0a5407e876880fb01f432a81a7028a072c32581c7039e178c04780390cb618bc01881d50c9e0a4408384010b660ea2047c0390cb6038c05d862f0c9e00c415981d5052101f60a280390cb60be403e80eb0d2a031c1d581d3011e072c0e785e30c9e07dc05e80bb054607c4148408f8072023c32d40c78072196c06383a30186)) (q (ReplayFast.packedGroup 6 0x152c05b847b0266123427a84ef0aca0abc02a40b78b7600cc00b84d307ca00a4230862700b21c2c2a5815d02821b8421e844304961c4c2b2867b04861e94372400380a600b40348627016e005c01480330372134c26a88f307ca0164215833d0ba611ec2c5848d09de0eb43f4844708b2000c19740b7802e00a4019806900a6008c02c870b005a06e426984d5081223cc31383e50a9610fc35082af00aa13d40d5887311be030c06a856b04f622d202ac14f0076055c01281b5043608e2016c03300a6008c065802c80a701a4019801700b2014c30980550cee06e41604055819a00b2029c0690066005c02a84d30411000e00180531111015605b8017005211e42a584bb0952015205bc02d016e03342fb40b78346005c014803300d20f942a5802d081a03340ef812f0ab602dc23d848d035e070413e819506de02fc2b388bd0ade05f446c8116817f00cc1f2802900b2110c22c82e50aed02de0148033002e04bc2ad841b081a0f942a585750db6168c05b8567117a0ac4160827d0ed502de2da80290066005c097855b081a0f94221845708b2034c1898671064623f405f82350222121c0ca80b70f59034e0198029087a110c33d8678819b00cc01180de81730a4c15982c3021500b6358802900d200cc1f2854b002e17fc26585010f26068c0eb80d7058209f41b7802d017102b620480ac807706040c582b5013600ec0b6813f047103160c082b480d301a406280cd01a5037e14987310389034e0118303004602440c0818b056a00ec0b682a10611033601180b300650316034802300b200cc31f80b38e62067a048c34b061101f607680e50be101a600b802300b21a9c31a86b1009203a4280855908120544073813101c5016601983d7072a01f408682d902f601a403e80290a96005c01983d70122010402280870bee172c30784b90cfe0164305409180fa00a42a5801700660f5c26580b3019a10640bc80d30fa61d2c048841d0a8e0bb40ae87910aca15bc1248243048e212c29b80c509120672066c02302f601a4093803301971cc43408293038901a606f806880fb00a42a5801700660f5c26580cd0832024444180cb00fa037430c86b9073a150c0ae80df01de094c3c885ab0aca048409b804f0c6103be00b84cb019a037c01980290a960f5c20c80dd02ba0e84170839d0a861ae430c87c300fa024444180cb0bfe1e442d58565024218d407786a281bf005c10a8032819b049c323802302f603a414b4069802e00cc1eb84cb037206ec066803f00d1033613c80cd050501a601983d70052005c26582db0166213c093802302460bac2e1806901bd05ee35881278066240400b4105802a152413b82790e0a14842c24025804a0ad2019c033024e008c08283590d4d041600b81a509a600cc09386bf0c2618fc38587b70ab204140d581b911e6237c0bd84d50a8a143c12041a5824e00cc33b802302d704f4353412f8a02005a093c127002e04bc280855909a6237c1cc8872824f049c0258017025e008c0dc82db02d60694323416b802e06e4269802307be1e5406c87b30f3a20d40b5414f80f621e2097c1dd024e012c01180170a021564204814f00de0ad4097815300f6215a0a7c1dd024e012c0118218824f049c019870b0d7e184c0a780168347211400b4127834606fc32380d307be005c0ee8861106a049a0eec02302de1a020dfc1a30326008c0d2c2970d61068e39b801682b309dc13c809304921872093c4cb01a60f7c3ca8873037223cc28184f7073e118c13b84110e0900ce01983f7024e00cc00b802308ca04b61ac86b0820b005c269878881c30a44096820080a30acc2c282910a4e0754070403380a200cc00b84d3005206e42a581f5072a2114280846510ba0b6c42784d502f6109c2a284050346158c28e822e80a3191c0828051029b031c09ac3f50159014618e8017006600a447981b909a6152c1ca80d10506189c2a2827702f6123c281856b00a221fc12d85330aca158c0b0856e820b005c01981b90c8e008c082804b01fe1b9431382450f4a0174061825b04c6045c0a68112820b03fc00b803303720b6c47980d1050605dc2a282770dca06e426987a50f4e07dc48d825b0de205641ab40e38df217e2033c0e301fa019a019c10500660fdc340801708ca049e063835e806700cc1fa81050d02005c23280c7015900ce082812700461a0400b85010bee156420484650096015401983e90cd6046429782108067008c00b8033018603b407287750ba2069c10d8135112601ec11d4105820a06920dac0e501da17f20d2c02302df04f4358411982da150415e821d0545041600b8793055214042ac84090046012c09e85ff00aa0784082815702a201e40988476820b005c3c982a9014b039407685f880ab005c014854b0996140401184790a46024c02a885280bf04641dc4023804621ec00b40238046005c0df84cd02de1fb40da4023814a077c00b8505037e05bc12f81b5034a04140f387f50e9e236c011805e82df005c0df85050d6216f40278680814b029400b80290d7a097c0ef850504ca0414293837711821fd40d5848b0e9e010c011887310ca07740668596814b1b9400b8505037e16f405286b10d0219fc38940a5802e141401481bf0b7a077c2a58443079a0eb42938771091a05bc2a183b1014a0c42077c0ef0cd5) (ReplayFast.packedGroup 6 0x84358800d0efa1a9a033c80702f900f6006877d005f1afc30982030ced002e14581e500161832010c00d007a008200ec3f108a20404162801c80430084358804b005e0186005806f004b097404d802480a302dc3064045828a1ac201ec6a70bfe1a7c14486b0805f00343534021801a00bc35882a7004100be00686a700470634358402190321a9a00fc11705f1006e14481ad0c7d006646182a50041005e461870b0c8e0f54340400d8052005c00c829500460dc40c7801f001a0fdc03380610bfa07ac48b400d802e004c340800d0e260a541ca89170ed207ac07a80fd094607a42fe854700f21cec1d5801b054a0942011c145003f00641a7801680331a7c00c401b83a2027200ac3e5002a0a9c0d688cf008201140218083010e02242fb81b110061e6c0188409083623542a3860b01a6074a00bc029002e18dc00f86d3009e19b4011802d028a006a016c2d505ae1ad407f80a48047005c00f8637009e19b416a82d7015a0f9405286b4802f007c01e80170c8e051402786310bde080c06383030045005e00f802d028a013c340802f0dca052427a8016805f013c053402d807a007c01680e1009e1a040a486e500a203443d380f505660a4406a81d5005e0162028c0c7004602f40da402d807a007c00a801b01fe013c0dc802d09ea02dc2ac855b08120aa40048023018603b4072883503020b742e881c90f4e07dc30380f501f20142016c02d0552034414281a7019100b600d8183018e008c06180e5017a013c16e85d10b4e0b7c02c87a7005a069c07a80b480370bec0a4811707ea059405b801b00e500f601e8647028a024405b83088123230c181803b012100f60568653003e0e54027803d00021a040a186e4800306b419682a7008a00042fb860b09fe14444678141014900f600f804f015a00f434086e50f7e0304070c0b710f10306372801f009e1a041ca82ff05c201640bd81b502660eaa019c10711fe00cc060403d803e013c05686531186038c27a85590372102420d811109ea205400a818101c200f2088c07901da0eaa01ec03d0ba211dc2c2826701860dbc3c840e3918602b400f81830222100418b8731005a039406a83a8805b013c071805905ba02c40f5802c8223007c0c188c3009e02b439880c901c6039408381310181038e0bd81a70ba2169c3d282b3007621da064c0d500b102d601881d5057d02b600f80ad029213d4023832d0d02005e17e8016815b007c0a480b7022e006c007401784be1f7c00b401f8d3e007a052c4dd0649007e01480198d62029400c85ff06c60aa410180c90cd5006605287311186012407481450696007c0c5801901c5007e08886a309ae04ac46180e9009200540eb85ff02c60d2c335801f015a1aa41e587e908861dc42ab8527116a056c133856e803f035c45f83530dfa02d400f86ba8193048c0ca855a815b0fb400d805e814b029435840a782861a02052c1450d6204ec0d380a50552239c28384f90bfe09fc142841304ee0322052c13b02f6061c14d80ad033a029c0d58731018e0292056c17b09ea02b40d1419d8276061c0bd819d00ee182407281af018e02a418b81ee8277067c09d86f9034906e626c822682770aa42ff855d084a04ec33541a581aa06920d7c29b0e6206ae01d82f4834b016427a81a38ab21024052c0a50755067e06a8164833b0bec0a48111022e059405b82330536006c03983f511861cc4168400f896612b40f6852e8007003c0014195843e000a002c00506a106460f18002817b02f4001411b8236000a07dc0fb000502c605880028317073c00141878396000a0c1c31f00050606167800282fb0014143417b838e000a0b6c26f000505a648e800282cb0c6c001409d813a000a0aec1650005052634a8002828300140e140b5800a02d209fc2b7000504be0c18002824f1b1c001412389c2000a08bc4df000504463118002821b1804001410384ea000a077c6250005039e183800281c30bcc00140df8b5e000a039c073000503562d9800281a7081c00140cf8442000a066c2bb0005032e3b18002817f001417840b784e2000a056c4950005029e249800280f30c140014077892e000a034c4990005016624e800280ab127c001405385ee000a026c4e5000500ce0b48452805b14bc25a40238152012c0a88157043a01e403b83330c5a038423b40178006188c26f81a70b9d00162428003800a000c01988c30da5001602c800500aa1c2a002c02d00a601a429e804d052a00cc01480030046005c19088c30dca0fe414b8171015a001200bc003002e06443898617030d01a6029802d00460d3a006c013052a0fb43478103001a1a2429f405380a600b202ac0331186000a029c0330006005c02983e5053e191a029c033002e000c02c88c30c4e191c0bc80d100a61a0426981b9019d014e0148205002d00b60198003000f230c358400580661964014400380060b5400b8005000e0a3c3364007804602e40164005800600b400b833b06720b5400380050c06013c33684d303721bfa016c69f000701a40198029002e0f940298627005a05240198017005a134c034805307ca00a40dc800308c2189c2a580b700aa029c19f40b7802e134c02c870b00660f9401481e708b60cac21e87130cf61b9402e82e30651015600b802d09a601a4029802300b21c2c01481b90006))) (q (q (ReplayFast.packedGroup 6 0xc2608653002e0004323868100ba06c40fd82b301ce075414880c30bd50006153800103620a1406180e6800318c433680008023000c088803301860c0c07285a705ba1e9c02e80110566210201dc003017a00f4088803b0ba2100414e403d84a2215a01dc111006603942e840398a52068201ac17b00d100ce0068319022200cc23b401f801a000c00380130ca60a4c2a88523097e1cc436481850062071400b818906f222ec12c82610e4e142428584fb0f9e0cf447840178dca18ec35a860b0359001e0038035002e003400184c10d3e17fc07485230126214c39882af003e00341bc80750ce100d600b80350006230c37286470f7e1a0201ac00d0e620a6c0228093055e0c0406282c8802f1a9c01a80170e62058c074804905320bbc165841f04e601b40b3806502a200e4128807e802f005c01ac0030063230c10740178e620114358800d030e09b42a88523030a12fc36485ff0006194c0fa80930ac6035c15784470602047c11f808d09ea13e411e83650f9e052c0a3853907560284170837b0d4500561a48128800b003406c84bf08c6088c3f24003806a005c00a800500621c2c06e80030d021ac441383588007004c00140358052003400280170c8e03442a686d30c4e005418e80310e160f7c29184bf006a1a042d6817710f20d1404988530b0a00ec3b5844902fa15bc27881208077003425f83df0a9a024c429876b10be0c3c4314035801a001400b84bf0a46153436981f5006a0a9419a883b02b2235a01ac01502dd00c600b80150155000e006801503260fec002804d053201c4115800300e5005e00b883d0009005e00b8015000a108c154802f0ab614240b54017802a00141188134802b005401a8713000a084c00a80350e26005c0978681027e1024014800d0da6189c0184035802e0054013c53d0d61005e00b8005002a191c389872f02f2009c3408029001a1b4c3138443049e117a013c1f30009005e00a8647000a1ac400b870b004e01e4014402787ca066c0024017800a191c068817901a60fac20483e5100100564618005805200340028015002e009c3698627006a1a04263825f0a461ac40f88713045205cc29b81d9012e142c27d857f10a500d600b80eb002900ae12f8268804b01843534015801a001418e80170c4e1b4c32380250d02131c01581b1006a0f7c06c87b30a8e09dc13c822d0366219c00a4035829a1c2a015c017004f00140a780e103ca21e41c1805306c10096006854d009612fc35880290526148c2b282af058e095c29b84f5024e21e200bc005028a012c030814d002d006e0308676800b0014074801b0e620c9a00dc005003600943b986b0804b001401380250d61009e0598004804b03a4030801b804a006c3854025828a03a414b86a700370fe40248168802b16c405f4005804a005418e801b004e1dcc31386d30c8e1a0400684c70009009e1498913023e1cc423a401b804a005435883d7072a105c44185ff003500960068015004e0acc05c818d0c4e1b4c07086810076131c0128728804f1ac40158015801a0054353870b0c7e184c35f81ad056602e401486770c1a131c05b803b004b1cc4291824f003f21dc29c4015801a0c7400f80150c4e1b4c323868107ca131c01381b100ae009406181b50506065c08e816d045206cc0ec86390de221240454031849e0caa013c2fb0206009a00ac01501f60a9c17d880308120eac06187d901bd0086006824f0ef1005617d8021100610241d580ed01ca01f41698014804300342a680210062030c07680e5060620d42e882df098e1f34014836f006a17b41f5805e806b00342a6823704d61dc2018c2fb02360eac1288029001a243c303401f82ba007c013c1b5004b0474012402187ca0082012c2fb07550086397807d0235007e0a2804d030e032a008c07700b212dc2df400d801a008400881f9069d00460a2834e801f033c0084005836606c4002400d8052003c0068021003e013c012870b0c4e1b4c32386e50d02043c47b84dd00ba0acc0bb81f707ba044c07a829103aa00c40fe81b70352096c3c381390de900963be804f001a00ba00fc00f0042007c006870b0c8e0f7c06e80470d021b4c31381170a9616b40bb82fd004a07540f6852f0cc612b4389830b071609343a487610896219c17087910aca16142b784f504b621bc02a4025822e043425781190a5d007e023803c801f003c010801f001a0acc027800b021e020c32386e50d02036426e805d00d6044a005c70b028a012c028860d001601ec012815702a608f401a813101e1007e0078021004e020c04480470d0206c432380d907be1b4c313811708c608b414182e1069a0e5c2a2808709ea007c17e8713036609340824087822e01da041c04b028a0182013c00d0e16051400bc0510c1a002c02983830519003e0068021001e009c0278016804f003c01082b3009e009c04386470dca1a0406c84dd00ba1e9c035c0f50522075401881fd034e06c412b80e1029e08f2013c021009e0acc2a5800d06b6003c35f86130e161b7431f8677003613743068345016e00ec398887703ae0bfc0af802709f20502007c021022e020c043806b0e260c54007408981c203bc43c408790320a9c0c64083822e003435f86130e16006c3068053016e01da03cc4190c8e1a0423181b706b901ce09280f28043) (ReplayFast.packedGroup 5 0x4e0068003000a0ebc320854d097e148c00986e5061a1bdc04984ab01ea0abc0ea80990d61004e0068005000600042918013055204f400686350d46034440982168027003400183af0c82214c22585230a9a12fc2b282af04da1b2402582c702160ab431a86a3061a1bdc10b84ab01ee1204124861d0ade027c47e40058002001400983310cf1004e00b8013026e19aa009c0130089005e0ba80170552006c33680188037064c00a4019801a148c2a6856510a6104c45f82e90031005e0ba83630326000c00a867700de097400e82b4802b003404782b8800b00040028617002a005c38940158cf204f43544005801a12fc291854d0002006c00282a50556191c06882810a8a024c10681210d920a140de8198800b000c00f800d097e148c01881450c8e1c2c06c8015000a0eb4049840502c2113421485c10bad006e006800100060c6400d80230d020aa43be8021005d008e00d80010046009c0b7403181fe043c31f402785521574211816a8047006c000816f001a000400183190552008600683e90a460eb42ae843d08120eec054803701761aaa00dc00100960084340801f00350086006804b003e008404982af02161ac2010c00d04da012c0378093055e042c353401f87d2031c0c88342803305840574017801a1424134809310a6156412c826102c210142c386e88023000c37286b50c16080c33840018052000400880170ee607e43584017801a004400b802700c5005e0008011118603a40304011801a00040018523097e004400b80950ee6062445d8647044a1e72008c00d0002004439883d70aa2148c25f86c9030a007c00c83791176063439385390c8e1a04131825b01b2017417f81cd07ba1e9c045825505ce1e1c31c8066803f000c149803103890066001818d0dc9004600080450045001e00680850a86082a000c00d000e000c00086dd00220a54190853d0e050046006801f0002000c36e83e109821afc2a88319080618fc306834500be1c0c18687e908860f8c29580388003001c000800d00060c644758063028a00ca000c01f000e004400c8000802300342a885230006130436484eb0076189c372864700c61a0401087bf09ea00d40998010807700342a885230006130436487e90ac6035c01d80810dbe185c452892109f222ea01dc00d0aa2148c2b1843d0e62000c32988c301260abc06b8319078203d408482b5059a05c408f823f016200f445d860509ea1024008803a807b00342a885230ac6111c0c284c10d9218ec305867100421fcc27c86e0806700340018295063223ac05988c30dca0c84389400180021024128880310f100060068007003e)) (q (ReplayFast.packedGroup 4 0x340008005098e001c0018523025a097c0d88229007e07fc29c81d90146024c2b7816110a5000e0068007000a0004015800d0a46131c0fa854d00061b2400482a90022080c00c83cf001500260c9836306b20092003c0050002002400680030c8e03fc263854d0632189c37280070e26003c06887a701ea21541e04007801a017429186c9061a190c003805b0a3e14941ba400f801a1c4c32380030dca017431380ff098e148c2a6856510a6045400f870b01b2195c43185db0bbe15c42c8853906fa05fa004c00d000a131c0018013002a0ebc320800b028a080c004400b801a010402181550c1500260068003000a07d400980150a46214c224844b0a9a024c27583af0c820004025800b072a031c00b800f00120c3402d86f70a4a01042b740178aba22fc06d855a802b0034001800503ea004c00084eb002a0aa400c4015828a012c005801f0c0e003e00780cd069603941a0400b809601840054013805a18da002c00d00060014009801501d6005a00ac001000a004c0a28193001a000c00a80178ce20f3c33582950cbd004e00280130d02000c1d78641001a000c37286b10526197a009c145001a000c00283af0c82153429184bf0d92004c34086710bee18c42b2830d0aa61bdc10b851f095603e4240824903b602342c985070b75) (ReplayFast.packedGroup 0 0x52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2423886 : (runProg 6 (evenMask 217) (s2423886,get4 s2423886 0) p2423886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  intro h26 h27 h28 h32 h56 h58 h60 h64 h93 h94 h96 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2423886 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z997,(R Z2274 u124 124),(R Z3906 u27 27)⟩,⟨(R Z298 u69 69),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u57 Z2503 57),(R Z3997 u126 126)⟩,⟨Z526,Z1756,(R u56 Z2764 56),(R Z4131 u127 127)⟩,⟨(R u96 Z787 96),Z2033,Z3384,(R u96 Z787 96)⟩⟩,⟨⟨(R u1 Z38 1),Z1078,Z2346,Z3928⟩,⟨(R u7 Z340 7),(R u125 (R u93 Z1493 93) 125),Z2594,(R Z4037 u27 27)⟩,⟨Z595,Z1831,(R u56 Z2808 56),(R Z4156 u126 126)⟩,⟨(R u65 Z843 65),(R (R Z2143 u58 58) u170 170),Z3604,(R u65 Z843 65)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1135 7),Z2386,Z3952⟩,⟨(R (R Z436 u89 89) u105 105),(R u96 Z1641 96),(R u56 Z2653 56),Z4086⟩,⟨Z682,(R u101 Z1890 101),(R u57 Z2922 57),Z682⟩,⟨(R u26 Z884 26),(R (R Z2222 u105 105) u123 123),Z3668,(R u26 Z884 26)⟩⟩,⟨⟨Z178,(R u56 Z1198 56),(R (R Z2461 u64 64) u176 176),Z3974⟩,⟨Z467,Z1712,Z2677,Z4107⟩,⟨(R u7 Z725 7),Z1957,Z3231,(R u7 Z725 7)⟩,⟨Z947,(R u60 Z2240 60),Z3769,Z947⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1008,Z2329,Z3914⟩,⟨(R u7 Z312 7),(R Z1388 u89 89),Z2560,Z4004⟩,⟨Z538,Z1763,(R u56 Z2768 56),Z4135⟩,⟨(R u96 Z796 96),(R Z2061 u120 120),Z3424,(R u96 Z796 96)⟩⟩,⟨⟨(R u65 Z63 65),Z1094,Z2353,(R Z3936 u126 126)⟩,⟨(R u71 Z363 71),(R u26 Z1519 26),(R Z2618 u179 179),(R Z4042 u27 27)⟩,⟨Z599,(R Z1844 u164 164),Z2817,(R (R Z4167 u126 126) u127 127)⟩,⟨(R u26 Z866 26),(R (R Z2167 u105 105) u122 122),Z3632,(R u26 Z866 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1146 7),Z2394,(R Z3959 u127 127)⟩,⟨(R u26 Z446 26),(R u96 (R Z1654 u94 94) 96),Z2657,Z4090⟩,⟨Z691,(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z691⟩,⟨Z902,Z2227,Z3696,Z902⟩⟩,⟨⟨Z183,(R u96 Z1210 96),Z2478,Z3980⟩,⟨Z479,Z1728,(R (R Z2695 u120 120) u124 124),Z4114⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R u71 Z746 71)⟩,⟨Z956,Z2250,Z3854,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1021,Z2336,Z3920⟩,⟨(R u71 Z322 71),(R (R Z1393 u89 89) u123 123),(R (R Z2567 u58 58) u178 178),Z4008⟩,⟨(R (R Z569 u28 28) u140 140),Z1788,Z2773,Z4141⟩,⟨Z802,(R u57 Z2076 57),Z3475,Z802⟩⟩,⟨⟨(R u65 Z67 65),Z1112,Z2370,Z3940⟩,⟨Z387,(R (R (R Z1574 u27 27) u29 29) u32 32),(R Z2643 u113 113),(R (R Z4048 u27 27) u126 126)⟩,⟨(R u93 Z631 93),Z1866,(R u56 Z2862 56),(R u93 Z631 93)⟩,⟨(R u26 Z875 26),(R Z2191 u171 171),Z3641,(R u26 Z875 26)⟩⟩,⟨⟨Z153,(R u71 Z1167 71),Z2415,Z3966⟩,⟨(R u26 Z452 26),(R u96 (R Z1658 u94 94) 96),(R u60 Z2661 60),Z4094⟩,⟨(R Z701 u94 94),(R u37 Z1913 37),(R u57 Z3010 57),(R Z701 u94 94)⟩,⟨(R Z911 u90 90),Z2232,Z3743,(R Z911 u90 90)⟩⟩,⟨⟨Z187,(R u96 Z1222 96),Z2484,Z3987⟩,⟨(R Z490 u90 90),Z1735,(R u37 Z2706 37),Z4118⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),Z3321,Z758⟩,⟨Z966,Z2256,Z3896,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1051 93),Z2342,Z3924⟩,⟨(R u71 Z332 71),(R u96 Z1437 96),(R (R Z2589 u113 113) u122 122),Z4012⟩,⟨Z577,Z1814,(R (R (R Z2801 u117 117) u120 120) u126 126),Z4148⟩,⟨(R u1 Z814 1),Z2135,Z3519,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1126 u94 94),(R (R Z2379 u109 109) u126 126),Z3947⟩,⟨(R Z410 u137 137),(R u96 Z1584 96),(R u56 Z2648 56),Z4082⟩,⟨Z664,(R u37 Z1874 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z664⟩,⟨(R u26 Z879 26),(R (R Z2217 u105 105) u123 123),Z3661,(R u26 Z879 26)⟩⟩,⟨⟨Z159,(R u56 Z1186 56),Z2439,Z3970⟩,⟨(R u26 Z456 26),(R u37 (R u1 Z1677 1) 37),(R u60 (R u56 Z2665 56) 60),(R Z4102 u127 127)⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z710 7)⟩,⟨Z924,Z2236,Z3753,Z924⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1245 26) 57),(R u57 Z2490 57),Z3991⟩,⟨Z500,Z1752,(R u56 Z2755 56),Z4122⟩,⟨Z771,(R u56 Z2028 56),Z3327,Z771⟩,⟨(R (R Z992 u28 28) u148 148),Z2264,Z3900,(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z999,(R Z2275 u124 124),Z3911⟩,⟨(R u7 Z303 7),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2511,(R Z3998 u127 127)⟩,⟨Z529,Z1757,(R u56 Z2765 56),Z4132⟩,⟨(R u96 Z790 96),Z2048,Z3385,(R u96 Z790 96)⟩⟩,⟨⟨(R u1 Z39 1),Z1087,Z2348,Z3929⟩,⟨(R u7 Z341 7),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2606,(R Z4038 u27 27)⟩,⟨Z596,(R Z1839 u164 164),(R u56 Z2811 56),(R Z4157 u127 127)⟩,⟨(R u65 Z849 65),Z2156,Z3610,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1137 7),Z2388,Z3953⟩,⟨Z440,(R u96 Z1649 96),(R u56 Z2654 56),Z4087⟩,⟨Z685,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u57 Z2926 57),Z685⟩,⟨Z891,Z2223,Z3670,Z891⟩⟩,⟨⟨Z179,(R u56 Z1201 56),Z2464,Z3975⟩,⟨Z470,Z1724,Z2683,Z4108⟩,⟨(R u71 Z739 71),Z1958,(R (R (R Z3232 u61 61) u64 64) u191 191),(R u71 Z739 71)⟩,⟨Z948,Z2241,Z3773,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1009,Z2330,Z3915⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R Z1389 u89 89) u123 123),(R (R Z2562 u58 58) u178 178),Z4005⟩,⟨Z541,Z1765,(R u56 Z2769 56),(R Z4138 u126 126)⟩,⟨(R u96 Z798 96),(R u57 Z2067 57),Z3425,(R u96 Z798 96)⟩⟩,⟨⟨(R u65 Z64 65),Z1103,Z2354,(R Z3937 u127 127)⟩,⟨(R u71 Z365 71),Z1520,(R Z2619 u179 179),(R Z4043 u27 27)⟩,⟨(R (R Z620 u5 5) u29 29),Z1856,Z2824,(R (R Z620 u5 5) u29 29)⟩,⟨Z868,(R (R Z2168 u105 105) u122 122),Z3633,Z868⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1148 7),Z2401,Z3960⟩,⟨Z447,(R u96 (R Z1655 u94 94) 96),(R u60 (R u56 Z2658 56) 60),Z4091⟩,⟨Z693,(R u37 Z1908 37),(R u60 (R u57 Z3000 57) 60),Z693⟩,⟨Z903,Z2228,Z3701,Z903⟩⟩,⟨⟨Z184,(R u96 Z1213 96),Z2480,(R Z3982 u27 27)⟩,⟨Z481,Z1729,(R (R Z2698 u120 120) u124 124),Z4115⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),Z3317,(R u71 Z748 71)⟩,⟨Z958,Z2251,Z3866,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1022,Z2339,Z3921⟩,⟨(R u71 Z327 71),(R u96 Z1425 96),Z2583,Z4009⟩,⟨(R (R Z570 u28 28) u140 140),Z1791,Z2778,(R Z4145 u126 126)⟩,⟨(R u96 Z803 96),Z2086,Z3500,(R u96 Z803 96)⟩⟩,⟨⟨(R u65 Z68 65),Z1115,Z2373,Z3941⟩,⟨(R u1 Z392 1),(R u96 (R u93 Z1580 93) 96),(R (R Z2644 u113 113) u123 123),(R (R Z4049 u27 27) u127 127)⟩,⟨(R (R Z647 u69 69) u109 109),Z1867,(R u56 Z2863 56),(R (R Z647 u69 69) u109 109)⟩,⟨Z876,(R Z2193 u171 171),Z3644,Z876⟩⟩,⟨⟨Z155,(R u71 Z1174 71),(R (R Z2432 u109 109) u127 127),Z3967⟩,⟨Z453,Z1659,(R u60 Z2662 60),(R Z4099 u126 126)⟩,⟨(R Z702 u94 94),(R u101 Z1933 101),(R u57 Z3011 57),(R Z702 u94 94)⟩,⟨(R Z914 u90 90),(R u60 Z2233 60),Z3745,(R Z914 u90 90)⟩⟩,⟨⟨Z188,(R u96 Z1225 96),Z2485,Z3988⟩,⟨(R Z491 u90 90),Z1737,(R (R Z2722 u61 61) u181 181),Z4119⟩,⟨Z759,(R u101 (R u71 Z2000 71) 101),Z3322,Z759⟩,⟨Z969,Z2258,Z3897,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u93 Z1054 93),Z2343,Z3925⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1444 u90 90) u124 124),(R (R Z2591 u113 113) u122 122),(R Z4015 u126 126)⟩,⟨Z579,Z1817,(R (R (R Z2803 u117 117) u120 120) u126 126),(R Z4151 u126 126)⟩,⟨(R u1 Z823 1),(R (R Z2138 u58 58) u170 170),Z3545,(R u1 Z823 1)⟩⟩,⟨⟨Z87,(R Z1127 u94 94),(R (R Z2380 u109 109) u126 126),Z3948⟩,⟨(R u65 Z415 65),(R u96 Z1585 96),(R u60 Z2649 60),Z4083⟩,⟨Z668,(R u37 Z1882 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z668⟩,⟨Z880,(R Z2218 u105 105),Z3663,Z880⟩⟩,⟨⟨Z160,(R u56 Z1189 56),(R (R Z2456 u64 64) u176 176),Z3971⟩,⟨(R u26 Z457 26),(R u37 (R u1 Z1678 1) 37),(R u56 Z2666 56),Z4104⟩,⟨(R u7 Z713 7),(R u101 Z1938 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z713 7)⟩,⟨(R Z938 u27 27),(R u60 Z2237 60),Z3754,(R Z938 u27 27)⟩⟩,⟨⟨Z293,(R u26 Z1293 26),(R u57 Z2493 57),Z3992⟩,⟨(R Z519 u27 27),Z1753,(R u56 Z2757 56),Z4123⟩,⟨Z773,Z2029,Z3328,Z773⟩,⟨(R (R Z994 u28 28) u148 148),Z2267,Z3901,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1000,(R u37 Z2278 37),Z3912⟩,⟨(R u7 Z305 7),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2541,(R Z4000 u27 27)⟩,⟨Z531,Z1758,(R u56 Z2766 56),Z4133⟩,⟨(R u96 Z794 96),Z2055,Z3386,(R u96 Z794 96)⟩⟩,⟨⟨(R u1 Z44 1),Z1089,Z2349,Z3930⟩,⟨(R u7 Z343 7),(R u26 Z1517 26),(R Z2615 u179 179),(R Z4040 u27 27)⟩,⟨Z597,(R Z1842 u164 164),(R u56 Z2813 56),(R Z4160 u126 126)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2164 u105 105) u122 122),Z3611,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1139 7),Z2389,Z3955⟩,⟨(R u26 Z443 26),(R u96 Z1650 96),(R u60 Z2655 60),Z4088⟩,⟨Z687,Z1905,(R u57 Z2927 57),Z687⟩,⟨Z894,Z2224,Z3689,Z894⟩⟩,⟨⟨Z181,(R Z1203 u32 32),Z2473,(R Z3978 u126 126)⟩,⟨Z473,Z1726,Z2689,(R Z4112 u126 126)⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3233 u61 61) u64 64) u191 191),(R u71 Z742 71)⟩,⟨Z952,(R u60 Z2242 60),Z3810,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1017,Z2332,Z3916⟩,⟨(R u71 Z320 71),(R (R Z1390 u89 89) u123 123),(R (R Z2563 u58 58) u178 178),Z4006⟩,⟨Z546,Z1773,Z2770,(R Z4139 u127 127)⟩,⟨(R u96 Z800 96),(R u57 Z2070 57),Z3443,(R u96 Z800 96)⟩⟩,⟨⟨(R u65 Z65 65),Z1105,Z2366,(R Z3938 u127 127)⟩,⟨(R u71 Z367 71),(R (R Z1524 u29 29) u32 32),(R (R Z2641 u113 113) u123 123),(R Z4044 u27 27)⟩,⟨Z626,Z1858,(R (R (R Z2853 u117 117) u120 120) u127 127),Z626⟩,⟨(R u26 Z869 26),(R Z2169 u122 122),Z3635,(R u26 Z869 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1149 7),Z2404,Z3961⟩,⟨(R u26 Z450 26),(R u96 (R Z1656 u94 94) 96),(R u56 Z2659 56),Z4092⟩,⟨Z696,(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60),Z696⟩,⟨Z906,(R u60 Z2229 60),Z3706,Z906⟩⟩,⟨⟨Z185,(R u96 Z1219 96),Z2482,Z3985⟩,⟨Z484,Z1732,(R (R Z2699 u120 120) u124 124),Z4116⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1988 71) 101),Z3318,(R u71 Z749 71)⟩,⟨Z961,Z2253,Z3868,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1044 u5 5) u29 29),Z2340,Z3922⟩,⟨(R u71 Z330 71),(R u96 Z1426 96),Z2586,Z4010⟩,⟨(R (R Z571 u28 28) u140 140),Z1799,Z2798,(R Z4146 u127 127)⟩,⟨(R u96 Z804 96),Z2117,Z3501,(R u96 Z804 96)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1123 u94 94),(R (R Z2376 u109 109) u126 126),(R Z3943 u27 27)⟩,⟨(R u1 Z396 1),(R u96 (R u93 Z1581 93) 96),(R (R Z2646 u113 113) u123 123),Z4079⟩,⟨Z652,Z1868,(R (R (R u56 Z2880 56) u64 64) u184 184),Z652⟩,⟨Z877,(R Z2194 u171 171),Z3645,Z877⟩⟩,⟨⟨Z156,Z1177,Z2435,Z3968⟩,⟨(R u26 Z454 26),(R u37 (R u1 Z1666 1) 37),Z2663,(R Z4100 u126 126)⟩,⟨(R Z703 u94 94),(R u101 Z1934 101),(R u57 Z3013 57),(R Z703 u94 94)⟩,⟨Z917,Z2234,Z3746,Z917⟩⟩,⟨⟨Z190,(R Z1231 u120 120),Z2486,Z3989⟩,⟨Z493,Z1749,Z2753,Z4120⟩,⟨Z765,(R u56 Z2023 56),Z3324,Z765⟩,⟨Z970,Z2260,Z3898,Z970⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1072 u69 69) u117 117),Z2344,Z3926⟩,⟨Z334,(R u93 Z1487 93),(R (R Z2592 u113 113) u122 122),(R Z4016 u127 127)⟩,⟨Z586,Z1818,Z2806,(R Z4152 u127 127)⟩,⟨(R Z833 u145 145),(R (R Z2140 u58 58) u170 170),Z3601,(R Z833 u145 145)⟩⟩,⟨⟨Z88,(R Z1128 u94 94),Z2382,Z3950⟩,⟨(R u65 Z418 65),(R u93 Z1590 93),Z2650,Z4084⟩,⟨Z679,(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57),Z679⟩,⟨(R u26 Z881 26),(R (R Z2219 u105 105) u123 123),Z3665,(R u26 Z881 26)⟩⟩,⟨⟨Z161,Z1194,(R (R Z2458 u64 64) u176 176),Z3972⟩,⟨(R u26 Z459 26),(R u101 (R u65 Z1692 65) 101),(R u60 Z2667 60),Z4105⟩,⟨(R u7 Z714 7),(R u101 Z1939 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z714 7)⟩,⟨(R Z943 u27 27),Z2238,Z3756,(R Z943 u27 27)⟩⟩,⟨⟨(R Z295 u69 69),(R u26 Z1305 26),(R u57 Z2497 57),Z3993⟩,⟨Z522,Z1754,Z2758,(R Z4129 u126 126)⟩,⟨Z776,(R u56 Z2030 56),Z3359,Z776⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2270 u124 124),Z3902,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1002,(R (R Z2299 u61 61) u173 173),Z3913⟩,⟨(R u7 Z311 7),Z1384,Z2551,Z4003⟩,⟨Z535,Z1761,(R u56 Z2767 56),Z4134⟩,⟨Z795,(R Z2060 u120 120),Z3390,Z795⟩⟩,⟨⟨(R u1 Z45 1),Z1091,Z2351,(R Z3935 u126 126)⟩,⟨(R u7 Z344 7),(R u26 Z1518 26),(R Z2616 u179 179),(R Z4041 u27 27)⟩,⟨Z598,(R Z1843 u164 164),(R u56 Z2815 56),(R Z4161 u127 127)⟩,⟨Z864,(R (R Z2166 u105 105) u122 122),Z3613,Z864⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1143 7),Z2392,(R Z3958 u126 126)⟩,⟨Z444,(R u96 (R Z1653 u94 94) 96),(R u60 Z2656 60),Z4089⟩,⟨Z689,(R u37 Z1906 37),(R u57 Z2928 57),Z689⟩,⟨Z897,(R u60 Z2226 60),Z3691,Z897⟩⟩,⟨⟨Z182,Z1209,Z2475,(R Z3979 u127 127)⟩,⟨Z477,Z1727,(R (R Z2694 u120 120) u124 124),(R Z4113 u127 127)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3234 u61 61) u64 64) u191 191),(R u71 Z745 71)⟩,⟨Z954,(R u60 Z2243 60),Z3823,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1020,Z2335,Z3918⟩,⟨(R u71 Z321 71),(R (R Z1391 u89 89) u123 123),(R (R Z2565 u58 58) u178 178),Z4007⟩,⟨(R Z568 u140 140),Z1787,Z2771,Z4140⟩,⟨(R u96 Z801 96),(R u57 Z2074 57),Z3469,(R u96 Z801 96)⟩⟩,⟨⟨(R u65 Z66 65),Z1108,Z2368,Z3939⟩,⟨Z386,Z1553,(R (R Z2642 u113 113) u123 123),(R Z4045 u27 27)⟩,⟨(R u93 Z628 93),Z1865,(R (R (R Z2856 u117 117) u120 120) u127 127),(R u93 Z628 93)⟩,⟨(R u26 Z873 26),Z2170,Z3639,(R u26 Z873 26)⟩⟩,⟨⟨Z141,(R u71 Z1161 71),Z2406,(R Z3963 u27 27)⟩,⟨Z451,(R u96 Z1657 96),(R u56 Z2660 56),Z4093⟩,⟨(R Z699 u94 94),(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60),(R Z699 u94 94)⟩,⟨Z909,(R u60 Z2231 60),Z3742,Z909⟩⟩,⟨⟨Z186,Z1220,Z2483,Z3986⟩,⟨(R Z487 u90 90),Z1734,(R u37 Z2703 37),Z4117⟩,⟨Z754,(R u101 (R u71 Z1997 71) 101),Z3319,Z754⟩,⟨Z964,Z2254,Z3895,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1050,Z2341,Z3923⟩,⟨(R u71 Z331 71),Z1428,(R (R Z2588 u113 113) u122 122),Z4011⟩,⟨(R (R Z572 u28 28) u140 140),Z1813,(R (R (R Z2800 u117 117) u120 120) u126 126),Z4147⟩,⟨Z811,Z2122,Z3505,Z811⟩⟩,⟨⟨(R u65 Z70 65),(R Z1124 u94 94),(R (R Z2378 u109 109) u126 126),Z3946⟩,⟨(R u1 Z402 1),(R u96 (R u93 Z1582 93) 96),Z2647,Z4080⟩,⟨Z653,Z1869,(R (R (R u56 Z2881 56) u64 64) u184 184),Z653⟩,⟨(R u26 Z878 26),(R Z2195 u171 171),Z3651,(R u26 Z878 26)⟩⟩,⟨⟨Z158,Z1182,Z2437,Z3969⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u60 (R u56 Z2664 56) 60),(R Z4101 u127 127)⟩,⟨(R Z704 u94 94),(R u101 Z1936 101),Z3178,(R Z704 u94 94)⟩,⟨Z921,(R u60 Z2235 60),Z3752,Z921⟩⟩,⟨⟨Z287,(R u57 (R u26 Z1244 26) 57),Z2487,Z3990⟩,⟨Z497,Z1750,(R u56 Z2754 56),Z4121⟩,⟨Z769,(R u56 Z2025 56),Z3325,Z769⟩,⟨Z976,Z2262,Z3899,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1076,Z2345,Z3927⟩,⟨(R u7 Z339 7),(R u125 (R u93 Z1489 93) 125),(R Z2593 u122 122),(R Z4036 u27 27)⟩,⟨Z593,Z1822,(R u56 Z2807 56),Z4153⟩,⟨(R u65 Z840 65),(R (R Z2141 u58 58) u170 170),Z3603,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1129,Z2385,Z3951⟩,⟨(R u65 Z424 65),(R u96 Z1639 96),(R u60 (R u56 Z2652 56) 60),Z4085⟩,⟨Z680,(R u101 Z1889 101),(R u57 Z2921 57),Z680⟩,⟨(R u26 Z882 26),(R (R Z2220 u105 105) u123 123),Z3666,(R u26 Z882 26)⟩⟩,⟨⟨Z163,(R u56 Z1195 56),(R (R Z2460 u64 64) u176 176),Z3973⟩,⟨(R u26 Z460 26),(R u101 (R u65 Z1698 65) 101),Z2676,Z4106⟩,⟨(R u7 Z722 7),(R u101 Z1940 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z722 7)⟩,⟨Z945,(R u60 Z2239 60),Z3757,Z945⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u57 Z2499 57),Z3994⟩,⟨Z525,Z1755,Z2762,(R Z4130 u127 127)⟩,⟨(R Z782 u32 32),(R u56 Z2031 56),Z3382,(R Z782 u32 32)⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2273 u124 124),(R Z3905 u27 27),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2423886 ok2423886)
