import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2465784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564659515436) (lf 155653) (lf 155653)) (lf 6778298373) (lf 128107668906181) (lf 1080992019110461640)) (node (lf 2214731785) (lf 1342130966160048171) (lf 48384216547396) (lf 508966138500743216)) (node (lf 100615985504407) (lf 132504104607917) (lf 15101288661) (lf 572024230804963390)) (node (lf 14966595743) (lf 69823216672799) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 7315497029) (lf 62129722712109)) (node (lf 3025491222364862709779) (lf 97318390292645) (lf 9076798002144061571270) (lf 974947)) (node (lf 396330512580509704) (lf 1466531) (lf 53332690001951) (lf 3162371)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 61029942616135) (lf 3244369))) (node (node (node (lf 40134926082057) (lf 125358553464916) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298467) (lf 53331750363153) (lf 1080994218401956012)) (node (lf 46730922074117) (lf 11879702699) (lf 5973401625) (lf 2023603)) (node (lf 1270031589472165906) (lf 135801968320663) (lf 1144037465621479582) (lf 3244303)) (node (lf 123705863938193) (lf 125908377215173) (lf 9076870067985174806694) (lf 3162479))) (node (node (node (lf 86321394720901) (lf 139653278580836) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824421) (lf 1080987069898653840) (lf 140203907735783)) (node (lf 954848892909928580) (lf 62126769446953) (lf 119311441666201) (lf 7986667575)) (node (lf 88521223397517) (lf 1458346) (lf 17248821409) (lf 3326241)) (node (lf 1351717) (lf 15436677319) (lf 7047258153) (lf 1245208)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 8560262138234951729288) (lf 1080992018976014504)) (node (lf 5436088337) (lf 129204227498147) (lf 14564368581) (lf 132507192074417)) (node (lf 118209782145171) (lf 132503030800529) (lf 15101239453) (lf 1153061708850118878)) (node (lf 999887088878043286) (lf 1581121) (lf 486445941139456036) (lf 3293509))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 1679557) (lf 62129722466349)) (node (lf 10403111059) (lf 1062946280693907620) (lf 9076798002144061472918) (lf 1007699)) (node (lf 88520954929289) (lf 303125) (lf 69825364418591) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 55530505183301) (lf 4353927054535982596134) (lf 3342675))) (node (node (node (lf 84122371432581) (lf 139652204838996) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981128999074) (lf 12396716465226405969936) (lf 62129856929895)) (node (lf 5704491029) (lf 16040452267) (lf 5973385289) (lf 1108019663920054450)) (node (lf 10537361555) (lf 9076626847213796245654) (lf 53332622901328) (lf 3178773)) (node (lf 123708011454617) (lf 125907840311429) (lf 57731273498697) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 1966192) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 5704933395) (lf 140203773485231)) (node (lf 47830433718291) (lf 91882494582086001678942224) (lf 123709622395033) (lf 16577781975)) (node (lf 720662262378037388) (lf 11946770586) (lf 7181475939) (lf 3326247)) (node (lf 3020202019) (lf 40136939708425) (lf 62129453998121) (lf 1277980)))) (node (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 774711505958748292) (lf 181426532859980) (lf 7449960491)) (node (lf 10805715081) (lf 15771984035) (lf 52232641372183) (lf 132506789224625)) (node (lf 963870386419851410) (lf 450611) (lf 123159933780124) (lf 140204243271902)) (node (lf 35736342749209) (lf 4362477601) (lf 130307766132933) (lf 3260743))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 10847144912193109418018) (lf 1679501) (lf 132507057873125)) (node (lf 46730922074131) (lf 1062946280693858444) (lf 48934106603593) (lf 679987)) (node (lf 119309428072601) (lf 34638307680279) (lf 140202833862875) (lf 3326211)) (node (lf 123705863954589) (lf 55531042086981) (lf 135805726957799) (lf 3277151))) (node (node (node (lf 110511187370117) (lf 131955757547606) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 132505178579089) (lf 69826572574767)) (node (lf 117108257235091) (lf 26941189365801) (lf 53332287234073) (lf 974951)) (node (lf 14698111123) (lf 106115288719513) (lf 436900846807679008) (lf 3277079)) (node (lf 6644080675) (lf 1026937276964839556) (lf 62129454243881) (lf 3219847))) (node (node (lf 385041) (lf 97318121808009) (lf 14430150867) (lf 1144046262788374702)) (node (lf 47832446984211) (lf 132503030849709) (lf 6376087635) (lf 8523833435)) (node (lf 6375612447) (lf 368669) (lf 15504023779) (lf 3195197)) (node (lf 24741763391493) (lf 3837319128084159971396) (lf 128108608659625) (lf 105564391079976)))) (node (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 15705260236) (lf 16040943787)) (node (lf 7674638256168252833928) (lf 3288703013) (lf 4353854988144777674774) (lf 9445818464107209818288)) (node (lf 18143619768329) (lf 3691405331) (lf 53332690034775) (lf 141303419248833)) (node (lf 53328528777241) (lf 106115221553312) (lf 9003056068993060733092) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 1638472) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 62127843418185) (lf 132507057823917)) (node (lf 15944596496389) (lf 4228243499) (lf 6510288983) (lf 2007251)) (node (lf 7969822190145161576596) (lf 531458844581576726) (lf 140202699612375) (lf 3227913)) (node (lf 88521223381137) (lf 11953940565911115702276) (lf 9076870068535266394278) (lf 3195245))) (node (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372964) (lf 132506252353681) (lf 13503521126143666995246)) (node (lf 117108257235077) (lf 26941055115281) (lf 119311441764553) (lf 8523800663)) (node (lf 1946378261) (lf 105565532897432) (lf 17248821471) (lf 3326235)) (node (lf 11476967587) (lf 179227241021511) (lf 7584161893) (lf 109961363914776))) (node (node (lf 1433759) (lf 8560081976655523119240) (lf 14430134419) (lf 62129722499121)) (node (lf 10256777044239291965458) (lf 106114751766697) (lf 1794259) (lf 69827243532351)) (node (lf 6375596055) (lf 69823350956087) (lf 15504007331) (lf 3326269)) (node (lf 55528088969221) (lf 3837319128084159971336) (lf 132506789388489) (lf 123156577386536))))) (node (node (node (node (node (lf 141839281831940) (lf 116559775957036) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 8560262142083443769540) (lf 1080992019110461608)) (node (lf 3288473609) (lf 11745468587) (lf 48384216547348) (lf 141303419363565)) (node (lf 118208171548823) (lf 132503030833297) (lf 15101288605) (lf 572024230268092478)) (node (lf 10671579287) (lf 11732417495893667069982) (lf 57731139018789) (lf 3178821))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 14027432133) (lf 59930565189677)) (node (lf 10134659219) (lf 97318390292621) (lf 8191327264458147414166) (lf 974931)) (node (lf 396334361072549896) (lf 1466515) (lf 69825498701855) (lf 3187075)) (node (lf 53330676293657) (lf 1153027619828400288) (lf 61029808365639) (lf 3342673))) (node (node (node (lf 9740061028098951421956) (lf 126458065109076) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005875364007) (lf 62127843385361) (lf 1067481769849749676)) (node (lf 5704458261) (lf 11879702695) (lf 53332287332425) (lf 1859795)) (node (lf 1270064574955225115) (lf 828762948696850582) (lf 1144036915530088606) (lf 3260687)) (node (lf 123708011454621) (lf 117111478853765) (lf 1908841) (lf 3211631))) (node (node (node (lf 95117487743109) (lf 131956831289446) (lf 95117487743109) (lf 95117487743109)) (lf 101716168335525) (lf 1728595) (lf 132507192058031)) (node (lf 1237015) (lf 62125695639569) (lf 123709622493385) (lf 17114783975)) (node (lf 10805813403) (lf 1458330) (lf 9445746397715736690848) (lf 3211559)) (node (lf 24741763391523) (lf 15436792007) (lf 57731139051561) (lf 105563585773596)))) (node (node (node (node (lf 10872832132) (lf 131952938975276) (lf 10872832132) (lf 10872832132)) (lf 125905692598437) (lf 8560262142083443769480) (lf 1925227)) (node (lf 5436219409) (lf 15772000427) (lf 9002984002601856041108) (lf 141303419347177)) (node (lf 118209782210711) (lf 132504104607889) (lf 15101173917) (lf 140754603131118)) (node (lf 1318945) (lf 4362592305) (lf 468429893160960036) (lf 3342661))) (node (node (node (lf 13221666949) (lf 1572928) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 15906480325) (lf 59930162339885)) (node (lf 7748434236364146507923) (lf 8707655931444491223180) (lf 9076798001593970114710) (lf 1007667)) (node (lf 119307817394327) (lf 3355738132) (lf 12913153249393756520478) (lf 3260675)) (node (lf 87046201075363972919820304) (lf 55531042054213) (lf 4353900032388126785574) (lf 3162463))) (node (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 1035927981531652258) (lf 114912724066449) (lf 69826572574827)) (node (lf 5704425477) (lf 16040452263) (lf 48933972287513) (lf 16443547861)) (node (lf 14698127515) (lf 1107986675685179542) (lf 436900846807679008) (lf 3277077)) (node (lf 123708011454609) (lf 125908377182341) (lf 57731273498665) (lf 3342703))) (node (node (node (lf 112710479093893) (lf 139654083887216) (lf 112710479093893) (lf 112710479093893)) (lf 128104984289447) (lf 6107619411) (lf 140203773452463)) (node (lf 30238650343447) (lf 91882494649641645491191824) (lf 1008925627905638600) (lf 16577781943)) (node (lf 1302559) (lf 532525) (lf 6778806307) (lf 3260715)) (node (lf 55528357404707) (lf 44535120453641) (lf 7047028777) (lf 139648446742556)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 1026915284316102818) (lf 1794253) (lf 16040960235)) (node (lf 14026940553) (lf 1053937981860438178) (lf 4353854988144777773126) (lf 9445818464107210014928)) (node (lf 1253401) (lf 417827) (lf 119860996178076) (lf 141304358904033)) (node (lf 53328528793625) (lf 35738289045536) (lf 9003074085041039229124) (lf 3342663))) (node (node (node (lf 22541129293829) (lf 125357748158536) (lf 22541129293829) (lf 22541129293829)) (lf 96218610196643) (lf 15906480269) (lf 132507057873069)) (node (lf 1946329107) (lf 3288719399) (lf 5973401685) (lf 549504032302579762)) (node (lf 119309428007049) (lf 34638307581975) (lf 140202833862871) (lf 3350935)) (node (lf 106113677910169) (lf 55531042021381) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 1753174) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663433) (lf 132506252353737) (lf 69826438324327)) (node (lf 117108525670547) (lf 62125695688749) (lf 6510288921) (lf 974935)) (node (lf 981871590655615122) (lf 101717107875993) (lf 53332220182560) (lf 3326231)) (node (lf 6644097059) (lf 1630279) (lf 7047274569) (lf 3277179))) (node (node (lf 148437157003280) (lf 128104984289445) (lf 14698586323) (lf 1974385)) (node (lf 47832447049751) (lf 106114751783081) (lf 8255168603) (lf 1702429936633856090)) (node (lf 2080595991) (lf 173727132516380) (lf 15772459235) (lf 3244349)) (node (lf 55528357437477) (lf 3246987285079943315464) (lf 132506789404873) (lf 109962437656616)))) (node (node (node (node (lf 9463472261) (lf 126456051843126) (lf 9463472261) (lf 9463472261)) (lf 25841275035683) (lf 1679437) (lf 1071986469458690218)) (node (lf 1204243) (lf 7315267629) (lf 122610110881943) (lf 9445818464106941382832)) (node (lf 18143619751945) (lf 1499315) (lf 69825498701915) (lf 141304291786976)) (node (lf 35736342732817) (lf 140750441873584) (lf 9003074083391570215076) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 139651399532616) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 62128917192781) (lf 132507057627309)) (node (lf 1946361877) (lf 4228243495) (lf 53332287348761) (lf 2007219)) (node (lf 7969822186296669536392) (lf 531454995955236886) (lf 140202699579551) (lf 3326217)) (node (lf 106113677893785) (lf 117111747322053) (lf 8781695141208057757862) (lf 3244397))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 468396903785332744) (lf 1080987069898653896) (lf 13503584177088541573166)) (node (lf 117108525670533) (lf 62125695672361) (lf 119311441764505) (lf 8523800631)) (node (lf 2214830101) (lf 101717040758936) (lf 15101321377) (lf 3178785)) (node (lf 12013838499) (lf 179227241136199) (lf 62129454227529) (lf 116558433779736))) (node (node (lf 11678236816) (lf 8560118005452542083208) (lf 14698569875) (lf 508967238281003088)) (node (lf 87421443301523) (lf 97318390276241) (lf 1794203) (lf 69826438225983)) (node (lf 6375858207) (lf 69823350956079) (lf 15772442787) (lf 3211583)) (node (lf 3020201989) (lf 3837319128084159954952) (lf 132506789388457) (lf 125355600674856))))) (node (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 7969930299079227113608) (lf 1049465172316979368)) (node (lf 5435957257) (lf 129204361732267) (lf 396363501956268052) (lf 132507192107185)) (node (lf 118209782161559) (lf 106114751733905) (lf 14698586269) (lf 572022031244836926)) (node (lf 14966579355) (lf 11732696719620923834398) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 11074117765) (lf 125357211287616) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 1712333) (lf 62129722662989)) (node (lf 10403094675) (lf 130304007577765) (lf 9076798002144061571222) (lf 974899)) (node (lf 396334361072533512) (lf 417829) (lf 69825364451415) (lf 3195139)) (node (lf 53330676293649) (lf 1613893) (lf 61029808136231) (lf 3227987))) (node (node (node (lf 9740205143287027277828) (lf 131955623329876) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 819750800968704162) (lf 62128917192721) (lf 1080994217999302828)) (node (lf 1946329093) (lf 16040468655) (lf 6510288981) (lf 1859763)) (node (lf 1270064574955216914) (lf 1107986675685277862) (lf 1843297) (lf 3293455)) (node (lf 106113677861009) (lf 125907571875973) (lf 62129454243941) (lf 3244399))) (node (node (node (lf 95118293082253) (lf 1884262) (lf 95118293082253) (lf 95118293082253)) (lf 92919941079177) (lf 5839167571) (lf 140203907735727)) (node (lf 17044108140563) (lf 62126769446929) (lf 123709622493337) (lf 17114783959)) (node (lf 10537361557) (lf 1392794) (lf 1859683) (lf 3227943)) (node (lf 2751766563) (lf 1646665) (lf 7584161865) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 1409068) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 8560262142083443753096) (lf 7449976939)) (node (lf 2951695242168969035784) (lf 11745452195) (lf 1761367) (lf 141303419314385)) (node (lf 819742003801809042) (lf 8855234388183685070992) (lf 14295867549) (lf 140754603131102)) (node (lf 18144022470681) (lf 4362592289) (lf 486445941139210276) (lf 3211591))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 10846928735012546469922) (lf 13758931085) (lf 13429734148749316948012)) (node (lf 1220629) (lf 1062946280693907596) (lf 1777753) (lf 811091)) (node (lf 119307280507017) (lf 1499191) (lf 12913288357382577635358) (lf 3285391)) (node (lf 88521357631641) (lf 46734143692805) (lf 4353927054535982366758) (lf 3211615))) (node (node (node (lf 110510650499205) (lf 125358687682646) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 132506252353741) (lf 69826572574823)) (node (lf 83418980732527781374738436) (lf 1071953480082866342) (lf 5973385241) (lf 2023543)) (node (lf 10671579283) (lf 1107986125593821334) (lf 53332622901280) (lf 3211543)) (node (lf 8264866511433774596240) (lf 954875284611965060) (lf 7584161895) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 2080894) (lf 112711552966797) (lf 112711552966797)) (lf 101716168335497) (lf 5839151123) (lf 1144046262788374758)) (node (lf 47830836387863) (lf 97318524526761) (lf 1008925627771322520) (lf 16577650871)) (node (lf 2214846487) (lf 532509) (lf 7181492323) (lf 3178801)) (node (lf 6778298403) (lf 57729259986953) (lf 132506789404901) (lf 94569274638376)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 1026913085091496068) (lf 1925325) (lf 15906726115)) (node (lf 11879587985) (lf 1417261) (lf 4353854988144777773078) (lf 9445818464107210014896)) (node (lf 18143619768341) (lf 417811) (lf 123159531061404) (lf 141304358904001)) (node (lf 53330676293663) (lf 106115288670369) (lf 9003074085041039229092) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 126457259802696) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 1712209) (lf 130307900350637)) (node (lf 46731190509587) (lf 4228259887) (lf 48934106603545) (lf 2023669)) (node (lf 6789122479188201341064) (lf 279253416822489110) (lf 123710025162911) (lf 3178761)) (node (lf 123705863954585) (lf 11953868503918762827780) (lf 131407143297191) (lf 3342687))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 123709085524113) (lf 69826438324271)) (node (lf 86321931657349) (lf 62125695688745) (lf 5973286937) (lf 974903)) (node (lf 1286173) (lf 106115288604825) (lf 15101321433) (lf 3195163)) (node (lf 3615787041520735256611) (lf 56630687899719) (lf 7047274537) (lf 92369177608216))) (node (node (lf 1302673) (lf 6789194545579406164104) (lf 14295916691) (lf 62129856946225)) (node (lf 10256632915856673923090) (lf 132503030849705) (lf 549490837693284378) (lf 2089087)) (node (lf 6375596059) (lf 35738356211759) (lf 15369789603) (lf 3277117)) (node (lf 2751766533) (lf 3837283095438648967176) (lf 132506789404841) (lf 116559507521576)))) (node (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 5436448837) (lf 1941613)) (node (lf 1543675923) (lf 3020201997) (lf 119311441649815) (lf 9445818463007429755056)) (node (lf 144128933447761928) (lf 12282388643) (lf 53332690034719) (lf 141304291786944)) (node (lf 53328528777233) (lf 140750441873568) (lf 9003074085041038983332) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 117661971955796) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 53331750395921) (lf 130307497500845)) (node (lf 46731190542357) (lf 7449468967) (lf 5973401673) (lf 2023651)) (node (lf 7969822190145161576584) (lf 531458844581478422) (lf 1144037465621479638) (lf 3162383)) (node (lf 123705863938201) (lf 125907840344261) (lf 9076843046387410583718) (lf 3309933))) (node (node (node (lf 900803498022609028) (lf 131956697071716) (lf 900803498022609028) (lf 900803498022609028)) (lf 468400752277372936) (lf 1008921229187940496) (lf 13503584176538450182190)) (node (lf 702645114753925252) (lf 62125695672337) (lf 123709622509769) (lf 7986798679)) (node (lf 144131132739452940) (lf 105565532782744) (lf 17248821465) (lf 3211553)) (node (lf 11476983971) (lf 127008023060679) (lf 62129454227497) (lf 117657945423896))) (node (node (lf 1187857) (lf 8560118009301034123400) (lf 1744981) (lf 508967238281003056)) (node (lf 100615582834835) (lf 132503030833321) (lf 14967070931) (lf 572024230805094494)) (node (lf 3468267126628559306774) (lf 69823350956063) (lf 1876069) (lf 3244351)) (node (lf 6778363941) (lf 128106595147973) (lf 128108474212521) (lf 126455112319016))))) (node (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (lf 3288604689) (lf 11611234467) (lf 48384216432660) (lf 141303419363561)) (node (lf 100615985488019) (lf 132504104607913) (lf 15101239501) (lf 141304358887647)) (node (lf 14966579351) (lf 11732696719070564040734) (lf 486445941139456068) (lf 3227973))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 15906513101) (lf 62129722662957)) (node (lf 12013707411) (lf 792728653582860428) (lf 9076770979996205891734) (lf 1007715)) (node (lf 101715094462613) (lf 417813) (lf 69825364451359) (lf 3227907)) (node (lf 87045020344130017658339344) (lf 46734412161093) (lf 4353927054535982596166) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 1736788) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1035923583082487970) (lf 12396644407632368042000) (lf 1957999)) (node (lf 46731190509573) (lf 11745452199) (lf 53332287332377) (lf 1728691)) (node (lf 10671595675) (lf 1107986675685277846) (lf 53332689952801) (lf 3326223)) (node (lf 123705863905425) (lf 125908377247941) (lf 7047274597) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 139653412798566) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402149) (lf 6107603027) (lf 140203773485287)) (node (lf 30238247673875) (lf 91880723694654925561987088) (lf 119311307448473) (lf 17114783927)) (node (lf 10537361549) (lf 11946770586) (lf 6913040483) (lf 3309863)) (node (lf 55528088969251) (lf 44535120453701) (lf 7584161833) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 876635) (lf 7315742819)) (node (lf 10805715085) (lf 15772016811) (lf 47834326425623) (lf 141303419314353)) (node (lf 963857191877664914) (lf 1466419) (lf 123159933780172) (lf 140754603065566)) (node (lf 53328528793629) (lf 35738356162593) (lf 130307497681093) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794660253730) (lf 1941709) (lf 13429720636300764741676)) (node (lf 1677893651) (lf 1062944631225090188) (lf 53332287348821) (lf 811059)) (node (lf 119309428007061) (lf 34638307680295) (lf 123710025195735) (lf 3293443)) (node (lf 106113677910173) (lf 55530236715013) (lf 4353927053985891008550) (lf 3244383))) (node (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 123709085556881) (lf 62129856897071)) (node (lf 86321931657363) (lf 1450033) (lf 6510288969) (lf 1040503)) (node (lf 14698143899) (lf 106115288719529) (lf 53332622835744) (lf 3227927)) (node (lf 2617548835) (lf 1026932878649892996) (lf 62129454243913) (lf 3187075))) (node (node (lf 918820095555379332) (lf 128105521160359) (lf 12470404365078758055954) (lf 1080995317913796782)) (node (lf 47832447000599) (lf 106114751783085) (lf 1794139) (lf 8523833451)) (node (lf 4228128799) (lf 4362444829) (lf 6913024035) (lf 3309873)) (node (lf 3020234789) (lf 44535120437257) (lf 128108608659657) (lf 100066832859176)))) (node (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102788) (lf 1925339) (lf 15906726059)) (node (lf 14027202705) (lf 7315234859) (lf 4353827965996922093590) (lf 8892402629997261095088)) (node (lf 13745439023113) (lf 3691405347) (lf 1826911) (lf 141304358772929)) (node (lf 18143888220177) (lf 141300197695665) (lf 8707908163813707907236) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 131954818023496) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 53331750395977) (lf 132507057823949)) (node (lf 5704425491) (lf 7449485359) (lf 53332287348809) (lf 2007267)) (node (lf 7969714099905612644488) (lf 531458844581576742) (lf 140202833862815) (lf 3211529)) (node (lf 123708011454623) (lf 11953940561512800755716) (lf 9076870068535266394310) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 1835104) (lf 110511187435657) (lf 110511187435657)) (lf 216195324652584968) (lf 132505178546321) (lf 69826438291503)) (node (lf 117108525703317) (lf 35737416605737) (lf 123709622509781) (lf 8523800679)) (node (lf 18143888236565) (lf 105565532897448) (lf 15101321425) (lf 3244315)) (node (lf 11208532131) (lf 179226167279687) (lf 57731273269289) (lf 100065759117336))) (node (node (lf 1433745) (lf 8560118009301034123428) (lf 14698602707) (lf 62129856716849)) (node (lf 10256777031044749778962) (lf 132504104607919) (lf 1827035) (lf 69827243663423)) (node (lf 4228112407) (lf 35738356211743) (lf 15772475619) (lf 3309885)) (node (lf 6778331173) (lf 3837319124235667931144) (lf 128108608430249) (lf 117659019165736)))) (node (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 7315529805) (lf 62129722712165)) (node (lf 1812111379) (lf 7315234853) (lf 122609976533143) (lf 1007735)) (node (lf 396334361072549908) (lf 12282388627) (lf 69825498701911) (lf 141303352131776)) (node (lf 35736342700049) (lf 140750441808032) (lf 1892455) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 123159530176596) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 62128917192777) (lf 1080994218402152620)) (node (lf 1677893637) (lf 7449600047) (lf 48934106505241) (lf 2023635)) (node (lf 7969822190145161560200) (lf 100617327796375) (lf 1008928926708973726) (lf 3211535)) (node (lf 106113677893777) (lf 112713432342661) (lf 9076870068535266164902) (lf 3342701))) (node (node (node (lf 900812294115631236) (lf 1867876) (lf 900812294115631236) (lf 900812294115631236)) (lf 468400752277356552) (lf 1080978823225868432) (lf 132507192090855)) (node (lf 954846693886673028) (lf 35737416572945) (lf 123709622509721) (lf 7986798647)) (node (lf 88521223397525) (lf 12013887643) (lf 17248821457) (lf 3244321)) (node (lf 8338730055520019054755) (lf 14362935495) (lf 7047258185) (lf 123155503644696))) (node (node (lf 5435957261) (lf 8560118009301034107016) (lf 46734814781461) (lf 508967238012370992)) (node (lf 118207768879251) (lf 106114751766673) (lf 14967070875) (lf 572024230805094462)) (node (lf 10805829787) (lf 69823216672815) (lf 59930162520133) (lf 3277119)) (node (lf 55528357404677) (lf 128106595147913) (lf 132506789159081) (lf 1376296))))))
set_option maxRecDepth 524288 in
private def p2465784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab250ec4cd143928961a883989447041409b4a2180b604fa50fc31b13b1240e18d8902943b030c4c14a1b8c72167250cc4670d652836506839e942f1b041b04a1582a60d8a509c35b074528461f789dc8a5314a429288a6941f11fc2404a0d85ee1c543ca814706ca0d8c3608321135e1c2a3adc75b00e50f9e2a483e70925282e10e81d4941301cc0d3875b8e7a1f3c3ad4a078dd22282502c63904161672501c2250c9a16b2254c3a513b9128e25186bf09512806061848293ff1c8c3c149fd81c600c409b49fb85aa0b8c4fcc3850eff1dfc03947438f8e1d0a4fbc4910b5527d622282e30cfd27ce141836493b7121c31c85f913b51f7e26284cd0fbd27c60fb880693df10bc28749ed86222222425c4c50966212a4f5c6d30daa205a4f4c30713cf0d541cc49e582aa144a4f1c6650e1d23b61b282ef05fe23b24f0c0c312d9277e018840a93bb1194259848093b70e942ce49d985160d8223fc6ad08fe162a2cbc20b0ae2165a4ebc347068a040447149d584720d124e9c69b0d3a274621786130831273e0dd81c90a21273601480e0939713e427b84a0939310a42128402938f1b1c25249c581aa04fa4e1c71711e12706299870c937f0e94201489783fa07bc3fd47fd912e17ac2e987fc912f225c3f949bd819225b2462c305118926ee082813c937313244b6459d8b3a1adc2cb49b788ca125a4dac4170a1d145621f86808a23145420985109243014c49049b3860e0e824d8c0e30a2e12924d7c619052526b61018287054d26ae35a86b70476198c2dc49a988d6146424947218f9e1c8400149a78d5a124a3c3c7cd0f0d2696159867c934703bc09049a180b609f24cfc0e702411ce63e68738933b05a427c84310a1d266e1a788ca9333129c25484770a811e7e3cf8410932f07dc2ee825e932b0c4419d499388820fe24c8c0c30249263e23284b1075612124c6c05b081125fe018897e93171aa4241498981d6039c394498783ee21f24c2c43f07f5260e19586b10905260628b84aa92ff086412e497d81de1b8419c497b87aa16aa173c2ff05de01ea0e0c2e7038201ca4bcc1990aa525de323869892eb13444b3495589a2255239fc73f00e525ce2b385a692e301b4157496f847a0d124b6c465090525ae2f6859492d302f44aa4967887e154a3ccc7990821259608284a68bb70eac2ed858c92c7086412c4961898e068c08f495f8192256a4aec58b0d5a12124adc4c312b30eac2434957820a0d1a4aac19912a1254e1d284868997132c4a8c0410249253e082894d86a60d1a4a5c5f10b2925260618484928f030c1954945825209d24a1c5ff0d39250611a8344927f0f1c2cd479b83e2097a396c4110e5a1e6a49ec06d056124ee02084d5024124e61e28598926f1a9c2c44935923a083413d85950b3210ac01083cc926717a421f83f8926304141a4492f8ae21ba41ee85ef0b79222636f8888925b17c413b492b8b9624a61128258924f08942eb825a842f0c6c1b142138426001c10b4925814a13ec0a9492386aa0e821c3c073070e1dfe3a187c70efd2486106827a8e93000c06687210f9e1d2248fc571078217bc2cc491d8d9608341e585989237040403d491986220ce248bc3790e010bd617a807a922b18c42b9859292270364245491180a20f0c20448af874a22ba487c137093e10123cac30b05ee01ea04ac095058a01ea391c7230f2a1042486c5670b11242e3e88724921311143404907810602041c94705830a13fc2a0470388ca125234fc7050d3e1c0a482c6a50d561c02481c8ef12030a0c1b048ff85e60e6247ec3c10b2523ee326867a91f30f7425548b1829222c247bc797082123d6373834691e7051c0c448f18a661b9438648ef86c623b60a3807a91d70c6c44948e98a3e1c02473c321051a0d82472c27d03ae09fa471c23900f523861b5880c91bf0bf4105827e91bb081413d48db8ae2164a46cc23d04f51e463e3879091af0f7437484a691ab1b2c1e0859891a708d418e834891a31b9c38548cf8daa2336188833688670a9c154843300dd232e11c834b86861b041a548c9846a0c741a148c785e608e413e48c585e601ea461c6270d01230636586c30aea22cc24548bf8dca129245ec3dd0b791d563e887549177189c2ec858c905322ec17c82fd105122ee4008307101522e627380d1027522de2628486916b159c2e3858a9167034400548af88ca22ba458c475015522be25984848ed71f1c3b548ad860e1a6a455c18502a522a63278649114f01cc208873f0fa21e5a452c3a50915228e23884a6914315c42f885b8913f147c2a6489d844a16a244dc4c11061226623884a0912f175441a489580e6011c39e87cf0e69224e0a3836291231b7c2d486af0675223e04982788e8f1e4c399c0730e661d1a446c1dd0495222e180839e9113089419b4887874a121243cc6df10f1221631c859488f711ec36448838ace22060f9858890ff17ec184827f01261a72394c00300e61c943e8873e8e4f000c394872690fb0c44195476d8006104439387cd0f311cc600187330e61070639e87cf0ed906c60e081b100f521ee2fa823d04f921e611285a90d5e0cda43bc22b0c9e16a243ac0f30a420ddc439c4950d620ce2438c43b0aa521be28c854c90c712e426987dc907f20f425c883e90bb218c42d85cd10b9218e2ec85c710c5) (q (ReplayFast.packedGroup 6 0xf5a184c2c706112da6100832a96cf0c0c5b2c00b0f870c843e14b638db62d8a184c1dd05250bd618482f496c70c441bc833896c30e942024b5986360d1a516c1f7145a2d625afc0ef023d2d761eb8b5b8f1e1e625acc1f70b152d562d485a704462d525abc11f136215325aac74707ad02e601a80b902492d4e35586fe96a30d441a283470486246a594c62316512d3e376810511452d3614881de96970c7418f800a969303b40748728968f07cc16d892a968b0c5c18c872496871b2c1e08b3f0b312d062998898967f1adc361848a967b19a43854b3b844a097259cc6d90a3e1bf2558c6d909262ac437e4b378596091259ac5870d5a1202599c10908f2235a598c4b512d92cbe0d0855291531a0433e8445087622a2596c4c709052cae2348484965315a44404b2782da05e42a64b25857a0adc12c4b23927605b42654b218f3215ac3934ac5866609723dec7a915e22b1445341f9876607e44ae42eb8ede0baa208c4110f792c7e0438124963b119c24046558caa1bfa58dc19301d6048a417c4d5105d2c6632586fe962f01041fc4b1581121a02589c11704b52bb62b58aec962315c42f78594910f02b44434b0f807a049247cc6e911f12c3632485a696172c24393879b806a1e6a584c1e3043a096253ac33714ea0ce2583c5750b352c1601a81f904bd2c0e034802e9603066408f4aff857a0972072c4cd0162039408f4afd8c4a187c2c2879f0e6211a4058848495f70b6412f4af98076065c0924af78da61c0a57ac2cf073d2bce0fb832a95e30e041bf873e95df07dc5174aed83ce1622575c177023d2ba601d819f02492b9e0ce855295371a0454d84450e7d2b9612c801104b92b8e020825a95c315bc2d5451d8a3a153256fc41d090d2b76170839295b7000c3bb4ad98876152256bcabb0e861ec44b6852a95ab10742a94ad3957614aa568c2cf04b12b3e16f819f07252b360c88179023d2b2e233851b09e9242e232846901f3242c07c4ac98e7e2a0c3924ac782de05c438041ab8eb606aa54dc6810cfa10ec54d4ac58ca21bfa561c6250f312b063c983da957f193436b86fc957b187c2b485889577119c2414ab98c96187c33e4ab7877a17bc2c94ab58326047a559c21901c60d324f8c1ef13e12ac61e986470b6d2abe1bd837d0e5d2ab62b385cb0b112aae07181209553184c3374aa7898e2a9605e84828a2b0b6c313851495470b143374aa18756162a54fc6470cf92a76220843715192a6e32587a8953315c4340867f0c3a191c2c985b7152f0e9454ac3d307e123a636c88e894731b5c51c4a938e5e1e3c1ec4a918dbe08942e585670b552a3e1d5895c951b146c29188a6951700ec0d08124951301042f4825e950f049408f803b1311028623480e701412a1601d82e304bd2a0e23484828bb7189c2ed4a8180e61f2432c4a7f8876229a53ec51707a6128a53dc6c3094129e602084d1126529d61108a7494ef145c3864a75843a2622539c21d03c6096a538c74707b510ae2cc859508560f32537c1f304bd29b637186670b6d29ae0c180a9022109b610c833b01c604dc136813894d30c6c1438203046a077c35e834494cf0d444f3839905de0b9c080834293cf0be44f3434386360d0c1a386eb06c20a1c123489b8646276420c430386460c0a052c0a506c51f763ee889b0fb11f7625e84d50fb9299626984cf0fb1298e25184a50dd20f82530c6cb0ae61b2252fc3230642002a52ec14b042d296e18983150e4d29660a7821694931f1c1b14a4780960262506c6c106c5259e28d851f0f3e1cb43a0873111ef15ac35947d38d96166a3e8c07b0f9f051c1b247cd827e04d426d81108b7716ec35e85be8f8f054400547c1855a1ee631984188f671c5450647ab899e259a3c0c6e114911de63c087788ed31e043b447618f021d823acc7810eb11d4e3c087528e771e0439d44118f661042039c7b300e5000e3d980028f131ecc3c4472b8f8e1caa237c7cd08dd1d963e687648e9f1f343a7478f8f9a1e3a3d4c7d111ed1c963e887248f4f1f443dc47858fa21e123b8c7d10ee11cf63e7873c8f4b1f3c3e0479d8f9e1eaa379c7d30de511be3d2846e8e8b1ea423747418f4e11ba208c79d082101ce3a280728e7b1cf4039472f8e8201ca001c72f00051cae395800287cf12dc1f34a0d948e28324fdc2e113f5275e1a989d694af0c6c1b048758dc221d24b4c4c312d12956259896c9107172c4414a49896a29224c8c4cd132121de36f8876948f0c0452345978be2165a488c4e7122124362e3890c93570c6c48048df8bf6237a463c34f118d247e2fa89aa911b1b2c48f484b858e223241fc84b107d26be16489ae924b05944924a53886a19fa528c7150741293e3268a4d8ace16a2525c6e907ba16da524c46501de12524c6c3dd13191d0e3a180729217000c485874c948f1c541cf4a458dce1c423bfc6ff0cfa0b543bf4a4388d21aca3bfc6fd0cfa05ec17183838efe0e0a520c0ef067528fe35e86b50b3528f611d82cc8e4b1c940014a3b809609d251cc64d0dfd282e112825a85030a045054a378d760d8251ac3ab0b1928ce262898294631abc2c44a2f8b1228b6357832a860705241b142f186060bc403d4a2b81c6086419d47c3850e0d82144c28903bd1e5e20886590f2e1f443e14a2986a20e72513c6ed02160d1a218c42f0862) (ReplayFast.packedGroup 6 0x21a240dc85b130e206a49fc2070c7a24fa3e0c7c1072532f631a8cbc8f83068c3f0463b855a18ec3e04cbd8c7a10620b2c165091532ee1e180db0915264e01f8992936b10544da4c0f81862da4607832a818303040fc4cb981622a0a3b1c7250ec608c265bc69b084e1a5265ac5df075613242424cb380d20ac2658c701057e1bf2657c28f06c132b60208812995718c42ca4ca983c22872653c283054d32960a583629947185c1b04ca183ea07943934c9f8c6e3276318841899370d441a34c9982da08843adc75b035129be48288888bc7178c5374c9786221b7c112833a8f7318ec3dc4c95851618cc32f861a99271b2c59f8592992323f41e084e7167d323e2ec867e991b0d5402a81348f7b1b6c3de4c4f80762f6a5dcc03d189d2d3617e8bb8814302c405046458af62d3231fc63f082a19125d1c51f17452dbe3568b6e98df0c444a345158bd21452627c4d113252b6636c8c4e90e71b8443944c389862b625c7c6dd171d2fa61068c6e917b0d3c45e4bb98bda2fa2534c6f1177124d61a98a689243248449a4bad85aa2eb25f7c63b17dd2fae2f78bea81430c640504c6985f631a2632c6c118c930ae2fe8c2a987b17f461e4c358e2a30d2645c6e713a92596376896492d715c44b54b4d86422d32565c6f115952ade2b88ab695ef12cc57b4c598dda31625fac5f317e929b62bb8a6c99131ad435e8027004a166a586c46708d21cc45864c8783ba091a586c7930f3e0f5c5864c858ba20b8412c4bd3807600d45e94c8386d6203a550c0e3031604e22e4c5670b922a82215c6b50d7a10aa048c09100bd3206145836698ff0f042454c7d81de12ec5804c7b887e173c1f84c7987aa20ea1d7c3af0402162a63bc063000a007c15083630132058c0a94c75893e126c2024a49864600240028a4898e7173c1ea8b8f971e125a638c6bd0d6a1652637c5fd078a30ac61c859c98db0c146164a3b860a28ea635c31b068931a61048a3a98cf1bb405448bd8dd608f42fb8c6711792d7628f851b16b924862fe892098cf1b1435e896e96e717c45b94c0f83da303a632c6c7067e12aa513ca2700f5318e18d89d498c31b1c25045c58c4e171262fc305009609fa62ec5cf0c9a305a62dc579046e16e262cc479021212aa62bc441034a154a62ac4410aa125ee2e4856712f5314e22083fa98a30ea41d7876c989f147c47486a90925313607189b69897008413a4c498212002a623c62703fa1712622c31f021d310e2458429079d310613b801f04f930fe17d804b041209fa4a0c31d128130ae02983c5080d02a60548c2a987b014c61dc20d04fd30e62138460986f0f742044c358cca1c2a619c6db15e21cfc29187008b8b159c2e28588949f1b5c5274107863e041c03d4c318ace17142d44107820e0d1a617c05b04fd30b602c827e9857060c0874c29863a09041a44c2780be04f2612c139003a04f2611c007048d308601083d08ff31fd43fc84af0fed2efe2f18bbe983f032405d87da983b0db44154c1b841a3066102800a982f0f5436c851f0b4e1a9c37e49178d9e245a2dfc6e90bee0f742df4c15808213440924c1381922952608c1f7062a02bc1954485890a1ab42c34c0f8b0a2bf42338484981b146c2a647418f321d0437786b2981710fc2a44b218ad22c82604c64d0b5122e607e88b8980f041437684db114530160ad85529807136c2454b518dd62d42600c7210f060ed246cc35311b12d061ee8b4097ff0d4c080813c97fb0ad42a9854d011605ec3974bfb8eca1cba5fcc2b7056616a21fac3fb07ea12f41ed4bf783da1c9a5f6c1bf17d92fd632f857714952fce32f85770b712fc61e98b9a97df0bf449e40fb81f604d25f6c1af00f52fae2b8892f166e292a5f4c5710c72082c2cb859505622f9e01386cb085a0f325f2c083010a1a025f1c01307712d3e1ee8b4e91fb1b2c47e4be1810a02042a84bdf862225f25eec3d509312f6e0d0812297b3088410e8728821b061c0864bd783c216625eac33b0b56038c1e984a6965b030c5964bd18dbe03bc25f83d517a12f4e5a2873e97a30cec3588496979f048405880c10e492b165628122979b2d1419d4bcb86f21b6c4664bc98ae215d41254bc78d7e122a5e2c18702212f0e018813e9783148428c88a6977f0eac5164bbd83ee16325ddc5dd03ee09625dcc5250db2193437e4bad8ba22eb25dbc6510c96229a5dac01d005209ea5d9c43f0b9e23ea5d8c2190b592ebe01f844317552eb6327867e81eb027407a4bab8b9e0f541fc49738b8a1b5c3268972949f17145274ba9887e15425d3c4a70942061c051810c974b28e435385a68cef19dc53f86ef0dfd2e8e1c9869f11d20654328864b0de229fc2a44ba183de097a5cfc4a713321b1c5134b9d87aa16b25c2cb850b252e563778b94973711942494b99920a0cda561c61f15852e5e3268a390d3e1bbc5464b958de2229a5b0c58b00622d825c9c0e309452e4601882cf04e92e3e35685a6971b15dc3644b8b81b2122c010813a97131bc437e4b878786244a53fc44514fd255605d8954955b07dc5564b85805a0f325c1c3d50b4d2e0621f85e90cfd2dfe313867c96fb0c141d14adb95b60dca5bdc2db151128b60618a2c96f31bec2a84b77885216725bac207041e002a5b9c5710b792dc6273848a96df1a8c23284690b562db63928b6b8f1a))) (q (q (ReplayFast.packedGroup 6 0x35661a582c706c1355e1708ba2955f0df428f8a5515ee153407a81a50e9e2aba0eec34d03ba0d826aac34d06c2354e16382469aa3147c57b4cef90a633bc423412f825e353e1a9823d1a9b1bac6354d4b813a1d2262ac19d18a9350e22085529a73148c2a6412f9056215c09784e709c20f942cf84ad065a044c43688471a72214a5cdc51f17352d6e28f88e915b227742a486ef0de20f6420e8b5a9a73147c2328af709260f643c987530a9a11940ca80f5090504be0978d1482670e342a6412f825e21b40aa859f095a211c1b584db1072214c28f8d051816341a097c47d09d60414099812f1a7e30a63758c288267350c09881331a7235263e188e09a731bac23e8d39095a35243ff4ad184322b426a4c47d1a3220e400585eb00d205a427d850f085200bc0f0820f141e217a6a3c1f7141f0eac507895a9a8b06542a64d4388fa13ac082831b0dd60d1a6a0c5bd0b7615dc6614d3f819e34f606a800a9a730c6c07e8149015631644ce48b1863603f44584d378dd6090c1a64c5982620d1a084c479021202ac3828c589a370c7c23c81091a3602aa69ac01f005a101a665c03102692e2e0a480aa8d9b041426d8b8b00150d0e35d86c5047a0d0c5a5404b8daa207402586d31a6a0d4442986cd199500ae01585989a6b1b540258d191a2a207418d8a57143e0d8c5b38903028e052c024806901aa1064212842918ee00ba699c0d5009206e409b4d2f83161eaa489c6cb1225012e02587e09a4f0db43f549138796244a67dc4290a1d31161e5820f0fa52cce0e281b300f529f62458021188529de09c813f0206015403d4a6d837201ea522c65d00061f224f5c0970d29237611a88dc93870834030802e93830354490c049027d234602b807a877f0d4c11e834a868717c4490410b8372240a025c6cd0216012c6938717068627041df43438096042c69383430226270c38b86cd13d608f41a7870d06960d1429b8c44905f1334417404b9a6e012c36a881c8097042c1a186cf02261b344368d2f1a2a14cc38886670cd606c468c8d1506362d9c481836300d2012c17d814b0132113c20c410b90ae042c69a88469033038c53e410b821634da1dfc6d10da6213a085ca450daa042c40c83430d9a29b2085c6d5103a1b341a18d27148a29dc11e83bf069e0d2c08588c511a22cca620c23d18822d2a599c399031620e43d5886894ef29141a186cd13d629b611e8cfa877f08f423884d916660f742fb84a10b7a29b429c857900160efc20c4a459056349c1a1811314ee1b5436886cd1a5e2074432823d0bea19842dd8d3b093e2912697c6d30da234ba53bc8571a4e34cc69c81a309a621a4366871f14ee20e269dc31b069934e61b683431a6e0f742fb8a6d1a0534de36888649a671b4c3688343022634be36689eb109e08f418d8d2f06c534c635285989a5f02a41a64d2d81c6344a1a1c3430ffd34ae4b4883886870d0c2668d329a1b07bc5bd4bd78bd6178441943438686211a596c50d08311a961e384188687349c36a86d106862cb440e886510be23444348bd70d4a02ec3f448d18e2a19844684bd790be1b5440e8d0d101a2d060aa8d2c965b1b5436986d10d9a1b2c40e88651a56214a45fc3c70c7a16721a1c7ff117e0d0c69384d51072133425686d30da21b3442388651682214a45fc3431a4e044c1ae8b2d117e20840618bd7103e1b5440886cd1a2224ea5ebc6d31046137436685330da2209c1ee84a10d721b0c45f882101861a9441285ef17ad22fe36988230a661b4441386cd08e2135c44c88bf07ba038c40f893b017614243f14b2d9a6634bc423434390ae34c43518343165a208269ac4d31a671a8c50043438346134c36a8d3102260d74470881d108e030c4d583429a6320ac697c6d508fa3074470881d1a5b287c6824d2b8ae211c4694c31b0d91349e367886c977f217c5df88469a4b05dc0914d2382f62ea2690c5710416166268fc0e31a3b08641a549f183ae09123f6c89713e21fb253bca771751043608684a0910b082c2b88884986f15c431c88fc877f014c1df8c369a371c14252416588e2059268cc8e11055345e31e820f0792167268acc1d0fd124b660d892c9a27030c4b04af38126025c13e46a58d4a2bca688c0e316b134363508d0c9a1f17742c44d0d8c4e17744404d0b882e3412684c80d0c7221a2683c865101a21a464ac577192934164238d038fd21434282841897af1a8c35280c312920cac1d28bd6929f1bb418d894e85cb0b941c94d01810a19fa573c44515cd1de63bc837299ff1cc43c94cfd8376279a67dc34f18d533e60618b3099ef0f542494cf582b61532679cb090d02097c390843f088a1cd40224c67868a319c1a54cf186a206ec1cc4cef8a3e1c0a676c77306e533ae5fd823099d3056c2414ce78d522afa672c56b03a9338e0ee824499c3038c24c4cdf83ee097a4abc6ed12ad33760fb8a1c99b7011439c872e94f729ec2e048a589ce229266cc225066932ce1048cb2891f123c2d54cd789b6226266ac1ef04b1334e0f78a1c8687047c071834299a30acc12d4ccf83de260a666c3510dda332e0828b588c870a543214cc983ee096a663c31901ce0cea19ec29910f90cd619e86a50669331635786a1066d26c64d8870099870b143384cc1816e1c9265fc98710392b7615682a70c3a07842c4485b95ba) (ReplayFast.packedGroup 6 0x214c3dd80e30a3e2bdc42347bb8fda017c1a981090f751fb619f805f06a604243f687fb0202200402a8d6490031fec08080d706a604fc0dc8d648ff7035c1a9813b009e2d2c1a347ed90a6147c1a9886508ae20e402d87ed01c633ba3f6c35311a634fc09d433f80be0424376833f1a291f8e2f88c1b11b1128e6a7805e867f0d4c19f80cf0945102602d83c10bfa10223ddc6c1112604f46ac8a6c8e0b311c40144a386a6041419f88d31a79115e2e983d519c23472200c4570815017e02f885687ff05dc24a405f9056017c099c36d01ea1fa2085c36b101102ae23283e713b9017e68a840100be042443284b90a3e238405580e3092a1aa409988e8815702ac45883fe81570c6c1ff81490156042c4ce44019a2a017c42981090dda041468d886507ff0c6c69b88e10f86002c0348d3300f60ff60a38d6280bf017c42b433f8dda04145cf895702760cfc1f0405f80be20aa093c3c10bf2100a02fc05f024e3452096c4b910a5049e23e812680bf017c19681130636255c41f8847025a214a19fc0511695095e28f849480bf017c415423f8bf23242109c4211801080e045855083bb1b2c63f405f9a2a017c093cb4111c1017e02f812703ba1fc4262859f040602b406a80cf00161f0c667880083bb131402f81270b3e0cb4089836d025a084c0ee87e48427017c07acd491a7d017e02f80f501c604146a8882281eb017c2cf811301ea080e3f18c1303ba208a07ac4c5065a05540ee88230a3e03d20eec6ed025d017e262805e825f0c6c0ee412d8a3e2abc57b405f80be044c6b0405f90a635b4084812d047e04bc02f859f0dda0414018807906360d3410c82470f8620343ff82d703de095a02fc1090b3e017c09786ed1a360ff2097c2130212167c02f86ed1a36041409b81ad037201ec10186ed00f60c6c1a6821905860b1c20083ff001a1fb409787fb0b8e25cc19f412f8baa0dac642812f100d10061e2802f02c20d8a1ffc069054d084e084859f00be1bb468d8105042601445a5800b03ae0d321fec051020a1bb410188d08427167c02f86ed1a36041409b818b035a06e403d86ed04061bb4016840d086a154428b84a50d861ae423b83fd1206084a1fec593084e327461c423f8b3e041437683d3047d04b6084859f00be1bb4082812d07fe08fe4b2899909461b1c03c8705069a321c1b4412d8212167c02f86ed1a36041409b81ad037201ec09682039696002c11f834c825b1bb44cc83fd07a6170c2cf800d025a15f43018673040600bc03487ed067f0dac09742038ce615f400681e104260a54097c567121a169c45a8653076218b43dd87b714b61c8c3788a18825b1bb44cc83fd07a604bc0178069025a0dac403412d8b8617e4096864d0dda169c2d686a704321bf428b89c7069904be42f820f11c104b61b5880a80bf041437683e112ca2664363807900ea06b409b834d1846017a084c821105a21640978109129e215419f8401095a219c42484e710760f544d485d306a6038c07e8101025a126424b8b8f0a421ab42d5821910d62374005836b0406203a435c86710760f542e9827504f60b3c17a886b0c0210fc4548c7b0c9215f45d5842113fe2f8a46ec209190510066938d6f10910cfe410882d095a04bc084894f10aa0f8c433847d08ca0db427587eb1aba016c1a989bd01fa040419f83410802002c101880f1606239446e82f513852c0e2ff85fd138721ac62388608407080c13a894d85da0bec03d4401929a2184200827d04f60bd4104886b188e203a19fc82d00b626f407e833f001624d4641433f8202016c1a9894d10c2100419f886b188e203c61f820900f608e413d433f8202016c1a982f504fa09fc19f8d3508ae275a200c5ff080221ac623880f04122c0a4dec353026a232c41348219042215a4a6c3c513862fa417a8c3c904f35ac6ba4821821204bc6a988210a2e147c41186ed020a13841f084ab0d8e2532410cd53025e209c25689bd01c604144118d691042139c5ee881e9ad32bdc41149bd9aa604bc413810906a612b46b487e31ae2208c4de882109ce207c2e983d51a3b124c3568d1d0b5526f641184ad137935a66a981091ad235bc4104d6982120d4c23e8d7109d6016c6b44d77809e03546b581351aeb06b403d4d71929e04226a9cd53025e12b46ba8d7101c604146b9cd7310ca214c24c83d5107135d627388469ae304244a78d7109d535ce28f88529ae334546b7c0d706a635ac47588e29ad701540dc81349aa7354c2708d6d10a6147c6b580e315ed35b61b687e89ad7042402d83531ad3232c4648d3f026a359e0d68a6c9acb318c03d48e391c60d2a6adc51f1ab5354e18d810906a611f44ab84ea929b0414376894c98b318e417882b0936b0c6c1b0834512e30b1c64341099056215c68a87ff10da0424256812f12e2211c27389b510c927be5f0825e936b214c41c851f07aa04cc56c497190da12b423e832d022621944298aaf19dd042626d8847025e13843fe88e1095a138441c8d4710be0f8426d81050dda0c6c3e18c591a7e04240058069041e05a44da814b08320d344f78d5312e103d657b8a550a9a152459380f501121d3c3af81a69ac706b40b44d5581021d6a0eec1dd1aa9358628f8af7065a2abe5578d5f88ca147c34f86570a9a06540d2874309061d4407a4d5d815a120a6adc18b0a99)) (q (ReplayFast.packedGroup 6 0x28522e2c1f30b8921ae375896e82171bd41c4847d0215219e00c8486879b009c1e648618c721a7242dc0410bd6097a42cc9bf0901042e085882a909f0aec2d44449898e121c2a98125010a2b7c1f78449008e1e8e39d87a290870ecc52d483f97c2048a237ca5b08de1aca419c219101300c413c47df8762121a192c5730b29042e42380010fc2030c42b843d034625840928a1d064a00440858379066e1f0448387de8217068c0618125143a2584085837d06f62022407c011018600ec0f28ac8901300440618a01090e154c48583ef010a079444a410b8186068c092836b0f8209540618abb0346280440786a902161bfa400c12517220e4a3efc1cf056626223a2c1ed12151ce6378851b0e0110f626987df0fb50fde0f2890a8003000443641a581b22302098c03f17b100060008856825b19345d24001800220aa02fc7310e89000602f8001103a04b40d240018262017c39c8001103a11c423e836d1a2a346406b87c307ee002c027820900d200bc1e18b6301c604dc5318d0b08791ce626d84ad103a06960d28852887b06042a041a58a3e0de45e5843d10ea2b6434f81a50722169415e8ba30e71130e14582ac8263211c000805f105604c440e88010986214a400c81d11c20de468a8b631086038c02780d500d208246998833101104c660e882b103a1fa447088011086013c06a8069041204c441f4801895a13ac1f2880110a520fe3f488e1107e210e3dd8b64907f08244044833831606b41c9807b059e329a3fcc4c50ff1209e0e7822e89870de428f84c31731206e23186a90f2d203e2918d4482170e4c2a982b70215130e1bc84c50a3e10f4400887517361a7c0d283d5057a130c39c480781962da2400c3790a3e2d6c5cd869f120a169419b47fb816e2caa3fcc5df141d1fb61058c70826304ac098882705db0bb465340018002215a25bc51f096e302a3cbc9b112310006000882a887b12e428f8379122e1aac35486ef0de20cdc43a84930d3e154415e85a507e329fc32c87970f9610f439940ab883e1042000c05f00021ffc089881d06f202ac429851f0972201a055c379101e1fb2000c05f015600043ff8471091a20741f8836d0fd20dac23e8113101a217c0fb887d0f761f0c5b18bcb0016027410e800d0e910fc608987ed07e2035c68a43f18d96122c1d283c106f220e426785eb16c62f2c11083f08edf0f142ce433f8c9a0cfa261c69f0e0219442618b948eaf02dc54146bf8016106423dc32308f519de10e8d4a82bb0c8c0a48c810831051611285d50b5a22441e98b9280ff032432284830eae1cbc234819d028a154c03f815c85d3089452640ab815620aa0cac2b3056e04ce5a983368217022c03986770ede0ba2055c36d01561fa207acae5008902ae421837900be03d408587f50fee1fe428f880101562d6a085c0f51086017c1ab8001022620fc08588530266147c57b8aa1113d042e1bc883d0a3e21d43fd8d570d7d03d63ff884300be0d5c000884f1066044c24687ed06f2000402f819502161ba41ee881b01c626640d680f5027106562628bd7032a13146a3885e909f0d5c1bc836b16c6203407187c30f7604cc005813900d2083c0c581ad18b2216a40dc6e9066a0ce410c86ab120a1bfc28b864714f5042e085881b16c61eec3e180ad01c6002c028813a90670de4089884116c623341b587bb130e0874401809d0e921f0c006800a832b0de441981951199210e02f881c906b058c1b24411882218b240ac6c118c11eee06783f68d7f24143dd833683370b7c0cd83928c8b03244c1848308d23282000c8571056000402f87ff103a191425683790a3e203c403464589b6214a1e7c027079d000642b87ff000220aa1fbc32307ed0006000805f06f220721fbc0ff0c89000641584ad00be1afc2cf800109c20fdc40a883d0a3e201e6ab88cd10ea1eee2a68221034a1ce21fbc4e1095a0fda2a3ccff07b10fde1f2859f16b6214a000c001108d0fc662b8b2714e20fdc1f88253086e0e4c5ca85470e01000602f881d09d612342568113000220e20cac1f7130e065405b80cb05be0e4469c8bd88d7f12b402f81130d7e0f9427087bb100e1fec42148078ff62d6a3ddc7bb109d1afe02f811309d6123440e87fd100e1afc42148078ffa017c256881d09d6123408986bf106a000648c88cd0442087462b8b270e7e1cbc403874f000203da416c3b113b9075e2de85b703ae2cda410c0890eb5203e11285d514de336466289f68407021c101480b8c8e08642dd4739922e1a7c3778a80832b17841c9825904be06540d282210e5e1ce4022800f03f120260348169005e13ec67d48078e4a2d142348339013a120a37bc6b30dee16a2400c51f0fde1fd41bc89170d560cdc5cd85a50d3d1fee28f88e9120a1aa444484951abe20523ddc1130f76138440b87f70fdb17541bc86be8f77204c3f983790ffa1afe112888919b221e418c89050cae148c07b874d0ea22d143a182df15c9191623c8b8a8947310c016848a86831724430405f80be21b219fc5a90d4e2afa02fc05f10ad0426673849480bf128c68a833f025a017c08487ed0d6a1afc3dd80d7091614143fd804f00b6310c3528d6f01fa0d0400582050c891fee06b8353027e058c50647bb867e017c1a981090f76015402d8d7301c6232c03d81ad0272232469f47bb867e) (ReplayFast.packedGroup 6 0x346426681d1022606c442b81a30f82344c16780e305f61b9c18d89ab143e26c46528b67083232cc1378aa90e3e1c2a17dc0c303a20e24089881d06b2233c43e821903c220020d8c3891a320d1c18d89ab143e240c6528b670362106403282fa868f0e240898359103a34640e88b67041201a4176870317be233c071885304321b941a38c690d8e23ba0e8c1d1021621b21bdc5cd0b5109be1b1814706c20a0c03d8ca50f720bc4228893f12790746137831b04de1b1c36086bb099a030c1c48113103a0d641ba837706f60ccc191832100160e3468c887d1322203c68a87ff0062078400680ef10a6038c034834710ae074438f82fd05621a2c13f41d18ffe03bc025870d0e16145c3238be10e66262444a879303da07445d483ed10be21a41c3c81b10c90d1e47885330aba1292137c3891a2a113c26680c302161b9c196804b0712044c1c68d1916ce287c48188dd00fa16bc08f838701c60afc15d83470d420f3c1ae8865041209bc5f78d17115621a2227c3891a2a20741bd80ef06ee0dd426680c302160e242278857034634641b0836316ce0a2c141887d1322051c00688dd00f60784407807d0ffe1ccc5f787b514da21a2227c81d06ee0dd426680c307120e3468c836106c62d9c43e899105160a0c0a381b100d2203c46e807b0ffe0bee22782fb148d29be05e8a5494db049455d88950a5a2ea24edc4450aa519be30c82c90cdd26362ee896f83e60962470c7e90a17142c42b48ab9862217a410c18509fe14fa350c31b13620d741c945af82de2baa1f6c5af0b520fb41eb41d383a61aca216c4ff115508ce30c830883a71a840e9833a83bf2c842c541918466077a0b8c98d1071042e0c886cf02160e240b888e10ffe345421685030f7110b63e182fd196625ba0c8c191099a217c061839183ee260a0c8c6cf099a11f40b888e1032210b43ff820b0186276a0c8c8e10d9e05c4266810b0a8a030c574898b1952276c41c85eb0082132c410819107221bfc3808aff15ad10b63ff88e10bf618e410582fd0562286c1e6c42d079929a65c2859494330ef450c40018002211a51ac29511c12366683841889870eac26485df131a0ca424241a98bfe1a6a000c36d0fc21b3c0d4800106d61fa440681bd0f8634fc46c800b00d205a40a581470a161ee417884c30831000636786f50712000408587da94470cdc19c822b0452262250cc6370b39285610f825a941f18dc2c949f78ada169a4d4c219149d202e07789a910160cd24e3c573195506961e085fd11aa06945a149c58c9a173c2d349c3805a002a098c0390261248606c892082bb1434282815c937f016c0278c428f971da43e549bd90a604143f049b18dd608f41a649a98db62d4c4be49998d9e05c20bac16d158e1aac19c41338ca20884099417382ea05cc48283388d471194351493f882624fa0a2c6df028926560658cc0931b177c51a42e98dbe0ba24bdc6e713ad241e2fb89068e3b1b2c38e46a38d462c323cbc04b0f2d24fe03a8c76867f1b5c19f412d8dae04b2366c4710d99172e36e8c7285d3172c174491986363562483c4e113192336025899489631b7425848b189ce2e1a442c6dd12f521ae26c8b4e903717b444247bb8be234823afc5ed186d1d6e0e28c8c8e3b15d449f47038096246221ec545087912a618d8d36879f1b9c69d43938dce2d621bec42d079d0b1e1638ce2833f179c12e419b8cfa19fc20f844682e3042c2a2817110d206a426680c306fa067c4c58701159a066a1bec10b06f2207418d836d0fd223841c68a1f13222374018806d1356240c0d882fb089e02621bdc0c3099a0e3408f421b968a0ce20d4c86902e2042c1c487e10352238468a87c31a7e086c40e837b10a62364005804f041201a4254802e86f734fc0de84df0f76002c0278b6301c604da10dc3530636086c172c86b10c9086e2e6899909be13a4429883907aa04b20d4c7e102160e241bc837b06fa207418d894f06a6214c435886511c234541c58999116213a441c419f833e0b920b8c6f507121c7408585450ffe21a41708821072605c406184cd0322067c4c5819b8dfe1c043288ad682e31ffc1b687e90216208447087c305c20e4c0c583890fc234fc0b884ad0966132442988390f76002c028813f026e04141ab41718bce0db43f4810b104223843e187e11a7e0b841c9818b0a8a066c4c580cb016e0ca412c825f0062241c466881d035205c40b6870310a6137c51141a99aaa06a410d87270ebd066e3f085e70216208447082e107260db43f4854514721bfc56388650ca235543ad899704be01f442f83290336120c35a84651206214c40e84df103520861b68379103a0c6c3f4836b101a144e50f850b11b9066e2b885e705c20e4c3f0810b0a8a1bfc3808ac70ca2066c4108d550d02097c30e81e10b362c441d2883909920fea0cdc5170316151423e815502b6066c52a873310a61ed426f852b0ac613bc2128512933b2acc09149318dda24c24ccc7c31a7e06f409f804f12df23640054965808a1e8c223496180920262466c8cd1932246248bc04104b92376652841891b3140c285815c91a701444e248cb8bfe0bd4464823904ed23262ff82f5185a01ea21cc4390a51015602a813e896311942588cf691630f5432685cf14d219fc33e85a7083e110c2b688a691271bec5c74875882e)))) (q (q (ReplayFast.packedGroup 6 0x215a284c50910ad06f60de88568aab155442b47198e32215a2aec55d10ad139627288568e2f1c5c42b41c38386215a271c4e310ad1ece3d981c30e2a2fb44f18c350d820d8c3328a8110412dde2178b7698471ba41ee85bc97ef1b2c105894a962f17ac58b4bf5860e268258bc4d5162d2fce25e8cf69783154c2a6808b17810236220808c924f249c45a4a918782139c4604927924e0fa45484bc78d6a2f1a5f7c4bf175523b647682a685430a844764945966608e44a2899a97d705fc10b4ba78dd20f745d34be98bfe30ba585c28b0c6a0aba216cb0b04ba00ec39744098e2a30d4204842c8f0f17e446a4447883a0ed43c38446927317f449c4055838a01525f1c2c313e12f760e28b0c88132fb43d941a587821b2c0d28409040a08341f1800b08e203442454bdb8aea002a4d0c35513412636080898c979f0e6c0d9879493630f744d84b4f89b2235a45dc1fd11752606273898095572ccc09e49a586fe19444d288ce90f70494090819713110d2611e86eb169e21ec1a4803115552f2e064898297630b6c66a4ba5853e0a6433e4ba386aa23145cfc10106952a8e32685cd07aa2ec45514083844a0c44025833b13da05dc4958cc9056a020c66d4b9b873a0e6c0d982e683230c8414681909733096c14c825c8c7f0a5431f4b938dd60d325c8c4710dd21b225c6c2c304892e2e33786e2970f10bc20c4b85969604141a88c2495c30f5c5704b73846e16ea49fc425085e01a40a382e708620ac4141835f127e01ea563c523158e15325b4c4d909412c0605d8b0096cb0b6c33e4aa38c9a172c071834a821b0434253459f8b3e2a8a337c59f0cdd21966a68864948f291c432494b929621924fbc9f710c9281e50388649017202c4324b6398b621925adcd4110c926d62cf89b48fc71f8c432412f8b3e04ba0ebc1d710c921ae4358864895312a44324b53985221925a8cb8d10c92286450886486870d0c4324b4f9882219246dc8db10c91eee3dd8864920f241c43243bf877e21924b8c59f12e124b649688648ebf1d7c43248bd917a21925a6cc9510c923e647c88648b7f16fc4324b4396e621925a0cb4d10c9292e5258864966f2fac4324b2b97ea2192588cbf310c925ae4b5886495632ac44324b0d96a2219255bcab710c92c1e588886495332a64432491f923e219251eca3d10c91ff62cf87fc8b2f165c432492f925e219246bc8d710c9090e1218864847708ec43245b58b6a219211bc23710c90906120886487bb0f7443246638cc62192335c66b10c9199e33388648cbf197c43245798af2219211ec23d10c916ce2d988648dc71b8c43246e98dd221922fac5f510c917c62f888648bef17dc43246058b3e1812375c6eb10c917be2f788648be717cc432484b8b3e212a123c59f048d092e2cf824a8b83170443245bb8b7621922dcc5b910c916f62de88648b6f16dc432466d8b3e19b242ec59f10b9198633088648b6316c443245778aee21922b8c57110c90f8e2cf83e28493167c12446038b3e180a300c59f0c010f862cf83e090f721ec43245ed8bda2192303c59f0c0d2c0e06181fd10f92bfe318869295d70e7c1ce82f906b52ba612c808304b5282e0208a0a95bf02142a9483f834220fa56cc0bf16d12b5e38a870c956b03ac55a47cb8f961972216c70b0e1a2b5c4d7836106ca0c8c2164ad780120c842168362959f0c1c1cf4acd80b604144dd899b1665095e25c825692ff0d441cc82cf05ce040409a897f06952ace53389ab16652abe52b835a95431cbc55088a682572ccc095899a8813139c2044aa980b60d5413f4aa183a22af24ddc4e113752a0e061895a94a30d541cd4979869e0c1c52886e7186a2cca3cec04f187511be025846e8f3717e447e473d85b61e6a099c37f0265195600f8098831b03ac0c6811e876f133436a80bd024a047c45b8abb131615344bc83ef010a03ac009841d076e1e0c3ce873d0e4614b41bf865495031b943854a7b831e15322a3ccbd160d03a624a849301d2151a536c29b053e216a529c1a10076154c045825e948f17cc32f8694941f183c35949f780b617dc13d494b8ae2252a3b7c5fd0edd27ce16a82e30e8526c623c80ff094d26366128c2681ef0cec19b817701ed0eee1dd8418930306942fe891d1831209e1da87890ecd1b66128882682131b64084493d8c9e088c2d64917807e240e171825c920300f45ed48f1817631f2414c1e103fa20a413f42138426162a477c0ef08ca125c3c0833b12fa0874112822102f62a4c1ec803b179e1e323d0c5d7122d1e1e3c387a091bb319c50648ab8d762402449ca53080d192632489f6911b27cc5f64861817a31f2148c29106c1206e4498498901f19d449548018966119440085250f321db43c780f107b2125a400c4b308ca2bdc24980f10a8d1f0624a849301e62a4a350c2db13191a2e32685d1044a2242289c5fb10c1059626d8164889f0e34504417982f21c0a200c5f908010fb636983d50ba616aa1e7c16f1a490e4e41c835d911a21921acc6370d39023601e808c864b18d419243478a2e126217dc6a5141d06c64c08ba88217042c0d8886c83a308045fb41b1871234541c4811303621ffc1ae82fb10ae074440e8d2d07250bee1c48d1905f60c6c28942fb83621ffc40e81d18622030c02581d104df07d443e41d183a22b3c53a41b18712) (q (ReplayFast.packedGroup 6 0x8d6599835300aa246c09c40d986a62e8c4a28398805704ac1a9839901b2139427487190e2e137c095831b06a623141828ba30202275c10c826b04d204d447a86bd0d6a02b411a802b085508d663f8a5516590366095831b06a61f9c5c788c5060a2e8c0808a27046a09a409a84eb01b222ca3f3c3530fce0c1c5f447e798fe215c1f184e700b604ac256831b06a62e3c16788c505e60c145d1810112f6275c10c823504d604d435e86b5015a1f9c4288855107a1734326895311251f9e056810118fe0d4c3f385cd10ba211445785988fcf1fac3f38d7717a52e3e0958a168fd7212469f87ea965b214459688548fd7304c3f54b2d949e21323f3c51f067e211460987e6959f13dc29f48f591ea151427288469443211c06c800a8b9f173c02583d5097a2e3a50bc3530731241626b84710dca30fa0dac1c7036a01ea41fc47500151f26034850516162cb23bcc21911991bde2bc82371845196607188cc8b4b1de43cf45a38e322b3a2d0c4e91441053e0a78364896f03c4247cca10e5d0fc6229869287cf0b1c50b439386aa27a42a2839c86630cc425c8d5a86630fc41bc882b07ce0cc425c851f0dea123c2d087e9191a07842d186730a8a0e741aa87ff03ee217c25b83928b47078443489e90ffe07dc0f7885f1a121b2c4b5448f87e20de4415848f0661168619884b90a3e0fc41bc838106fe044c0aa84958112321a1f3c6d509720fc41bf851f108e0f9c19883f106f220ac4238c130fd206ec247c9050dee21a44f487fe86631b5425c83f106fe0e0428f87e101de1e04478883f119a125424c80730d521f2459c83310b4a341425b860b0cb10cc628f80ef107e126428f833106fe0e0454985a30b4216942474c91860e0e623e0c2f316651bde1f8851f09721b5437b43e78112119424083e70f81029e11b800a814b029c0524939841a24e2044c0890a99323667a887c9677147c25c854893df147c25c8b3b13dd321e504854c8def08942ea85a3091e0cc635883310929123e247833a8b47147c35685a30925123e24786f68b471a9c2d18b38920b0fc428f84b902121734199833e90e7016c273813e87e3147c25c86d510e623a434f890501e61aa437886ef066e124c15e85a507e21522044c0890a91321638c81c907412cee28f820285bf0b7c59d4c83869e0c1c38c839a985f047c617812098ff0d3c11e886498f707d405f887c95c303bc075872f13121e3c5704c77968a086c19b80e7043a1c92639c32306c6053403d4c7187621db2634c2ff00c60ac2446c1631119240e01d890293fb0c4466489fd0675319e33f829b0cf531862fe88d4944f1bb44ea8a2698b70b0c12541eb8c56188c0f540c78902121c2338469018e11fc0f5c1eb0ed92f4e067800a86ef0cd419d837717a52e3e3268b8f1a3e16b23f1c259043216e2019c2e30066097a1dfc3bf01fa1f8a62cc5d31705108e2c984230d25315e0db85350ac52d865b0825e988710942b14457897a147c22b449781e2125a620c225110930ce10c83d30b811e165a382db03e6176431383ef0d0219f412f8b251652163421f843b002619741da87890f91111e16d81f30bb2189c1f781330d02097c440858d087e10ec22280130d4e0ed43c28c3287df176431381f305b6097c2c6868117ca004c1f7844692870bf44a14c3f8a66128261dc6e907ba272a5c5c70d06c22e2c3874c39836e072c03d4c37827e15741ce4c35844a010450287a114e607c416882d913112e1603b845c96d3070c1cf4aa38bfe2a8a02cc05904f118c63e28658801315c432f89c7122a18c430d8b4d001207644e1498d80ea26324abc35103922e144ab4b2b89fe150257fc4530be613741ee8bf516551ec636589c71a610eee23886e907ba2da42f983ba8f231e443d84acd8cbe2bfa4ffc6e908e22b32394c9ff076900de1ea843f1756125c24c803708da14843944c318c8e16da617c081035500260028009042130b621f864d17660a6c33f40dd82aa037249ec93d145130a622a840489fb13f436442d38c9e0b4c33f4c278f5e1eb43c787a907ae1922612c4550396158a5fac40b08523082595c3dd09ba100a1ddc45309c614bc1ee8b2b0776100a5f9c1c902712fb63ca89d291fb17bc2b888fc959b0f745b44aa388a61a721dbc199076d0d262fa834894471b7c51144578dae115a540c6d715451f0637087c0889f05bc227417582de05d2505c6dd17e528162eb8a0a82671b6c09942fb88260bea0b9c6db02e525161aa8944834b139c0d2493d86a22f3a48bc6dd19ed24062e8893c8bd317a448b44d189a224024e2c6d71389278e2ff8bf480ab0d5402a49b189c226c242bc351159920861a7839c8e3717ec50245458a8a1c6a275c54509d513b62a284ec839b15140e6450f8a8a143a38fc5450e3d11762a2845c88c31514230445b8a8a116a2a0c5450a8114fe2a2853e8a7b151429e45118a8a14422b1c56310ad071e0e388568397072c42b41b5836a215a0dbc1b710ad14be29788568a07140c42b45618ac2215a280c50110ad07260e4885689af135c42b44df89be215a26ec4dd10ad13a627488568abf157c42b445988b2215a22ac45510ad114e22988568ab7156c42b45578aae215a29ac53510ad14de29b88568a6314c442b45338a66215a2acc55910ad113622688568a0f141c42b47138e26) (ReplayFast.packedGroup 6 0xb6c5bf41f9819607e2416c737008a1cfc6688996900309c463884808c6f0c442ec880700962af4416890d0b1215ac40044238bda18dc2114ab189921f6a554c63910191fb634082b70cf51aa62748c248ba3114c55845a78bf61fb2105c5fd04162aa2291c5d10c9a10fc222843b1486148c19f869f0dfa088c35386a90dde2e542d387a907fe2daa291c5d10c9a10fc222843b0a3e148c5aa856d151a2d744804b518a460e04593817302ea05f25a5c5010d492cb63f48ae38a062b8a25ac0ef096a0482595cb110cbe1ba41ef85ba840f081c4064b1583ba11cc5c345798af2002a36fc6df17a92bce105880c81271a6c65b845d15e601dc04988e591ca092a57eccad0fdd2b8e470841887ff14841ff4ab1836a158a044ccb101121cfa555c56f043e302250dca1b10192a8e36d838115e22f645e6489d844a1b7c44e88910ade262201bc3d517721b745e880ef045208ac01b4a8f8602203231dc2f10c751a8e25c849988ca1202235c56707560ec435140ed87aa245c24c846b01da229a44cc4d711312936311862b0f5113c627885489487146c5c44a2b85360a644864a17890211a4233876c909f0afc42740c78c56188c2ef83ab018d010e5f2804293d727ac22e40918272024409d4447888e1e12484c2dd12110f4610283d094172e9443e4a03844a2ec2461c2db1185275e11d8274939b07f42c6495b89aa303c2c1479f95761db23acc95b06521fe22c1c0c31969050e0cc80c306220edc50e8931130e2b640f688b7157632e4224855315fa1c9c2c18445134a1cba050c76d0f3e02843ac81429033173432686d514721aac096833910321a7a4ddc0e3192d196632c88d693531ba425088150d8617044cac2c706c109ae36a826a92f708ec4d0493183260e04498497989d2072409f495383321eaa4a7c4ff030a14fa0cec681033a063c0e0483b8e4a20ea479c10311e52516184836490cf1d5c392899510ce21f207ac0f5033d24c607581730a4605f248dc10b000123d65768ada85230c8414848c7830a2caa28ec1930a391b665fd86d8917315d419086c8916715c42cc859b0bda19022c8ca5f0d91163e30e85910b1e30c433d48938a2e282a443c1c50616026200ac00f002a096a343c67d0d0e19ea13dc5fd00b610ac515827a90bb03bc466485783c21f9a42ac0871629093e3a682e3049e1cfc07b80f30675212636a85d51139211622984e90ac50c6618c8a4290772bc453a48058dfa1bfc1c0852a8fd71e541cf47e78bd62b8a3e0c8d1137504ae38c839d0f820e6a02bc46509d201dc02b812b110e04fa3f2c1c907391f060db87948e0b1c6455146f78842107c1fd468781160702336c0a9042d0d0e375823d069e0d0c1a242e585ca26a41a244af8432293411e44618bee1bda1e8c57518c10d063758b5084e70ec42d242718a361bc46068cb101122b1c504426b8ba2280a134c0af17b1099e23284af0a3e2ac2132c4e517e508d620684d907c5076e38c8c39074100b60168c4a838f15dc30d412b80f623440e38c29027a0f4c6264129929e214a015c02b025609c41a9826502520e62095c35304d204ac082834a825700ac09587e701fa076c11a8029001508d60ed812b0fce03f40158235041a002a11ac12b06a604fc0dd81db04ce09cc3f380fd01c609a463f802b03c208d44f18979001608241a087e506e2201211ac12b00aa0d4c09f81bb00561f9c07e81db138609cc63f83e304d22e7c462827d0c021014230841302a6085a0edc273025631fc1f1826906a62e7c462827d04ce11f4015800703b2076c10286870bfe09ac11a805519160b34336841507a21184202426b84d20d4c5cf88c50056099c09587e701fa09aa343c02b040a07641338273098a04ac3f380e304d20d4c5cf88c504fa170c63f86d103c218044bc87050d0e1f0409f80ad0fd626dc6a88c788fd7213454788308f830b34599470584d20d4c5cf88c504fa00ac1028c7f127a18021a0c70508ae0d02382cd51107509ce1a98269173e2314015812b039204fc3f380fd04ce09ae23e8cf1139904ae095826906a62e7c135426986a600ac11c8b3304c20e62133c267005609a41308ba284d3231c5998a1684cf31fc015835304e6099c42b85ff0bfa0f8c38287eb09ce211420282690f82071450b426998fe215c1f184e7080a07242af82688fcf0d4c3f3484586a622e401589c31696200e0ec83608fd7099c2ff85fd108a210401581e118fe24343138ab310051c161f1802d0052082438284e710aa015420287c1884a1182382c8450e0a2102133c02b04ce09cc63f835310721fac42e88b3041a00a430087c112f204144248893107922ce015826704e631fc1a9800b03b608144988601107a25e4424889388ae321242ec35301fa0d2a3f5c7eb10ba224c0058c7f00560814300897910d9224e42e8c7f07c2301c41c88530fd6224c005802b04e631fc1a98205190a1802449cc7f06a6115a42ec83900560d4c01487c110aa31fc015820d0c0225e44368c7f06a6044c22b89bc90ab0724272813e8fd703f406887c08fcf266c55547c186a6266c599813484cb00ac1a98265069510ae02d84e9027900ae01588210f822512134c35307422ffc46240d9860a0e62015c02b01b208e45998353085604f413483988857036411c8b3306a60404135c8c50731))) (q (q (ReplayFast.packedGroup 6 0x20323dbc97f10191e8e5a0880c8f0f24fc4064755915620323a9ccbd10191d1e67e880c85130a2440645138a262032176c2ed101905760ae880c864b0c94406471b8e36203239dcc81101908ce14a82328e470a5468c471d917e20321c3c38710191b9668b880c8c831ee4406463d95ba203231cc7c3101918d638e880c86130a54184463396ea2032317c88b101915ee44d880c8adb279c40642e785ce20322b2c935101910c6218880c8a9f299c4064547935a203229ac295135d0bc6178880c896f287c406449193562032224c8df10190196032880c80c7018c4064285850a2032151c2a310190bbe177880c85170a2c4064433852a1902152c2a5101910b631a880c80d301a44064287850e203217cc2f91019084614a8210861b0a541864293852a0a4a157c2af10190aae155880c855b0ab4406406d80da2032033c06710190cd631e880c85530aa440642b18562203217fc63310190826104880c841f083c40642fd85fa20320f8c2ff1019078e01d8afa81d71b5411285d5198e020c266843301d6096c5748b25006a2b8466c833b168a1122075c225198e07c40f187250f1a03ac66283350b5603bc1eb40eb83c6089466381f10e4a0afc224833b01d6262416c842c88930afc3bd878d02161abc2d583d70f021bec0bd8384886708940208a05186a1e8453981f119b20b641688727079e1cba058c0b1133d050e266833102850a262bd8288871f28cc4c8801108910a9e061898a83670d5403c81b314ed0a0e141880c80470a9c1aa88cd01c633f44f381c50866013c011813a871b09d413b805b0c010e2e15e82bf119d05e60bd8178802b089400a898686eb0a9c406433f8dd226c41ee85f708c224440054129825233343fb4157902204a43f84141888a19fc043854e813f146c37886cf15962b1c0448abb0a9a1d540ab809f02810bae326808284df1c8c3db862e84d71bbc58c419b94120204043825c828b2034173839e81070bac127808309be1b5442481450d4e145c29986fd10d903d6299886c814704f4051813e8107020c2ea822501ea097442982d505c6096c137889102ee12da07ac083049e0bac08982250baa1b5413585ad05d219fc1f580f50f46066a135c08305c220ac175824f0392020c42982cf044a17541cf871710da09ac64b8491067d0ba61718d0084ab1b2c36188b11521020e1f1824f05d608942ea86d510a621a45ce883909d2114c174885f024e211c2598465173a20e427484530bf2216200ac1f7002a020a127c8490d4e1b5412784ad04aa051428b86fd044a175444885ad01c60f4c262884711460cf6372886c85bf151c4064255844a1754448824f0972212435786d505d6044c26785ad07ae1e4c3a980f7013a09bc0bb856505d21314426883d106221f40f081ef0f0e203412a885084df175443c424f844a175436a8891109216b443c81770ade093c1ba826f01e2124416f838f0a990b7e572825d0e4e2f84397426f8baa21e4127822511221b542d6837502ee08942ea838d04de1ccc3c9855307ae0fac1c5825c84df2b7c16f424f90921abc2ea8879044a22440bb86d505d6044c127826f04b22ba415a87430ea214d419880f7013a0cf229ac5d510f208941378259056a2ba4448830182ee27e2137c1ef049f21242b786af0baa21e4112889102ee1b541758113049e078412c853513e61d4413780f7013a21f2137c17701e209ba127c301101a2db4424856f0aca175443c8225112205dc36a85ad05d6044c434825501e209bc127825884df0ad4171872f0e4e005413742558baa093431c82cf056a0b8c399879307ae0f9421f86070cf61874158859517ce1672127c8490ada175443c8225112205dc36a85ad05d20bac089824f01e218e415a82e304aa1ccc3c987bf07ae10fc33d86f70c5d18e65c0867f07ae11143c9873b01e9093e0fa88490ada15bc35785d510f2089417482eb02261c9412743018baa21e4112889102ee19cc29a81e1060114d612c8ae9056a01ca180c80d16da18e42ea887910921a9c112889102ee1b54175882b06020ac41548535073e1c54436833114861bf41bf88530a2e051426d884700fe1fa40348b668a6b0a0c599424f8daa14d415a824e8a6b2e0412e867d0cfe021420f80f50c5e1e9c39b42eb844a175444887e10daa21d429a84d30b5a331c07588490ade21e45b582b517120f5c50280410e8e0bac4c28019113921d611285d501de22423a3c5d5044a2dac15a80eb0e8e0f5c3c687930e4a1ccc01a8015163d1d1e15a80eb044a17545028c3505d62b14039838f12a10bae043832912a101ce03982ea8a6b14d42ea87e1044a240c36a8747198e22443d08a0501d60b5424747478baa089448186d5198e21242d688910ade2dac1eb80eb05aa1d1a29acb6d14262f4442983e507c2241443684d708e221a43f08a0503c22db411285d510f222440a2837901c630d429a852f1056129c4068d090e321b0451f888b111a0f1c352889b10e9284e2ea82250fc22db45c7824d0daa0cb44238869021620ac42487190d5a15bc66385ad16d60b3c55287e90386284a5c7c4d5171e2f46365883910d22f362fc83c10a0224545d1c50708312e3e266884697131e343c987250e6600545454b7f8342350a5b6c2e910bd2dae3d08ae516d92b1608b8115002a2b1415a898896bb) (ReplayFast.packedGroup 6 0x21b44238869064214d42ae801f10be07f42ed8c470c4e20e431b885307ba205200fc64706460c8418d86bb0d8a0dd410689c3003e1ffc2c981370106287c2d9881486eb1aec36285950b360e941e2802113ba30dc4298355102a181c2d9407d8642000429a831b106a044441587cf0c8e20744f4865f00fa0b0e12787fe854b1b04386882b082e1054287871685431aec36388b1107104461b5800080fb1c6445f400d81aa20d4152811110da0dd4284831b06460a84000800d0d820c3c36285030aaa15641e485430936038c24f87eb16d221a403e807b058a0b0c2e0881d0d161ffa03ec86d009601f440e87ff108e0ce40f78aa3016e21f2285c5c30b9a2d6a24dc6c7000220d406a86c10d8a04dc2538d33006201441f0807b16d20b1416182cf0b72170c204cba10ffd0f2606a818707fa006c09b411186ea0a94191831b0d8214cc29b871702222da438582c500f61554699437586360c8c06a8835054a0a8400086c706ea11f4035814b129e231c3d984c508fa145c2878549103a1ffc4348429084a07bc2f382db087e2ec412f8839044a00c42708c7511ad01ae0b484f700d6143a1bcc4951962195c353884f0d3d0dd6152831b01aa20d428b80010d8e1b0435d881d108e22c441c837510d2102443688c7066205a4429802718050dd62678c0a85430d5402782a0854b1c8c00042a1827e04d424d8bc4849313a446941718d761b142c983c914d1000600080d500d20ff40b8807b06ea007c41a816909f60d7c41e863b06460c6c36386bb0a1222c428687cd08b60d5c1508098800301a406a83fd106a05a41af831b02e201ec1ba801f0002007c034824910560a840a2855f0131092627d850f0f0e20aa000c07b00d203540b484fb107a18ec3608113071200044368357138204d4535849b09be1c7c386417180d2035441a816909f60d7c1fe863b0d8205c420c850b0a1a10c43c382c5154a044c5484171906a0354034816906be05c43628a950c3505c618d80d500d20ff441a816906420c8c1ba89c306f2105400f820f03c213ec1af883d0c7618741528613059a09244248509120605142ac855d026e29ac4d483dd10be05c442349038d822b12424c50f12060d5c3e64379882a13ec36086bb150e2acc56781650a1d0dd603480d5106a05a427d835f07fa20f431d831b0d8e1b0435d86c5055e0dd4424842f083210b43098a3505862b141bc871f16790de628788b110da20ac40e860906f216e44f687fe958b044c2848ab315232a444364ab3950e156459e4a3580d2035441a816909f60d7c157842f10920ff441e8323063601ec0248357026a1f3409f8a6b0a1e137a41ec83d04120dd241ac1bb1056359c51a828310692a9638f870a952b0b141564a91800220aa543c6690e21024607e809094e711c426c81dc94cf0f0428082de947f2fd420149af8f2a3212063c0c7098526ae0b68338920f241c40b4631996218c2400c9af0e4621b4434880103761c641c987fe900307f423e891b02261784594882b0e32131451f89ab02aa11f448d804b103a22cc4c38807016e11fc4004a3f8bc207f4576829b04b22c2410c821f103a0d444324a3d809605e40ba8ba8837b06f43f44a33907231744294a1f94d60d9250bc5091a29035e06b87e885c30b841108bba912b06344d2887b17ca2252222c14b05290046188832b09a6066409280111602039c0f6872512a61cdc2a98445008d256e55a831106562b644ad8c0f03da26944fa89891427225409049f583422f944c849e783ca087443e8b13119919763e2872f0cba27d24ecc3c5120d260636583c11302034423a8b70927f1ba449f49af86e21fa24d6c5090fd120b6392882c935733c447587948f9713140648aba8387070c3f446a18c4e07cc3508b2516522bb43e58230934b0e2c33e82b3056a233a4cfc9a503821a024c2c719187218ba4bfcc39073d163e1d28a950b1d25ae21f8c66929b0a0c61c87b88f6b17bc2dc47298aa6153420e85190e51054639987b4829b10fc26783fa80cf0c8c1b08363050605440a6807b0af620f403382b0928b2aa44b5494388e22d3a105c2f9041524fe23089b1001524d61418a3c922307242a748fb94e229e4504480f8452075202bc05700f5187e041880f12190f3e1a8884c84a7171c368864d149e148c5218223191e23ec17182530c3e18945cb83cf114d24160f28988920715141cf48ed88821f9c42d82b300e5239635d836291bf153c18d8bdc91831ce428d8cb107050dde26981a3049e31ec1c5837703ca0ca4543444d970a1a5a1bbc6d5049e17541128a05164a096c574803515c20dda16fc20705bd0d26183834f06910d662268358917f1e545b448b386222072455caa91436164c64980291181228e5e7839c88a31144287489d8fc2042c42345d78bae2e0a44dc31b06c602a40974285850a01ea13ec8e504f922462fd89c6816b11a405a848288d70ecc235480d957a16342c586250ad6285a011c0231019169e2d3880c8417082c406463b8c76203214ac2951289223614a88b29117250c4064879988a203243acc6910191f263e4880c90b32c2c406484d97362032204c29508112126476880c907b253440642a185422032418cbf710191eee3dd880c8b2f165c406481193b220323e1cab310191efe5a6880c8ebf1d7c40647b995d6)) (q (ReplayFast.packedGroup 6 0x1b5c29145a78db620120cac6cf0df902461bf8194800b0014048459f8d9622aa2c1c5e716c915be36e8c58801317b4004455989a62ad20bac6db02e90eee1dd8afe8a631b742eb414d8bca0532290c5dd118514662ee8b5c884715c4211451389d21742284c6d7155514161a887e484af1b4c12b44d589aa25420b9c38102e512ee3658a6688530c1c382434186360d021fec4e912ad0fce2f68acc85fb0bf428943778ae60fca1b6c5f914310dae55485a686070d445cf42fb8dd226c2170c20d0edd0abe26a88388347246c423415d84aa2602048c0d10121013e298886c80030db400087e91a060124027400186da1fa40ae800106d620420aec36d0fd20dac44e847d1a0a0a2c3e7836b113a11f41b68d050516182c3f082af10a61fa428484bb034618e40ae800b00d2141441e87ff0c7621a417d885f0aa6153428c8521096e29fc170881c85f7083c3e442af86da0dac44e847d1a0a0abc35d8810855f0dac44e847d06da341414587e10fd214240d1863905f60574005847100d2141415789c30412122c3ff830310d2341c31d837711d62072157c1a308e201a415782ff10d20c0c65d897510710c0e26c87ab10710bee06d80d300150bc6365841505f501ae55d832b12ba210c3cc404986d60124423810b0fc20db417887e88093211c08587e10ab20db43f484c5071221a44cc871f10da0dac0008639060615bc2a18d3f0016359c034806b07fa052c4a7807b0a1e01242a48425085210fc41c84e1121d1566423836d0fd2042c1c485170fc215644cc871f10da15be0008b8a8ab3211c08587e106da1fa41b582f18c7234fc00083030a860bc400544f380962a84207873f114e1c9423384f311ed114639686f286f715bc1bd42f19ace01a41fe816900f60bc40a5845112c1155642582aa8a870a0c1b041c78516071a20fc41d083e1632299cc010b15142e389886c893f1b2c5e6449d89b211c42f989ff07ba235c28b80e30aa2048c21a89de89370c1c38c801a89130e144fc877d19422ba222fc9eb0d25116e65287e8889b2f6412c444589ba14bc2b14235846a101a1f9c42d10f10f2636588db0cbe2d2a1c9cbe3089a27c2163c2c70c350de664f886886eb0dc4554435f89ee158c26e835794aa214a19cca5d0fd10c3635b899518450b362398d28858b14143f442c38e8e1fa2152c34f144d0a8612185b8851f02ec4d6424f913a20aa124ca31128d0446088891b0b06207a063c4c9018d09165b18b730dd20f7a0f5c1ff03d505960da84df14ed0446412891b108102060f985c8804f07bc43e40218ad2188c2c4401b8392248a000c32106460004005400d86aa23fa000c02101aa20d400d800d0a0a000435d86c711620c8428487230a1a1064191831b0d821c343888ad70a6a19a422d87cf06ca1f440b3804901320e5c3e640218d82035441a800d0222006c35d85090636012c282850d0832182c1878155022621b4013816906be05941d28021091204dc0718a1f19ae0f4c40e82a1099e0ce45a8837f092a2a741f98553010228220b2c165003d0186198881c804f035400d86bb0d8e1424436831b004e122c26d801f903a0cc4429401b86420004360800d003e1c4429a8647106a006c0308111063620ac38b87cf06ca052c0b38419084a09141cb835512c201ec33582c31039091608880d5106a003400d86c1003e20ac56b88690642000438885350f9e018438b831b0c8e1b141cc82cf118a2e34162859f0fa201244e08135143e127427085bd0b8605c61ba867e803f20d403081111056091400f8170848b0d540b8c31b10da012c00d8061022200040aa8113103a211c3ff804f0a8a1314198867310a6200442f824502e2175403e417186420c6c36086c5166e05c43418c9f088a16e203ecb5100f909165a885c30bda01f612783790df627b2030c111106a20ac1ce835506360d5c42386c1001a20d4386839f00c20c3c18d86c1000221b42628321171a20d400d800d0d8a20743ff833103de214c19580b700fa23cc3ca407d90da0cc442987ff059e330c43485e705d62ec420485c107ba20e451e813080c3006c027c15515c5007e06a804f0726157409f401b87920c3418d80d5106a00040068111054a21b435d86c5103a20ac423871910d2007c1af828f0c2e05a42ae801b004a009c0308137027e166c03d810306aa217c44b88530bb6189c31b401f861a0f24088882b0e3221a406a88350636207400f800106421f3c03e807b059a09241cc8839059e23145c685e50ffe07bc1228bc308110b361aa83970ffe0b3416d81ef0bce258a1e4c417078b1054287430d882e1054287830c86eb10fc41c430d86360c8441a8001001a0444152886d10560e7c1ce8355171a0b3c00f84150d821b1440e87ff03de09142b18097061a0a3c17b861b08be21a431f82eb0f690c3641a839f001a158c04b839d06aa1ffc18d881d06422e3400086c10fa201ec186835f0d2206244dd8b10848b1b0436284df09d20f7c41c85c10bd624a200fc1111056007c19080010a6a191c18d8835001a04441528417082a1b043e7839d073e0d541678795058a091418680970a1e21a42b186a909be0f7c28584090cfe211c41c8a1110a501f620b841501aa0124030850f0abe30dc1cb8098803f0c6c40e80d5106a00040068111054a01f42a2882b0c26) (ReplayFast.packedGroup 6 0x29605280dc82bf01dc03c815501b6034c0af800b051a0d921b7c39b0ac20e621b4c31b04722374631405586aa04ec41c8055037615b41ce89e910d215142ed82bd935a211a02ac13b107200ac40e887d06aa02cc1b880c501920be442382bd02b602b4015881d099e0cc46028c0d10a610dc0ef84db036611c41d2805509161d5403d413b8056207443e80ad06aa016c4bc833110a6138409f813b0376038c1b888cd043221344f1854486bf01a431c82ff80160bde191814906c50b960a4800a85af07f417c81e11072012c2a285ff04ee0b5c0d7839885af086441c88c9119608ec40e85670b560cc41eb42c9862231fc40e42bd83920e62152c2f906aa11c426d8055036601ec3aa8a7d13ad0a3e1be848a84a302ec1288af116fe26b2128c48d0622159c1d78a23007a0a3c025873918a60ea43a041db8dda00ac3f0834f06360a945ac8c6305ca0c14071886903b62c040df8398845b1abc1d741bd88e222c40c389ff05f61ba452f857909f9061661d8186810306143ff8719018e06f441c8081108e24f40f3c4e50afa181441c87ff0e32030440e87091882191c42986930d2a11c42ab87950206298a0dec0c7030a1c6406083e508a613a40de8c5707fa1e544bb8708830b1f843ff857d06e226b44238bbf030a20e20dec839018e0f8c3ff81f3030a211c27184530ace171c5158b60830b061425684e909ba0bfa0c2c47d03ce105420b89e508a6031c2be80c1045a28fc1f181bd08520612116c47d08a617fc11683e3030a06f6415824f034606f428580f50ac508b62ff87ff08a6159c2e382511056061638c87ff03e6171c11681850d322074167892884a307cc22982d716c1061638c81c30d32158c3ca8185042d08b6323861914ae1c220f3c3711659031e2be810b108e079c32f8b2d018e20e41dd81eb9826214a0f3c10b108e15f406081e7034620ac38c83f1107208b42ef84c907561204243846708d207ac23f41e78216211c060850b07e220e426483ab0932073e0ff885283530d4418189ae818306a40608641039e20ac0d1836f1359073e0e78453085e030420c86130ce60de442f864103521b3c30e87190e0e1ffc0f981e7135a070c42382510fc213a42b18517057a12cc429890d07750af6423885f08a6220c2f983bb08062fc4429425183ce26b442380c10c8219cc1bc885f085e106430981cf0e0e1ffc0f985e10c3a09220f3c0c106e219020e7c0c10ce60de4320861d045a042e1b889ac818306a428081a301821c6441540c1818206a428081a309ee20ac08581c91089042e28185010c3a042a060c5030a021874060810b86ea08b2060c501108e042c3f084530a06187405e82bd0e0e030434d82f7039d030626687ff08a60f942e185f30bf2217c1ab890d088a03040f3818b024a120c1288b6e857b133428180bd08a613e427d84f7057a0b2438784dd088a062c08f80e306d21b0425242bd8a0602f422981cf98720d7a0d4c50b039e06a431d82bd09ee1404289889d0a1606a431d81cf057a13dc289850108a620ac37a84450ac612b442382ff90a627843f042bd93a206a60d4850b09ee19a20d4cc9f170e0af417f861d03521c340e784530a161a6c16786150ba216e410c83e90bc2217a1f4c2ff12de217a0d4c1cf08a6142c3ff81a90a6e19a215ecb8705fe327c0e7861d0be617fc38687fe839f073c554867306f20dc428141cf8c3a073c116c83910be130c42341cf8a1610bc30e8501039e2f5c41c84190c82217c30981f303fe214c36984bd1106174436d868b0432145c12d88810b1a0fa44d341ff81ea0cf434541cf8a02190442f842f0c86182c309850b0c3a19cc41c870507c2159c368871310a612f444283d50ade24340e782bd0cb607fc3e287650e4e08b423684968e2703d419e88988e2306d433546f58e32156c37a8c388e1f29bc429470d9106217a385c82f09921f62085c7e1021620aa384c7ff01062072383c5ff08a61c6445647058ba219aa37ac63b0cd1102e38c893c87cf06d434142938dd60f9a0a7c41700f20a4c0a744038806308420546f387360e7c599835a8d6b1adc35a85bc830f250c0c389fe8dcf0c1c1d1c35503760e8a371c37101ad1b8627083e287e317cc1f84541802e003c0a644bf897e268a253c4a7030f061c2a046dd82921cea028c05101aa04fa36dc5770cca1a2c2e080f507bd1aa64c487030b5e30ba17ac0d5019e002a0c4c147031106a617a81a88d3f18ec33541cd817622520aac155039903860aa80e08a230554288406f82aa01ba0a9c15502a505a60b487e88a07140c3f441ad835a1fa20d7c1af0fd1019603287e880d301a43f440d581aa1fa206dc0db0fd1057e0af87e8837f06fc3f441b983721fa20ddc1bb0fd1033e06787e881a7034c3f4406d80da1fa2286c50d0fd1052e0a587e882c7058c3f4416782ce1fa20a3c1470fd105860b087e8829305243f445458dea15122a0c6f50a8114f637a853c8ce31bd433846918e2221b2345c70910d91a0e386886c8cd71c2c43646698e1e21b229bc53710d9199e38b886c8ccb199c43646618cd221b229cc53910d914ee29d886c8c7f19ac436463b8cca21b230dc66110d91776383886c8baf1c5443645d18dc621b20dac6e710d906ae47d81aa80af06d402b4089958e02222e4c6db16a116ce37088ee8a47))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41cd41b78cce25343dc8361036e1b0402781f2863b199c30a86830d82155a0f9c667129a0d841b2832302a503a61b7866701d20f9c33386f881d30dbc42f8605063a1ffc28b80f510a61c542f084c103e60b6c313873d07e2343c35680e88c0b0dbc333870707ce0dbc33387070a6e0b9c3024707863a0dbc33387070df319a432387090df11c1e089853705ce199c1cd894d155d1816248897e87430d6c302431d86de217c383831d0fc220741d08715810221a21d0cc4707750c76383836f0cce1f8440e81c9036a0d441d081f105ce0bbc1ba824782020c0c123831d19351c3e0e1839e8e0f1c1c3f0837106de07243ff86670e1e21a42b186690a6e1faa387c85f06de1ffc3338b470e1a2cb2383c7070fc11c362e886650cd51c1e3ff836f0392199c1cf82e70a6e19a432380830df3174434146f58386199c2e88643873e190c17346db8cce141236ac2e70da714dc1f346b78cce1ee2350c35109491a6e32386908cb711e42a1807a8c2306d44ea404f809e1a0a289c6110cb501e603c85128cc3198438840e98da617844868aed01d119662e886da831f15243d7818f0a590d161a7802b0b9e0da461c410f8cce0d3c01581b5036e30e411c899b068a0c7c1f380f5021d19561a88c848a2714dc28940d98636318c27c81bf01b1190e29b86828c2b070c2d14605838617ce333839c8bc705a41b1806914bd10c60a581470a1e01ec141843082c706fc0d7807b0506058c1b243e980ca05a40a581490a1e10c41f485e2891f131c24742a383760e64173814706ca0a1c15185e785ea05a22f1c2870015123e0208b2318de02c424745cf85f20d3c1cc43f789a62c0405d804b02862a9c4c1898b158e0fda1dcc4d315161ccc3c5893b080630545a483b9035610845d945c3831606fc0d7811f01c6238a2d9c3dd0d6e1aec35a8a4b04660d822d5c6150c26292a2c6c2db19e515e603f817914f512d606183110b66010425a456f964e242a039c09100e5158e32380830c3515860a381c30fd5155e33483610d0619bc2e845198cd219ac19e894e8a1708743b644fd829205a227cc363028e01ea261c6d5148112961ce81af05ce0e6a24cc1bf00f5125e1cd839d05de30e20e5c1cb16f911e60a3836288db04040c4446583921c642b1444b8ba20d0a217c4df10a510ae07780e30666089463b878d10a6250c1ed89931071109e07a8682880701040a643f18082178a1f4c063085e109432a82b0877f01940f8839906a21f8425b8639042e05240a5800b08320efc41c83d71a062efa1ebc20f066a21d21dfc04d089602621ddc375038a0d441dd81f107310eee07d802b0ffe0cb41bec6a10a310dd618d8b0c8687186c2eb866a865f304c42342758cce0e82127c02b0ffe0d4407d82db03de096410c8c6b10ca33340da85cf10a508f61b888de846f307441c89530fc220e41aa837105f234bc1cc41d380560d3c3f08d11160105fe63085731a0504f60038bb518b61e7206ec7ff1072217c2fe813d02fe0dd42fe80dc82ff15c43ff88390bfa308c42986d30fc213040bf8847049e11941a1881d01de23343c089b707a60f642de87930ba21da4405837f0df208bc19781d282ff15c42fe86cb07820f4448e87bb02bf002c1b882f6827b217c3ff8839043208f440e815f10a605fc11b823d103a08642fe815d00b623340718375108e0124609882b03760d5409e4237847a207411b823b043209d40ae805b09d2211c024882b18260d5459988cd01c60bd409a4275847a207410c817f90ba1f820afc23d103a217c2fe867306fa1f840bf84d909ba211c0af827482ff08f440e8571046e0efc10c865881f717642e685e70bca217c2b887ff107203ec1dd87e102fe086411b823d103a217442984dd0cb20efe35c84791272002a1ddc5e51072176442f85e70ffe173407d85c306eb0dd41b7437d93b224fa1bac05b077e20742748355039225e421580a301c61de44fb8bb5183105fe2e685d910be15c42e185e51072308c42980fb0bce1ffc3f08cf9108e1b2c1e0810b0f7503ee2f288390bce1ffc2ec885f0b9a15c42e1817f1846214c06e87e10da612e4000882b06862074478833101de17445a188a107a619944db8d0481bb15c4611885302ba016c1df8847103a012406e882b06aa2ccc4d08c1313ee231460d80cf01f505fe2f288390bce1ffc2ec885f0b9a086411d8237047a20740bf815d00b6012441583551666082c46680e3026a0dc417a436f800220aa0bfc7e10b9a179c3ff85e51072176442f85c30ce605fc13ac7e1047a207411b823b043215c446680e301de214c52583dd05ee002c49c82e118561ae4309842711f219c429c841882ff17342f387ff047a20742ec885f02be211c1ae837115e5057e43083b681bb15c411d8c2310a60cc42e8863f114102964bd8b328053211c015801d103a044c1c482cf05f20bcc4628307166605ac434839d10e6151441c85e5099e05c4323838b06e2051c50686910a2e125200ec84701ae00741b882f8803b211c1cc836f003a034451088e7166500761cc801d037e02940df8075000e00a462f8a3b02be1f8405680dd103a249410b40dd849a0cb41258374803b0e640af87e1015a093403d81af17d605fc40e836501ba00a400e827f04ea212c1bac5f50be221a4008885e81bb0e640af807b035e) (q (ReplayFast.packedGroup 6 0xed46008783043e1e9412c85a919ca0adc33a8512806b0cac0908313006a3002091c7e1182207dc12680e302462b641958c01022e2852091c1b5061e0d344b88aae82331f8460885e1071231ec4f38ada805b02743f080e909a60df41b787ff05f2046440e81b5069e25042e7818b035e06fc03d88e30c2208e4071831f023e048c00580ad006200b208cc85f008e03a404e87e10b820dbc2eb81b710d2086c194843f0232134c02584ab119a1c0c268821905761eac0c9811b1a061ccc1fc8347158112ae21f84d3022a154a08cc4d306222b6443e855902320484466870309a20aec36c411983da03bc07387250f1a154c1ed811907f10ca63ff88390bee12642bf421b808e217c04e87e101d2134c2e0831115b20dbc2eb81b710d20df43ff82f908fa0e242b3887709560f9401b860110a611c410d81e103da0ca426381a10a83262409088331199086e19e83e507c210fc2b384d3009621dc1888ad910fa06c410d85528363038c08a81b08957159c025887706222b642ee81ed095619dc2a0821b8342064c10d4677822a1502255c4d3098e06844c484aa8bbb0c4456c890d116a18941b983b50f121dda2e0c36f06fa1ffc04e85c08b8718744d245c185f20e6c1a781630f7115061888ad909a607b419484c7823e276c4c44213815e300204ec37d06de011c42f81bb01ae0b0c3ff85e1013a1edc40e409d808e0dbc1be82c30ffe217c10985d710d207dc2f0811308fa03a443e861f098e182441c85410a3202742bfc8cd0aef086468180cd8ba215dc33285b8813b0ccc04e817704b203344f9874a8a33233c33b8702898f035c16187ff009607dc2eb88690c3e178443e81bb0a1a11f41c484e713fa086410e822108a2214c25c84c71a060d1e2e885770cca170434883d3068d131e0fb811301c6027407981370e9200c400b8033132e2ef4504846b8cf2154a228c5d113fe0f742ee85390b8215dc20c421390be011c1b7837d05861ffc10983c58e1a340a109c6a1103a07dc2f081130307249c00a404786fa0dbc074885f0306211c10987e104ea03a4263836f10be1ffc02383a3903a06d40e94047898e0c444038cf90332032445b8947075607b44338125031a1f2c0234213842609d60fb842684271ffc17c8355042608562b68b330c7e24d2109c7ff098a03242e388b70756260c41c848303c207b42358be910d107666088aef065602e44aa86af0626084a0a0c87d018a02cc13a8b330281060e1be836f01d2217c42384c50746175c43481830fc2030c66e87ff035a20741a785c30b9d060e42f80e906de0df41d18847098a175c0db886903760b0c3ff81f7157a060c46f87b7121a22d4056842100d5060e1b7885f01d20df41d185d7036e21a442384c500960b0c3ff81f7157a07e41c4881d0622261c05b847f101a0ec447a861d0afe1acc0c184ef08a1060e074836f06fa217c1d185d705861ffc40e8987015a21a40dd83c50832076403682cf072e0b9c0b489970306332a0ecc36f06fa03a416181bb083201b40b482b1055a10940ec821512c210c21d1c84707120e8c3f085190bc207dc34fca2d128e156e1d9853794b633b228cc7e1108e13143ff82f907360d3c40e81ad10d2207442387e101861ee40c581af037e047c03d80ef0c7614dc42943a3898a044c0dd816b0ffe07dc35085e10ff220744c3801503f202dc1d184f3889621a21d1c5e1002a17440a0416b85f20e8a0a0c66b0d060e7c3238517059e0b9c0a08bbb02d62f62251ca8f0ab5126607180ef1286214a179c4db094626fc0d9813f118a275c59940a58bee21cc59982f301490eee0d7849886fb0dc442f85190ba20dbc07483bb0bc213cc3f0834310d20df466e878489e717840fe8113089621a4313837d10fa1e1406580b70b190eee1dd885f03fa14641b780e909e606dc43486270ffe1f8416480d9145e2b642c48909103a02bc2b589a5000626243b3822f119913ce29a87fe87770dbc0dd811310be07f428c838901d21a7c31385d90ffe0eec1648355103a0cac45d8909134a0e6400b88c5005205ac26280b7076213cc24a469f86de21a42eb86158dce1ffa2a5c5d7114514fe29f82330d2114661b780e90a32217a06cc1b5069e036210dc9f904361cfa29ac30705191466623837110d20a3418387950a96051c10b428d8bae156c1cf86c1141a06fc1b0851909f20a3429a4605817a02d43cf40958cd61a0c1ce839b030202522adc5d70d3e0e7c34181810931155e19e84db0aad09fe4df84a304fd155e23886de8a9707f4486829b0ffe24ac40e440d81ae21ca023c7370f5a011c29680850a95101e20686e1080d12ae26985591425082619186dc8373174423b853907ba12aa008c0bb002106b606184c50bb2256a0b7c3b3040222d20a6c1b9035a01ea021c98f0196010a034c3b11669010e26285d907561fe43fd8b1d029a07b40e8872115861cd4021402f86222694504816f135500b60348209005a00ba29bc33d0cd5130633281c6884f13145e543f1808226743f342758c7e1c120a2c6670a6e156c0a241b790be176443440e986de199c07481b7021f0d3c08782750da623120dbc36f01d206dc0f9c371063906de0db836f01d2199c0f941b786de03a418e837106de03a41aa81b706390f9e19e8426863b0f9c462853706390f9e333870e83e7) (ReplayFast.packedGroup 6 0x2eec4cb8aed1176004c57780150ec608c405b8826802b008442f8015088d01a641c806906de008442f862703fa24340ef881d0ffe22f442941df90be0084313801103fa243433981b70d9e147c25c8937032a1944474858912121ab424983ff1525060648387ee80d320e41b78015108e0044198832d004219cc0db885f0c4e07f448687ff10a601540c0401590be00843138673036e0044262806903fa0c4443e8807016e027c00a4167949616ac61182cb0ce105060dd840c817f02f40cc838e812f038c6a889bc80430dc4010408d86d20eea040c1a1011901a6315806880d71c643f089471166158410b402180020084035882b10d20934040885e80d721a40a0809700221b3c42f85e1000207f43f084d31822078c0b1881d0dd60c6c035885b0fce0fc4168819319d60e0c39f8aed0e722932035c85f03fa178400886cf1652050404b87e109a601ac60881e302c620740b380bf03be0b4414d8aed126e1c94563873e83bf1f8426981fd0bc22ca403581671072211c18d825919be086408d8b93093a19b20b3c1fd0bc23044577832b0c560a6c3578313160a14ca035c0c30fbe01aa0b1c6cf0622279c63d883a828321a41b781bb0226025c42f85e100221b3c594800103fa031c459881d06560cc4056885302aa211c26d89fd0442058441c84cf028218ac14d8cdf007e00e45468519070212520a0c01106de025c0dd86cf10be07f42f080c711660cac056881d0662214c5948155108e058441c84db13fa086423886e911022ef449b83a50752005c24581411a0a1aec04d8363162232bc148811902ce1a3c34684f912c2002a0b0c2c5030d0556008833110a602b408986cf10be178400084c50ff207e405b847f107209c424084e10762142c4fe4097812e217c0fe88b5155a058c3f08a6d18222ab431585e103fa28ac12c8b05043e300204bc85f03fa004445a83a50bc20934089804706de06ec40e8351018e180c6668a57042e21441cc814708ae0b0403d883711a2025c20340c786a206ec1cc82cf0f2a096410c8302804321a40aa8021018e217a010c15502c200841b781d5903a060e63f87fe80430044434885f03fa1b3c196831106620dbc3ff87e110a60c1c2fa84d312622c0c43e8ad9108e02bc0c088390bbe00840c1861d0c560a5c0ea86f11486050432386b30d2e10d427841d590be18ac18881fd002229343cc876d16421e3423781d507b6089c5dc8b948307217c2ef801103fa1b3c49b8589139a0ea40a0418188e21ba41ee84d9030e2924086415582c221a4000885f02aa1f8441587ff0302320c40e418183fa0c444a382bc82ab0584434836f02aa20743ff834f06d20eec64841638b8e07f4262890d0c56188c3f0806b818601aa0aac01110be171c2b3800103fa0c44198890d10fa22d43158017052e05543f08853108e134c057880f18021c94395872704a10556188885f03fa251c0aa416190d200040b08181105505860b188690022217c0fe836f0376058440e87ff06620c1c1aa85f510a604ec42380d7081a11c426d8a77123e09fa09dc01110be1fe409d883882c7058c1b741818e3218520b1c85f0b8e00440fe80550ffd058601587fe82ab217c0fe80110d9e13140b78567121a188c315831110fa02dc14b8271101e1db20a9c7a915e10506008885f0ad215ac59089670e4e18c45214123859e1c3a08cc39f06c6051c3ca411782c20d92074c31b08b612dc2868418814b175c547839a813b19ec27b869a811f09342eb8a8f0ac61bcc33586c10a85011e0fb85e1030500d60b18398805b1b0433540238376175c317401596421622008c37d06de03a442f804708fa00b400885e103ee005426981990176076200ac24d0fc200542eb88690c72008c40e81b506a226d446f402383ee178455e847d10fa187c06280b302b61eac41c802310a612e4437872910e2077a011c47112860bec4ff8103001614e4458815311c900563f08015079e207200ac7e1002a17440fb85e108960504434401586221f842f08567044a0054620855710a500562f0801480231ffc016885f06fa0dbc074802309a602ec01a81e1011e175c43480110745023e05d81130ffe0be41cd839f069e20740088c7d10d2214c19e8683030214e40aa8641011e0ac201ac87d0745008e1b7837d0ffe1f8404e81e1006a175c01182f90429008e02380e910d20dbc015881d06aa0df417c802d071a08dc10c884b09ce008a01ac7ff006a1f8204ec04706de1ffc015881d06aa00b442f837d01d202742eb886910fa02b40ad87ab0ada20e459980a50a861d5445a86c7114902763ff803586aa2132016c85f008e0df41b780e9013a1f84016824d03ee046440e8123006a0f142eb8869022e0f943f386090aed045e0fb85e100962af41958ad91822134c23e8839022e086c12c825b023621c4159846b15d90ace600846b1779086e41c82191a0610541a3845110a5045e0fb80e3022e04544a1825b19be214c159855308762f0201ac7e10096046440e812315b230440fb85e109a611f448688b5084200d42eb88690436300439287e710b610fc11182e30aa6064c39f421b843e0dec33a825882470c3c32d81bf077d00d63f081f708fa129401a885b059e0e7c0d781bf00f61984681403583ee1f84486804b116a10842b38c110bc2048c01a80bf064e))) (q (q (ReplayFast.packedGroup 6 0x4c00886cf098a03244c58ac7090e0e9424186ad0fbe304c4af87cb15ce02d45db8aa10dfe213c1bf87d70302204a09ac85f04ea004a021c155065a004442f801308fa068c001816d039a1fc43f081570086354440f80e300b60d4c2b2891905ea053409a41cd8fc2000c0aa81b78376153a0b6c85f002613142ec81f703f205b20c1c21d062e03da0b7c315016e0caa0b6c013098a004442f85d9013e2af423e81a3000609cc40641558fc22074339801300221514001847d034620ac0b587ff0376217c2ec81f7130e2af40aa407395e20884467401b80e6113200bc6bb0eaa13e2009c013002e211a00cc9a50d522f9442a8124802f005c00c81c30006006c0acc8690e3218ba00dc0190386217c00d85e10022004c0d1800303ee2af40a087e10a9e207442f81f7000600444c38133062202dc06583730ee61dd4393876b0ad60a020a0c85f03ee1784001869e8037006c00b40e5899a217c0018c0f0d62156c4a4401b8032070c001885f01ca21a454787190ffe006c3f080c319f20504429883908a617fc22289d281cb1ffc00183450032070c001856d0fc22074266885f0bb2056459a83b1076613340728467140105661888c0e803300640098846828313344ac40198282217c3f084cd017a0e4400b800302b20064434871908a61ffc060888a81cb133442f801119721764367808b143900660a087e110be02f426685d902b20f9400b80030ffe03941248345090a00640f681cd103905660a087e1017a133442f8487075620e20a0c85f0282005c0e480030192261c0a1c54f1039050600180170277072407ec56d0ffd022e42f81ed00220744392876d1586192c1358ab90cf6022c57840f98eae2cc455d876d1046182c33885be802f004c00b40e5981e1ac450040338b5e0394135876c80270dbc4d680f90066004c126800310d22a3c38c850701fa114c28080c108321a64523864708161c2207ec0f910d200cc0e484e50026093407e8351131a26ba07ec0f9000621a401985070026093442f850103ce236207cc00301f20f94008801310be1784367803303921394089847d03ee244440e82eb10fa02b406280b302b227f410e87310e4e1c943c580fd076a189420e85890d021a9c171882d15e205e438040fd90be00440fb85e1177a162c56186a70d5a13d428b852513fe214a07cc0330ce6004c12686090022217c2f086cf0392139400181f71222207441c82eb10fa2af405680c5016605644fe8219043a1cc4393879301f20e946288b3f178e13bc28385bd0b7210641ef861908e228dc24540f980220bac42f81f70bc22ef42c58ac30d4e1ab427a852717b204c422183f481b720e440e8041026621ea019c9ad0066000c43480db0922261206dc0db0fc100ce3f080f901fa0cb44d683e510be004c0088c1103ee1784367838908fa02ec19586ab0d5e0c4c687858b0c4a30040198b0505aa19d437f86fd02f60e0a07cc7e101fa0cb44d682af10be004c0fb8c1101760cac57c86af062620e40fb85e110b624ec26a83af05aa2d240b680f881fb1f844d680db8026217c05d8cbe817f034407e826480271ffc009813b142d004e1b78003068a1f8405f885f0bb200441c480db09c60f9423e8003103a0c4456c80130ace19344b98a4f10ee0f4c114811d07021a1c30e86250282078445a821310f9050617c84e305520a1c4a680670016014c1e1855f080904765ef881910a5004e008885f01b6000c36782f90bee1264381838106fe26b4466821906222b6405d887d03c207b413c80130062065c08e40db942e036c09dc1c9000615b206dc00110561f8409d89ac81a7034c06d800a82770044367885f017e17641578003068a0be405d85010a0e20e440e813b08320c4443e828b15b207840f682a90b86063443d803d002504ee008885f0bb219cc3008a4f0432159c05d82af107220741d7822b045221f443d81e1101102a614184a901520d9205fc869000220ac3ff849b19061f8440e89ad0e32000c54780bb10fa07844a680c10551028606084288043008442340699396129c25040218ffe00440d18021014201a442f8a830fc101a642f83ab00d21a8c0ab40a18042000c00881a3098a21a4367885f014220ac3f080c3017e20741a783490fbe2aec0b784a50ace171c08d853706561acc0f682d708d233fa08dc00300221bbc2d240a1905601a6015881c804321a4010875910bd0086188885f098a0044403800303461b3c01087e10186050c498887d0fbe2aec0f6837301420a9c3b9856906320742010c0110346005c1aa885f1072016c2ff88290275005e00881a3105500561aa814080271cfc39787250eca08bc66340038006008442f81fd0bb6004c28a83ee8027004c42f802103fa176c1b882bc8027217c01081fd0002189c486801303aa20aa009c0210ce606dc42f81fd0c4e004436788bb075210fc3f68909157a2434267833110fa0dc451e8a8d14e22ea41fc811b005d000e00a80210ce606dc42f862703fa000c16d83ef0492148420f899711762f94009896480070054001885f03fa0084313881d06de24340c1400386e20af442f80210ce606dc0fe862700221b3c2c4856b10fa22ec00b89a50622311c06180b70c6e000c39587670ea208bc07b401580d2217c01080110b8a0b6c33981b70c4e160c29086510876) (ReplayFast.packedGroup 6 0x8a65a18002844f00441db421f8bde000a10dc35d0005085659b8002842724bc001420d8ebe000a102c5ed0005080616f800283fb1e8c00141f9956e000a0fbc401000507b6170800283cf1d4c00141e385fa000a0efc3250005076e38d800283b329a40014127824e000a0eac23f000507464898002839b1a9400141c79a12000a0dfc92d000506f63728002836f322400141b3993e000a0d7c635000506b646a8002834730f4001419f9532000a0c3ca1b0005060e530800283031f4c001416d923a000a0adc4490005055e216800282ab1664001414d840a000a0a0c20d000504e62fc8002826b0cd40014129878e000a08fc3cb0005046e2c98002822f165400141118b36000a082c59d000503fe2ba800281fb15cc00140f99552000a073c5fb000503961de8002818b0f0400140bd8bfa000a059c87f000502ae3658002811b000c36582cc8117000c2e885710d9617b4554861b128a0bc41c985b88113000c26d835501ae06ec0d9813914ee231407f823b1259017e001857110f21b2c31c81c7107e16c43644055800615c447e85ef0ebe059a023c0030bda271a019c00305b615c441c8171008229e43238c3304b90076001857106ba17bc0f087e28037000c38c85ed15522a3c1e48694802b2cbc538401384420b540cf40118afa000e0008033108e000c60e80148007004402f80030f850016015835109b621ac082800516a61b32008c82b103a005400e885f03ee017c089804710fa0314059801b0022004c198885300aa20e200dc01502b60044367801310be178400184cf0f5630142e48441003501560098011030e27fc04484ff11c9007602f881d0026004442f803300060cc404585c70ffe214c17c835508e2136c02a81e114a215b42a28b3317d20bb43aa801d051d022e3ff801100260cc4429835500060044019885f067e20e42ef805503c200741524089802606f4008405f8066211c00a805f183a004c04484d30fc10226009885f002a00cc3f08199017602243ff85e103ee0762044c0150022004c3f0885f0332076c44f885280bf005460e87e100260044367885f002a000c0cc84d3017620744c383110ffe0cac08f8c0d15b20be4073805f0bb221c4045405f802a02ec009819909a6004408f80e710be0c4456c832b03da1cac3928033181a23c402f872703c204944c387ff0d9e21a404685670b8e1acc3a086ef0111023601885f5093209e441c8219007a2bc4467408981122b542c340898026134c00a81990022303400180ab0aa5008647683fa802b0dbc00a83890026000c008885f0d9e134c04685e103ee294c0108253155a22d421080bd081e1bc428d862d0f4e022205ec85f155a159c60880130006004408d8ac70822194c2d48b390446087c5aa872f017a1c9a010c01310be02342f080150042134c00881f714a61b3c196838901f20394378851d118103e642f85e10066211c00984d30022107c2a48b3b0a2e214c4ff883900820ea41fd40e590be023400a803303ee0e2408d80e50c163412072c7a90026217c2f084d30022294c01988470d9e2b1c04488a70a2e147c59288530dfe27fc15a885b1071023600a80030042044c04687fe817b08b456c408d869e02342e74021802a004c008885f0d9e134c05e881d06222b6401085e103ee30440b18c4f08562ba2010c85f017a000c3ff82f90042159c2e3835f0c7a0a2c6814021802a02f440e80030ffe0be4008801310be24c4198885307120d7c68180211a0e0a2c41c85d9087e1eac15681a10c3a267a05ec033108d010e0d781bf05ce01ec14181170559005600a8033008602f43ed4043802a000c0db40158fc2000c0dd80fd002a217c023881c802b005402180bd800603a2021c015000600cc46f87da802b00543f040218026058400840158086207401080d70376000c009801106621ffc429801506aa05ac26d84710a8a29dc48f82f2804300cc009800300221fd4010816b0ce61512021c0430fc1018616284188087010c42f85e1002600443678003071200cc0dd8847103a214c06b84db08e21ba40b08839099e01a44fe85c907a60dcc11089930e861dd2021c01300c20042019c01108fa068c415801308fa00cc01081350022004c23e80330042068c02181410fc1010e001803310d22a3c02181bb1449010e009847d0066008409a801308fa00cc0108011034620740a0801308fa00cc010885f130e004400983310d9e217c262847d006600842f081a3000607e405b83730ee61d3c0c187268067004c262885f0086053419680c300662a9c45b8b01143a0ecc59387448067217c00886cf002613142ec8043000611f4094814d017a068c3f880c30fbe027c33980e513ea0924088848503da08042c0803309222edc34384af0cfa2fe407c40bd829a0cb402180110d9e217c00984c50bb211f40d1809f02aa066405e8aa7116e2b9c4c588710d620ecc5638bb70dfe0e0c15d82b505722ae433e86050b0a3392019c85f00221b3c00984c50fbe027c021819300650556001814d025219cc00980110a8a1ffc1a784a4829b004c42f8129008606b440e4129826a05b2021c0110d9e217c00984c50bb2010c57380b508fa068c3e580c918261f7c241898b0d5a2b1c09a814d065a2edc55086ff109e04a40ab87e0825304a463f87d4829b217c2ec8043026a)) (q (ReplayFast.packedGroup 6 0x6c00486db0036003c02380ab001200141a885d1045a0c6c046886516b2040429f8360808f011c00740558cb2087c066403f8392199c1aa839c801f003c00d8a17045a00242e884e50216199c3868ba2801f0154391805500362074225886901f60e242e88009022611f403087ff03de2ec416d887d06e20864110825f015a003c28c80891072133c01f89f9089e348a044c00909ce09d410f80cd052d01861b8823b00120d540ae822d037602241cc83df045216dc13080da80ab006c02a80090ba20dbc0e4806880ab006c04588690ba202fc41c843f099e03ec40e8311015608b40308c050656078404e80550832073409a8110813b18e4055847b00160ab430e809c821702ac239847b05060744005408b81560a1c106808a80d3199c32140618a1a01a42608060817f0024273821f043604f4103820f08e6017e00580d103b9006e1b7800900360d443758375038a017c08584e5017e2484005824118d5042e00480ab000a214c1a886eb045a02345ac80e304ae118c1a0841906e2143202fc01b008f237c00440339a1a20e200ec473107e06bc120820705121062004c7e1008e00cc375800100be20ac63f87ff001220e413a85010c3a0072004c0ab000220ac63f87ff03de1bac1168b7b0011017e02380330dd608b402f813502ae023420c405f815600044158c7f0ffe1bac1168275107226b405d893b01c60c6c04684b7069a073410c88570221011e3f080011056011c01986eb015608b463f805f0ffe20e4686800990d20814178808d0012106202fc03318fe011c23e87ff1072255402f81571a09017e41c80ab006631fc3ff86eb045a0ab4085886908060e94088820700bd042e11682ad0251011e019810b04ea187400080470dd608b43ff808d003b0bec07d801c8217086c01986eb015608b4103820f00bf20fc694404798fe20aa019c01b0fc20004415803300be20e4023844b10d234340f987fe808f1f84000882b0cce207402381e1057621f41ad80bb0949011e000882b0cce011c057c35b092d017e10d810b030100ce3f080011056006c2e880ab045a017c095883902c2067c07d843f00661ffc11d816d015e05340af40af847608b4057419f8ba208b443485d70c360814152845f0d1616dc17d853907bd0586000882b103a0c442e8844b10d203ec21f81610ffe31ec53c80411636004c00a80ef098612fc268826882571f842e883e504ea1874095819f01f6004400ec2db153e00720cfc00109e620aa095c21b03c2207443e80bb0255039e0738868830b199c2524181843e140409e4047845a08ec280804682c302ac15982f5051d04f615d822d0156079c08d81cd0cca0b1c066412b84ea04d4034c15700c1017e256886314ca11c45d382cc804306040ab841880370dbc00d881d0042042c40e802100be081c107800b0a0e14042bd405f804208b428080550832073409e4055845a011c18786390016055c191805e80430cc442984db0dd201540c28839099e008443480fb087e1b8c034402180420154198885309b611c40e886e901560dc4141808904210086102822d015609c4010815480ab0cc442984db08e2074437480ab08fa015441c84cf025221a407d843f00d203441418a2080d3136c23880ab09162a5c0344129845a02ac10282f10f7e18e435f40db847608b4055822f02aa184c0948432808f02ac0aa81df0399006e00d881d008e0dc43f080db135a21a407d80ab0a8a0cc426988530dd2058401988390ffe10fc11d8c67033e191c167823104c60e6a06dc8690fc202ac10d89ad055e20e407d822d066210fc42986e900661ffc11d80af845e0bd40aa40478036011c1b88205045a0bc440e80af05fa04ac1ad826302da0534595800b14921062057c205045a02ac23e833110a611c43748b9105060c8c4e182511a09011e00d83710156011c6814021823e11cc11680ab0662214c37485908037006c40e88690fc203ec01081e1057621f43ff80af150a058a010c81d0fc221a407d821b055e18e401080bb03621ffc4f38c7b01b506c611680ab047605b4159800b03ce11ec3e38a0c80431f8410d82af107203ec40e838908fa00843ff813313ce31ec4d68331126229e418a885307a629c423886e90362313a010c0ab051e08ec0ef82c50399006e1c4822d015619cc102820d01f20b84143811b03c2006c1d2881d0fc220e43ff82af0bd601044988020827b04d40c04003827a000a18fcbc900050c665ed800282ff0f5c00140dd82fe000a008c01101b90c5600883b886270db400142f185e2000a187c37700050bf624f800285f70de400142f58b1e000a179c89100050b864a2800282bb057400142df8b3e000a16bc35900050b365398002858312ec001420f841e000a15dcaf30005082e105800284ab095400142b98c66000a15bc59700050ad61b58002856720c400142ad90f2000a152c42300050a6e38e800284df00441374207840e000a14bcb15000507760ee8002851f1eec0014287870e000a141c8b900050a06446800284ff0f44001427b84f6000a13ac8fd000509ce630800284e31ec4001426b87e6000a004c0090005099642c800284b724e400142538f3a000a0d2c1a50005094648a800284931e6c001423f96ee000a11dc5f1000508c65038002845f252c001422d8ae2000a115cb070005) (ReplayFast.packedGroup 6 0x2763ff81c30e320274392874d019a12341ef80b10cbe2cb2066c20510a603dc374821916222cb205fc00906be2cb41328209057102de10e81e504b102c6102822d0b6e0a4c2dd409d95ea2c22039c317043a17a4578833680e30dbc1f28013000a012c00481c300e201cc2748847103a1ffc0f7809d10d203ec16d887d015a032c05b8b0917621024398821900621e4c109813707b2214c07184b3136d027638c845304d62cb2039c07100260014044407180260024002884703860d7c0588853165a295413280ad09fa0ae201cc71908a62a3c07c869c80270dbc00481c3002608ec002804b045a00e40388355093621a4423881d059200340398165165a23841ef885313ba0e9404e815503b205340a086170016287c3ad8c72813b070c006835504761aec35a84f904da15740e5407381f608ec05680cf01aa21f40058ba50c8e0912038c009002600e400288470fc2207441c870b00c3030c0e1838910fa0a7c0fd81e90b4621a42f28018808b192c2d34039803a140c0f3401386de002400980c107ca0934030401380120f94126842900c1002600b881d00e6001402580090ba20c4442387ff008a20e42f5801303de05bc43e894701960d0c434843f05b62ec42c68c67161208843108a448027001442384c5013a21a421f8013182619143e5818f0f55004e04e8869087e001442384c5071217443d585490316145c0bc8013096a26e43f080ad06be0a8c3418169072e0fa421840138bd6004c0388039081e0f6c3c8852c808b1ffc00288470622174411683e5043e112c43480fb017e07bc16d8bb102de21f44a384091612086406587210b721cd432382e9008902fe0028847017e214c60987ff000a211c26280bf10a612d43f0821f0376295405686390bc613ec0a4850f037a002a05fc21f045a08545258213040e199410c88cd01c606e40f38419002b03940824013887e133c0208a791636004c00a40b18c720852038c03907b61e4c3c787610cba01c40d340399266264c01c81ab034e088416a875d17022d1415f8336813b186c10285d701f22a3c34a4073903a0024024809d0476174411680b100e60f941ef85b70c8e186c43480fb12d501ce12680728163214c60982c319f21f8204ec09d049a012c1c48371089621a400880fb087e02c418889a5121219ec323823104320cdc180833a8163027c3f080a783760d541cc88c5020614ec0c4409f86220a7c4a3409d849a0e2404e801d03fa1874434809f002203ec3d5843f134a067204fc24d07120b0c00887e101f610fc06189f5134a1a042ac81c0813b09341f2807388960186008886880930014423402f898a0c4436780c3126231ec43e8a8b03ca2b241bf8a74804b2a2c56440098012005e00280491055002600f801700120e24012861d0d9e00140308113108e20740d982fb098a0dc404580fb1072027c21f8a3d121200ba030c61d000a211c3f0881d03660bec061808b107203ec21f887d05321a02012c0610dd2005c0048005108e20742628371037601cc3ff81ef10fa05bc05680cb001e20e42f5809d10d20814012409d8ffe0b6c5d88a3d01b5009641c87ff03762074002822d004a05a42878425028e172411f879503ae1a5c1e98663132601ec5ec888700622e62012c005045a0f3408d81050d7600944018210801f087c10a800f06420c32039c35513d215141ce4061800a10f43748017108e1f8440e80c3011221f411d81e103d207ec14c829d045e041415386b9074a16cc3fd84ed10721c943cb808115e1005e00481e7003e0274004800500c20074423881d0ffe131400b84270f9607942bc886700e201ca00bc839003a1ffc2f58005108e13140dd80170a8a21a404f8a3d0266143c20d8af517022a6c306826e802f0c440028205151e005c0de804700da0784103887d001602b427e409d8012079c002843d0012018400e88470fc2207441c87ff018601042f58a8b0162058a00ec00505760be400e82b680c318e410a82bb05f20adc15480e505161062004c413082e002403080cd0866007c20b8477013a1ba41028005045a20741b881bb1492052c05387ff03de21f40568169079a23941418155004a002a053c355060e029a017c67b005e21c45db40618012033400f841708ee02740028847103a20e42628371029613dc3ab85c900c21ffc2f580bf040a21a416d8bb101b704c420440bf882602fa030c4770826239403040a78476094c05381be819b002400289cf0a2213ec31c835f0bcd005e002822d040a2a3c02381d903c2005c19580ad07d1027611684e1043e292c1ee821311ae0b2c081867111a207dc03d4009882e104c0028389087a13ec00488470fc220740618cf9143a172424381e1074a02744728280813b214c00288470186187407c81c7011603ec41c89a513ea10fc247899e80130014004801f09f6104c52480890476027405fc005045a23940ec409d83da11840054009800a1444021809d05760be400482b100ca005a04ec35b073a1514046ca8f0731022e116821f02cd022642387e1103a1ffc061802680c30014116823b03b2084c47c821901c6233440e4047830e00761e682b08037211c3f08d2b0ffd003e374822d043e0f740eb822a80130aec1174005800a1c8c007801b0ba202ac116831b011a1b2400e830f055a04d420c4005801e)))) (q (q (ReplayFast.packedGroup 6 0x211c0f7806a80331f840e18025014221a44d68847003220741a7831b06d20e6418284f8803300142e680c3099a0e24188894703d207ec04f8018804b00941af804e80ab0bac0c24039827200e2010c02d051a015431d8685061631cc36286bb0642045c4e1811a8027001400981bb00ae008401583510ffe17540f780c714521514039c1b51369008600280130042015c2628113103a0c4403987ff0e1217540f782250c8e096416882db05b221a4444802d0df6113c2a64073800a004c0dd80bd06aa016c006827d118a0c140a38c7309f22394362832104b6002a016c54b0bae00b402a4057800a004c01084c502260e2410580570ffe207438485d5044a27b464b838b02ee066c039886905d60e144fd877b016e219a039c64701f22a3c09c86970d2a10d45bc85d680af0014009820b03760d4435080570a8a06d41cc82ef048e0b9a02bc35103760232010c0050376211c0d284e701ae015c3ff88690baa00840f782db1762097c1128031103a0d4409f40578272015a02cc3510a9606ec66683390a7a0e64236879480af02ac06284e701ae075412882968043031427380d704aa077428682c508ea0ae40104055851a175c025c3950231009605e82f905760d3c13b82390776173a009c0250026131402580530fc21ffc0618cce80a703641a7836907762084648854480970094009800500961f8440e80eb0ffd012e02581e10fc231bc40e404b800a012c05e84c50fc220740618053083221f455d831305320a7c43485cd0ab222a2029c0fd0186121c1d2810502aa1aec651404b9492012c0a681410015012e0a58a49082e02f4025814f00162314029829504f1012e0a58417017a03fc0c8832109f20c1402c830906cd0096009847d004a0ce425b81e700961062012c005002613143f0881d06be030c188804f06b61ffc384802f014a251c43481f503ca193c2ac8024809f001405e82f90576151c176824b04f201640298c730015004e00988468097010c004403b9096016200ac2bb017a04d400a4027800a1b442ea8c7b13ce089404189ed192e331c1c589890e4e00ec0d08bfd04b9004e00980270096034c1488d028097001418d87e109a61ffc16688531a0603f46518249009221a40da85231675012644d8004804f001400980c501561f8440e87ff062208942618853059a0b1405680d3004e080201ec34f04fe02f417c82bb034609dc0d68c6d001608e435e8106802709fc06e814105fd002618d8491042e11e427c814905ce0fa40bf80de800b0dbc0028013047a0022002c00900260d440dd80490be6004c004803d0092012c0028839049e21a2002c00903760d4401586eb000a0e640f882e7161a0c0c4c684eb0a761a442da8c6480971bac1a14049807a004c004804906ea20e403a804b10d2093c46f404b86a226ba024c01300120d4408986eb000a211c04b8b58807b004c0048351005600f422587ff10d2237c07d82db03de096410c8864807b004c0dd800906a20014367884706ea01dc03a87c110a612cc02b8005108e1bac28f8d1115ed004e009836e802f06f420c40138026001400486eb108e1f8400b803d18fe20e43ff89690cce1c441b8863f00e100f60028847099a1bac196821f18fe00f43ff837100e206642138b01154e02e40f2856e807b1bac116863f0541004e002889d105600f400280090dd60cb40098c7f108e1f8441c87ff0e16307c020831b09aa2c8c09080e3069a08643f381f503ca242c6744013807a004c0048005108e1f8426680c9043e08b41b88039096e01241218671149625b44294049843e1bac11682130b7202a4338403d800a227441580178012005c3758005063631fc19c88470e161f8441c87ff018617ac020804f0241005e00480490672012c63f87ff03de28743f04013800a002400b803d002631fc00d40138026005c01e80090dd60c6c63f80490fc220e43ff80c30bd6010449d804f81c60d3410c87e704ba07840f782cf03ce01161af82b0807b005c002800918fe00f40048045002e31fc10f86eb045a01243f087ff0186012c0f7832b0d56099c4298a4b042608cc52b404b843e079c25b841901ca06f40fc810511ca081c17240458012005c63f8005002600f642387e10ffe28740fa83f680270ce400440118cce013a007c0a301c100260048013001e0dc42e88c1d0cce01c431f866a801f004c002804b001200040088847103a20ac3ff80c90622003c41c83710656078401e8869008a26e4429404784de1bbc50740458622032419581f50992123455d898b0c8a121c05a87af074e011402a403d800a0814547801d81f2011a007c371043e2074002884701920004415803910fa0784007808b06ad003e10f800f020a22bc42940118026002440e8371000a211c000882b002220e412681fd10d2179400e861d03ce2694277803d0fc207242b6403d8bca1324064818d0d0e192c243898b074e1ef401e81971321004611d824d07ca00444348371007101c661c806880ab1ea4039876c80270dbc038801300120274333844b0ffe21a407d81ef05b62cb44b18054813b002437a407186de01c400980050096002405f8847103a20e43ff83110bd607bc4a3887d015a032c3ff81ef02de1f8418888390386027443482db17621024098803102f20e040ba817302fa038c079842f026d) (q (ReplayFast.packedGroup 6 0x19cc2a28009000628cc00c8ccd0e110066001823702d500560048019002a21a400d837100b1006e00286d7000620e42e98869022613141c4881d06e206ec4f4807d0ffd005600280190012000c00a83511072115c6668852802b0014262847d000600543fe881d0e121ffc4f686570702006c3e5807e8037001440e81130dae0e2403e4015800a000c1aa886901ce0c1c15d81db01f209dc1e685548013001400180090b9a00940028019002a00243398545098a1b5c32685cd14860cb400d805b087e2ecc33f87e10ffe0b8c16a80c30082100c2848b2312761cbc37b83ad1216296c023401b80060d3c11b84a48013005400c80090fc2006c66987fe80370dc40294009802a006423e8003003a006c02d87e10ffe030c265818b067212dc0048418802b001400c84c500060e2400a864d0b9a00e402d843f0cfe00bc40e82eb000a1b5c51e8091038100be26280870aa5005600c84c508fa000c0178089107220743f088691166039c18380c3002900be23e801d103a1f8401787fe803b000c43483070039007e00289170d5a14c200cc847003e015c00c405b800620e202bc00500060d441f08c071072115c429401980ae0dc400280190dae000c3fe8a651072016c3f087ff10a607bc1ea851f182e27bc58b86570ca610dc076405b803e11c4376850d058a106418d818280af0064001805101d2007a02ac02b00a5011600286d70c9a290c21f8bb30cfe0b4c314862105ba054c5cb401f8032011402a8005000620e4423881d003e1c243ff84cf08e2136c32b89ed03a21bec1c0837118aa323439786391942026c0054055808a006400286d700061ff40898389107220743ff84cf00f9011600c804480a320e4027c7e1009b25543ff4045800a000c3fe8a65107220743f087090ffe279c63d865713da325c11289890df6080c3d040198032211a00ec2bb10d2039c00e4019803201140018236808b0014001803905f20aec41c8bb30c3a011201cc0050b9a00966168838803321a4073801901560dc407c81db0576045c08f80670631006643480e701563414179825105220bdc4e14015800a21f40f081fb03d20a7414c808114460dfc2a04013800a0c1c00180f903b60aec158811f05520194425805d04f1004600285cd174a2872007c0050b9a282a001c003002a00640098011108e003c0f5401186e2095428084e90582079c156883f00bd000e00280150032004c008802510d21934001870906e22442001c02b000500960028015003200e41f181390e32114c26e8c570f2a030434e40158fc2006400980150cce009442384cd07ce214c02687ff096a0dc440e81b5092201c2026c7e101760dc401dc66707ce214c3f083450d6e20740c58b5e804b006400985010a0e10641b882c1061e15ec0054015800a004c3f080bb0da200641f283890022211c266802510d219342e680150ffe1c241b882eb15f212dc01d84190836013c51c8abf0efe01342d7852504de0e0c307884e809f133405d898a809b00142e684cd0da228e455f85af1576309c569403b86362964173863906c612443e38c3900f6115402680630131005600280130b9a19342668371000a02f41268013017600641c4801505f20d1415d804f103a0634028861d03da0aa401d806e80a326943434025803200940094011800a006400980c50a020bf4434864d00221c241b884b71745004605e837103ce0aec0824003800a00640e484e9002602f41aa8002801f006433381c909d2004c07a833d188600444f2400380b61684001800e80730064274801308a604e44e4846509ee2792012c37100710066012885300260cbc002802510a60f8c00c8389034a139c3ff805100aa00141a881a50079015600281a50ffe175440e8709044a325c4f6838b02ee03c42444051800a12e459d84350a46049c434403d80e60012012c019199a00141f28013103a009442384c5019200f43ff85d5044a109c0fa81e516de120a01ec01306e2082a012c81d09c2004c23e80ab018a095416680d11442009419e837102160802012c005034a1ffc06282eb10d20dc409c82de8033006400987e110a6218c0cc80bb007a1ffc0128c13108e2c0409280e30062014400281b5025d014600280c50a3e154421a8523046a04e4434403d80260cbc00988f1103a0dc401e4019800a1f84269801300321bb4028812f01c62c02028c6ed09a6074c009401980261f8405d848d103a009400c8227108d0096002881d09a61ffc3848c97071621f463d8a8b1209006600984d908e21f8405d819909a60dc415d8b570d7a09ca009c0130032009402b86670a06015443480510a0a00143ff85cd1406207202bc005002600644d68025108e01443ff85d500ae21a416d82eb0c9a20741a883fd10a62ec4204867d0966086411182e90c5218841a5852901c6042202bc0050026006422987190272030434986470a0a1c22028c0050da2004c00c84e9038600ac1aa805b103a014405183110016053413d4025800a004c00c820b00ae199c35087090c8e199c0124057800a006410587ff002600e443481c305d6050a02ac66708a604e403c8bec804b0514334401980261f8400c87ff004a07bc50e82bc804b004c01288690032015c02a406b8cce1b543874057896e2cb202ac0050ffe20741ad8054804b00643ff82fd0072) (ReplayFast.packedGroup 5 0x193400183e10712135c23887e1055e02ec1a2881d023a0dfc0c686870c7218741588067001606dc08640198012001c002864d00060e244d687e1108e0abc061898b032a28e455d817b0a561eb43b88372800f0024003801590d2126c3ff4007800e0dc4003800910d21ffc4d68003107200541578ab0802b1f844238c8300c22072003c009000e004e0e48158800f00144348a8f00121c6400183e1000e0abc3ee87d90faa132407382b505761f6c16b80ab11320bcc2978418800f0014009800910d2016c2e987ff000a2a3c07c871901ce076c0f182bb0d2a0b5c1d2843508b20fec018815b04f20d3c42582cb04960aac003806e802721a454780090e321c3a004c0150012006400983510079004e00c800300a200140018013003219cc30380150012016c00d87e11a1a1ffa00dc005036a0ce409784b70c72012400bc017189100660098003046e015400ac01300120e2400a801900b6001440e87090ffe193c01080048033000c11b805b000a06ec1aa85cd0006029c1cc8853059e231401484b102e2051c28b8647141a1a4200ac005002619cc00480030712299400a835b0c0e007421f8023009a006c00c4023800a1f5c3ea8bad0043089464b89ed0bd20c0200cc015003a001421f800300421fbc57e840317560e9440b8005067a173400c8105008607841cc82cf15110086002843f0b9a00dc01387f7067a00d416782e70cfe14ec34d401d80061f6440980270fe500560018237002a20e43f0801b903a00142e6843f05a60e242a980050622064c0d089f90e06288c08a81fb10f9005602d87e1000a10fc17c82bb0b9a19cc40e803710a60cf400a80198c3a079c33d85390d350056002833d05620aa4032806d0cde1a4429c853b050a1062009c0090026005400281b506a200ac4da40158026002400c886906e200240098015103a023c3ff4015800a175c001835501ce0c1c00a80930c762cca00cc8690032175c016828d11461a240104019804621a200ac5d706aa26ca009c01306e2002400a801310d2175c0da828d0636012c04a401580260dc443480050006004c41c80090fc2207429a87ff03de2812009c0030012005423e8013003a014400c4013802a11f4001801310721f844b4801d0ffd005643480030036002400a8839108e175c02780f900060d3c07382bb03c602cc14d845c8037002400a8019836a128c43440158006002402d8013108e21a42eb8a8f002a1ffc4aa808f0fad005607c80ab01ce0aec0f1829b0d2a045c22e863b063e223a009c00910d202941ad80e700260072004c0050006002400a85cd003220e412780451039006600280150c9a))) (q (q (ReplayFast.packedGroup 4 0x4c43480050e3207bc2ea800f103a195456881a8801f00142ea81ef044a09641b88122801b0014003824d00061f8400586730c0e00cc00280030fc20abc2ea864d049a1b4441c8709001e214c00686ed017624ec071812e801f0014020864d07aa2fbc00f8baf0c92240421c400d800a0934326870910a60ce431c80050dda12dc00b812e801700240058371000a002400587e1000620e4020824d0baa21a438c81230811002e001883910d21c64547870f0fc21c6405d84d5031618ba003c0050da2002400180070016005432685cd001e1fcc25e83d50b960034096400f802a000c00784bd1071003e002802b0b9a1b4400180050c9a20e440e83d50b9604b419985ac801b16b419987ef06a22a02005c00700161ffc0028003091a1f7432687e1001a00140018839103a0d3c540400d800a000c07785cb1071002e00388690ffe00140048003091a1f743688c830fc220e440e80ef0ba60f54188881b12f9001e00480070016214c09d8005039219343ff802b06aa2074007800d015a0592005c853000e00240058371135a001432687e10022211a005c7ff0032002400380030016307c00d88390fc2211c1a2881d031a00744c580050c9a065451c8ad306fe054200ec197161d006e157870b0fb5002e00282f90576006400480070b9a) (ReplayFast.packedGroup 3 0x20e438487ff10a6191c112800c80230024003803f0015003e33380031072003c3ff881d000a08940418647001a073a007c1c90cce0d544d98868801b00141f686ad112619a2005c0070012000c3f0800d0016004400780330ffd003e0da800300d620e43ff80bb001e1352008c667021d002e0068009001621a464187fe801b00441b8801100121f840018007001a199c05d803b015d00460038009063a0e82007c18b00d1003600283e10fba1c4c00d4007800a00241c480070baa0034007864d05d6004416d81ef1762097c33f8223010a016c1f5812d138a0e0c353817b157d0046002800f0c9a09344888708801f)) (q (ReplayFast.packedGroup 1 0x1b6c002800900160724003866700060f8400786730022181c40e800d0e2603d419e84df0942310c36186b908ee10640ec861303fd00363338003000a) (ReplayFast.packedGroup 0 0x220ac00480070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465784 : (runProg 6 (evenMask 217) (s2465784,get4 s2465784 0) p2465784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h30 h58 h60 h62 h64 h90 h93 h95 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2465784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z884 26),Z1858,(R Z2694 u124 124)⟩,⟨(R u7 Z339 7),(R (R Z1047 u5 5) u29 29),(R (R (R Z2138 u46 46) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨Z525,Z1223,(R u110 Z2356 110),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1572,Z2551,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u37 Z1911 37),Z2757⟩,⟨(R Z410 u137 137),Z1103,Z2217,(R u57 Z2920 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R u121 (R u93 Z1279 93) 121),Z2389,Z3317⟩,⟨Z776,(R Z1657 u95 95),Z2600,Z3691⟩⟩,⟨⟨⟨Z161,Z4134,Z161,Z161⟩,Z958,Z2029,(R Z2803 u126 126)⟩,⟨Z455,(R u71 Z1158 71),(R u60 Z2233 60),(R u121 Z2938 121)⟩,⟨(R (R Z620 u5 5) u29 29),Z1387,(R Z2432 u103 103),Z3385⟩,⟨Z799,Z1752,Z2646,Z3818⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,Z997,(R Z2061 u103 103),Z2837⟩,⟨(R Z491 u90 90),Z1200,Z2258,(R u57 Z3015 57)⟩,⟨Z680,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R u110 Z2477 110),Z3475⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 Z2662 60),(R (R Z3958 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1868,(R Z2699 u124 124)⟩,⟨(R u7 Z343 7),Z1056,(R u110 Z2154 110),Z2892⟩,⟨Z535,Z1227,(R u110 Z2368 110),(R Z3258 u125 125)⟩,⟨(R Z754 u95 95),Z1606,(R (R Z2563 u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u110 (R u101 Z1936 101) 110),Z2769⟩,⟨(R u65 Z424 65),(R Z1124 u94 94),Z2221,(R u57 Z2924 57)⟩,⟨Z577,(R u30 (R u26 Z1305 26) 30),Z2401,Z3322⟩,⟨Z780,Z1724,(R Z2616 u179 179),Z3706⟩⟩,⟨⟨⟨Z178,Z4139,Z178,Z178⟩,(R Z967 u67 67),(R Z2034 u39 39),Z2807⟩,⟨(R u26 Z459 26),(R u71 Z1171 71),(R u60 Z2237 60),(R (R u121 Z2945 121) u125 125)⟩,⟨(R u93 Z631 93),Z1391,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3412⟩,⟨Z803,Z1757,Z2650,Z3824⟩⟩,⟨⟨⟨Z290,(R (R Z4163 u62 62) u126 126),Z290,Z290⟩,Z1002,(R u57 Z2074 57),Z2847⟩,⟨Z497,Z1205,Z2267,(R u121 Z3039 121)⟩,⟨(R Z699 u94 94),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u57 Z2493 57),Z3506⟩,⟨(R u26 Z869 26),Z1822,Z2666,(R (R Z3978 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z911 u90 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2716 37)⟩,⟨(R u71 Z365 71),(R u93 Z1067 93),Z2188,Z2904⟩,⟨(R Z545 u67 67),(R u57 (R u26 Z1239 26) 57),(R (R u110 Z2378 110) u126 126),(R (R Z3263 u95 95) u125 125)⟩,⟨Z764,(R u30 Z1620 30),Z2579,Z3647⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R Z943 u3 3),(R u110 (R u101 Z1940 101) 110),Z2780⟩,⟨Z444,(R Z1128 u94 94),Z2225,(R u57 Z2928 57)⟩,⟨Z591,Z1353,Z2411,Z3327⟩,⟨Z788,Z1729,Z2625,Z3754⟩⟩,⟨⟨⟨Z182,Z4143,Z182,Z182⟩,Z973,Z2053,Z2815⟩,⟨Z470,Z1183,Z2241,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u93 Z644 93),Z1426,(R (R Z2460 u64 64) u176 176),Z3427⟩,⟨(R u1 Z821 1),(R Z1763 u97 97),Z2654,Z3868⟩⟩,⟨⟨(R u7 Z305 7),Z1008,(R u121 Z2093 121),(R Z2856 u103 103)⟩,⟨Z509,Z1212,(R u37 Z2287 37),(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),(R u30 (R u26 Z1517 26) 30),(R u121 Z2516 121),Z3599⟩,⟨Z876,(R Z1839 u164 164),Z2677,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101)⟩,⟨Z386,(R u30 Z1087 30),(R Z2195 u171 171),Z2909⟩,⟨Z551,(R u57 Z1251 57),Z2383,Z3310⟩,⟨Z771,(R (R Z1653 u94 94) u95 95),Z2591,Z3665⟩⟩,⟨⟨⟨Z157,(R (R Z4112 u62 62) u126 126),Z157,Z157⟩,Z948,Z2023,Z2792⟩,⟨Z451,(R u7 Z1143 7),(R u60 Z2229 60),(R u121 Z2933 121)⟩,⟨Z595,(R (R Z1364 u28 28) u155 155),Z2420,Z3353⟩,⟨Z795,(R Z1737 u33 33),Z2642,Z3811⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R (R Z992 u28 28) u148 148),Z2057,(R Z2829 u39 39)⟩,⟨Z481,Z1194,Z2251,(R u57 Z3011 57)⟩,⟨(R u30 Z658 30),(R (R Z1443 u90 90) u124 124),(R u110 Z2464 110),Z3449⟩,⟨(R u65 Z843 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2658 60),Z3948⟩⟩,⟨⟨(R u71 Z330 71),Z1019,(R u121 Z2106 121),Z2875⟩,⟨(R Z519 u3 3),Z1219,(R u110 (R u101 Z2307 101) 110),Z3227⟩,⟨(R u7 Z723 7),Z1560,(R u121 Z2529 121),Z3604⟩,⟨Z880,(R Z1843 u164 164),Z2685,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4008,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,Z1865,(R Z2695 u124 124)⟩,⟨(R u7 Z340 7),(R u93 Z1051 93),(R (R (R Z2140 u46 46) u58 58) u170 170),Z2887⟩,⟨Z526,Z1224,(R u110 Z2359 110),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z742 71),(R Z1574 u29 29),Z2557,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u101 Z1932 101),Z2760⟩,⟨(R u65 Z415 65),Z1105,Z2218,(R u57 Z2921 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u121 (R u93 Z1280 93) 121),Z2392,Z3318⟩,⟨Z777,(R Z1658 u94 94),Z2606,Z3696⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4135,(R Z162 u3 3),(R Z162 u3 3)⟩,Z961,Z2030,(R Z2804 u126 126)⟩,⟨(R u26 Z456 26),(R u71 Z1161 71),Z2234,(R u121 Z2942 121)⟩,⟨(R (R Z623 u5 5) u29 29),(R Z1388 u95 95),(R Z2434 u103 103),Z3386⟩,⟨Z800,Z1753,Z2647,Z3820⟩⟩,⟨⟨⟨Z285,Z4158,Z285,Z285⟩,Z998,Z2064,Z2839⟩,⟨Z493,Z1201,Z2260,(R u121 Z3036 121)⟩,⟨(R u110 Z682 110),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2486,Z3500⟩,⟨Z865,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2663,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4013,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z903,Z1869,Z2700⟩,⟨(R u7 Z344 7),(R u93 Z1058 93),Z2167,Z2896⟩,⟨Z538,Z1228,(R u110 Z2370 110),(R (R Z3259 u95 95) u125 125)⟩,⟨Z758,(R u30 Z1608 30),(R (R Z2565 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4077 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u101 Z1937 101),Z2772⟩,⟨Z436,Z1125,Z2222,(R u57 Z2925 57)⟩,⟨Z579,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2404 u39 39),Z3323⟩,⟨Z782,Z1726,(R Z2618 u179 179),Z3750⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,(R Z969 u67 67),Z2050,Z2808⟩,⟨(R u26 Z460 26),(R u71 Z1174 71),Z2238,(R u121 Z2980 121)⟩,⟨(R u93 Z635 93),(R Z1392 u95 95),(R (R Z2457 u46 46) u176 176),Z3417⟩,⟨Z804,Z1758,Z2651,Z3825⟩⟩,⟨⟨⟨Z291,Z4164,Z291,Z291⟩,Z1003,(R u57 Z2076 57),Z2850⟩,⟨Z499,Z1206,(R Z2270 u124 124),(R u121 Z3040 121)⟩,⟨Z705,(R u30 (R u26 Z1511 26) 30),(R u57 Z2497 57),Z3522⟩,⟨Z871,Z1825,(R u60 Z2667 60),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z912 u90 90),(R u101 Z1891 101),(R u101 Z2729 101)⟩,⟨(R u71 Z367 71),(R Z1072 u69 69),(R Z2191 u171 171),Z2906⟩,⟨Z546,(R u57 (R u26 Z1244 26) 57),(R (R u110 Z2380 110) u126 126),Z3298⟩,⟨Z765,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2588,Z3651⟩⟩,⟨⟨⟨Z153,Z4108,Z153,Z153⟩,Z944,(R u101 Z1941 101),Z2783⟩,⟨(R u26 Z446 26),(R u7 Z1135 7),(R u60 Z2226 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z592,Z1358,Z2414,Z3328⟩,⟨Z790,Z1732,Z2626,Z3756⟩⟩,⟨⟨⟨Z183,(R (R Z4145 u62 62) u126 126),Z183,Z183⟩,Z976,Z2054,Z2817⟩,⟨Z473,Z1186,(R u60 Z2242 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z647 u69 69),Z1428,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3430⟩,⟨(R u1 Z827 1),Z1765,(R u60 Z2655 60),Z3870⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1009,(R u121 Z2096 121),Z2859⟩,⟨Z512,Z1213,(R u37 Z2290 37),(R (R Z3129 u29 29) u62 62)⟩,⟨(R u7 Z716 7),(R (R u30 (R Z1524 u29 29) 30) u62 62),(R u121 Z2519 121),Z3601⟩,⟨Z877,(R Z1840 u164 164),Z2679,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4045,(R u65 Z62 65),(R u65 Z62 65)⟩,Z918,Z1905,(R Z2748 u125 125)⟩,⟨Z387,(R u30 Z1091 30),Z2203,Z2910⟩,⟨Z557,(R u121 (R u93 Z1274 93) 121),Z2385,(R (R Z3311 u124 124) u126 126)⟩,⟨Z772,(R (R Z1654 u94 94) u95 95),Z2592,Z3666⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z950,Z2025,Z2795⟩,⟨(R u26 Z452 26),(R u7 Z1146 7),Z2230,(R u121 Z2934 121)⟩,⟨Z596,(R (R Z1365 u28 28) u155 155),Z2427,Z3359⟩,⟨Z796,Z1749,Z2643,Z3813⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,(R (R Z994 u28 28) u148 148),(R Z2058 u103 103),(R Z2830 u39 39)⟩,⟨Z484,Z1195,Z2253,(R u57 Z3012 57)⟩,⟨(R u30 Z664 30),(R (R Z1444 u90 90) u124 124),(R u110 Z2465 110),Z3469⟩,⟨(R u65 Z845 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2659,Z3951⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1020,(R u121 Z2109 121),(R (R Z2880 u64 64) u184 184)⟩,⟨Z520,Z1220,(R u110 (R u101 Z2311 101) 110),Z3231⟩,⟨(R u7 Z725 7),Z1562,(R u121 Z2532 121),Z3608⟩,⟨(R u26 Z881 26),(R Z1844 u164 164),Z2686,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1866,(R Z2697 u124 124)⟩,⟨(R u7 Z341 7),Z1053,(R (R Z2141 u58 58) u170 170),Z2889⟩,⟨Z529,Z1225,(R u110 Z2362 110),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R Z1577 u29 29),Z2560,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u110 (R u101 Z1933 101) 110),Z2765⟩,⟨(R u65 Z418 65),Z1115,Z2219,(R u57 Z2922 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R u30 (R u26 Z1293 26) 30),Z2394,Z3319⟩,⟨Z778,Z1712,Z2613,Z3701⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4136,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z964 u67 67),Z2031,(R Z2805 u126 126)⟩,⟨(R u26 Z457 26),(R u71 Z1165 71),(R u60 Z2235 60),(R u121 Z2943 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1389 u95 95),Z2435,Z3388⟩,⟨Z801,Z1754,Z2648,Z3821⟩⟩,⟨⟨⟨Z287,(R (R Z4160 u62 62) u126 126),Z287,Z287⟩,Z999,(R u57 Z2067 57),Z2841⟩,⟨Z494,Z1202,Z2262,(R u121 Z3037 121)⟩,⟨(R u110 Z685 110),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2488,Z3501⟩,⟨(R u26 Z866 26),Z1818,(R u60 Z2664 60),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4015 u62 62) u126 126),Z35,Z35⟩,Z906,Z1870,(R u37 Z2703 37)⟩,⟨(R Z360 u136 136),(R u93 Z1060 93),Z2170,Z2902⟩,⟨(R Z540 u67 67),Z1231,(R u110 Z2373 110),(R (R Z3260 u95 95) u125 125)⟩,⟨Z759,(R u30 Z1609 30),(R (R Z2567 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z938 u3 3),(R u101 Z1938 101),(R Z2777 u62 62)⟩,⟨Z440,(R Z1126 u94 94),Z2223,(R u57 Z2926 57)⟩,⟨Z581,Z1341,(R Z2408 u39 39),Z3324⟩,⟨Z785,Z1727,(R Z2619 u179 179),Z3752⟩⟩,⟨⟨⟨Z180,Z4141,Z180,Z180⟩,Z970,Z2051,Z2811⟩,⟨Z462,(R Z1177 u95 95),(R u60 Z2239 60),Z2999⟩,⟨(R u93 Z637 93),(R Z1393 u95 95),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3424⟩,⟨Z806,(R Z1760 u97 97),(R u60 Z2652 60),Z3854⟩⟩,⟨⟨⟨Z293,(R (R Z4167 u62 62) u126 126),Z293,Z293⟩,Z1004,(R u57 Z2080 57),(R Z2853 u103 103)⟩,⟨Z500,Z1209,(R Z2275 u124 124),(R u121 Z3041 121)⟩,⟨(R u7 Z710 7),(R u30 (R u26 Z1512 26) 30),(R u57 Z2499 57),Z3545⟩,⟨(R u26 Z873 26),Z1828,Z2674,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z914 u90 90),(R u101 Z1892 101),(R u101 Z2732 101)⟩,⟨(R u71 Z368 71),Z1076,(R Z2193 u171 171),Z2907⟩,⟨Z547,(R u57 (R u26 Z1245 26) 57),(R (R u110 Z2381 110) u126 126),Z3299⟩,⟨Z768,Z1649,Z2589,Z3661⟩⟩,⟨⟨⟨Z155,Z4109,Z155,Z155⟩,Z945,Z2011,Z2786⟩,⟨Z447,(R u7 Z1137 7),Z2227,(R u121 Z2930 121)⟩,⟨Z593,(R (R Z1362 u28 28) u155 155),Z2415,Z3351⟩,⟨Z791,(R Z1734 u33 33),Z2639,Z3757⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z982,Z2055,Z2821⟩,⟨Z477,Z1189,(R u60 Z2243 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z652,Z1437,(R u110 Z2462 110),Z3443⟩,⟨(R Z833 u145 145),Z1773,(R u60 Z2656 60),Z3940⟩⟩,⟨⟨(R u71 Z320 71),Z1017,(R u121 Z2100 121),Z2863⟩,⟨(R Z514 u3 3),Z1215,(R (R Z2299 u46 46) u173 173),Z3211⟩,⟨(R u7 Z720 7),Z1558,(R u121 Z2523 121),Z3602⟩,⟨(R u26 Z878 26),(R Z1841 u164 164),Z2680,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4048 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u37 Z1906 37),Z2753⟩,⟨(R u1 Z389 1),(R u30 Z1093 30),Z2205,Z2911⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1276 121),Z2386,(R (R Z3312 u124 124) u126 126)⟩,⟨Z773,(R (R Z1655 u94 94) u95 95),Z2593,Z3668⟩⟩,⟨⟨⟨Z159,Z4132,Z159,Z159⟩,Z952,Z2026,Z2798⟩,⟨Z453,(R u7 Z1148 7),(R u60 Z2231 60),(R u121 Z2936 121)⟩,⟨Z597,(R (R Z1366 u28 28) u155 155),(R Z2429 u103 103),Z3382⟩,⟨Z797,Z1750,Z2644,Z3816⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4154,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z995 u28 28) u148 148),(R Z2059 u103 103),(R Z2832 u39 39)⟩,⟨(R Z487 u90 90),Z1198,Z2254,(R u57 Z3013 57)⟩,⟨(R (R Z674 u46 46) u142 142),(R (R Z1446 u90 90) u124 124),(R u110 Z2473 110),Z3470⟩,⟨(R u65 Z849 65),Z1799,Z2660,Z3952⟩⟩,⟨⟨Z334,Z1021,Z2117,(R (R Z2881 u64 64) u184 184)⟩,⟨Z522,Z1221,(R u101 Z2313 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z728 u143 143),Z1563,Z2541,Z3609⟩,⟨(R u26 Z882 26),Z1847,Z2689,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1867,(R Z2698 u124 124)⟩,⟨(R u7 Z342 7),(R u93 Z1054 93),(R (R (R Z2143 u46 46) u58 58) u170 170),Z2890⟩,⟨Z531,Z1226,(R u110 Z2366 110),Z3245⟩,⟨(R u71 Z749 71),(R Z1579 u29 29),(R (R Z2562 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,(R u101 Z1934 101),Z2766⟩,⟨(R u65 Z421 65),(R Z1123 u94 94),Z2220,(R u57 Z2923 57)⟩,⟨Z575,(R u30 (R u26 Z1294 26) 30),Z2398,Z3321⟩,⟨Z779,Z1723,(R Z2615 u179 179),Z3703⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4138 u62 62) u126 126),(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z966 u67 67),(R Z2033 u39 39),Z2806⟩,⟨Z458,(R u71 Z1167 71),Z2236,(R u121 Z2944 121)⟩,⟨(R u93 Z628 93),(R Z1390 u95 95),Z2444,Z3390⟩,⟨Z802,Z1755,(R u60 Z2649 60),Z3823⟩⟩,⟨⟨⟨Z289,Z4161,Z289,Z289⟩,Z1000,(R u57 Z2070 57),Z2843⟩,⟨Z496,Z1203,Z2264,(R u121 Z3038 121)⟩,⟨(R u110 Z687 110),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u57 Z2490 57),Z3505⟩,⟨Z868,Z1819,(R u60 Z2665 60),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,Z909,(R u37 Z1885 37),(R u37 Z2706 37)⟩,⟨(R u71 Z362 71),(R u93 Z1064 93),Z2185,Z2903⟩,⟨(R Z541 u67 67),Z1235,(R (R u110 Z2376 110) u126 126),(R (R Z3261 u95 95) u125 125)⟩,⟨Z762,Z1614,Z2573,Z3645⟩⟩,⟨⟨⟨Z87,Z4105,Z87,Z87⟩,(R Z940 u3 3),(R u110 (R u101 Z1939 101) 110),(R Z2778 u62 62)⟩,⟨(R u26 Z443 26),(R Z1127 u94 94),Z2224,(R u57 Z2927 57)⟩,⟨Z588,Z1352,Z2409,Z3325⟩,⟨Z787,Z1728,(R Z2620 u179 179),Z3753⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,Z971,Z2052,Z2813⟩,⟨Z467,Z1182,(R u60 Z2240 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u93 Z641 93),Z1425,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3425⟩,⟨(R u1 Z814 1),(R Z1761 u97 97),Z2653,Z3866⟩⟩,⟨⟨(R Z295 u69 69),Z1005,(R Z2086 u33 33),(R Z2855 u103 103)⟩,⟨Z503,Z1210,Z2276,(R u57 Z3116 57)⟩,⟨(R u7 Z713 7),(R u30 Z1514 30),(R u57 Z2503 57),Z3550⟩,⟨(R u26 Z875 26),Z1831,Z2676,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z916 u90 90),(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨(R u71 Z370 71),(R u30 Z1085 30),(R Z2194 u171 171),Z2908⟩,⟨Z548,(R u57 Z1250 57),Z2382,Z3300⟩,⟨Z769,Z1650,Z2590,Z3663⟩⟩,⟨⟨⟨Z156,Z4110,Z156,Z156⟩,Z947,Z2022,Z2791⟩,⟨(R u26 Z450 26),(R u7 Z1139 7),Z2228,(R u121 Z2932 121)⟩,⟨Z594,(R (R Z1363 u28 28) u155 155),Z2418,Z3352⟩,⟨Z794,(R Z1735 u33 33),Z2641,Z3810⟩⟩,⟨⟨⟨Z185,(R (R Z4151 u62 62) u126 126),Z185,Z185⟩,(R (R Z991 u28 28) u148 148),Z2056,Z2824⟩,⟨Z479,Z1193,Z2250,(R u57 Z3010 57)⟩,⟨Z653,(R (R Z1442 u90 90) u124 124),(R u110 Z2463 110),Z3445⟩,⟨(R u65 Z840 65),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2657,Z3943⟩⟩,⟨⟨(R u71 Z321 71),Z1018,(R u121 Z2102 121),Z2869⟩,⟨(R Z515 u3 3),Z1217,(R u110 (R u101 Z2304 101) 110),Z3226⟩,⟨(R u7 Z722 7),Z1559,(R u121 Z2525 121),Z3603⟩,⟨(R u26 Z879 26),(R Z1842 u164 164),Z2683,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u37 Z1908 37),Z2754⟩,⟨(R u1 Z392 1),(R u30 Z1094 30),Z2214,(R u57 Z2919 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R u121 Z1277 121),Z2388,(R (R Z3316 u124 124) u126 126)⟩,⟨Z775,(R (R Z1656 u94 94) u95 95),Z2594,Z3670⟩⟩,⟨⟨⟨Z160,Z4133,Z160,Z160⟩,Z954,Z2028,(R Z2801 u126 126)⟩,⟨(R u26 Z454 26),(R u7 Z1149 7),Z2232,(R u121 Z2937 121)⟩,⟨Z598,Z1381,(R Z2430 u103 103),Z3384⟩,⟨Z798,Z1751,Z2645,Z3817⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z4156 u62 62) u126 126),(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z996 u28 28) u148 148),(R Z2060 u103 103),Z2833⟩,⟨(R Z490 u90 90),Z1199,Z2256,(R u57 Z3014 57)⟩,⟨Z679,(R u93 Z1490 93),(R u110 Z2475 110),Z3471⟩,⟨Z859,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2661 60),Z3953⟩⟩,⟨⟨(R u7 Z338 7),Z1022,Z2126,(R (R Z2884 u64 64) u184 184)⟩,⟨Z523,Z1222,(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z733 71),Z1571,Z2547,Z3610⟩,⟨Z883,Z1854,Z2692,(R (R Z3997 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465784 ok2465784)
