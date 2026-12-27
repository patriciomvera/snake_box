import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2261062 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1581121) (lf 141839281831940) (lf 141839281831940)) (node (lf 963857191877664914) (lf 17114587355) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11611185315) (lf 140203907735727) (lf 11611185315) (lf 11611185315)) (node (lf 35737416572945) (lf 105565330604086) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 900803498022609028) (lf 179227241136199) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12550660251) (lf 59380607778852) (lf 12550660251) (lf 12550660251)) (node (lf 819750800968704162) (lf 8188166204) (lf 819750800968704162) (lf 819750800968704162)) (lf 106114751733905)) (node (node (lf 11879456905) (lf 14027432133) (lf 11879456905) (lf 11879456905)) (node (lf 14966579355) (lf 132506789404873) (lf 14966579355) (lf 14966579355)) (node (lf 129204227498147) (lf 3162383) (lf 129204227498147) (lf 129204227498147)) (lf 35737953558553)) (node (node (lf 1253525) (lf 122609976533143) (lf 1253525) (lf 1253525)) (node (lf 1581217) (lf 7584194605) (lf 1581217) (lf 1581217)) (node (lf 7449485359) (lf 3277151) (lf 7449485359) (lf 7449485359)) (lf 12953510063))) (node (node (node (lf 10872832132) (lf 35738154827808) (lf 10872832132) (lf 10872832132)) (node (lf 18143619768341) (lf 1144036915530088606) (lf 18143619768341) (lf 18143619768341)) (node (lf 11611185285) (lf 508967238281003056) (lf 11611185285) (lf 11611185285)) (node (lf 97318524526761) (lf 1523770) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 11610988677) (lf 15436792007) (lf 11610988677) (lf 11610988677)) (node (lf 87971266199692) (lf 130857454854342) (lf 87971266199692) (lf 87971266199692)) (node (lf 3837174995301750325256) (lf 17114718431) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 8855301943827497287824)) (node (node (lf 7674638256168252833928) (lf 62127843385361) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1318945) (lf 131957033582792) (lf 1318945) (lf 1318945)) (node (lf 1053937981860438178) (lf 3326223) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 549472143847800858)) (node (node (lf 30238247673875) (lf 122060220711062) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953329809) (lf 131957302051020) (lf 12953329809) (lf 12953329809)) (node (lf 16040452267) (lf 3252619) (lf 16040452267) (lf 16040452267)) (lf 17114341535))) (node (node (node (lf 40134926082057) (lf 140750441808032) (lf 40134926082057) (lf 40134926082057)) (node (lf 119307280507029) (lf 1153043564894748832) (lf 119307280507029) (lf 119307280507029)) (node (lf 56628003282983) (lf 9445818464106941382832) (lf 56628003282983) (lf 56628003282983)) (node (lf 132503030849705) (lf 1753174) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1433745) (lf 128107668906183) (lf 1433745) (lf 1433745)) (node (lf 10335977612) (lf 130857387475110) (lf 10335977612) (lf 10335977612)) (node (lf 1044931881915957412) (lf 17248952513) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1343636)) (node (node (lf 10403111059) (lf 16174948497) (lf 10403111059) (lf 10403111059)) (node (lf 1319071) (lf 16040943787) (lf 1319071) (lf 1319071)) (node (lf 3984766962290204688396) (lf 3178801) (lf 3984766962290204688396) (lf 3984766962290204688396)) (lf 35738222026797)) (node (node (lf 47832447000599) (lf 14564270233) (lf 47832447000599) (lf 47832447000599)) (node (lf 11208532131) (lf 69826572574823) (lf 11208532131) (lf 11208532131)) (node (lf 1450033) (lf 131951596797976) (lf 1450033) (lf 1450033)) (lf 17114292399))) (node (node (node (lf 92919001391241) (lf 13691822212) (lf 92919001391241) (lf 92919001391241)) (node (lf 972865490711134344) (lf 811043) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 127004935774371) (lf 1040507) (lf 127004935774371) (lf 127004935774371)) (lf 132503030833321)) (node (node (lf 3288604689) (lf 8560262142083443769480) (lf 3288604689) (lf 3288604689)) (node (lf 6375596055) (lf 7047274537) (lf 6375596055) (lf 6375596055)) (node (lf 32438747504683) (lf 3285391) (lf 32438747504683) (lf 32438747504683)) (lf 30790016876566)) (node (node (lf 1677893637) (lf 1761367) (lf 1677893637) (lf 1677893637)) (node (lf 12953329817) (lf 893035) (lf 12953329817) (lf 12953329817)) (node (lf 1062946280693907620) (lf 3195211) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 12953542839)) (node (node (lf 118209782161559) (lf 1826911) (lf 118209782161559) (lf 118209782161559)) (node (lf 3020234789) (lf 132507192090855) (lf 3020234789) (lf 3020234789)) (node (lf 35737416605737) (lf 1376296) (lf 35737416605737) (lf 35737416605737)) (lf 864793395251757214)))) (node (node (node (node (lf 1204357) (lf 292766964886405152) (lf 1204357) (lf 1204357)) (node (lf 963870386419859607) (lf 17114587351) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11611218085) (lf 140203773485287) (lf 11611218085) (lf 11611218085)) (node (lf 62126769446953) (lf 131953610063926) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 900812294115631236) (lf 127008023060679) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12550627475) (lf 1892455) (lf 12550627475) (lf 12550627475)) (node (lf 1035927981531660455) (lf 2089087) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 132504104607913)) (node (node (lf 14026940553) (lf 15906480325) (lf 14026940553) (lf 14026940553)) (node (lf 1302679) (lf 132506789404841) (lf 1302679) (lf 1302679)) (node (lf 129205167038635) (lf 3211535) (lf 129205167038635) (lf 129205167038635)) (lf 31339772715033)) (node (node (lf 10268876933) (lf 122060287959238) (lf 10268876933) (lf 10268876933)) (node (lf 106113677861009) (lf 892973) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879702695) (lf 3318163) (lf 11879702695) (lf 11879702695)) (lf 12953510047))) (node (node (node (lf 11074084997) (lf 35737886392352) (lf 11074084997) (lf 11074084997)) (node (lf 18143619768329) (lf 122060287901856) (lf 18143619768329) (lf 18143619768329)) (node (lf 774711505958748292) (lf 508966138500743216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106114751783085) (lf 131954281152576) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 13758734477) (lf 1646665) (lf 13758734477) (lf 13758734477)) (node (lf 87971266199692) (lf 130857454854310) (lf 87971266199692) (lf 87971266199692)) (node (lf 3837174995301750308872) (lf 140754603065566) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 3959873587)) (node (node (lf 3025491222364862709779) (lf 16174948553) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 35736342749209) (lf 128108541313192) (lf 35736342749209) (lf 35736342749209)) (node (lf 1053944579064430763) (lf 3277083) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 549471593488007194)) (node (node (lf 47830433718291) (lf 14564384969) (lf 47830433718291) (lf 47830433718291)) (node (lf 1335331) (lf 1957999) (lf 1335331) (lf 1335331)) (node (lf 1433767) (lf 3187075) (lf 1433767) (lf 1433767)) (lf 12550856879))) (node (node (node (lf 9740205152083120300036) (lf 1613893) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 720660063086346376) (lf 140751985574048) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56628540153895) (lf 9445818463007429755056) (lf 56628540153895) (lf 56628540153895)) (node (lf 132504104607919) (lf 1884262) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1433759) (lf 7969930299079227113608) (lf 1433759) (lf 1433759)) (node (lf 10738630796) (lf 1908841) (lf 10738630796) (lf 10738630796)) (node (lf 1044928033423917192) (lf 3195139) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1499191)) (node (node (lf 84672462880915) (lf 712787) (lf 84672462880915) (lf 84672462880915)) (node (lf 106113677910169) (lf 130857723322538) (lf 106113677910169) (lf 106113677910169)) (node (lf 130304007577765) (lf 3350935) (lf 130304007577765) (lf 130304007577765)) (lf 4362575931)) (node (node (lf 100615582834835) (lf 119311374549144) (lf 100615582834835) (lf 100615582834835)) (node (lf 93469629776035) (lf 69826572574767) (lf 93469629776035) (lf 93469629776035)) (node (lf 35737416622121) (lf 1245208) (lf 35737416622121) (lf 35737416622121)) (lf 17114292383))) (node (node (node (lf 110511187435657) (lf 1630279) (lf 110511187435657) (lf 110511187435657)) (node (lf 972865490711117960) (lf 59380608024644) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 100617059377319) (lf 1007723) (lf 100617059377319) (lf 100617059377319)) (lf 106114751766673)) (node (node (lf 9731940489) (lf 2703466) (lf 9731940489) (lf 9731940489)) (node (lf 1319071) (lf 7584161865) (lf 1319071) (lf 1319071)) (node (lf 58827831877675) (lf 3350935) (lf 58827831877675) (lf 58827831877675)) (lf 12282290327)) (node (node (lf 10268876947) (lf 51682885648406) (lf 10268876947) (lf 10268876947)) (node (lf 1319065) (lf 7315742765) (lf 1319065) (lf 1319065)) (node (lf 1062946280693907596) (lf 3244363) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12953542831)) (node (node (lf 118209782145171) (lf 69825364418591) (lf 118209782145171) (lf 118209782145171)) (node (lf 2751766533) (lf 140203907735787) (lf 2751766533) (lf 2751766533)) (node (lf 62125695672361) (lf 139649252048936) (lf 62125695672361) (lf 62125695672361)) (lf 1144019870952046750)))) (node (node (node (node (lf 1335429) (lf 35738154893360) (lf 1335429) (lf 1335429)) (node (lf 963870386419851410) (lf 14967038111) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95119098552453) (lf 1144046262788374702) (lf 95119098552453) (lf 95119098552453)) (node (lf 62126769446929) (lf 1490998) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 147335631970308) (lf 14362935495) (lf 147335631970308) (lf 147335631970308)) (node (lf 14698373275) (lf 495453140528414758) (lf 14698373275) (lf 14698373275)) (node (lf 1384489) (lf 8523825262) (lf 1384489) (lf 1384489)) (lf 132503030800529)) (node (node (lf 11879587985) (lf 15906480269) (lf 11879587985) (lf 11879587985)) (node (lf 14966579351) (lf 128108608430249) (lf 14966579351) (lf 14966579351)) (node (lf 102816082649251) (lf 3260687) (lf 102816082649251) (lf 102816082649251)) (lf 35737953443865)) (node (node (lf 1220741) (lf 122060287959190) (lf 1220741) (lf 1220741)) (node (lf 10805780625) (lf 132507057873069) (lf 10805780625) (lf 10805780625)) (node (lf 1450159) (lf 3342687) (lf 1450159) (lf 1450159)) (lf 17114341559))) (node (node (node (lf 13221798021) (lf 292766964886405152) (lf 13221798021) (lf 13221798021)) (node (lf 252219172996694036) (lf 140752388292768) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 1368103) (lf 141303419347177) (lf 1368103) (lf 1368103)) (node (lf 132503030849709) (lf 1572928) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 148437157003280) (lf 468414498119122952) (lf 148437157003280) (lf 148437157003280)) (node (lf 10738679956) (lf 1071984270166769830) (lf 10738679956) (lf 10738679956)) (node (lf 92919941079177) (lf 17249067249) (lf 92919941079177) (lf 92919941079177)) (lf 3691405331)) (node (node (lf 10134659219) (lf 14027399313) (lf 10134659219) (lf 10134659219)) (node (lf 35736342700049) (lf 131957033337000) (lf 35736342700049) (lf 35736342700049)) (node (lf 1417261) (lf 3178785) (lf 1417261) (lf 1417261)) (lf 12550758555)) (node (node (lf 30238650343447) (lf 14564384921) (lf 30238650343447) (lf 30238650343447)) (node (lf 2617548835) (lf 69826572574827) (lf 2617548835) (lf 2617548835)) (node (lf 16040452263) (lf 3219847) (lf 16040452263) (lf 16040452263)) (lf 12550856863))) (node (node (node (lf 92918464454789) (lf 598085) (lf 92918464454789) (lf 92918464454789)) (node (lf 972865490711134356) (lf 843875) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 96218610196643) (lf 1007715) (lf 96218610196643) (lf 96218610196643)) (node (lf 106114751766697) (lf 1966192) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 11678236816) (lf 8560226109437932765320) (lf 11678236816) (lf 11678236816)) (node (lf 2214846487) (lf 7584161895) (lf 2214846487) (lf 2214846487)) (node (lf 1044931881915957384) (lf 3227907) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 30790016974886)) (node (node (lf 1220629) (lf 679955) (lf 1220629) (lf 1220629)) (node (lf 12953329823) (lf 1941613) (lf 12953329823) (lf 12953329823)) (node (lf 130303739076749) (lf 3227975) (lf 130303739076749) (lf 130303739076749)) (lf 4094124077)) (node (node (lf 118207768879251) (lf 14967070875) (lf 118207768879251) (lf 118207768879251)) (node (lf 1351717) (lf 69826438324271) (lf 1351717) (lf 1351717)) (node (lf 62125695688745) (lf 126455112319016) (lf 62125695688745) (lf 62125695688745)) (lf 17114259631))) (node (node (node (lf 110512261177481) (lf 56630687899719) (lf 110512261177481) (lf 110512261177481)) (node (lf 1269787) (lf 59380608024612) (lf 1269787) (lf 1269787)) (node (lf 127005875314855) (lf 1007675) (lf 127005875314855) (lf 127005875314855)) (lf 132504104607917)) (node (node (lf 11879456909) (lf 1794253) (lf 11879456909) (lf 11879456909)) (node (lf 10671579287) (lf 7584161833) (lf 10671579287) (lf 10671579287)) (node (lf 10994736874783114616866) (lf 3326217) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12282282134)) (node (node (lf 10268876947) (lf 47834259308566) (lf 10268876947) (lf 10268876947)) (node (lf 12953329809) (lf 925805) (lf 12953329809) (lf 12953329809)) (node (lf 1062944631225090188) (lf 3260747) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12953542815)) (node (node (lf 118209782210711) (lf 192420910907422) (lf 118209782210711) (lf 118209782210711)) (node (lf 95119098552483) (lf 140203907735783) (lf 95119098552483) (lf 95119098552483)) (node (lf 35737416605713) (lf 131952938975276) (lf 35737416605713) (lf 35737416605713)) (lf 1144019870683611294)))) (node (node (node (node (lf 1335443) (lf 35738154893344) (lf 1335443) (lf 1335443)) (node (lf 1253401) (lf 17114587295) (lf 1253401) (lf 1253401)) (node (lf 11342749829) (lf 1974385) (lf 11342749829) (lf 11342749829)) (node (lf 91882494582086001678942224) (lf 131953878499386) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 11611021453) (lf 15436677319) (lf 11611021453) (lf 11611021453)) (node (lf 981886983952621714) (lf 468430992672604198) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3837174995301750325284) (lf 8523825246) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 132504104607889)) (node (node (lf 14027202705) (lf 1712209) (lf 14027202705) (lf 14027202705)) (node (lf 1826975) (lf 132506789159081) (lf 1826975) (lf 1826975)) (node (lf 129205167022243) (lf 3293455) (lf 129205167022243) (lf 129205167022243)) (lf 549472143847866410)) (node (node (lf 1237015) (lf 118761685827734) (lf 1237015) (lf 1237015)) (node (lf 12953329817) (lf 132507057627309) (lf 12953329817) (lf 12953329817)) (node (lf 1433771) (lf 3285391) (lf 1433771) (lf 1433771)) (lf 17114341551))) (node (node (node (lf 1122313) (lf 17248559281) (lf 1122313) (lf 1122313)) (node (lf 252219172996694024) (lf 140752388227232) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 30239724216359) (lf 9445818464107209818288) (lf 30239724216359) (lf 30239724216359)) (node (lf 106114751783081) (lf 1638472) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1302673) (lf 468418346611146760) (lf 1302673) (lf 1302673)) (node (lf 10738679948) (lf 127558852591782) (lf 10738679948) (lf 10738679948)) (node (lf 792726454291169416) (lf 17249067201) (lf 792726454291169416) (lf 792726454291169416)) (lf 1351829)) (node (node (lf 10403094675) (lf 132505178546321) (lf 10403094675) (lf 10403094675)) (node (lf 1297054836638023696) (lf 7449960491) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 3984766962290204688420) (lf 3309867) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 12550750362)) (node (node (lf 47830836387863) (lf 119311441666201) (lf 47830836387863) (lf 47830836387863)) (node (lf 2886000675) (lf 62129856929839) (lf 2886000675) (lf 2886000675)) (node (lf 1958063) (lf 105563317338136) (lf 1958063) (lf 1958063)) (lf 17114292407))) (node (node (node (lf 110510650499205) (lf 565253) (lf 110510650499205) (lf 110510650499205)) (node (lf 972861642219094152) (lf 876643) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100616656707747) (lf 811091) (lf 100616656707747) (lf 100616656707747)) (node (lf 97318390276241) (lf 2080894) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1187857) (lf 8560262138234951729288) (lf 1187857) (lf 1187857)) (node (lf 6375612447) (lf 7047274569) (lf 6375612447) (lf 6375612447)) (node (lf 1044931881915941000) (lf 3252619) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 30790016974870)) (node (node (lf 1677893651) (lf 5503483924) (lf 1677893651) (lf 1677893651)) (node (lf 10805780625) (lf 7584194667) (lf 10805780625) (lf 10805780625)) (node (lf 792728653582860428) (lf 3342663) (lf 792728653582860428) (lf 792728653582860428)) (lf 4362575917)) (node (node (lf 100615985504407) (lf 14899962010) (lf 100615985504407) (lf 100615985504407)) (node (lf 24741763391493) (lf 69826438291503) (lf 24741763391493) (lf 24741763391493)) (node (lf 62126769446959) (lf 131952670539816) (lf 62126769446959) (lf 62126769446959)) (lf 17114259615))) (node (node (node (lf 110512261243017) (lf 179227241021511) (lf 110512261243017) (lf 110512261243017)) (node (lf 155033153003538) (lf 57181181870116) (lf 155033153003538) (lf 155033153003538)) (node (lf 127005875298467) (lf 8523833403) (lf 127005875298467) (lf 127005875298467)) (lf 132503030833297)) (node (node (lf 10805715081) (lf 15705260236) (lf 10805715081) (lf 10805715081)) (node (lf 1302683) (lf 7047028777) (lf 1302683) (lf 1302683)) (node (lf 102815948431523) (lf 3195149) (lf 102815948431523) (lf 102815948431523)) (lf 35737953558569)) (node (node (lf 1220755) (lf 119311441649815) (lf 1220755) (lf 1220755)) (node (lf 1319057) (lf 7584194605) (lf 1319057) (lf 1319057)) (node (lf 1062946280693858444) (lf 3342667) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 17114341563)) (node (node (lf 819742003801809042) (lf 14967070935) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11342749859) (lf 132507192058031) (lf 11342749859) (lf 11342749859)) (node (lf 62126769446957) (lf 1409068) (lf 62126769446957) (lf 62126769446957)) (lf 1144016572148727966)))))
set_option maxRecDepth 524288 in
private def p2261062 : Prog := (q (q (ReplayFast.packedGroup 6 0xdec1bb8375014a04fc05f810102ae057407982e702c600cc0fe412383360dc2050c13f017e029405081ed024604ae0c682e702b5048e05081ef072a0e5c18c813d0725028605280bf02aa04ac120812305a60284057412b827e0fbc0ad82e70255066e03080b282ab0494091c13f017e04040ab80f302c6048a052c13f017e0c2c05f813f0202055c0cd80a50719012e0d8806106de012c1d040b586320fe414740a5814a08fc1728395017e04fc0e780a105a602d41bc415380c206c2095c101027e03cc0b5812303de055205ac001017e04fc0e780a105a6060c09f810101e605ac09181ef072e0bc41c94001860e0ddc1ba813f017e04040ae81a900020fb2007c20b0372022c0944001837e00dc16e8183057a03ac10580c9001e0c240a980f30256043407d83b9037206b405a800087db0dec1c241a982ae03cc0b181a8877306fc0da437b827e047c08080f2861704040ae412b8772049a007c15b02ae0b5407a830b0256091c0074377827e02fc0cd810102ad0dd608c83ec85a70fbc0a2c197028905be16e839482ab0ddc1bd831b06e902fe09f80a50056009c11f81dd0776073c05f83bf03fa05ac0b7815505a50ed616e82a083930e5c1968394814b02941da4139827207220b2c21102ca01041f9434180ba036c1f541fb881203cc0b381fa819f0d0406743ed81fa0fb21e8c01901250f360e082068097015c0254177830a05da15bc2e70799064e0e28192809706b40254015832e0052132c2b707a1069e16081a683970a5415b81ca820b00fc01140838186020a00ac105002908c6134823104c90eae08e82c50755103608c82aa87af001c1eb440b843a027e15b809e8813030c0de43c58262002c09a42e1823a06f2040c2e107890146028808085e30bc416e82b506110bde17b832486370c6409e424383ae0ec210cc24304310c5e16e829d852a0ad414e40bd803a04da040c0bd01010be6098804102650a6618c83c882d7059c0b580f284ef013c13b420d8636083212bc257062e0a6a14bc297053106860d083f0834f0be40d343cd83320f32203c283065a0caa202c2fd018e0caa16dc31b05b60c82062c031004101fe062807e868b087412e42d785ba0a6a0bbc17705ae0e9c18d8320866f0bcc17683a6866b0ad41a241f983ae0812026c26704c60314026807e832305ac0fc416d85be0c2206ec0dd034208420a3c1a5032101be0a380f280d701bc0358336824305b409041b7838607141c04175833a0842036c1ab00da06da07bc17501ed0a661ad829906690f2e1ff83a685df047c15542d983560f2a0a8c15102bd083616c832083270604066820c82a3009c1f8414f863a0f2209dc193042103b609580ed025103de1778308804b04ec0a7815101ee0092201c24b051d0006000833506860bbc1ad440182c20c921ffc0cb040d0d3e0b98204811b032c05c808c86970c7c1798324869304240d8419383c6064a019c033005e06a2153c1bd01860134040429f842a08ba12ac31f0279072e10a829e827b0bc4192409f852a0a9a016c02d06660d3c1a5813d013e072a025c25500d2012a02fc06500be0022116c2bf045908861a4822087fb02f4028808487f7009c0ab436d84a20cb414942d782ee0b5c1d3436984a20d8e196831286b30f941038205016e09f401c833b06c9066e0cd81dc86a70b741bb433d86a60cf2016c36300590d561b48354868f0db41ac400186da000219fc36d067d00b61a3802c87d30b1c1f44169835606da0a4c16902910d1617882a484b7094c038825a86670d1401640018666000200ac015025d08b610a822c8483011412043f984f20c9a0c6c19f031a00d21b5c14101e50d9e0e68156869b007c04d4341805a0d041b5834c868b0d9c1a243f7804e02a21fac07301250fce061803487e3078c0f08034831f06840c742d183ea07dc01a425d84a609720a4c2d102910fbe07e813f02ad0fb609f80f287d7028c05643e9834a0f9e00e813487cb0c6419343e3804e035c059435f80ce097211dc35f047503460de816b01a10f860bc820c87bf01b4034833687bb074c1cf43db821a06f21e8c21507a10f66086812887af045c1d243d580e206da0c5c19b031600d21a8c35100590d0e1a1802c8183030405343d380f606f21adc35b04750f4614a829a879f08541d6435d858e0c4a19cc23b06720d721e6c02b02bd043e08781b48797044c0da4315853a0c5419043c985ba0c821e3c27f04c506460c88034834f088c1544193834e064c01a43c586320c821e1c25304b50a9614a82a4838f0c7c0e343c1804e0efe0f581ed00690ef6111826886b30d6411d43bb83e207cc01a43b9821a03ca1dbc0fd025d0ed609f81ce83bb076c0ee4189839e02ec1da4145831200d208ac115028a03ca1dac16700690ece0818199026d0ec618c82e306410ebe08b81bc83bb077401a424182ca03420c7c18f006908e611c8237048208621d6c25304ad0eae11182ae87530654081812e874f00b411d834306da0d621d2c1bd018602021abc11d055d0d261ab833b805a0cec1a443a3834a006409a400f801e0122085c251051d000e001800702150cde000802d06660db41a1433580020cdc19a43a1800208ec19a836906b50e7e18e8320873b09440d2831086a30d041b583508737037c068c0d100690e66161811d0269) (q (ReplayFast.packedGroup 6 0x402f81b1021200241f580a302b5004e00f83b2801f01f41ca8013015209ac00b838500460de4121837f001e040c1c482b700560e4c11181a7078e08fa015c1d3011a070418c8205040e0ffc0668050804702341c281c1064608040da80cf0712074c106820502e606040c4802a802f004c12c807d072a005c1bc82c700460e24089837f0206066409880b18362045c02f402386f207b406281af027d005e011807d072a004c0da80170712074c011808d03260d3c1ff833b06ca09f41f240a9811a0e4401180b1070a01c40548243001e04f2054c0b10646008c1008379036a02a41bf838903f202ea09ec169071102c603e83950026023404380b106f20f5c02f80c5027a050e050837e827b0e24089c1d3076103160f581ed036200d40ae83e9014606ec02940b1804601f41ca8013036a005c1c480a983a602a200bc37f04960f041318001077e037c0cf804907d6005c00440a9804602341a7821c80f706ac1ea4051827a02c2009c07b071202a409281d3011a004c1c281c100fa090c1ff81cc80270144011808d03a601f41ca8125010e0ffc1038205019a05c40898393023a0b0c0098399078a0312028c023011a074c03e8395024a021c1ff8207040a0324066817102260e4c170811d05860e6402882a7078a008401d80aa822701f418c824301630bdc0c340a986f201ec1c4808d0152096405880cb019a0c641f2832504fa0d8419982f5067102c60e2802a815302340e2838f057e0854008808704e60f9413c802b01920a2c123822e8057074c103400f86fe040c1918201001e0664000802b001202c4014836680f7044c0544013824a0b8408e82c300f6004c15682f88227090c05c40ef82b20fea054c08d06f207141918201015206d4067c37f04c602ee0d8802b055502a6007824304c60dfc0f681eb031a00d41cd8027016e0d9c054408d811a0dcc03080db036206dc05bc3eb055502361b981ad07120c7c0e98023064e02dc1bc402b8146073c0b38143073607f405783eb018e00ac13b823e81030b7410d407d860e003a034c0c30175016615c81128073038c1e8402d803204ba009c07d0069003e0078013024a00b40eb81d306fa02341c3403380be06c2016c319064a008c016820502c20d62016c31900460f941928205040e09ec0b080330072061a007c02300b20204009832304020dfc08180cf0712074c0c1838503560f3406580cd005a003c07781c6805b06ac18c8169038e0c941a580690059060e0d8824100bd033e040801301730dfc13180a080b3004c1b981b900b1023e0be81b0811b040c11c405981020dfa009c395037e033c18c802306a6086c192832705da0bcc11d8347067a07ec10581850676023405c80590026023a067c1bf03060c6401180ce837f0dcc14c81d703a60dfc1c481f901b600041a081be843b064c10683ca839b008c18c8205040e10040e6409f843a0d7c04f421b842a0aec12b829b00af015c02c829683f7032c15441cd819a061a0c4c0cb074d056e06f818882b3073405440cf864a082c06580cd066d02de1a78207016e033a09fc2c7028e02f408d8130817b0b1c0a380bd0069008e011815b072a07141bc824306fe040c0cc81b1048604fc0e982a4827f008c0e08385038a0de4121837f0632040c191820106420b540ac805f022e04fc0fd415b8046056c1c781c1070a07141bc831b0726047416283ab037a0d5c1c88067043609720adc02303820e1418d8393038a0de418c8323059e06c4100805f0792056c0eb826281a30aec06842cf857603d40684023859e008c100812182420de2169c0190135027e1ed809e81a308541da407984da01e406883af02f9008e01182cf86e606b612181b906fd008e1b9802304860e3c1bf827101b601840a98095021204040d640238456090c1bf80db00c2054c084810107c6002401183f48103075c040429d81f20b7c14e42ad82ba0de2155c10902020022154c0cd068500b6167802c854b0e24131c1f906fd090608b81fa847307e40d842378812051c09741f98002017a019c2db0065061e1a88186837f02cc01480088373040c0a941b784860dfa031c0630691044e08982a4801b08e4006823682430e340df838481e30abc15480f1024106d60bc81f8835b01cc00440d180f2025c04a803f01a1051607e8145025d06a611a81070431066e086840a819f08141038181019d065e05183f7006902ee01780bb0126002e005802282fb01740b1c0630011057607f81070011056e08e80ff03f503de00380f681a7038c069803482ab0dfc17382e5047d04d600a8197076e002200dc01b01ae026a095c2c305fa0ab2091c3030561047e135829081f70bf420340f7823e0e92075c2fd055501fe03f8262817f010c02381348163019401480b0814b01cc0de40a1820606c2025c215054100ce0be83a6801f06ac0da400181420dd41bc800f01420dec1bb80a5017e04fc0db81010362057403082e706e200041b7400f81420dec1bb8375027e02fc052803303e604ac0aa837900960e0c1c5810102ae03cc0b88241021a003c091404b85ba04fc05f80a106ea0ddc1bd8033039e0eec0aa8379006e027407581010002055c079838102e2090408680b3024e018407d836f009603dc1ef81b882ab02841ba8379027e02fc05281f302560af41ca40338142) (ReplayFast.packedGroup 6 0x5b201ec32d023d004600882bf053d00e610a83cf00ae0222019c19d06fd00c600882bb045a0464117402d812a041404b401f84e2039c04d401d81c20cc40d1821080330384108401583aa0a62002c379002a00b4002811b01aa007407a8019013d00761bc80b1000900661988018800b0de40168005055a0f4c1c880f5002a06f41f88067068a0e3c1f48019862e0e52002c033005a0de400f8015003200140978131003a008401f803b00620dfc01e838e8063001c06e815f061a029a00fc01906e6007c00a8379006200de0f283968063068c1ca817105e100b600c8025803e0dca00ac01906e6005400fc017071900561bc801f002a0e3a00fc0df0196078c1f8818f07cd005600c8379003e00541bf80238046015416781b08047085415d82df04ad00561f8830701be00c400a81bd03ca008c1e98009026a03f41b5803f00860c1405f826104be0a2a011c0df054e028200fc379072a033406f8409028e04c415683d3003e0e34007839700460124112401f819a049c03b401986f2007c1ca801901be0334012401986f2007c1ca8019071e0b1c012811b00f2096405b8039071a003c1cb81f7027e051c01a8107049e033c10c836280330de403c819b06f200e41c6800f072e029400f839505a200641568236804b00e41c6800f072e0e8c168401f86f200e41c6800f072e07bc012837900720e341c4800f072e0b4400c801f000e01cc1bf81d102fe05f404980c90411007e156802506f200e41c6800f072e01e412c803703ea02ec01680df003e0294112806b001100b603c8259016e0dfc01c838d001e0e5c1688019010e023c1d7802d008e0114048809904650116168802d008a052a05dc039071a003c0f7839680d704440354087810e0e3a01bc005011d00961bc8039071a003c1cb82d101ca009401c838d001e0e5c05d807305a2006401b402580720e3400783970256009205dc063001100960038117004902ae07580bb0182089405f402b80560d6a03cc0790721026610982b5052a0b5a012c2d1081200540128008810f0b7c1324077844a03ea01cc12500ee00e4156407780ee02ac04f4077826e046c04c808700ee01cc08b81628133021c09b811b01a6047404c407781a604a403b8094826f083c0a840d786620e52043c0d7066209c410783f10032021c09b40d781be068406b8151823a04ba06bc03902b9016e02d83bb03e207cc06b8196829709c41a641458496036c138829281d30b8c0744141866205d201cc05d00e600e2074c1d5073d035606a80e9006904f607483f0814f00040a881e307e2009c0ab814105d208f4053411f8506047a09cc24d0515029e05380ae82670e3400b806106e503fe12680e90521007607f811708120fc40c7801d025d01f6137807c817b03bc05e404d81de0132095c01905a104a607182d2807300e41f8412781be0fa41f8412383860b6203ec0ef00f9047e05d832a823b00641f841198492088203bc0770069033e163824f019d01fe03f8266803f007c1c940eb81d60e4a011c0230725044e206839281e303c41c940f781ee0e4a088c1230725042e1de8392821310141c940fb86ae0e4a079c119072503be111839281db0bfc1c940df823a0e4a066c2c30725032e1628392818b0a8c16540c185820e4a05fc2b1072502f6157839281770bf41c940b7854608a2043c2a30591013e02780868157078406940a9863e0c9a04fc1a10421027602e83f4805b045c01682d081170b8c07c831481130b7415d829a803f007c1628132810f09d4060407d80ea099a035c14b01e501261f482d0806f01740494025822e0512011c11d0255005e01181d706fe074c00b83888047003c1cb8023006e0e54012804880a30e7c1c44037806e008a01ec2e304c900de02481c506f207d419682d1005e094401b803d0726047405f403d84a609641518229007a027c1c7403d834a00bc05e801d018a0b1c0d4403785a20cb40fa839105060142015c355043e0972011c023072a009405d8391070a02a403d837f071207e41dd820501be009c0b880b701dd00960a781ef0711008e19680bb010e00ac1c282d104a201ac17e832b0502009415982c1004608941c7807d056200441ec402580560e14196806b05fa07bc1c4831d05a20944017803705de0c441ce8045031a00f41bc837f00be0f840558025013a04e2035c02b070a0b44018832d00a201ac05d802b070a0b441288391065a021c13c82810652008c03e820301120f0a011c0df00620cb4011837880d700ac1c282d100620cb4028832901760e441c98279079e0e3c140802b070a0b441288037065a03341bc807d0786080c04582b9075a085c0768129022201aa015c0bb072201ec1c4802b065a0cac1808051077502ee06580bb0729032e07d8407060204241cd80ca82130c04141832d044e09a40618051006902fe17e82c3028e02fc18840c5849e0d72011c0c505020a1c01a814704a20db413980cd058e008c17d8369048a08fa067c01d0469032e196824b0506047a012c0cb05c605e40fd83a7067e009203ec17100fa05e4187823f05ca0dfa066c2c7073903162018273051902ee1038205019605da054c17f0409023607c812680fb05c40bc830f05ce0dfa028c39b0215008e0a38022809307041c2402b84f2096a011c01d0091004e1638012802f))) (q (ReplayFast.packedGroup 5 0x9ac077807f017e001c051806b039d00ae0388003002e0a7401b82ed005500de01f8016803b0434046400d8006005c1838379000a010400e80cb01d20e240068037007a028c0418052806f017c0d780f3022604540378062801b032c13580ef009a02f40d8812d00190076001831b002f0e5400b8037071e0854171801d06f203e403a82a0806f000c12580170662038405a40358152019c0b4402d87aa0e4200fc02700f2013c0594003802e00d4001805b01b9002e1258313061e00b40604003802e00dc022801700b606cc1bc800306e6070c024803b0722010c03d83888007038403081b10032007c0018069001601f201bc037070900ee01d805b04d603fc01a4045802e016c02c8073003100e61c88039071d00960098372802f0e3400b804b071a00940eb82e301b6018402280508097009409981428083036c030814a804b01040124017802e0dca020c013071a0de4025804101320512025c01306f2012607c82e3071e01d4025404183ae0e5415e808a80170104005401f81ce09c4047801e806b0164024803480fb026c049826d010900461c7837900220dca03cc027015d019e13c8067021501de19181fe80c70c8c182405d86460a2202dc32f072d01660f483968093079c1cb404383be0e5a01fc2bd007d00f615681b080770a0c1cb402d85d60162009c02d00260e5401d805d036203d418b403b80f2054a016c03d02fa004c01d80430362018c023807900920e240e9838d00b60b34078822504da00b202dc0d900fa09c404a83fd015901260d880790092024402d8396809306c403c81db03ba034c0178076808700f40be8013072a010c0d880f5029e0e240ee801b01a20e3a021c03d02fa004c0b7838d01220e5c1ee83890362016c03c4013802600f60248152802700ec0be808700260de40218091071a04841cb801b070a0eec01e82d90711021e04380430719021e1c7817d010e06c407a81ca810f003c1cb803b02a601e402d803d801e0e5c04c8201007a04240c880aa8077018401d401b84e2006a01dc08701220e5c0d8807905a2039404e803b0165021e1f880e3036201e404e803b010d0286135827f0521027e198813d027501d615f838e805b01d40164099860e0cc404881c8812f0c4c18780c501d90246007838c811f059404a408985260a3c13f8272810f03840594031842a00c202dc05b06fd018e031837e800300041bf4003829a000a009c01306fd01e6155837e80ef065c1bf407383160dfa035c14d0291015e1d4837e804f009c1bf402980520dfa02ac19506fd0126080837e808f040c1bf404583620fac0ae404381ce05041bf403f82f6) (q (ReplayFast.packedGroup 4 0x5c0058010802f0954001400b81c2005c07b800a802f038413583f1003e04e2008c003001e0e3404f839506e602041c7400b80be005a004c003001e0e3400380090003038400040098712000c007838d0012035c1b9800b0102006c1c7400b871206ac001800f071a002406b81b306e6001c1bc80550286011c032805f02d6005403b8057026200bc06180c7004208c401640098006003c1c680e1000e002c000c263016602b401480a300020022005c3730006003c1c680e1000e0e240d5802300160554008824b014200b2008c3890046001c0058155003a000c007838d01c20224123801080170074001800f071a001c019800b0006003c1c680e1003a04940d98011048e000c044828f004a031c02e4011824a0042012c003001e0e340038033051e025c1428076804700741b983950046006e03d801b0721008e0d5801d021e0b641b9838f007209640368030803b000c007838d01c2001c1bc80550421006e00380250006048c01a40178166009c1f840158006043419a80f2801b004c003c007071e008c00b40078006003c1c68017002a0e2400381d90709001e001800f071a003400b80150712006c1b9822b000e00ac1c840078366005c001800d002a0e2415e817b053a003c1c6801b06e6070c00e80068037018400d81dc800f) (ReplayFast.packedGroup 2 0x41bc8007001a00140238003001e0e340a1805501720064032805f0712035c00a816b00ae04c403b802f004209540654001801200341b981c3070a000c007838d000e00040054009800e004c001800f071a001c0008009070a002e0038003001e0e3404f83950712))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261062 : (runProg 5 (evenMask 217) (s2261062,get4 s2261062 0) p2261062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h46 h50 h59 h60 h62 h64 h90 h92 h94 h95 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u78 := (R (R (R Z3977 u14 14) u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have good : Claims4 f s2261062 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1606,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z541 u67 67),(R u112 Z2411 112),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u90 Z895 90),Z2841,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1199,Z4035,Z1199,Z1199⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u78 Z628 78),(R (R (R u50 Z2567 50) u58 58) u178 178),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z964 u67 67),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z964 u67 67),(R Z964 u67 67)⟩,Z1225⟩,⟨⟨(R u71 Z366 71),(R u101 Z1932 101),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z746 71),Z2679,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1056,Z3382,Z1056,Z1056⟩,Z1400⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z2214,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u112 (R u78 Z800 78) 112),(R u62 Z2768 62),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u7 Z1139 7),Z3754,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u95 Z1584 95)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z547,(R Z2434 u103 103),Z547,Z547⟩,⟨(R u90 Z907 90),(R (R Z2881 u64 64) u184 184),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1209,(R (R Z4062 u60 60) u124 124),Z1209,Z1209⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u78 Z699 78) u94 94),(R (R Z2641 u113 113) u123 123),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z995 u148 148),(R u95 Z3257 95),(R Z995 u148 148),(R Z995 u148 148)⟩,Z1233⟩,⟨⟨Z386,Z2030,Z386,Z386⟩,⟨Z758,(R (R Z2694 u114 114) u124 124),Z758,Z758⟩,⟨(R Z1072 u69 69),Z3390,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z1471 u31 31) u157 157)⟩,⟨⟨Z496,(R (R Z2222 u105 105) u123 123),Z496,Z496⟩,⟨(R u112 Z804 112),(R (R Z2800 u114 114) u126 126),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u71 Z1171 71),Z3854,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u95 Z1589 95)⟩⟩,⟨⟨⟨Z161,(R (R Z1658 u92 92) u94 94),Z161,Z161⟩,⟨Z576,(R u112 Z2486 112),Z576,Z576⟩,⟨Z924,Z2910,Z924,Z924⟩,⟨Z1215,(R (R Z4144 u60 60) u124 124),Z1215,Z1215⟩⟩,⟨⟨(R u71 Z321 71),Z1852,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z2646 u113 113) u123 123),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1018 u92 92),(R u112 Z3310 112),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94)⟩,⟨⟨(R u65 Z424 65),(R u112 Z2057 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u112 (R u78 Z788 78) 112),(R u101 Z2742 101),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R Z1100 u150 150),Z3545,(R Z1100 u150 150),(R Z1100 u150 150)⟩,Z1502⟩,⟨⟨Z503,(R u112 Z2267 112),Z503,Z503⟩,⟨(R u65 Z840 65),Z2811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1182,Z3956,Z1182,Z1182⟩,(R u95 Z1594 95)⟩⟩,⟨⟨⟨Z184,(R (R (R Z1763 u97 97) u106 106) u114 114),Z184,Z184⟩,⟨(R Z597 u92 92),(R u57 (R u50 Z2497 50) 57),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z947,(R u62 (R u57 Z3106 57) 62),Z947,Z947⟩,Z1221⟩,⟨⟨(R u7 Z342 7),Z1869,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z723 7),(R u50 Z2651 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1025,Z3324,Z1025,Z1025⟩,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,⟨⟨(R u42 Z455 42),Z2170,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u78 Z796 78),(R u62 (R u50 Z2758 50) 62),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1124 u94 94),Z3663,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u95 Z1580 95)⟩,⟨⟨Z529,Z2382,Z529,Z529⟩,⟨(R u50 Z877 50),Z2833,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1193,(R (R Z3996 u60 60) u124 124),Z1193,Z1193⟩,(R u95 Z1600 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1627 u31 31) u160 160),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z544 u67 67),(R u112 Z2414 112),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u90 Z901 90),Z2843,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1200,Z4046,Z1200,Z1200⟩⟩,⟨⟨(R Z190 u67 67),Z1799,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u78 Z631 78),Z2594,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z968 u67 67),Z3211,(R Z968 u67 67),(R Z968 u67 67)⟩,Z1226⟩,⟨⟨(R u71 Z367 71),(R u101 Z1937 101),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 (R u71 Z748 71) 95),Z2680,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1058,Z3384,Z1058,Z1058⟩,Z1402⟩,⟨⟨(R u90 Z480 90),(R (R Z2217 u105 105) u123 123),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z801,(R u62 (R u50 Z2771 50) 62),Z801,Z801⟩,⟨(R u71 Z1161 71),Z3756,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u95 Z1585 95)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z551,(R u112 (R Z2483 u110 110) 112),Z551,Z551⟩,⟨(R Z913 u114 114),(R (R Z2885 u64 64) u184 184),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1210,Z4075,Z1210,Z1210⟩⟩,⟨⟨(R u78 Z293 78),Z1818,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u78 Z700 78) u110 110),(R (R Z2642 u113 113) u123 123),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z996 u148 148),(R (R Z3258 u123 123) u125 125),(R Z996 u148 148),(R Z996 u148 148)⟩,(R u57 Z1248 57)⟩,⟨⟨(R Z410 u137 137),(R u112 Z2054 112),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨Z764,(R (R Z2697 u114 114) u124 124),Z764,Z764⟩,⟨(R Z1073 u69 69),Z3446,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R Z1473 u31 31) u157 157)⟩,⟨⟨Z497,(R u112 Z2254 112),Z497,Z497⟩,⟨Z811,Z2806,Z811,Z811⟩,⟨(R u95 (R u71 Z1172 71) 95),Z3866,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R u95 Z1590 95)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1712,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z593 u92 92),(R u112 (R Z2487 u110 110) 112),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z926,Z2911,Z926,Z926⟩,⟨Z1217,(R (R Z4159 u60 60) u124 124),Z1217,Z1217⟩⟩,⟨⟨(R u71 Z330 71),Z1866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z2647,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1020 u92 92),Z3319,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1341⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u57 (R u42 Z2067 42) 57),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z790,(R (R Z2748 u113 113) u125 125),Z790,Z790⟩,⟨Z1115,Z3613,Z1115,Z1115⟩,(R u62 Z1504 62)⟩,⟨⟨Z522,(R (R Z2273 u106 106) u124 124),Z522,Z522⟩,⟨(R (R Z859 u89 89) u113 113),Z2815,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1187,(R (R Z3957 u60 60) u124 124),Z1187,Z1187⟩,(R u95 Z1595 95)⟩⟩,⟨⟨⟨Z185,Z1765,Z185,Z185⟩,⟨(R Z598 u92 92),(R (R (R u50 Z2562 50) u58 58) u178 178),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z948,(R u62 (R u57 Z3110 57) 62),Z948,Z948⟩,Z1222⟩,⟨⟨(R u71 Z361 71),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u50 Z2659 50),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1032,Z3328,Z1032,Z1032⟩,(R u95 Z1384 95)⟩,⟨⟨(R u78 Z467 78),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u112 (R u78 Z797 78) 112),(R u62 Z2762 62),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1126 u94 94),Z3665,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u95 Z1581 95)⟩,⟨⟨Z535,Z2401,Z535,Z535⟩,⟨(R u50 Z880 50),Z2834,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1195,Z3998,Z1195,Z1195⟩,(R u95 Z1603 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z545 u67 67),(R u112 Z2415 112),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z902,(R Z2856 u103 103),Z902,Z902⟩,⟨Z1202,(R (R Z4047 u60 60) u124 124),Z1202,Z1202⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,⟨(R u78 Z635 78),(R (R Z2616 u59 59) u179 179),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z970,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z970,Z970⟩,Z1227⟩,⟨⟨(R u71 Z368 71),(R u101 Z1941 101),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z749 71),Z2683,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1060,Z3386,Z1060,Z1060⟩,Z1411⟩,⟨⟨(R u90 (R u78 Z483 78) 90),(R (R Z2219 u105 105) u123 123),(R u90 (R u78 Z483 78) 90),(R u90 (R u78 Z483 78) 90)⟩,⟨(R u112 Z802 112),Z2783,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z3757,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,(R u95 Z1586 95)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1632 u64 64) u160 160),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z569 u44 44) u140 140),(R u112 (R Z2484 u110 110) 112),(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,⟨Z917,Z2896,Z917,Z917⟩,⟨Z1212,(R (R Z4076 u60 60) u124 124),Z1212,Z1212⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1842 u44 44) u164 164),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z2643 u113 113),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z999,(R u112 Z3298 112),Z999,Z999⟩,(R u57 Z1251 57)⟩,⟨⟨(R u65 Z415 65),(R u112 Z2055 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z775,(R (R Z2699 u114 114) u124 124),Z775,Z775⟩,⟨Z1076,Z3469,Z1076,Z1076⟩,(R u95 Z1487 95)⟩,⟨⟨Z499,(R u112 Z2256 112),Z499,Z499⟩,⟨(R u1 Z814 1),Z2808,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z1174 71),Z3868,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u95 Z1591 95)⟩⟩,⟨⟨⟨Z179,(R u50 (R u42 Z1726 42) 50),Z179,Z179⟩,⟨(R Z595 u92 92),(R u57 (R u50 Z2490 50) 57),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z944,(R u57 Z2923 57),Z944,Z944⟩,⟨Z1219,(R (R Z4162 u60 60) u124 124),Z1219,Z1219⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1867,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z710 7),(R u50 Z2648 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1021 u92 92),Z3321,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,⟨⟨Z440,(R u57 (R u42 Z2074 42) 57),Z440,Z440⟩,⟨(R u112 Z794 112),Z2753,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1121,Z3645,Z1121,Z1121⟩,(R u62 Z1509 62)⟩,⟨⟨Z523,(R u101 Z2317 101),Z523,Z523⟩,⟨Z864,Z2821,Z864,Z864⟩,⟨Z1189,Z3994,Z1189,Z1189⟩,(R u95 Z1597 95)⟩⟩,⟨⟨⟨Z186,Z1773,Z186,Z186⟩,⟨Z599,(R (R (R u50 Z2563 50) u58 58) u178 178),Z599,Z599⟩,⟨Z952,(R u62 (R u57 Z3112 57) 62),Z952,Z952⟩,Z1223⟩,⟨⟨(R u71 Z363 71),(R u101 Z1891 101),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z742 71),(R u50 Z2660 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1046 u5 5),Z3359,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨⟨(R u90 Z469 90),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u78 Z798 78),(R u62 (R u50 Z2764 50) 62),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1127 u94 94),Z3666,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u95 Z1582 95)⟩,⟨⟨Z538,(R (R (R Z2404 u39 39) u45 45) u48 48),Z538,Z538⟩,⟨Z891,Z2837,Z891,Z891⟩,⟨Z1196,Z4013,Z1196,Z1196⟩,(R u95 Z1604 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1629 u31 31) u64 64) u160 160),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z546,(R u112 Z2418 112),Z546,Z546⟩,⟨(R u90 Z904 90),Z2859,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1205,Z4061,Z1205,Z1205⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z651 u69 69),(R (R Z2618 u59 59) u179 179),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z992 u148 148),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R Z992 u148 148),(R Z992 u148 148)⟩,Z1228⟩,⟨⟨(R u71 Z370 71),Z2011,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z751 71) 95),Z2692,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1067,Z3388,Z1067,Z1067⟩,(R (R Z1469 u31 31) u157 157)⟩,⟨⟨Z493,(R (R Z2220 u105 105) u123 123),Z493,Z493⟩,⟨(R u112 Z803 112),Z2795,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z3823,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u95 Z1588 95)⟩⟩,⟨⟨⟨Z141,(R u95 Z1641 95),Z141,Z141⟩,⟨(R (R Z571 u44 44) u140 140),(R u112 (R Z2485 u110 110) 112),(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,⟨Z922,Z2909,Z922,Z922⟩,⟨Z1213,(R (R Z4111 u60 60) u124 124),Z1213,Z1213⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1844 u44 44) u164 164),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z2644 u113 113) u123 123),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1017 u92 92),(R u112 Z3300 112),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u122 (R u90 Z1334 90) 122)⟩,⟨⟨(R u65 Z418 65),Z2056,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R u37 Z2716 37),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1098 u150 150),Z3524,(R Z1098 u150 150),(R Z1098 u150 150)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨⟨Z500,Z2258,Z500,Z500⟩,⟨(R u1 Z823 1),Z2810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z3945,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u95 Z1592 95)⟩⟩,⟨⟨⟨Z180,(R u50 (R u42 Z1732 42) 50),Z180,Z180⟩,⟨(R Z596 u92 92),(R u57 (R u50 Z2493 50) 57),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z945,(R u57 Z2926 57),Z945,Z945⟩,⟨Z1220,(R (R Z4166 u60 60) u124 124),Z1220,Z1220⟩⟩,⟨⟨Z334,Z1868,Z334,Z334⟩,⟨(R u7 Z714 7),(R u50 Z2650 50),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1022 u92 92),Z3322,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,⟨⟨(R u42 Z444 42),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u78 Z795 78),(R u62 Z2755 62),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1123 u94 94),Z3651,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u62 Z1515 62)⟩,⟨⟨Z525,(R (R (R Z2325 u105 105) u110 110) u125 125),Z525,Z525⟩,⟨Z876,Z2824,Z876,Z876⟩,⟨Z1191,Z3995,Z1191,Z1191⟩,(R u95 Z1598 95)⟩⟩,⟨⟨⟨Z187,(R (R (R Z1788 u3 3) u33 33) u39 39),Z187,Z187⟩,⟨(R (R (R Z621 u5 5) u14 14) u45 45),(R (R (R u50 Z2565 50) u58 58) u178 178),(R (R (R Z621 u5 5) u14 14) u45 45),(R (R (R Z621 u5 5) u14 14) u45 45)⟩,⟨Z958,(R u57 Z3118 57),Z958,Z958⟩,Z1224⟩,⟨⟨(R u71 Z365 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u50 Z2663 50),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1054,Z3373,Z1054,Z1054⟩,Z1399⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z2205,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u112 (R u78 Z799 78) 112),(R u50 Z2766 50),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1128 u94 94),Z3670,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u95 Z1583 95)⟩,⟨⟨(R Z540 u67 67),(R u112 Z2409 112),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u90 Z892 90),Z2839,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1197,(R (R Z4014 u60 60) u124 124),Z1197,Z1197⟩,(R u95 Z1605 95)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2261062 ok2261062)
