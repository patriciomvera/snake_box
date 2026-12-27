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
private def s2288038 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (lf 106113677893777) (lf 680003) (lf 4501501009324950700074)) (node (node (lf 7379454317793767399558) (lf 131953878499386) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 22542605918217) (lf 1679437) (lf 9445818464107209818288)) (node (node (lf 46730922074117) (lf 139654083887216) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 123709622509721) (lf 3211543)) (node (lf 120407060603027) (lf 35737953558553) (lf 1153045214564843680) (lf 3211631))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (lf 6644129827) (lf 56630687899719) (lf 893005)) (node (node (lf 253959) (lf 1597519) (lf 253959) (lf 253959)) (lf 1044931881915941000) (lf 778319) (lf 8523833403)) (node (lf 47832447000599) (lf 35737416605713) (lf 745557) (lf 3211559)) (node (lf 88521223348365) (lf 12550758555) (lf 59380607778852) (lf 12214255623))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 11611185315) (lf 468418346611163144) (lf 61030076833839)) (node (node (lf 2214731785) (lf 13422461000) (lf 2214731785) (lf 2214731785)) (lf 1053944579064430763) (lf 132506252353741) (lf 140754603065566)) (node (lf 6715326495144419672198) (lf 106114751766697) (lf 53332690034719) (lf 3277117)) (node (lf 10805829783) (lf 12953510063) (lf 860263) (lf 1106004))) (node (node (node (lf 40134926082057) (lf 12214501430) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 8560262142083443753096) (lf 62129856946225)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 792728653582860428) (lf 46734747664404) (lf 3285391)) (node (lf 119307280507017) (lf 3691405347) (lf 122610245099679) (lf 3342667)) (node (lf 53330676293661) (lf 1144019870683611294) (lf 7047028777) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 1613893) (lf 130857723322538)) (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (lf 3837138962656239321096) (lf 630853) (lf 1007699)) (node (lf 10537312403) (lf 16040452263) (lf 119311374549144) (lf 3162395)) (node (lf 120409073868947) (lf 3825655833) (lf 876643) (lf 3342703))) (node (node (node (lf 9463472261) (lf 13892911144) (lf 9463472261) (lf 9463472261)) (lf 93469629776035) (lf 127008023060679) (lf 131957302051020)) (node (node (lf 1187975) (lf 14362001475) (lf 1187975) (lf 1187975)) (lf 10994520702001000833058) (lf 1827023) (lf 8255283261)) (node (lf 84022336846697872777953286) (lf 62126769446953) (lf 794709) (lf 3195179)) (node (lf 87971467575436) (lf 4362575931) (lf 495453140528414758) (lf 12885426183))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 11611185285) (lf 119310502125705) (lf 110621361578709332567638062)) (node (node (lf 5436088337) (lf 131954818023496) (lf 5436088337) (lf 5436088337)) (lf 33538124898341) (lf 132505178546321) (lf 141303419248833)) (node (lf 1253401) (lf 132504104607917) (lf 69825364451415) (lf 3178821)) (node (lf 14966579355) (lf 17114341535) (lf 7047274569) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 131953610063926) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 876635) (lf 508967238012370992)) (node (node (lf 1812111379) (lf 15435874388) (lf 1812111379) (lf 1812111379)) (lf 1062944631225090188) (lf 51682885648454) (lf 3178761)) (node (lf 972865490711134356) (lf 11289668611578869858322) (lf 9371950412022486253726) (lf 3260753)) (node (lf 53330676293649) (lf 35738154893360) (lf 132506789159081) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 4899512325) (lf 893035)) (node (node (lf 112710479093893) (lf 117660629778496) (lf 112710479093893) (lf 112710479093893)) (lf 97318121824421) (lf 14027432077) (lf 679987)) (node (lf 10537312389) (lf 35737416622125) (lf 745555) (lf 3326235)) (node (lf 1286173) (lf 3825541145) (lf 7315677253) (lf 10200743943))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 3020202019) (lf 1646665) (lf 1957999)) (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 53331750395921) (lf 2089087)) (node (lf 100615582834835) (lf 91882494582086001678942224) (lf 696397) (lf 3326251)) (node (lf 2214846491) (lf 4362575917) (lf 131407143297191) (lf 1105987))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 119311039013001) (lf 140203907735783)) (node (node (lf 10805715085) (lf 14362001487) (lf 10805715085) (lf 10805715085)) (lf 3984766962290204688396) (lf 6107603027) (lf 141303352131776)) (node (lf 252219172996694036) (lf 132503030800529) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 1318945) (lf 17114292399) (lf 7584161865) (lf 16107233392))) (node (node (node (lf 92919001391241) (lf 13087752250) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427555) (lf 1794253) (lf 132507191877809)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 122610110881991) (lf 3162383)) (node (lf 1269787) (lf 30239992635415) (lf 53332622835744) (lf 3178845)) (node (lf 106113677910173) (lf 292766964886405152) (lf 131957033337000) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 94569274638376) (lf 873787397950718084) (lf 873787397950718084)) (lf 2885984291) (lf 112163609419970) (lf 7584194637)) (node (node (lf 918828891648401540) (lf 139650862661696) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957412) (lf 1062963875027648652) (lf 1007707)) (node (lf 30238247673875) (lf 62126769446959) (lf 14967070875) (lf 3326241)) (node (lf 4093878293) (lf 549472143847866394) (lf 59380608024644) (lf 11274616839))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (lf 3020201989) (lf 44535120437257) (lf 69826572574823)) (node (node (lf 1695919) (lf 17046683715) (lf 1695919) (lf 1695919)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 8523726942)) (node (lf 118209782161559) (lf 132503030849709) (lf 12839366270349736509468) (lf 3326257)) (node (lf 6375596059) (lf 12953542839) (lf 127558852591782) (lf 1695751))) (node (node (node (lf 40134925950981) (lf 13087719478) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 7969930299079227113608) (lf 9372026984762365821102)) (node (node (lf 11879456905) (lf 15435874383) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 5704933445) (lf 3219847)) (node (lf 88520954929301) (lf 8855301943827497320592) (lf 140202833862871) (lf 3195211)) (node (lf 53330676293663) (lf 864793395251757214) (lf 7047028777) (lf 92369177608216))) (node (node (node (lf 6198790635083801870468) (lf 12482936890) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 1794243) (lf 141303419314385)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 118761685827734) (lf 3293455)) (node (lf 87421711769747) (lf 30790016876566) (lf 141302345441441) (lf 3244383)) (node (lf 123708011454623) (lf 140750441808032) (lf 7315742763) (lf 92369446043676))))) (node (node (node (node (node (lf 286739) (lf 10469531676) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 811075) (lf 16040960235)) (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 26940786663433) (lf 5436448837) (lf 9445818464106941382832)) (node (lf 10182981046450943836164) (lf 1433771) (lf 119311441666201) (lf 3227927)) (node (lf 120409073885339) (lf 4362543159) (lf 9445746397715736690848) (lf 3260783))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 98530627489893313900199942) (lf 892973)) (node (node (lf 385055) (lf 1695939) (lf 385055) (lf 385055)) (lf 1400875) (lf 909391) (lf 8255266875)) (node (lf 30238650327059) (lf 62126769446957) (lf 6107602973) (lf 3227943)) (node (lf 720662262378037388) (lf 12550750362) (lf 1892455) (lf 12214919222))) (node (node (node (lf 188423) (lf 11543371820) (lf 188423) (lf 188423)) (lf 11611218085) (lf 468418346611146760) (lf 69826438324271)) (node (node (lf 3288473609) (lf 117661166649416) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 132505178579089) (lf 141304358904033)) (node (lf 7895918115861830975622) (lf 97318390276241) (lf 69825498701911) (lf 3309885)) (node (lf 1319071) (lf 12953510047) (lf 7047274569) (lf 14362001415))) (node (node (node (lf 79791760533807327459983364) (lf 117659958689846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196643) (lf 876621) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907620) (lf 1761367) (lf 3293443)) (node (lf 88520954912905) (lf 3691405331) (lf 140202699612319) (lf 3178833)) (node (lf 35736342700049) (lf 1144016572148727966) (lf 132506789404873) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 5167980613) (lf 1941613)) (node (node (lf 112710479126669) (lf 12885549120) (lf 112710479126669) (lf 112710479126669)) (lf 3837174991453258285064) (lf 893005) (lf 1007667)) (node (lf 86321931657349) (lf 1958063) (lf 123159866572952) (lf 3195163)) (node (lf 981871590655615122) (lf 35737953443865) (lf 811043) (lf 3252619))) (node (node (node (lf 10000343173) (lf 11274977320) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 7896134315035445444742) (lf 131957302050988)) (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 1958095) (lf 1007677)) (node (lf 84023517438318590189256710) (lf 62125695639569) (lf 6510256157) (lf 3244331)) (node (lf 86321998758028) (lf 4094124077) (lf 468430992672604198) (lf 12886007872))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 774711505958748292) (lf 128106595147913) (lf 110621361574202983892762670)) (node (node (lf 5436219409) (lf 139651399532616) (lf 5436219409) (lf 5436219409)) (lf 59926403964965) (lf 132506252353681) (lf 141304291786976)) (node (lf 18143619768341) (lf 132503030833297) (lf 52232909938719) (lf 3195205)) (node (lf 1302679) (lf 12550856879) (lf 7047274537) (lf 15435874311))) (node (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 12175328519692063703106) (lf 508966138500743216)) (node (node (lf 1812127763) (lf 16107044948) (lf 1812127763) (lf 1812127763)) (lf 1062946280693858444) (lf 51682885648406) (lf 3211529)) (node (lf 972861642219094152) (lf 1351829) (lf 1843297) (lf 3342673)) (node (lf 87046200935750735069642768) (lf 35738154893344) (lf 131957033582792) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 8265006124671624741008) (lf 5704884293) (lf 7315742765)) (node (node (lf 112711552835717) (lf 123158187999296) (lf 112711552835717) (lf 112711552835717)) (lf 128104447402149) (lf 15906480325) (lf 67076786634802)) (node (lf 702645114753925252) (lf 62125695688749) (lf 1007707) (lf 3178785)) (node (lf 2214830107) (lf 1531963) (lf 7315677221) (lf 10201653272))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 24741763391493) (lf 44535120453701) (lf 62129856929895)) (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 129204361732267) (lf 62128917192777) (lf 69827176546398)) (node (lf 118207768879251) (lf 91882494649641645491191824) (lf 5704884253) (lf 3178801)) (node (lf 2214846487) (lf 4362575901) (lf 130857454854342) (lf 1597575))) (node (node (node (lf 22541129293829) (lf 102266795671606) (lf 22541129293829) (lf 22541129293829)) (lf 30239724216359) (lf 128107132035209) (lf 132507192058031)) (node (node (lf 11879456909) (lf 14362992726) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 5704933395) (lf 3162371)) (node (lf 252215324504653832) (lf 132504104607889) (lf 105785658228184424664121374) (lf 3227975)) (node (lf 35736342749213) (lf 17114292383) (lf 7584161833) (lf 17046683655))) (node (node (node (lf 110511187435657) (lf 109963645616186) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 1925325) (lf 141303419347177)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 122060287959238) (lf 3211535)) (node (lf 32437673615379) (lf 30790016974886) (lf 123710025179345) (lf 3244381)) (node (lf 123705863954589) (lf 17248559281) (lf 1925227) (lf 126454038577176)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 2886000675) (lf 109964384813188) (lf 7584194605)) (node (node (lf 139271) (lf 13422362691) (lf 139271) (lf 139271)) (lf 8560081976655523119240) (lf 1695823) (lf 1007675)) (node (lf 47830433718291) (lf 35737416605737) (lf 14899962010) (lf 3178789)) (node (lf 88521223397525) (lf 549472143847800858) (lf 59380608024612) (lf 11275395112))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 10773096719422698307588) (lf 468418346611163204) (lf 62129856897071)) (node (node (lf 927837191354318982) (lf 17047249022) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 101553901283135817486237712) (lf 17249067247)) (node (lf 100615985488019) (lf 106114751783081) (lf 1826911) (lf 3309875)) (node (lf 6375596055) (lf 12953542831) (lf 130857387475110) (lf 1105999))) (node (node (node (lf 22541666230281) (lf 109963377180726) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 8560226109437932765320) (lf 9372022478413690945710)) (node (node (lf 14026940553) (lf 15436734566) (lf 14026940553) (lf 14026940553)) (lf 97318390243469) (lf 5704933397) (lf 3227907)) (node (lf 84122774184073) (lf 8855301943827497287824) (lf 123710025162911) (lf 3244363)) (node (lf 18143888220177) (lf 1144019870952112302) (lf 7584161865) (lf 94568200896536))) (node (node (node (lf 7379382255801213173892) (lf 117660227125306) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707362447494) (lf 1925315) (lf 9445818464107210014928)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 999917878962077846) (lf 3326223)) (node (lf 102815008792731) (lf 12282290327) (lf 1153045214564909264) (lf 3277151)) (node (lf 88521223381137) (lf 1597507) (lf 7449960547) (lf 94568469331996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454621) (lf 1614019) (lf 15906726059)) (node (node (lf 86321394720901) (lf 12885450816) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 663629) (lf 9445818463007429755056)) (node (lf 86321931657363) (lf 16040452267) (lf 123709622395033) (lf 3277079)) (node (lf 102815008776339) (lf 31339772715033) (lf 1153045214162190496) (lf 3285391))) (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 11476967587) (lf 98531217785703672605851654) (lf 132507057873069)) (node (node (lf 647215) (lf 688195) (lf 647215) (lf 647215)) (lf 32438747504683) (lf 1712335) (lf 8255135803)) (node (lf 47832446984211) (lf 62125695672337) (lf 745501) (lf 3309863)) (node (lf 720662262378037388) (lf 35738222026797) (lf 61029808136231) (lf 12482723847))) (node (node (node (lf 319495) (lf 13892943916) (lf 319495) (lf 319495)) (lf 95119098552453) (lf 114912455614601) (lf 69826438291503)) (node (node (lf 5435957257) (lf 123158724870216) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 132506252353737) (lf 141304358904001)) (node (lf 7896026205551489900678) (lf 132503030833321) (lf 53332690001951) (lf 3326269)) (node (lf 10671579287) (lf 17114341559) (lf 7047274537) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 123157516910646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 876623) (lf 508967238281003088)) (node (node (lf 1204243) (lf 14362001492) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 52232641470487) (lf 3326211)) (node (lf 720660063086346376) (lf 3959840803) (lf 8265145767599913156766) (lf 3211601)) (node (lf 53328528744465) (lf 1581121) (lf 132506789404841) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 10469670940) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 5704851525) (lf 7584194667)) (node (node (lf 112711552868493) (lf 13893107776) (lf 112711552868493) (lf 112711552868493)) (lf 3837174995301750325256) (lf 14027432133) (lf 811091)) (node (lf 10537345173) (lf 1450033) (lf 1794139) (lf 3244315)) (node (lf 981886983952629915) (lf 4362543145) (lf 7181492323) (lf 3187075))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 8486430125394151096454) (lf 130307833036972)) (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 10994736881380318601250) (lf 1712209) (lf 892989)) (node (lf 84023517546408279781031942) (lf 62126769446929) (lf 794701) (lf 3260715)) (node (lf 87971467526284) (lf 4094124061) (lf 495452590436827174) (lf 548871))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 128107668906181) (lf 132507192090855)) (node (node (lf 2951695242168969035784) (lf 688207) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 33538393350181) (lf 8265082710607389065360) (lf 141304291786944)) (node (lf 13745439023113) (lf 106114751733905) (lf 69825364451359) (lf 3227973)) (node (lf 14966579351) (lf 12550856863) (lf 57731273269289) (lf 15436144742))) (node (node (node (lf 110511187370117) (lf 105565599039546) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 1695949) (lf 132507192107217)) (node (node (lf 5570224147) (lf 17046683732) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 47834259308566) (lf 3227913)) (node (lf 972865490711134344) (lf 1343636) (lf 6510338081) (lf 3227987)) (node (lf 87046201075363972919820304) (lf 35738154827808) (lf 131957033582760) (lf 10201235480)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 5704818693) (lf 7315742765)) (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 97318121808009) (lf 13758931085) (lf 1040507)) (node (lf 1237015) (lf 35737416622121) (lf 745499) (lf 3211553)) (node (lf 1946378261) (lf 33539064487979) (lf 6644342821) (lf 10469212167))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 3020234789) (lf 40136939708425) (lf 69826572574827)) (node (node (lf 1433759) (lf 16107044931) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 62127843385361) (lf 8523825262)) (node (lf 100615985504407) (lf 97318524526761) (lf 696349) (lf 3211569)) (node (lf 6375612447) (lf 4094009373) (lf 130857454854310) (lf 13422362631))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 128107668906121) (lf 140203907735727)) (node (node (lf 14026940557) (lf 15033172047) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 6107619411) (lf 3187075)) (node (lf 252219172996694024) (lf 7084346957107568115856) (lf 123710025195735) (lf 3342663)) (node (lf 35736342749209) (lf 17114259631) (lf 860233) (lf 17046757502))) (node (node (node (lf 110512261177481) (lf 12482895930) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 1794255) (lf 132507057856721)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 999917878962077846) (lf 3244303)) (node (lf 10404368998033204142098) (lf 30790016974870) (lf 123710025179297) (lf 3277149)) (node (lf 106113677910169) (lf 17248559265) (lf 7449976939) (lf 131951596797976)))) (node (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 3422871587) (lf 112163408068740) (lf 7584194637)) (node (node (lf 385041) (lf 13423370312) (lf 385041) (lf 385041)) (lf 1044928033423917192) (lf 663631) (lf 8523833451)) (node (lf 30238650343447) (lf 26941055115281) (lf 6510305365) (lf 3227941)) (node (lf 88521223397517) (lf 4501275802401721630746) (lf 57181181870116) (lf 11543085063))) (node (node (node (lf 7231862348606289805445) (lf 11543273516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552483) (lf 360328107062231048) (lf 69826572574767)) (node (node (lf 1187857) (lf 13422420040) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 101553901350691461298487312) (lf 17249067231)) (node (lf 118209782145171) (lf 132503030849705) (lf 53332690034775) (lf 3178813)) (node (lf 423355959239458838) (lf 12953542815) (lf 1908841) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 12214460470) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 1974385)) (node (node (lf 11879587985) (lf 16107044943) (lf 11879587985) (lf 11879587985)) (lf 130304007577765) (lf 46734814781461) (lf 3252619)) (node (lf 119307280507029) (lf 8855301943827363070096) (lf 140202833862815) (lf 3260747)) (node (lf 35736342732825) (lf 1144019870952112286) (lf 7584161833) (lf 100065759117336))) (node (node (node (lf 7379454313395251101828) (lf 123157785346106) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322024707295297670) (lf 1925339) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (lf 1450159) (lf 122060220711062) (lf 3277077)) (node (lf 120407194837147) (lf 12282282134) (lf 1013431976446263456) (lf 3318163)) (node (lf 106113677893785) (lf 565315) (lf 7449960491) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 1630403) (lf 16040943787)) (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (lf 3837174995301750325284) (lf 7315529805) (lf 1007715)) (node (lf 10268876947) (lf 1433767) (lf 123159866687688) (lf 3326231)) (node (lf 120409073901723) (lf 3825655849) (lf 843875) (lf 3309935))) (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 98531217821735768159698950) (lf 132507057627309)) (node (node (lf 9961593105864873607174) (lf 1597524) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831877675) (lf 1695943) (lf 1007725)) (node (lf 47832447049751) (lf 35737416572945) (lf 6510256205) (lf 3326247)) (node (lf 87971467575444) (lf 35738222026781) (lf 495453140528414790) (lf 12483354682))) (node (node (node (lf 581639) (lf 11543412780) (lf 581639) (lf 581639)) (lf 11342749829) (lf 128107668906183) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 126457259802696) (lf 3288604689) (lf 3288604689)) (lf 59926672416811) (lf 123709085524113) (lf 141304358772929)) (node (lf 7896026205551422750854) (lf 106114751766673) (lf 69825498701855) (lf 3350935)) (node (lf 1302683) (lf 17114341551) (lf 7584161895) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 126456051843126) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 876611) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 15033172052) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907596) (lf 52232641372183) (lf 3350935)) (node (lf 7969714099905612644488) (lf 3959840787) (lf 9371954918371161129118) (lf 3244369)) (node (lf 53330676293657) (lf 35738221944865) (lf 128108608430249) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 46734143692805) (lf 7584194667)) (node (node (lf 95118293049477) (lf 12885590080) (lf 95118293049477) (lf 95118293049477)) (lf 3837174995301750308872) (lf 15906513101) (lf 811059)) (node (lf 10268876933) (lf 26941189365801) (lf 778331) (lf 3277083)) (node (lf 981886983952621714) (lf 4362543129) (lf 6913024035) (lf 3219847))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 2751766563) (lf 8486466157489704943750) (lf 131957301805228)) (node (node (lf 1695889) (lf 15033983072) (lf 1695889) (lf 1695889)) (lf 96218878664867) (lf 62128917192781) (lf 8188166204)) (node (lf 87421443301523) (lf 91880723694654925561987088) (lf 794653) (lf 3309867)) (node (lf 1302559) (lf 35738221912093) (lf 128108608413863) (lf 1597447))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 128107668971721) (lf 140203907735787)) (node (node (lf 9731940489) (lf 1695828) (lf 9731940489) (lf 9731940489)) (lf 3984712917445207425036) (lf 5839167571) (lf 141304291655872)) (node (lf 18143619768329) (lf 132504104607913) (lf 69825364418591) (lf 3293509)) (node (lf 1826975) (lf 17114292407) (lf 925801) (lf 16107044871))) (node (node (node (lf 110512261111941) (lf 12482797626) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 1679555) (lf 141303419363505)) (node (node (lf 3025491222364862709779) (lf 123159664394326) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 51682885550102) (lf 3326217)) (node (lf 972865490711117960) (lf 1499191) (lf 6510223393) (lf 3277139)) (node (lf 88521357631641) (lf 35737886392352) (lf 128108541313192) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 139648446742556) (lf 1597603) (lf 1597603)) (lf 2617548835) (lf 97926090784102505085681668) (lf 925805)) (node (node (lf 918820095555379332) (lf 131954281152576) (lf 918820095555379332) (lf 918820095555379332)) (lf 792726454291169416) (lf 15906480269) (lf 1007723)) (node (lf 17044108140563) (lf 62125695688745) (lf 6376087579) (lf 3277089)) (node (lf 4093911069) (lf 549472143847866410) (lf 7315431461) (lf 10470088732))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (lf 2751766533) (lf 57729259986953) (lf 62129856929839)) (node (node (lf 1695903) (lf 16107724912) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 62128917192721) (lf 8523825246)) (node (lf 118208171548823) (lf 106114751783085) (lf 630813) (lf 3309873)) (node (lf 2080595991) (lf 11658630518499585654812) (lf 1071984270166769830) (lf 13422878792))) (node (node (node (lf 40133852209157) (lf 12214362166) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 8560262142083443769540) (lf 140203773485287)) (node (node (lf 10805715081) (lf 15034081376) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 252219172996677640) (lf 8855301943827497320616) (lf 140202833862875) (lf 3162443)) (node (lf 53328528793625) (lf 17114259615) (lf 860201) (lf 85772107743256))) (node (node (node (lf 110512261243017) (lf 13893058618) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 1925327) (lf 132507057660081)) (node (node (lf 84672462880915) (lf 126458870415456) (lf 84672462880915) (lf 84672462880915)) (lf 7449468971) (lf 122060287959190) (lf 3260687)) (node (lf 10404369013426501156891) (lf 252231819058266134) (lf 141302345441489) (lf 3211615)) (node (lf 123705863954585) (lf 141300197630113) (lf 7315742819) (lf 139648178307096)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 6644097059) (lf 1630279) (lf 7584194605)) (node (node (lf 647185) (lf 1695811) (lf 647185) (lf 647185)) (lf 1044931881915957384) (lf 647239) (lf 8523833435)) (node (lf 47830836387863) (lf 62125695672361) (lf 794715) (lf 3309861)) (node (lf 86322065875085) (lf 549471593488007194) (lf 59380205125668) (lf 11543830572))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (lf 11342749859) (lf 468414498119122952) (lf 69826438324327)) (node (node (lf 2214731789) (lf 13893173320) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 132505178579145) (lf 17114718431)) (node (lf 118209782210711) (lf 132504104607919) (lf 69825498701915) (lf 3244349)) (node (lf 10805829787) (lf 17114341563) (lf 7584161895) (lf 688135))) (node (node (node (lf 40134926016521) (lf 13893025846) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 62129856946257)) (node (node (lf 14027071633) (lf 16107823216) (lf 14027071633) (lf 14027071633)) (lf 130303739076749) (lf 5704818709) (lf 3260675)) (node (lf 119307817394327) (lf 3959873587) (lf 140202699612375) (lf 3293515)) (node (lf 35736342732817) (lf 1144019870952046750) (lf 62129453998121) (lf 102264782405656))) (node (node (node (lf 7379454317793297612932) (lf 126456320278586) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1384489) (lf 1053962173398220994) (lf 8892402629997261095088)) (node (node (lf 15944596496389) (lf 139653412798566) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 123709622509769) (lf 3326229)) (node (lf 102814874558611) (lf 35737953558569) (lf 1153045214564909216) (lf 3342687)) (node (lf 123705863938201) (lf 581699) (lf 7181459499) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133625284cc8287012c0a141478096051a0a0c04b028105160258144926b0c0449a427b809a09ea13cc04d04f109de026827684fb013413e4419880a106220dc4050835196625586588ad312a42b4456589521592217c407085d10ae203842a8cb712ac32d442d880e10b203fc04900fd28ae0248a2a8acf12a42b34945809625122fdc65d13b20dcc35a82530bf61d62555c63913592aa627e88d2954f133c09084ea944310a45104aa58d92204237bc6f7014d26ee00289bb0e0125262a8846b12921dda36bc6d700092a8e03482969543095c1454a9f8cca19ac31a832b12952a7615b82e2953718c42d4496781ba259a54cc50502d12a5e29d86b6952b0d2c19c80ba926f05d41ce470d8c0e0b0a36dc073126d0f760ba80050db61c321edc3dd016a0f6a3acc46b0c8e1d643c7878095271414262857c95230e841704a8f827213d2528c87714a12a364f18168951701dc0b74a8993c6059a543c5cf0b352a162a7854912952a0e36286510cf91c4e05386f10f1a1c4a540c0ad01560f8a27dc42909f529fe08a81688def1e1437b44e789ce16aa53ec349040224de264893694f702240d14a798c4e1a0253bca410faa25ac441441d880a107253ac5e30ca21a0a539c64f0c4a1a02538c42909e529be0e580f689bb1a3426e859c94db04cc27b4a6b849a0a62534c13102c9299e31886b494cb072c05d49438c62250a4b0c3f903962582531c3c3078202ea530c40908ad297e3cd85e10f6d29761a6896094b70f541eb80ba94b304e40b64a5780e2038a52ac4ab094a1a0a529c4cf09d929463d380ba949f045429d84f6949b08f415a82e094970ad41144a4982fe069a523c26b0ca616d2522c351148701d414f44d589aa14f42744a418d2a1ada51ec089147928fe4d189a9147b07ec0d646d38f1a1b4c002474d8f161d3251dc12102a528e603b829e946f04542764a358232054a376c78b0dd928ce4498a318a52223a517c22b06d928b632885b29457035c015816300f51d863b0846a92cb0df41838964945308d41474a27805a0db2506c60b0c462832512c69b12f1288e20684e0944301dc22e4a1f8b1a163c48d4a1d823a046448f4a1b8752246250cc24d06f927f620689fc942f14ec27e4a15849a0a324a3c265128d284e090837494230d1c19b80ba865f0cbc399c733014d283e0908150941b0bac42846f38de6029a0e4c1c9031d282e05387630f1a1bc2504c4bf0d09281e18383e28db3055c0a8805b0db12816126841f0b71280e09e837c94030e9c4ff475b8eb611aa4ffc1dd07d527f62c3859893f704e427c49f9881a17442d049e381ea278a4fbc59d0d1a13824fac40d12b927ce030815693e307f40d649ef8bd21a124f6c233051d1dd61d283e88ebb1dd4370c46b0dc21d724f5c24d0b5527a604a82ea8db30d7c08c811d000a1b5c36c86f3014e279e129837293cb0c0411382c293c707140c749e180c2054a4efc6870b3524f60fb893c93bb177c259844093b704e41be49d984ae0dca499c3f9079224ca4ebc043008a0dda4eac59b13a71a1c35749d18b8a095c14349cf84ae173414549cd8c2e1aba4e5c1d107d50cf619e80ba9393194413685b4938f19444e2c4290b65270e32886c093830d4c19f80ba8eaf132405d46d58daa1d5c23549bf8c72150c35c49bd8b0e166a4ddc78f0dad26e621785e7085526de34a86ae936b030c06083ee936717d42fd85988acf072428c85669363133c27549af887e031421d49ad8b0e16a24d5c68b0d6d26a604489a2934f195419e8682934b07f40ff889285ff0c2417f829e93270d044c949a387960f3405d49a1885213f24cfc263045126763ac846a93370ec4425499987060fc22ffc5ff073d265e1e883d3017526561268228932708f414b4991856a0e8a4b5c3bb12d5263e2a186b693070e8c0e18982931b0cd405d498b878e0f2405d4989853e088c1504987856a0b8a4c2c50503fe05b24c1c303017526061218345054125fe136829c92fb10a427c497b8d2a25e631186ae92ef09941be49758b0e17042ce4973880a101c22e497187f225be1e286ca92db0b841718497012d25ae1de80ba92d3090c150496785fa25960e180ba92c71294253845e92c30cec05d495f88be1174246841c92bb133c270495b885216e24acc7010e171e3c38549578682090c14b495592aa0d041a2889692ab20ec1a7884e8e531e3c39448a7914e00624a9c4c508bd25463e088cf0175244644e87b7122121c643887a70031253e387872d8f0a1cb24a6c63b0c66252e053846b0de625263c78758928f0df40e58142928b071407a8140928714ec359494184da16e249fc51b038e0f6249ec209017524ee05380650de21e34374493981120baa37dc7550dcf029c37386fa926f02240714935844e09f2499c201017524c620484e0925f0144071492d85d60b9c11282c29257079c1f5492989961602493c1e107d524962c38923846a166a490c0090026092a48fc005014e1b5c3c786f28dbb001436dc6dd0db5247605580ad07b1246e002846b0db61e2c3ad49198d361aba48bc4cb06a21a0a399c6f10f1a1cca48ac2430bdd244e10181f30175244611f82470031243e2f2826d053d11ee23d8018921b1a3c1b9490b824213b2484c25b0c7616a2483c4eb0d220dd2482c5cf0b8223f2481c5cf10d1) (ReplayFast.packedGroup 6 0xa3c10b828c971f0d7c1cc4b2d845e2dfc5964b8d812a12625c5c6370ccd2e2612a85a8970f0aac1cf4b8581f6040426e86dc8c332c6459486190e752e0e07d811702a12e063c0864a96ff0d9c36e4b7d8cce19ac17c8a0b941612e244ec8cf11392dee18e828e96f313042c041db80b6076c0ab4b778d420c3c35a82f9050d2dd646f8017001a005400c4b73849a16a25b8c4c50b012dbe18f832910752db650e86f30a8e075c0de4b6b845e166a5b4c109022221c25b3c05b03c6055a493c3a7124d2d9612089e9002d0076143801d05192d8e08481110fc92d8636b86dd0de618dc3ad4b5f8bfa0e7a59ccb3906be215a2c7c58f0b552d76021804102a919a624e84a30cd12d6e19483ee8bff17fc3494b598ec21b94453c365114d2d5e24484e096ab1b5c3904b538e421ddc5a9826095b31a8435989d915b12d4e3508a130d6e2d462878550969f10041fe84e0969b07541f54b4b862a0fa25a4c7770aa12d1e3508b3f168205425a2c32703c60fba5a1c1d50376054259bc1e5166d26ee26784d3137604b259dc51716752d0635081bb0d6d2cfe0da86b6967b1c4c0f64b3b81d60f72359c4a309421aca59cc40108061a4a59bc05b065612dc06644dd86ca137259ac6a11667151c35b44dd845e162c26e869296631a8431e86b4964f2c9c348836506ce2cbe27084150dad2c9e5968b19164e27da596c22f046e1b5c2698b2b8d2616542704b2996321684593c4130e752c96204803c963b20a458e4b238c6216d2590c24906d92c7e30c875a963b003400b80150f052c6e1e189c0963318342c4859a962f18d43068666962b0a1c12685b4962702d4055835a913b003444e4b118a7613aa587c3f90786284256fc88d15bd2c362dd88da958b00345624b0b808601040a944bb89761b543b14b0986fa072c583c0f102852c1620684429607217c00b800d002a1eba580c30704f12bfe350898e95fb1a8457b4afb881a167257cc4ad0b012bde31c86b495eb1b8c579c74b08492bc612b85c515df161c2d54aed881a27da563c00d158d2bae05386f70e5e1c3c1558175073d2ba629f854712952b9e02d81e502ad177e03085df051d2b961c2815702a2016c50e4ae380aa0a2a570c4d3023203ba566c00d15992b7e00b8015001a1e7a56ecaa710f5253e0ba894f05552b6e30d89f895b31a8435a839f05ee17f405387870c8d2b5e257894a95ab107c27a4ad38bfa2b46002872f05552b3e0d681a90212063a566c015002e1df24acc0eb02ea2564095477586361dd2565c35f070a2ab455f837295931cc41554ac7802e00544384ac5802e00543c549dd80c2277244ec01711392b0e35a86310b752afe1298abe95831dec2a84abf849e287255ec31f0cd52aee127822d05151bee24f86fb084d2ae6191866a956f0dfc1c087d8956b2ad43fd83a50ffd2ad61d383af1071279e1af89e69567175c4174ab1838a03d40a34aaf81120b8250fc3190c1e252a4dcca4107d60fa40da850f0aa2031c4cec6e70efd24d632b86089177161435e857c916f18a417548b385b20b5c01e48af80d2038a455c34712d51bd609081190dba1b7c3ad86f50b121a4a453c58b0d25228e30b88329143233c15a82b9001a227600a8796910f0efc47188598a862902411c2b1056a1db405d40198fa20062402c7c910451f963c987e48f5f1e8c402479f8f561eba3cbc7c1114d1e3e3e2878e8f1b1f343c6478b8f2e1e2a3c2c7d50f091e0e3cd87828efb1e7c3be476f8f6e1dba41fc4a7137111fe3de847e8ed31eec3b44747807e1d1a203c04f080d0fee3d883fa8f67013449a442f894e10ba215c4a7085510b6253842c8edb1ef43b64427893e109a212c49f0849108e24f8422884f0ffc213442587fe1092211c3ff084511fe3d9847e802f005c23f400d801a11fa00ac01508fd006645b8018904722bc00c47e58fca0062402c85900311ebe44380188f1f22ac00c478d916600623c5c80500311e1645d80188f07208c00c477d907e00623b7c89d00311db645180188ed3228400c47478f5e006223cc4790031101e203801887f70fec00c446f88de0062202c40500311b963a386e48e8b1d1c3a247398e8e1ce2398c7470e611c9e3a387268e331d1c38c47118e8e1c42383c7470e0d1bfe3a386fe8ddf1d1c377446b8efa11aa053c77d014d00163be80048e9f1df43a746df8f0a1b7a3afc7850f051d4e3c2876889af1e2c26b47238f161c8a38ec78b0e391c0e3c587028e971e2c3a9473b8f1e267236bc78f0dad1c263c7874a8de31e3437846f98f1a1c2226bc76d09ad1bd63b784d688d71d7c23543698e760da2053c6f9014d1bc637880a68dc71bd405340058dc6001236fc6df00091b9637280048db30e1c36c49618096258250ec04314391d66251875893c3100c50f4973872227824afc97312bd24962e289249277010449d4a458bd229124dec5c1137926e620389b8955b0d7c1ba4261808a098212ec04504b904a6021812884bf011412f44d78802135a324c4a30c9112ee24e84ba8c8f128c323464b8946192a2a8c4a10aa1154e2508552882f0ff420b406580820192031c04100c5109e0238426884b011c2124423808e108a25cc49d097112f624e84bc825b010c096412b808604aa523c5e5148d01f6024807c80f3012403c407b809201ea040c0490101)) (q (ReplayFast.packedGroup 6 0x1a6c5a586af0a52122c29087f1054a1fd436187f70d6a0fac1f485f5167e0c9c4a542a597421f8210bc3910d362e9410b87bf114a233447589490d921b1447388ed166a1cdc356848b0a5e147c4068bef0ec21d6c37f8a7d108e0a94373805b15ce079418e8155051e039c0118102854b2ddc152822d04662dfc1cb4a7d8f82233c53e80f9035a069c5ec8171171e21825f7c69b0bea1ad25f6c35f13b12b665ec82ea8e6f2cd447588cd0f82233c45287bf07221a6c35783ab075a14b428f8847101a1cdc3b0873114fa03e40d681a717b205c4430835f15b20dcc1cf809d049e0aaa53ecb35119a1f0446788a50f7e2b9c37386b70d6a15b417c82f302ae00740288061159623044308a7d14c51cde40688470f82233c39b80f9035a069c5ec817110c20d7c5af86b48e6f2f0c59a83e5119a22943df839115ce029c37886f30e6e1d24199839116d616242cc8b910dae105c1b3897301da1a4a4a4c391119a22943df869b111e0ea45a58b4d17aa1abc373848b12921d8428f850f11ce1b0c5f5ca4111d9252644783a90d36088630886ae842f1a6c11089490a6a14a424585210c22085a552caa51029085e10b80fb02022fb436487c711aa22b45f54bed8f9e22d446e8beb8ec213743724be98e6e0cca5f2cbd903592f8e2c8869292930e4434d86af07560eb429485210a62252410b80f901f604045f186c90fa2237c3e788b511ba20544278761035a1b945ec8365175a21a25f1c7c711aa22b43ad8b6b0db9085e1f2839116162d3c5f186c90d8e2374480873b042e1d6a5f1c391169e2c2c1f288d511f21cec3ad86c5042e23ea4a4c94901f2136c5f286c90fa2237c40a884f035a069c5ec817117c621a25f2c8d70f92204442581ad034e2f640b8886517c70d7c2ff494988ce11941f2839116162f8c36486c7129224025f1c3911616119c23283e511f21b1447d8949965a2f0c5f142218d36252444b888b110a1ea45f286af0a6a14a4245852111261b0c44c86110ec22f9c07d810109b61b941b2869304420e5a5f3c75b0e760e4410bcb47042d2f9635683ad0f522214445889707221a6c29485210a62224c361889917722d4e5a38be50e761d6c10bc719013a016c0ab80c7042e0a345c886dd06ce134c349858716a51c6639d87770ec21c641c88b4703da05440ab86b700aa1544267811b16b12ee644580fb0202137c5dc4be587222f0c3d4888511162cb45f1c05b02ae031c10b8395851a16245c8859909b21a4c1af8367072a1b5c30087210c7e0982596c391168e2cb45e1c6430d692cb61c88b3d0de61b8c0ab80550b122cb42cd494987221a6c1d48b4b0d5e14a424585210c222d345e18bd5173a136c5ed8bdd0d862f7c1f586b702962f8402387ad09da25225f0c94b13720ffc2764bdf8fa622e44a54bdd8f9e22d44a54bdb8f8e22b44a54bd5864e2f3e0f183f09787128c46a88dd0d6a1b0c4704ba58d362e845d289cd111e0eac1d6880d178603e40d681a70c2e233c3e08847101a2f64430835f012a023c0448083119a22943df83910d362f3c47386c711da2f54556814b06e6093c5eb4bd98112298a5ebcb3106be2ab40a68b4102321adc287875d15d6121419580cc97ab19742f9863517a20c343334bcf81121f04467865d0ad6262c3654bbf977e2f3c5e9c1d7023a05525e8c7c1119e22740c0817d0f2e02ec12082af0c520b8a5e7c35f177e252c18b825305192f261c8835f15ce14b428f8bbf1792055a5e1c3ab075a223c34d86171786239c36388ed16d62f2c5e6475d8eba14e25e6cb31119a1efc1c88b47178a2ecc59e4bc5919a22943df839102a2055c02a805b0de61ca436b82ab06ce2f125e5c6350d692f0e30b888f119a22943df865d07221a6c2b586cb15ce2dac296851f178e2f0c5e4c1d70ade252c18b866a97870e440ab805517852f1e1c88b6b15ce223c46688a50f7e2c6411b8bc303ae15bc332866b0bfa2d84142836702a62f16075839e9787233445287bf0db20f144304ba58d362e944e64bc1836e0e625dfc05b177b015455f4bb5902204240888804974b0eb42948bb50c2e2e925ddc06108812e9608080fb0a5214c45d5852109be2e945d98b6b0b32100c2c487610e321b9405081ec977322143d48b6b17532ea42cc4bb5875a185c34d853117562ed25d3cba717492ede34d85311116185c5dacba50a422e9a5d9c32b019219aa5d8c66b0bbe12e25d7c1b7073d275e4eb87a0974f0e445b58b0b169e2e9c18b832b167a06cc0d8815300aa0a142cd8b190d1e1a340778b58975b093c1b94ba58d36185c29485210a622e945d5c49d094619925d2c39116d62d745d280fb0202137c2cc84031753162448d4ba587222dac5ae8b4f17492dae2c58b6a974f0e44335866701922e9c0d981b112e6054c25c80550ece1b741b384d301dd2e9e0f68b3d0e2a18dc39d4ba5872227cc0a8815700aa016c5d18317050a166c58c868d12962e0c5ac4ba38cd6199c25c87670eca1d8c36e873b022e18dc3784ba187522e7e34d89cc973b2c2c5a7894a9737210c3ce883d129524c607c893097332d5c48d4b1b96360fe24f6cb990dba01544f64b99845a093c1434abf86e62afc1ba4b0580c22c125cbc55d0aae02ec0448ace972b15645c9c92914b52e4602a86a5846e0a3a351c6890d461a945ab8760842f) (ReplayFast.packedGroup 6 0xe29a83950136000a04fc2f905e60a1a04dc0f90c461884308869b0d5a14a4290809b09361eec46e88091636069c42e8171171d026e07c8b53020203ec1f283910e761d6c38a84dd0dba026c05081ed16b9000e1ca86230c4218441c8869b0a521484001849b013e1eec46e8b1b014a21741b28bac80070e4453e8b4f16160f945f3875b0006029410b86dd00b628d2001cb4f000608bc4fb84d916b1119e0d88398872b1a6c35783ab075a14a4290853116520e5456484668e330bcc3ac446787222d3c5858b6b14fa029404f805b0eb6055c36e80c706ce134c595828e814b0e4453e8b4f16160f9405286b30e3102965a7839108ce085c0528b9d1736126c3dd88d511ba20244708b85878e262c5cb8928814b0d7c0528abe842f2d3c1c88b0b042e2e121cac39509be2e2e2c48598965b24a44c544678722119c5c2897386be04741ba4467872225cc0d989f2872b0e44585846708ca0f945b585890b3213642068b8b165a2f0c02d8157018e0e525c5c69306be2e165c288690ffa20dc43588650f46217c42d83c7172e2dc25c2c3c507f221441a4890096530f945648b2896a7227c3d8883d10062f9459c4b2997561a6c29885210a521abc1d68ba693871a342d54937862e2e2a152c64f0d8100061528623000117de08481110ed1000629885210a5214d4152869b0bee000444588850f522264308875b170a2f9a000c69b126e1ab43088000926f128c35a88e080030e445a68b4b17aa14c429085290a6a1a6c5f18b9d17be03e426d81a707d605c40a580010f5a2f822fbc5310a4214a429a82a50c2e05cc2fb888b110a1ea444b8801112620ec59480f901f6040426f836d045618442ce88438eb6162c36e45f78d5a0e445ea8b4b169a270c29885210a6a1ab434d88430f3a20f45cd86e30dee17dc2fc870f126e03ec08086dd02ea2eda4e1c3910d5a2f545a58b4d16a614c429085350c2e1a6c30889c301f2137c5dc849d093e2374404843b06da06b445e822b05b613144ba8a7511b12ee65dc8be38f2a200c4a54bb9834e05c40008403145e1672000c94b0ec200043988b9585560e6a4e1c391173a23744e187bb0942126c24f8bb906be13a442e8b9511a1270e251849f0d1a133c2d388d111b215644e14bb997c613825dbc365073924de1c88b0b0dee1c3c49b869306ce05d41cd4b538a62148429488d50c222f6a49bc69109a624da152c3910d3605cc35783a907560eb429485210a62222c44287a9107620044498bb9054a225c5948b5311312ca63d5888d165229cc25684c5160a2222539c58114e60ce45cb4b29965216042bf84ad098a1424444806112e6110408a841f09f92ca62ab855d15be2b3e04a8ace854b1a6c35783a90a6214845dc8529075a2eda0b9c1730fbe21e41528b2917de2202594c61716512fe659f811d02a12ca65f78881165226dc44185290d8e21f25f7c6c9176314a443e4b2987222dac1f2887510de14d429486ab0a4214c443e86c711062fbc18f823516520a3c3b2805b17612fbe1db87410e5a1b84154c589162e18d418b82a90c010a96152817310da1f7c43c8bef072218443108bd510ea21bc3d2852117ef2d2c5f9cb4d12952fbe35682a582e621e4152888117de26dc44185290d8621f25f7c17310f221b41d983b10ffe1aac3ef839116d60a94440886d10ea21bc3d285290a4214c443e86c311062e944298b450d6e1ad45648ba994fa2d0c55f83630dae1b9437986430ec12e9643a886f0f4a2dac5d280fb0202137c5d44ba587222dac1b7883910ea21bc3d28b6714fa085c4398bef0ec21cec37280e517e62fd437986b50c6219145d24bf583aa2e0a5f9cb6910e22fc604781ac97df20e42f98b7f0d6a18c431f8ba590fe2e8e2f186fe96ff21dc5b481ad034e023c04a887103022b1a37fc2730b690a96436865d0da215ac3ef887510de1e942988521054a214c19486670cd62dac37f8ac981f2137c4ddc36d0456168237fc39106522e445b386ff0ec21cec3728765023225cc25c46ff96ce2c6431b8a1d02a61a961408378854b1f7c436856b10ea21bc3d2836f07220ca43338b9116d60a9407d84df0dca26cc3b042a587222dac1948b910cce19ac5b38217174612e40a887650ed6075439d86370dcd085e1c8840d12e627cc27081b3137505ce10b87ed054a1a6c0b986af0a521fc436486170fe905ce35283870fba1fac3c983ab075a1f6c3eb8be501f22d8c10a824102e6182c30b87f506922b620b9c38707561fa43c887e30d3614a429085310fe21b2436387f50fee1bfc598876115921d840b98b778dca29f620a823713ed05ce3b0872716620d9c269817309c21a4c54f894b0196031433386390b2a098414446a58d4a1fd436485290fe11a9634d89cd0c2e1bfc1d687d707561f6c34d85310fd61fa43f187930a5214843f887610d8e1cc43fb8b3116d60aac35280f9034e06b40b88bd90fba25261af839e8d4b1fa43f1869b0a6214843b0873116620aac393873b0f2225243728a7d0fd21e443f18a9f0de6032c06286a494fb2cc45a086b715fa2ab40dc8261073e1a442708027003e0a2a4a4c69b0a62148459887610e621cec001836709a60aac270869302e62a7c37980cb018a1654147417386ce05cc1cf46ff8d3614a43f886c717961fda152c7e107520e343f487910fc6))) (q (q (ReplayFast.packedGroup 6 0x16ac539c6d70ea2108a19ec351067927460e08140929b131423040ff80aa03fc0ab49338d161ad208fc11f0236247a48ac235063e27423e0c36106c61b5a3bfc12106f1130e1a584c314f11dd634385988ee7188c4914309861209da3b8c39901d61c461cb83990bf205d4388876082e7204c08881728ebf1ff408887ae8e6f0e141c588548e6319ac33384b7095e253238ac581089e15fa000c5d700011c1e2908760836302640d8446991aa2f6a231c8fb119623d426284ff0b090e56462842911dd06c608481ac82e7204c084878c800300043ef817303620e5443c839108c61a9c43c852910fa2734440870711061adc29d8b710b0221cc2568b0488c721d443786af136e1a2c34b8699110614a429883c510fa11ac429870708c61e1c4408581095a1994335831713b2192a1cac00108d21a5444186990d2e1f7c1c881b110f221b443a886f0a6a14a4298887d0ec217ec440839510720c6c1f445fb86520fa2234c00110f21f7c1c881b10a621484357886d10ea21bc3d2861108832f545fb41b1800205cc0d886ab0fbe21e42208839076a1be431187a710ee11a44408b1b10a60e4443a886f0f4a14a4290853110fa1b843b087070e1e220c5b582350b36168434784df082a2fe42fd86e48df3185437c470790ee1e9c2318b2c8df3162449144698c3e0c7c3358529095a21f42c0853b08c6290444144638a760f142ac8add10a5110643c846910f20f9443b87a7161e214c2318881058a06441db873f0e821d2c22046f5811206b2220c8770f4e1f7c43c887510de14a4290853110fa1b845c2888314821ad429d863f16e216042bf8873095a142403084e3084e1102231c46308d314d43ff4463858a06441db873f0e86185c298887510de1e94290846b0be62dfc10a858916322e2c11b84d90dba0d8c34941b18d5600040d8888110da0ec41d988790a5221f435680010fbe21e41c887ff107221b443a886f0f4a148429884630ec20e544418b6b174a214c5a28a410d6a2ea407d81010dc90e5638880010ffe21b43ef839110f221bc3d28173072a214c234824106da03e437a821516ed1bd61b18bf50bf705dc570446990ee1e9c5b48b7f035a0db43128a730c9e0b6c16a84c50cfa24d448a4463800221e441c817308c6220c5c5840d10e62dc4233c53b1481118e3ef839510a62e2c206887316e20e6e29d855915b90e5643b87a7172621dc3d383d5172d07b6120836c8363000443683b110720ecc3ff86170d56000443c886d065219ac256866710ea21bc0b985310a52148443e85810b0a14ec0d8873b0eca1adc43e87df0722220c2ac850908622d1425c41b190ee17cc31a88830aba155c5678ac6832b0fe41a3898a800305cc00081950fd61fa43f187ed0f261a6c0d88b9f0fea14d435785210a622c6c3ee838706be118c3b0871107320dd407581b702e906c63f683ab075a1f6c3eb81b103da1fd210bc40d135d07b63f58793161e1f741af838706ea1fa43f1869b0a52148429887f1170a1fdc35b85fb16821a4c05084cf02561544383877e8363185c34d87eb0f260eac3ed8b0f0fba0e1c29889e706be0eb43f487e316d614a429087f106ea07b43b087110e620aac1cf8baf036107b63f58793161e1f741af839503da02f41958667131618d43fb41ed8fd21e4437b81ed0e1e136c0738216872b0d7c5d78b41024e17f43fb87ef0cca156457c41ed8fd21e443f18b270de506c60758174832b1fb43f083a90d3614c429086af0c220e345a587e90fc61d84398819500061dd41f58365055606c41cd41958fd21f8c1c68b4b0f22252c19383e88007119c1f5400182e6000400181ed0329076e39487810c8d06563e088cf11d62c6c430835f03b603e41ca869b0d5a0e640b88195034e20320edc39508d223ac3e088cf07222c6c430835f07ca2334452869b0d5a122c23186f503b61d7428a83988deb279c4b988cd114a1efc37a894b0a4a2cf2234c39115ce11a229cc52f101911a61ca839111d61f044678b1b10c20d7c4b989e708d1135e1a483f888d3233445287bf0d5a122c28f894b08c71a6c2fc8396872b0e4447587c1119e1a6c35783ab075a2c6c423880d10c20d7c4b98a1306ea0dcc4ec8119049e094c1ca80f9035a02244c588ed0e6e1adc35a846308d10e561f288cd0f82233c45287bf07221a6c1ca8463178a2cf405e898b11da1adc35a84698a1e1544323875f0ef5118e23484630a721dcc3b884d70df2085a1cac69b0a3e2b9c2968395129507b630b81ec8deb0d7c46688a5177a055a2ffc05b1766055a1cac6e30dee135c387821782ea17fa0f6c8cf0f820e4434d86af0756211c5878861075a203432e88cd114a1efc5b581ed01f206b40d380830112023c04a82170be60e541af88cd0f82233c45287bf13160dd4476814b17ad0e561af851f0a5a2cdc5df42178f82233c44e8bd102fa28420f6cb6b119e1f0434d86af0756211c5878861075a20341f288cd114a1efc0f68217179a23b44c580ad068e24ca10bc39116d60d7c2348463163208dc37a837483db1a6c46688a50f7e147c2968bc9178e2f2c476400380020e4444783a9169a2f545a5869b00061aba052c11102121e5a001c7bf119a029c397848b0752229434d86110c46252c2888515114e2e52000c17300020e5430b800281430d9c04dc4d30d25) (ReplayFast.packedGroup 6 0x14a44328205022e08ac11a836d106e0434084875f00020ad44558aaf12d5045e63e88691206321408b8853040a21ac34a8c7d10d206b44e683ab106e02246484117840a31f44348903190a0db4435885d0f42215c08b87dd040a21ac34a8c7d0f46217c0d681a718e600cc0c187af048208941ae896b0d6a022c3188c88822f1a5430b8391180614c429081a70b422c645b586b502e2105426c84df0ec218f42ff86e51296045c0774c8590d61a5430b819110ba1e8442b80f9021a04243af8c850fba0854298852114fa2c642ff87610d6a1b945c78b3f1705324e15782e099071a0c247867c98fb31f41028c8298fb31f426b86c9190532463d1885f035a069c1b68095011e071c16a824105be02ec3d7830b030232263048b0298fb1e8c42f8c8918fa21aa644cc8919061b242338928991f0af41d14c8d8baa322e2068c0499131e8c42f8c8912d6214a644c85f0f4631f44358837190f0eac4bd4c85872204343ee4c8390ca3206294886098ff081436483f898fb1b146268c7503e2270263dc08f05d531e60f2805b02a931de053878698eb0fe41a9898a85670acc1734085810a06b2532c04907f20bf406c8a6498e7041c0ff8a48825b1bdc382812c98b3314c114830307bd1c4e38981ea949726ac4ec4a29847a292a2ecc5d91451307e12b806113b20de44e7828d06c208dc193831514392c8e1268b228c9b0ae4312864d0c112e560c1851a94f301c40b24669808a19a2200c40114f12a8e07d8aa28c5f013402785b68c57129c25585b686bb18ac239862e86af0d5c056835c96b30ff45ac4b7d865a2e5254fcbab153d19a63348b7c88830e2c22047318cd21cc2140c385050129e63468a7893db0e144f64b6189462d8255fc385157d2fe62f28bf8977f01045df4be387fa31625c7c4a3171d2b5e24e8ad6972f12845cb491f808a247a595c4011655047e021811e950b12845424ae989422ba23a4c3fd0e912f7646e8bdc96b70e345ad4be190122f8a4b2cc4b12c9251e008894697ab189c5f04b6787162f52570c38b16cd2a8e1b18ae093fb0d0c55145c38b8627f24b1cc1f12c51bee02386fa97eb178c5fa4b63821a2d8a566c84515992b1e43b8ac68b5f01342d7483f809e20fa217c04f085d10b6027842c98e306b40d3808f02fe1e12632c8e3001a3192637c505129931b61138278977f016c02a8bbe98d70c0c1f04afb8b0e170c57d4c6985720e8a633c3450cfd31964718017002a1e12631c5870b86166a15fc3bb0746089415f4c61869a0712551c2451545111e27e844709ed256e2f3895a8627186c189866698bf2c9c531442b809e10aa4a3c013128d19be13685b70cde0a6262ec13d09f9316e0bf81aa98b3102c208891a98af150c4c7868909d131562108aef8b862bba629c1cb06f931460e784fc989f182c33e4c4d87f20f1c5ef4c4b809601341be4c49875a2002623c34300d2091415049c3938613b2622c26d06f9310e30f89b6828703d40a14c418c72185c2df8666928710a44e2894309e530fe2c3869512961b8c308863f0c021c8c2d68c3d8436097261dc6450d6930e634a8af6986f08fc1238784986b0ec44bd4c3388b630c6249841c985f22441918848985b223c19188468e731ce43b04c2b8c2e309a614cb330de5309e2c385bf0b35309625584a90d81308e301865a9843161c2df85a8983f11b425284a7005e115a60ec0770541071603a82a0828707140a14c1b8b6a111c2dd4c1980ae055a60bc27306f9305603e816c982705a4015816c8b5f16bc216402f805e1072608c29901b20a72562c80b1589303e34a89cc981b0c0c18382289817129c25484fc9813012c27e4c07802a005c203878f0ab213f4279850102812a763128a9c85030a041bb42218d2e0882602c4e10d1a1662601c68f0b3530061138296908716244214bff869a298a3a4c6d30e92105a5fec13502d92fee0b781c102d52fe6136829f02de05ac0e0833c97ef0bcc17885a897bf08045ef4bf58c9a27125f7c34f05312f9e32685b497c30d144f447a78f4e173c4404bdf83e202ea3d3c7a70bae20723d3c7a710da0ec441c8345076220e412183b30ffe16f414c836d16d2099c2e0887e8f4f2f7c2de85c10bae21fc40e834f10ee1e9c5f38be110fa2fbc264898b110621644e2887a97df0d3c3418bef10f12f9e318865111062f9634a86b497c31b24262868297bf1754439475794ea2f343ab4bdb81860316062866a97af07f41fc47758eea1aba5e8c5590d861b025e6c651039e1b025e4c17d0a352f1e4ec82570d1e16a25e2c3450cf9185634b86150d5d287e196861d143d2f0e3bb8552923f094c127891e85030a040a94b2b870a2caa5dfc7c10de52ef634884ec97731844117891a976f185c2cc4bb381f6040436b4baf8a42252a5d4c7c106ed2e9e2878758974b0c9c0f483f0972f151429e894a97270804531460f8c1e2e4a5cac319143e252c5c9c6970d5d2e3e31e8635129504a60738128955716fc5554b8588b210242cc4b7f87620fa20e6c4f909e60734078814096ef1a745bb4b1f899e13a2306c60d163d2dde34f894a96a70144186829695af12dc56b4b378242284c34884ea965b0a140ab4b2b8d222afa594c61b0ccd2c9e1008b0f869a0fe2582c24708f52b7634d8852959f07641f54ac986460fb253cc4cf09a6)) (q (ReplayFast.packedGroup 6 0x20a42f284ab094a1a0c65788e30c56093465a4cc1911a32fe3648cb9994e235a65ac9b708ea11dc2368ca711ae1b2444683b3158a32dc2bc8cb506f132de0d481ad02fe04443b64cb5822a129c25284a90afa13d40ff88d302421faa657c4a71459329e29488ce994711dc236862d11be0b0415a885f11b6182c05c827f04ee18ac3398ca3194b30944714ca391b6237c31585e3117e175c44f86950d6a290428788cf081a14c45c585990eb2327617c890c962711d423b84a5095211b42c083a111ae06a45894c9588ea11dc236820b03fa235c589c52f15890b0605c847705860b04009800b044a0b4c5898c95111932661af8372992b0db4467852911ae1b241fc82050416044a620cbef06da255c2f486731456135a589c87707521a6c576c60b0d5d2ade25384ab0b752936593896a931b314c1e580ba9117004405d870782f6069a17dc5691956329451482fb0e0e217640f87378706206a383c2fb0ad232ac6528ab719320ad439b824106da0ba408686270fea21743f042fb8ad232ac6528a2900220ad464c8ab705f60e8c4cb83d3131a2bb4589870710d2225c12082e104520c344b3824d195e2932383c61700220ad464c8ab70ad228a46528cab05f60e8c4cb83d315da2c4c05e8171042a090442e82e10452223c445888510aa0c344b3824d035a0a1c08682370fc21c1c49b8a1d06f12c4e008898d017a207c40d8833114609041708229061a259c12681ad121a32fc2cd4aed80220ad464c8ab707a626342b48a290b9e2b7217dc569195632945148ab7056a326412082e105d208a431382fb16260f8256ec5d71065293664a87f48ad3004415a8c99156e29341e68569131b2a5431382e68ad3326415a8a4d079a26341e78ab700222b74652824105c20ba41868c9d0c16123c3668aed18820e34475852911f215a40e883ee98833104476838d07de07442b4892e98831a5457b88e9071a0fbc29481d10ad223da576c895113230e444b4a4d956e004464c8c41149a259c576898d02f606a2526c2b5149a0b9c3138cb8993b2a5464e4c95821a06b2620c27f15db0ad464c824105c208a417d827a956f0ad464c8ca719320ad41d1817b131a2adc5768ca5103d2bb664c82b50022090417088ab056a2b7400b82410452093464c82e1061a0e8c0bd898d0c4a2adc57685d302e217cc10a888f196a02f46208855192a08dc383c88511161ea41b680f9021a1f845518b2b0dca2d5c3834c41879e09cc44c8c41112932561c3828695db2adc0088add002e189464c82b51946225a55bcadd002e189464c82b5074605ec4c68ab710662bb41c685d704820b84114830d049a0a1a576cadd002e189464c82b5074605ec4c68ab710660e340088add056a326411582e112ce005c1d1817b131a0f943128cb501c22adc4758aed079e240436686950a5223e454b858095db0ad464c8add002e0e8c0bd898d0c4a08ac114824d05c20c3455b883310d20db408687f50bae32ba55bc3e500222b7400b86250c16326415a83a302f626342f98cb7197232ac40d824105c232d464a830d01c2259c05e8ab715da0db465fc82b0f3220840b8821501f204343ec85cf07de07545518c050a621484333802716c12ade55b8cbd821a0db2576c82b197a14a40d6882f01f2043445d87d915da284c4164aed89fe20942e88aec997b20ac3cc8821104e085434783630b3e14c420a8cbb8a42246a65cc241056a08a4606827b079e327265bc85d15ba005c64c82b5074605ec4c68625192e0f9430582b5074605ec56e824105c208a465a8c0d01ba038405e827b079e1b34194838d07de19ac33385690be632cc34a86b70c7a2cfc242856f0a1e11a2659c8ed125f14a447d45698b02161429d8569148213fc47688ff0b86232a42ec65d194a28a415a8c9904820ba465a8cb3125e2172657c3ef195b0de40a7828c932b174c11b8415192124be1bf80bd0c2e0ca42e9821507de0744497866b0cce0b741148995049a08dc656890d06f20a341b18599008606cc1fe8483087232bc3a4485d80220ad44cb80bd0c2e174c6558861048208a4126836d10ae1e8442e810d0fba14c41c5832916b6079c0ea828d0a4219ac03084b90eca1d8c39d89370de132ce6528a2919320ad46598241196b0b8411482fb06b532ce6558ca5015a02ac1f04cb180c20a32657c52116c132b61bf837299570ad41398241045132a62eb882a9217133c4854ca784820ba24cac995050d24be17382e10c1608ac335828f095a24ba652c011056a3264651c8ab04820b82514c267145126360088a4d06862632650c2e705c2182c64fc22b0b3532764198835187220c264dc82f065223e264cc2b500222b7404a8089002e25ac4cb83a3038e268c1f08c0d06160b7c3044c97992e17142e988fc992f20cc2df8830992b0ad40088c0d05c222ac1f04c918c2e1682644c11f02a12b760c189909207040453e411790c231f443481911206185c6448add10d6045c40d85310a4232441b680f902121d7c602840d10b60cec57b88668677099c2f38229053216d419d86070cb1324642e87a110ae08ac11f82470b362c642d087af0b161d8420a80e50dc92b762948add10c9322629488650d2a2b744354c8581f228ba56ecc7d10d2185c3d1885f040a1b1c0ca83bf106e214c56e83ab0d5d045e0c887a310be) (ReplayFast.packedGroup 6 0x414009800904fe129c05c80af09560e341c3888d10be07f41be816502d209e403e84550b65040e08188e308ee1dfc05c80b708ea063c00982c310ee1a6c0c6808104fe1974253846d0956273431483a9075622344228c95045630ac46d85bb078a09da081c4770efe02e405b8475031e004c16180e5031a064443b869b010217743f5839102e2197444f87b908da22dc1d588450c52185c5b58c9504562c646488489020617fc36f86dd1206233a36fc0811662227c3dc849b0eb61b8c2878b41167e06f2081c89f0f72009426f86df0dfa040a64ac2e9033a000245bc9cd01011ef6040865d0f7a02dc057847708da208c04788b68eff1fac040827f0cba02e405783a10efe22341ad808106520e4432e847508ee11b43148b5b03ba2b145bf817f18f7211465182e28eff1fac1c88081094e12ac1dc83bf10be2514471869515ee236c60585bb11a609343bf4ab784ae2aaa014c1a3005201f246fc54313610b5e1138276810312ac252808111be0b5c33d8cb90d921b0c44688e3156e12ac252808111be19ec364888d10520e34057867f01720d5418683e908ea11dc23683a9076631ea55bc4ab094a020446f8ab70cfd3006098837c888316cc46d42d785ae329c46b844110be0e0c64a83b1108a329c46b847708ea11b416b844110be0e0c64a83a9158e33346004cc3894e12a4255850109ea04541bc824d04ae2c3264ac89f0f72126c66188e30d2a0fa435b86b5136e0fac2fa82f30916143c64a4ccd913e1ee424d83b30a4a330c471869507d21ad44db83eb0bea0bcc2458c95967e031c4a54441994e0b5c23a847708da11041d883a90766211463dcac718032b14040871506da09241208c7b0ed91c563de80b7015e042408888230eda090464a82e88883237c46b808108ea11dc2368441105217a438a88e3156e30d4422824306da332c12180af021a0424088807b0eda30041714ccb958a310629a88ce8e2b310446f444192da11d423b846d0d5e233c29a8521158a1c5446f88d7091609fc44f87b9093602bc254861108821fac0ff810d152606b41b68033048201f4534876c999317d45424cc583a21602661c08111be129425586c30d0232fe18683e8996b07a43734c7b82fe316c16ac2d50745309607c836c95ff095c1bc4ab7868a30d442242d78102237c25284ab111a0b5c414834f197e1a02554c24518f52956122803105d5258e121836c85af223404088df094a12ac16b88d70d921a041a48845184a258a16bcab711be223416b8a5510be11dc23a846d15522b1c57f88d3181604541bc4aff910e223255bca5510be093412b8ab711b52aa642f8aa911c61b146124aa9894e12a45568aff022a2aa252ac88d14aa32e2651c24104921db252ac8df094a020425586c90d021b241a48845078a258e471862314a90b5e46f8cbf05ad1c56311884485af0e1c42f808111be12942558681078a0d24471884512f611d423b846d07560ee4563408181020b5c446838d11be258c339827f0c1632d411782371986236c651871511c5330e2de889f0f72126c23a8477094a12a423685e3117e309447189b707662b144678ca7081a14c429088d7171630143ad85810dba07fc07d87ea99830dec2dd4cb7881a168265ac5bd137a236c2f185a1117e103446742d792c6237c33988cf08ea11dc25284a908da14a429a82d711ad258e46f8963197e11dc252846d09561a0c1a4862c92c7237c4b188e31947329c46b8c418d8630924b1c081111a0e342eb860b113e129c24d84a50d2a2dac6208587137a30ec2cc82370812329c46b88cf0b86137c45f896309fe116c28288d300a21fac0a98ae1023d310665188da92db11d423b846d0d361a5456383cf11c5020646f8c411052182c04083450956129434185e9117e179466188da810320a446f8c4101020d14305896d10ee1a6c35783a9198125b61218475016e02bc1708cb512da00240c583a2996b090c1d18ca5833e0db264ac19f07453226190894a988311dc236862c96270e3c1f4408188ee11b4040862c94ab11d423b84a5095211b44db83b505af2b14160c2050b01020604088df05ae0b4c52a82d905820ad4467860b0b8622fc4b188cf08ea11dc2368cb90af232dc29a8ac48e9314a446b42d791be0b0404085a30c1619cc65a82d7111a1d2438a8ca48e93331446f42d78c160b5c33985a3196a322442f87b305b231044148257077e238c2de85870b4617bc21885a9137a16645b5823704ae1ee432284891626074464a87eb195e1d24663c36302320dda657c89f0936137c5724c89879e238c6578cc50e2b20a434a85bd0b0e168c44f849b08ea11dc25284a908da17bc35783b3158a233c61d89bd0b322dac653823709be235c38a857b09fe07440ff88d30fd62b846444cc58bd222fc661c5c3119d32d616b82b5196a330c1dc888d071e1fac1b68107021e1db2661c2d710be1ecc1c18c411119020646f82c111b6020465185e5196b20a4315c387071a32bc42f408188ee11b446f88db0c5a0b043158ca30b7a178c33985e5010232be1dc888c810312a41e788e30c1626dc45f82d9056a129c23a80af08ee129423683b3194e2b1446b88cf083232dc2bd840d03fe1424602808118ba03e4459876c994712ac25385b28c57217c46d88df0582182c23b846d0c5a0ad416982d91946)))) (q (q (q (ReplayFast.packedGroup 6 0x10c02384ee8253127c1ff84cf0a8626fc4c786b90d3a1a7c3228129093e0fbc0c684bb062a10843ac412983b207a45bb86f716ae1c1409444bb87de06342b88327097529760248a5c960b003c0bf8a7b017525fe04580168053312c014826d06fa314c09c813102c229dc51f830b0cb225fc11f8b0492ff09b41be8161027225fa66bc52f100100a60148cd7199d3366297881699af00a466ac5290a71330e1d98cc299a70784668c3b307d5333e4088ccd8a6a239a664c52f0ff1330e1f581e11465328e294882a946714a440640299466328c1398cc311f622b43e3882f00520e3434a88ef11ce301c43e83a916960fa44db8a410d6a14c41938cc8980f04341b68c07100a0924665cc351095330e65780291971330608a89b099732164653c52911c900a60af810d0272140c014815f021a0594625849b019e06b2651c37d0272329c65188fa994f329c657c52911d9329e1be81391947141c5f28631183532562a18b1e95eb127c57a4c7b87fe315c4544c758086011c52987c298bf08bc36e4c5d811e1e5a014c37d02ca09d40144c4d8e320fba014c3df0156071c014497f92fe179c2834c418156070c0b2802d805a01f2615c26d0bca16e2605cc4b0935057e0af8bfe980f04c45ec4bff83f618aa5fcc13d01ee159c62e4bc184560a3c18d8851048209243c2477197821dc25efc26d047e31625ecc17f01ed2f1604581ac95b3003400b8ad89727132453a4b65840e07d405d44f18d8213c42d94b1b8bca2f12586c55f0d812b6600a87e4952b07ec05d48ab801a22aa53bc33d121d1b6e1a581fb0db529c633d80e10cf9299613985b894c7312c3bf4a5b80e6296a52ec0730175296e0fd816e949b17d438c45558aaa319251fc5bb107e16d2508c5e50ca216da4f1c6570b75271e2e785d5119107060d381ab0382034410949c189fe160a4d4c00d002a005c3c749a3863e24024cbc015001a005c402498d8bc616ca4c5c65117a1260e27f8a7092db19442f1867a92d7178c51649678bc6271a4b2c5e10bba232227cc04b009e13e24b0c42d09e524f62e188f6922719442da408181022932471c0811319222e040888a85f7020417d4569810215a246dc08114c9235e0408a5c91a7020462648cf810231d245fc08115b122de0408bfe91570204603489f8102317a446c08117251d5e0408756910f02045fc487781022f7a0cac08103290cf6040833c90bf02045b2484581022f62414c08116350036040800c802b020400a480b810228423f5c0811155005e04080168f7b020453147b98102259a3bfc08114b51db604089968e9302044c5471f8102258238ac08114ed1b7e0408a948c5702044b245ff810228fa255c081138112a604089a8894f020449e44a58102260a24dc08113451216040896a8177020405d44778102244a236c09505c200dc0d6433b861a0a82160c0db01c20a7a0d8c28302a90636242857082070e0c1f440b78712284a057c6e50ea90206467853510160204471818d111a1294254852911ae1b1c1604081831a223405b80810b9e185c32e86b102061b2c34a88cf0a6a202c10280af06da03e40848111180a1db420688bf06762bdc46d40af816e02bc236823f0486091c0d8876c8207233c3a4818d111a040c25284a9058111d6002871f0475063623a80810c2e1abc34586970d32063223ac0810cba11dc2368629016e0ea41d883b310ee211440582430e2a0db205bc0b7105111061cc83e9000614545be418d8102185c0c6885f113e1ee424d83830b9e0dd41f483eb0eea06cc19683190912252a1adc07b052d06364b688b68173108427440b789562114057827f0102197405c84a706b622340c680b708ea11dc2368ca308820ecc1d48ac5158e1ef41d144418102129c446832908820fa2255c081094e2234194844116fd129e05c827f0c561b7c16b85ff077e238c040885f094e12ac55b8b0c8dbf17fc05b83a28bff02dc23a847708da21dc36f83ad158a233c29485ff11ad1bf6088808f03551b7e43b869b116d18ae4b6808104fe197405c80af0c5622341ad89cd031a02dc23a847708da0ecc1d483b1158a2b1c42283a319461ef2315c0810c2e233c1e288e3136e14a446b80b708ea11dc23683b910ee0eb456285ff840a000408681a6888311d423b846d07221fac220810d199511061c3885f12da0e34446818d01020db46518845077221dc1b4c3ab1399063605b818d07220e1c3f5885f020e04c407b418d831a020407280b70bba227c3dc849b08ea11dc23686ab0d5a11046208ac5034e07445b588cf0a521484298899511ae001436e820503fe1d6c44687eb126e2e2c2c483a9195e13641b48692888311d423b846d0212332a0c6c0810c2e020423a847708da1abc4db869b11c62b1c1df85fb111902de05b810388ea11b423b8cca816f11dc23a846d016e2b1c3158103021a020425384ab031a11041b6822b1856330446d4441831a217c5588103198632e20c6c47708ea11b405b8ac707420204081810d02fe09fc32e80af181618a4469818d03fa221c1b6816502d2235c016850500f90636040827f0cba02e4057888d06b60ca45bf8c7a816f040c0408475016e0e4c0c6818f13c617fc220888d06520ea41f4444183fa0414004827f0102129c05784ab06da05940b4822b00fa115461584408bff) (ReplayFast.packedGroup 6 0x110c2e484269a23100c1fe859e9a1f08fc12387e48ed71bbc3b54c898c2a3222234c48b0bea14842344d0d89360d2c49c4d0b80aa055a399c7330661342631f825e96a7055c5a983ee99672c140d6808f0fc91a7e34f853f0d6d24be244892e98d70e0c567861519120fa2014c02919651aa65b5858b0d521a4a56bc107021e1e12094c12914a515b602f891e82531d4421240298ada224c01488650252239c1c186950f8e23540a4853510221ad40868ad707d20fac06382f3167e1c4a56bc96313352ae61c183ea8adb04a4014852910c2223c297880d0ada293e1d88a338d4a211a2b6c3830ad91ae60868a5b17f602ea352c243197916ce2e8861b09662ae22a1c4a309421ae2094ca3311ce224c417802910ca0dfc3e388ad11aa04a40a4812b0d2a2acc52086b50d4a23bc2a4854f0a6a20442a1810d112620bc432837f0e06212c55988e7115a0bec2d98a4f100a05fc07b83a3039631aa527c10d0492023c036803d17e210240e889b316b60fbc29887188b6718c455988f7115a2314215840d0b6616ec4d985f104ee14c432e82ed0eb11a961bf8a410a76052446a88ad0f8e04ac47b8ac3118a103468484f309ee1a3c20f81150b3a1a9421f412b86fe172c273812a8317062c1d14a4b9496293c57f44b195ae191c3ac878909621b9a684c375149e2902683c3a9107115b634a856d0d6d2dde5c78b770d69062e0e3818a9a0b043c5904d0182fe31a400a4a33946628c266bc257135928ce5198ca299730bc41798c8192660dca4c3c241130d28ce51980290a4e334a519ca33197232046514cc992be00ec22e4c57846e315a640c0290a4e138c0868c810252052429487bf119a335c6548a410a762b0c4608a2f0a7e14ec6808cc906e93406345868f06c20d8c60186b50b3a17d45f14cd79a0223a2664c11509ed2b0e21484fb022a2b0a661c1d1064e0fba561c37906ea09343458ac2990300a4640485d84ae3152094c85d0252333a65ac32703be0fba42ec12919ae04a442e8cc890c7076465a485d825200a42938cc314651c16021804506f1150e43e83a913ce26fa094c129112600a4432882f06fe239c3e388ad0d2a1ad4318810d06da08ac2a18ab30a0623bc273870511ee093460d454391ce1a5435a87c711aa141c46284e30bc232dc04f86ad137104a6014812910ba149e1c6838710a904a66518a3100523414281812910b22392094cd050a0610c408681490252218c2a1836c825304a42934d05821a141c29488610d2a1c0c423836d049209043cb813317b203dc43c817106be0ea41cc4d03815e109264ac531171d31ee209892f89161682382c37313560dcc48682870d16300c2ce8327062a1ad42fa841315090c262dc85b304460c22273c2570b96292c57f890d09cd1c06115859c8257095c4ec8a4b15fe2f1c1b083630376191409587010e0a24bc36b4569818e15a24c7c631049a16da293c4e318f632544c7849f084a1a7434f87510a4e1cea381c31b16fd150e2eb88a90f8623441158543064e0c5418d88491482092412085470f1e1b8c37980e50e0604ac1ba868f0f82315e20a859c8a87175c1f78287051e07640f482530dc61bb4031801b14f9063620688408253150c0c6898f18ae26ac34489d909d604a44304d018b96095c4ec8aff178e24342d583631356010c251864507fe151c09587010e0a1f04497c6f7064e0072014c02911da00a44974cff8a56201a67ec107026205aa277c9b109dd31462108c5089df13bc21088c097ff17a45ff4cfb8842315a66ac5870ee52ffe264845e805300a466a889311ce2ffc67cc53510212ffe0868c3510960db41248241100a04c45ff816899ef041c087840699e70a8c1144cd599e6043466a4cf58a5223a2679c02919da32e2678c10d199d33be2c385c50ee533b609c88df82d605a406b862a8ad3032c2b84567885a27ea014c8df11f623b4014810d17f100a62b388df005204c461b836c8053159c46f80290ad2141c03b816511be23ec476815f17f1337e3c08648999708f414b8335068602ea2b4c8fb0a0623b4216856917f314ac40b48df8ace237c5fc813102ba33ac1b64bf991be159c5fc8107021e25dc4024bf991be00a42b3889317f201dc0b28cdf10220ecc6768243199533b63e487b90d2a273415085e911f133ae11f82471009337e03b8cde97f310b4283897717f2041c087880497f32fe44028ce9848e0db2672c3eb07d2031c188871298db161c5fb41058216041440248df8ace31b408a81390262057467288df06da339e11f82470f2d33961b68ce1847e091c3c74c6d98da33842b34ce3820e043c3c74ce180ee33540868cdf97fe0592636cc6d0a0d33761268c5498db00a450bc503085a285c5204569821a15a2628c4e90d121ada603c07103f6059254ac1ef152915a609c8c4b06fa057c183816500e2314405d45678ace23b449785678ace223c2b385291125159e636882f0052159c47388f70b96133c2b485351022043429885210d2a1f243e388d506da08ac61a82210b0e167420a884b0bfe21f40508b588ad3266c1d483b310fa20442b48c068acf31b4014856711dd31b642c852911ca00a42b3456d8ada0faa2b3c1390a060df4216830718da13f42b381cf07460f7a66dc6df05d52c06580837c937f0fa41f583270e2512ee2108806831b)) (q (ReplayFast.packedGroup 6 0x1d64323854d18ed2cb629885210e3216245c5859b09be2cb25f9c2fb1abd2ebe2988221169614843ac46ef8dde20ca525cd510d6d1bbe3fa88dd0f9e1a546a480dd0ad614d461a8815109e1adc6a883a911020bec08681ff18e635740d64065975e292c34a8d490a62209c4108799114614846b986b50d6e18d431e87610e761bbc0e083ef065a1b9c5a181bb020201940aa4baf81ba292c3ec869511461abc1d883a907662be640c881d0ff231cc68a81ff05f606b4047878294971a546a483290bae1ac41f286cd01ba1adc1f7853b03a2185c57c866a8e032d9c5d745ff8b46352406e8c970bfe1c0461c883311ba22d44348c1f09ce232447984ff14951c062d18d490d2a30e441987cf11ba22d466a884f0a6a205461d87010752220417d8d17079609e42988bf306da280c6b64bf3987622d43e7883311e61ad435b863f168a2a12380c6950d5e2d9c11086210a422fca2ffc5ff187220cc3e788dd116a04ac43445ff81ba17fc1d9870118721fd440a8501027207fc08681688e030ecc1d480dd187223cc3fa8881102a133c086870118960f2c25388c88bff03742ff8c0f0fea1404676810d146f14d440a45ff8d2a168c06e8a37099e303c4198cd50fea14d4427881518961c0465e81ff021a23241248241034e17fc2828019151b06045464a37939a23ca380c421146e1c026b9c40d0ba230142cc80fb0202210a502c4cf02420de450284ec9ae316645c5858b121a1cec390825e9adf18d45c7873b023a35a63908d6906e907060ea81c09adb092400c476b80c61dac25c4d6b80ce038a6b4c37906c2097a6b3c203094935961d081a29ac706d43894d6183661c4a6afc1a7035a05fc6aec08f0031356e33083e89ab3086c12f4d5787fa100c2cc4d5588ee06a2505c05b00c2282a6a9c089094935465a583eb036a26fa66acc9719a9353e0e380f69a9b17a419e81c504d20a6209dc13b02f203da0e2c5e9067a071405d4d4b84ca0a626a4c38f00dd351e08a841f14a535162e88cf69a8314042158c2a9a7b141403b895302d604e42174d3783fe04340b74c0b8ab634f2037c06f1816350469b4d438706219a6a0c3831a7f30d469ec837048632f429a87fc9a770e0c42d4d3780de34be1c187dc981701bc39bc3e50a4e1cda577c07102dd2bb61918b28943309b451f470194322bba0f5ca3d1815027604e81ea80df01bc06e87011a5e2bb44c28d3704da28fc69cc63117c934de06e898504fe231c217850500ee33f44a988fd0a6a156c4098469197934d62dd841f09d92bb603787011a5e037434a838d104a20c46258d35094e0f2c17e830b103a0ea44e68833098a178c576867e9a6b043429a87f8894f1414253816902de04d452e4d2f9a5e34ce06e89850d2a34c41368a67147d34c629a8813186a1a944264d2f871a10c406e8535186a1fe440c81ff021a32f42348249026228f403e81649a4b09d41ef4cf7881a3242613c22b08d2309c68f4c438c1626f24c2c501027233b44c2897719ed261628089fa8e0301bc61c87011886168c06e85351a1a141403b8cfd1a4a254c217813919da25dc4c28d2d821e1e2a692c8151a3e32f2686c807186a1a9442049538bd2254a621c5a3086210b4380827f0d2a01bc1b780dd0b92150c5208c3b0a6a14ec6218c75187e319e206897518a308ac65e4c3f9006203c20685c3084215242a78621135e30fa380c06f0b8203743808535186a0e3441287f90a0a07fc0868cbd02d204c423449eb82722a3c1be841f13d51c062c38535081a0e343fc87011979310e2808a8e8ab70ec4621438b8a621cea05cc4cf017101be1c687d900de1fcc1368c4b18a60e2c3fa85e5067a0a64121855a871709b41be8115042e1f9c2f38941083e10a452987ee842f176c30b840d0b423214602406f871a1f6406e8c390fea312c10b838b0fce17a4633826504d201bc4c0855b986a1f6a037c4ff00de01d42ad87e487171ac41f2840d0b8625d461a860b04561f6c1c58c4b1a1a0db46928b62842f03744a38c350fb6090c10b87e70bd213144c08c5100de0ecc3f2836d02121f5a687c6ad0b85319e6298a03067a343c14c455b8176156c6934c518d2a1ad43578c350c62182c63387da842f1fbc34a87e30f2231442e484210d6a30ec31f8531042e2a12695c235184f186c6134d298ff2091c3c549978b86201a4a6c02b00722532234c469048608fc123877c88d3206412482410f050e2e29a87d681bb30d429486b107ca037401487f1071e22b43e388d50d2a1ad41c5887d07522d3435783e907d6148450f80c705e61cca1c5c52901ba20bc42582430a6a33e417d8213976a0db20e0c1e30de503761f286b1005214a43f8838b0e0614a442583e50d6200a429487f107161a5467c85350d6a037443e83a9169a2d2c5b384690d5d037631886b107ca1b3c3f8838b04fe0bec5da82fb07ca07044028249011e1bf40d6817b0306074410983ef01ba326c17584c30c4a265a591cc9916461ad20e0c17f038203da5ecc11517b104b60d883788087010c0964d0b8202342a693c13d09ed34961328c589a470db417d8b629a4301842f0828e860b0c144964d1f848e08fc00c4d1d98a60cf414b4d178212345a68dc803021204441fd4d1985460e7a68bc111003134563fc881905f6042408887829a271f0455f443d887a) (ReplayFast.packedGroup 6 0xea43ef82fb16c635f41b682490fca29240bf8d66894f17a4341413b8a6a1bbc4a6813a83d70bcc691413b80ca0dbc6bc813b104e1ac41f28c3503d6129c4f58c4b110e11a40ff813106fa05a462283070a0a31041ef494d8a6a1bbc1b78d79104e0dbc09d894d00c91bbe29a87e90fc61e446bc856b0dde1f7c1d487078d2a01bc6af8a4b13711bbe29a87d71af215ac37783b10fb60bec5b183cb1afa11dc3834d7d801e001c3f246ef8a6a1a543f4879100de25ec3778a4b0fb125364a681ea9af31ac41f2802901ba1fb209dc8270275359603b898096931acc39d8b490d6d35061b9837504b6096450e4d3d8b4a0de2699c597013d1c065a58b4d0a6208843804019803209044274d3181d60542692c6050745347627e89450a3529364db848b0a1e2932665c3a907d5245e48b80ba977b04845de4c97876220da5decbbd1425319e3c5827310252e3626086271719263e0908933131e0de261fc2fb014930f61938c96982300ec202456d80b215b254cc39718aa30ec61e435d86ba1822533c48b0e2127ae1f286b1094e0db2443c7f919963114443806b17be34ca4a6c3e50d62129c6258a99199609b4443807111c5129e0868107021e1fe43c585e504da2f7c11f8c1111c507ae69888308277253429a80dd0ad635240f586950d620f9461a84a714ce30fc6338cbd048209244f58131027634941be49eb8d2a1acc3a389eb10e1319e34a86b30f2a27ac3ff4c3f8d66341c3ce8a4a94cf0434083810f0ff61e2c139824118b1129e43f83a9169635020f5c53501ba30d461f8c6703d6140467641eb986a319c625869504fe037425381eb06da21242678d1d0496305c139811514ce34d268ec36d03fe32ae01981ac894f352434a86b301ba15ac3ca836d04560f2c253880719ae1ab45254c67821a041c08787fb19561e2a61fc84d102632f417d810d03fe0924524878c929b01946af87910fd21f8c3f98c4b129a1f642f2826d18a60cf414c89b904860ec43ed494d989603746a485350fae1a543f487910ad630d43ed894d0fbe27ae1d48a4a929b0bec5b1836d04920f3424d83cb0fca080c58248279aca319c4f580dd00ca1a5429a85a3104e2614217894d0b82209c3598c3b1a1a31d461f48279abe209c3cc8821103a0ea44dc4c679aca27ac03286950a6a03742d18c3b0d662a644c2842f18ea253468685c9187f319c4078c3f01712a663fc810d03fe30d41b68a4908d1253669e85050bd2253468e49eb9af21a542e583b301ba27ac1d483b10ffe20e408681ff197a0924120822b10e22bec0988a9910e527ae61d80dd18960f2c1e686b50d6e02ec31f80bd0a76161c2988d7713d635ec086836d094e08ac57d88c311362a126bdc803150a203a4f5c50113d535e634a85351a921acc2e580dd0ad6161c5258d77808e01142d54d6580ca35943ec8d7707660ea41d886ef0fbd35de3f187e90f22357c4dc4d6581ba172c29a87d71aee0ea41d887df0fb6312c1e683cb09520bec2c386df08ee32845b18d649aef1a5429a87e90f2203742b58d4914951e2639387889aeb18842cc4d73835a023c3d744fb89fe13ea499c933142535be27f842c9adb11dc37a422384460df26b1c6170a6235ca6afc65d00c93576234836c9a5b34b41b64d5b83662cfc3458374990318f41298c809aa306e40db89ab06e935062a187cb10fe1a8469186b69a6704c43c54d2387d60fa40638d6299130c44644470785f61c1a273c38709cd347603b895e941712745054cd78baa32da510c5e7144132261d88c8898d70ec46354b778a862dda258c4a30961282e0208a0a984f09fc6134cd598963472665c5051a81210e20188429883072c62048e39896238a2efc3910bbd31c617d8c708cdf179433745c58b8a335a5ffc011199528862818a20919f1b144674af5808e2bd253cc07517fd0c061038a7885af0c0416b4cb380e20a5a331c58b081a16643318442827f012c09f80ba992f077c1f84baf8f820dd2576c63115d90cee2828bae80cb0cec45a88dd0f9e019413f8535102a26e41d883a9109e2204639c24305f6345c1b64a0f8c7e17042c385991406137c5074c1f85c627a415882b908fe11da501c5310b32148426f873b16862d224dcc6950d6a352406e856b14060fa417989b89407148429886951a92290435a83e907d6153c1798c89018e1cca2adc36114390cee0328d490ab60cec34a8af7148214c435a86350c7a2f3c3598c0b01f2280c13f85cf1a921a543598a410a621ad431a863d179e302c08080fb15ee307c382863d0c2e355c2908d6e983f215c3d086170a42137c4218598940709fc1b6824308d221343ce883d04da2a14501884898172d0c2878b9c979f078c19683ee8a9b2df45e7433b80ca1ac41f286cd067615322ffc69518161ad219dc5cf1a921a5406e85350d6a18f4520853b0a62156c57b86b304fe185c6ab85211a6617fc6b8840d1a1a141403b857f1a6e07443fd881307de090c2f3833a9817356c357454d9a921a543c887e30fd2302c3ef83a90a621532605c0650a6a156c37747078e0e32ca5d7c0771a6d1bbe3eb87db0486348a2ffcc0b0fb9153629083e907d62cfc5be40658bfe019441986ef1a9214d440a88b511ba1f3c34a85d7186a14c442786b50d6e2ebc1d4888105f6345c5f981d107de0c541938b2d0c22))) (q (q (ReplayFast.packedGroup 6 0x240c16a847f0952003c072818503121bbc36f8409081a201c262820f05ce0ae424c8ac4841f131400786df07ca1fa4046820f01760f2c1858a410ffa19fc29d85e30afa204c27f84e7101d1fa626286950f2a025c56280bd01a217cc3268813148230ec29d8d7b09fe15f223fc2d501ba001c124847f05d20bac15c86df030e2b1426087e9164112a63c58011130e071c36f42d58bae240c29887951006202406e84a90982221c16f80e505aa1bbc20484988ddf1484421859d1772166216ac1491012200c3ca84a9110e0b7c072800f01ba13041c785d7120609fc34a8531092a023403c82d501f203c452086b5027614ec31886ef1026103440385e3134219fc22d880f0dbe107c1e68bbd0ff90b5616a836c910f0374260824901260db43f4c039093112a6634849b958a290429d851a88ff0924018836c85bf26443c542d9858a019406e82fb0936182c31286270d2a0b7c16c818302f605fc006847f163a1b7c23484a905c20ac42ff882308ee03e426580e300ea32343b744a982fe0bec0c1800d08fe05ec1c7808909522c0c35b86b50a761fa216cc38f0d2a1acc17d82c51abe1bf4413874714821ad416c81a90356074407c83ef02ae2d0c17980c30e651fa623f8631080e052405d8141060e13f42dd89a90f1a2ef40908d3c85bf189c312860b05f60e3c06e8d5f0d2a148429887e9030605ec0bf800d08fe101c2eb86df0d6a18c416f888701f204ec645878d131a1dba443c2fb07f617fc0d68ca103a216242c38c4c85bf0b7c65247e9871e182c34a82fb1abe1bf441383fb0bae1ad416c81a90356074407c83ef02762cb216cc2d90745126e17d82c500ca126c3f4818302f605fc0ef84690f062f541a282e312720ae423f88228fd31a5417d82c501ba1bf452086b50a7618c441384690f061fa41a280f9034e2e5460f4827801e042462d8d5314911fa63c1834502561dbc3d0c5d50e2f1ab464547038bae2d3c08f866f8d5a2daa24dc69501ba052452086b50a7618c4381813b0cde2e5424d81090e0f316c04a8d0089371bf417d878d0c9a1c1c37e827f0e2e0e8c04482fb080e0ac424d82770b751c5e0d4820303e6208c36f82e68cdf1a5435a863105f603740c1817b02fe077c3c6864d0cde1c1e23f862f171a178c20d466f82f6077c0bf81830d2a1ad43188a410a7609fc36f866f0336067c17388230996038c33f857d08aa01fa381ca410a762e5408080fb01f20e3c34a86b50c621acc13f82fb01ba052438181ab0dfa069c04a808903a2340420e807916ba0fbc20383fb061a175c29886ef081a1dbc26284590af21a02381c2fb02f605fc0ef87470d2a05fc17d817b03be14c42eb83fb020203ec35a86b309be1bbe29089b310861d6c62f859c8cdf0bec0bf817b03be101c34a86b50c62290429d86df08de11ec2ff82e7011202ec24d8307160605042dd84fd0f1a139c4d445ff856235b441141df800e023c1248cda82771a5435a8a41187618fc1c786950d662b842988c0a81470ec4683409d80de028c415809d101a1fb4527806f014620ac04e880d0fda25ec51940a380de0e346bc87ed013a20340ff87bf119a15ac34a87031496211c1d48879021a0bec5248797049232f204ec06f0fda35e404e83b312f60ecc423813b0bfe23ac41581eb03be21844c280a283d717a46b240a391ca0ecc2ff88eb0d2a229446686af0c16188430885250ec229042a780a282770ecc34a882b114a23341c18861130a239460788eb068a290435a89b7044214942a786310c1618843b080a3025713142f4867e81471c9c35a863111ca20ac12188610f7e2334460842b025623a461d8c5501461b9c1268879017a238a095c66f1635028e61d8a9918aa0d9412e409d80de22943df88cd071a32d434a83b30d5e08841f58b4b0a4a18840e9894a80df04ac09d809d0dde35e429a806f00ca0ec41d480a30baa1fa457c83b10e2d028e03783a9076201942b58a410a761c1c05187e903d61c5e03b85e9067626043fd47078b0e343c0f58d0d0a0a17a403b895318de107c20485ab12ea0934115829c83d7209441387f880df15ac03786950e0a150c52086b503d60fa20efc5430e0a0fa41f581df03a632e4399412b827602743778d3f103502763778d7900ca14d4383806f0bae15ac3d087170ad601bc2eb87a10a861c1409587030752028c3f48505148214ec4438ac3013a209c407409d8ad601bc2eb87a10a861c1409587030752028c3f48a410a761a5435a8531099e153c04e85890c86315c34987c11526330c37948879026209e0ff8a928fd3201c439884103fe043417d8a4917e21dba051c6950d6a14c4520840d1366148405187178d5a355a051c6b51abe028c04ec54300de357c2a4854f0dc21c643ac8717013a0fba095c12b07fe2bc23d0c7050a862d2c1f58d5b137d1c1e29a806f0a8615ac3d088570ffa1c0c38381ff106e0ea4429810d05f629246b946ef9af21f74377806f0f221f8c3f485350fae1a543ec8d5f0fea15ac4dc83a90762209c52086b50fbe1f6c29d8631068a221c3f384c50bd219fc3128b9515b1221e34a85310d6a29043f487e30baa10344d988870d5a170c29080a39692028c3ac4887881a17542a486ad0b86166464e8d70904f0ec43ed824317a91bbe03787e90f2235e42b586950e0614d452587db0fae) (ReplayFast.packedGroup 6 0xf9443d886f0f4a21d4495887d07d60fa40e881d508fe22043618bd109360c2c0e3891d14a1126e2ac86c10c9e2de428d8ac6892f0c8c1f444958a420c8c298861506222f7223fc5310a422df221bc3e907c314c42908c8887b7174c11a82868717128415943558b5a16a421b842285bf25e440c42d988ee24a215dc24304250ace24f81ed963e23420eec52910c9068e1c785210c1e14c42a6894a82770cf409d419d85760af400b8477178a02ea0cdc62703bd06265f88804830f2ed40d641859a2e2fca0c0c55314a61ddc1ff838a82fb14841108531129504ae29d8aa68133205c40888151026262c407403380660e3c1f581d503a20fa406380990a86357c0a48695136e1ad4290853105e617d40008c350e660cc43d68738813300cc1c783eb03aa07740e883e9018e0c342a180dd1abe1a544db86b50a4214c430582f30bea2e745f080f901f6040426f81ad034e05ec0bf8099025630d45cd412b930e023c3c183fb0e8e175c3774099986a09fc1868733173611a401f8aa90bfe0b8a03cc8430b3900ce1d9803300f2024e1d487fe80f300cc051806501ba0ea43d380790126090c1a28099002204ac0ce81848257090c5ea8345153a005c0be812b01f2067c17582e10c160abc6458a5110e6132c09dc07501c504ae0088243035a022405d82af133d026601980a30126090c095409380f20ea401980a300ca03740a4881d01260044120800103e6067404c409380660ea43d3881d120601e434a853110de1e9435980a300ca037409d824910e2003c072818102f21b7c37784090126067423b8b8d158e189415940938066024a09dc03302570ea45b4836c80f300cc1d480a300ca037403c8011048204ac1a2836d027606840c2cc9308ed04ee051824100ca0d1435883e5029206a404483db0016099414b82990bd201ea095c2410022052440e81ed000207cc0d0809988ee1b7c6494079875200cc0518b6912c600cc1d48b69071e1a54298886f0f4e1e9435980a300ca03746af86b107ca052440e89030dfa21c400780e50dde1024206887306da08ac04c81d1040607cc03c86df14821ad41f7853b0c620b6430583db098a19fc34085e30af21164693842e81330ea440e809382920002019c09300660ec43fd4033812601940c2817f02f60e3c06e8695076200cc07c81110336083c3be84c50022026440c8469067a17a46a688370d6e1ad429d86310afa04ac61881a2813303741c783b1041e131421886950a6220f42b58ae114821ad409d853b1686143c318884d0afa2e8c27f88371092061c57a8bbc80670ec441e838f0d2a1acc0bf818301ba15ac6af803301322b3426081ad03a206243be800708ee0f2c52086b507de20dc16f8a4706aa213216fc83d05be20621aac6ad141d0b7e1b685d7045600ec24c860b05b326f4596418983a20ec40b880dd0022085423b82ed05760f2c1838837154606241d888370d2a14c441e879d0d6620642eb890315ca0b5626f86ee813300cc0d6838f0d2a00cc1d8817f1abe037441e82d50efa1ad43188a410742001c2f986b302e215ac0a481d108ee0fbc17683cb060e20dc4a28aa30132291c304884d0c16283a04cc6950d6a18c4520853b076214c441e879d1032175c1938099150a13dc42442d58be61a5429886b300220af435a86310c12182c29081ad0e7611dc3c082ed181a191c048c22b137900ce1d8817f02f6060c0b880dd033a00cc2608497011602443be888b05760bf41e583070616290433f88370a7616f4551857d0132062611f822881330ec441b86950a6220f43ce86b301ba206448186ef031a306c27f884d09ce2122019c3b1159a00cc2f9838f0d2a14c441e879d0d6603742b586b107ca1df404c82bd017a02b41f08a410d6a14ec31889290c1219cc30586ff109a161c2e08c3b150a280a0c3c6b505f2190c1bc81211691061604981851a4a18b424b81a9030e04440d5418781ba080c1d881ab02121df400884a4830b024c1d88065030a20640c3811119d1061e1d8809300ca061440c869501ba061c0d580f90212083c3be80110d6a18c409587b90351061e1d8809300ca061440c8695071e03740c380f9021206843be8011191e290435a853b0c62062426084950afa083c09585e903460cf41e68836834713fc42481a300a228ea107c7a11081068e27f845b1092107c5de41898a36005a0c3c36d08d2003c0c384a5034d061e10181a6830b03740c280070222061c6b381a2830f0444019c03306d906161d880dd030e04243be8011030a06246068d548313061c1d881090efa323c00880f915c2175c48186950d6603741f28a410d6a04ec29d8631109a30340c4808b0a362b320c4c27f013202ec1aa84c1079a19fc41b85e316560634270418784fe0db41258185844a0e8a049c06502920b6404986250c4e2b140c28189030e083c00382490dbe0b540188a9085ab18943138ac5030a05240c48b21041f1e2c08981ec830b1894313849a81270b64032820f0ff2090c1a282eb05c60ac415c82d5012612a40078185031202ec0468ac48127001c04380930176061c56242d58ff20d1412182e305720ac4175869501ba0b5416f800f0936130404680bb14de03e435a8631025619fc40385bd0e2d0b563fc8345048629541b6420f85b214c43ca88031012019406e81490bae)) (q (ReplayFast.packedGroup 6 0xdd20a0c13f0752214c1f7839b048609fc3d38875058a0f940ce8881179e0c6430b8141191a30140a88157003e047449d419d8d862f5415286c1158e195449f4141820203ec13f813f07521e9c43a886f0f4a2f3c18c8617010a02dc1b983751a8221ec126814d143a21fc4ad866310e502161b08475180501fe5a28abe80d30f3c034807f02820f441e981dd05f60644042836d049214a417d882f100a2f64582837903a206c41f7414180fe01a412182fb032202142948140829f013c27e87c482830f4c1e887c901760d0c24d8aae811719442f285b4810b14a45da407f88ca01a60428069079e04fc2bc82fb058a05241e9814100fe0db4115824908d21ebc3b483fb0bae240c5a28abf0d5a300a03fc56b032200cc07c81110ebe34542fb8d1b0e8e101c2eb8903168a344c3bb852100fe2a9c3c7855909f901fe5a1855280d30f3c09f814f010a325c23f83d108ee1db4034836d00fe092c11283a3030606b404580d5002e160436186bb06b901fe655836c80d304fc0a7814907ca1db41e983d108ee325c1b58111021201a40a0819d04520e8c126827b033e0de409083e109fa13dc27d898b0b5e16c403f835709e215dc071419d87420af40d48b9512fd02161e78085048606741b644a98ab217fa0cec2430af20bec2b5819101f2044468d875f0e8e0f441e9819d0092013414b8b53053a0c341a281d503c616f468b84378c2e083e6458c050cd614c4334841509720dcc3e08764833b0bec23c80bb033a0d0c557419d85720ac417d846f104622ac1a189f512721dbc0e28628810b0f3c09f814f07a211dc04281091491021609f814f192e11fc1e88477029210dc1078085111602ac0a0819d07c204841bc824d0452126e1d081aa833b2e542ff819d04ce08a2042c14f00d20f4423b80850ed911fe09f853b0ab22a9c1f0420f827e10dc09f8c9701f204fc0a7856b0762083c21883d107a61db423b81c5017a131c42786170b9e14c445d84ff07c20484553815106f22d0c1f38668835706ac06881a688cb04fc294899a886f09fc1d8846887c30ec4424414f801e001c008806987621df201ec069048a00f209fc38f006604fc45c88e10fa6053c23f8900829f04fc0198465106a10dc0a7885101f2258a0a7c033027e119441a88b911c21f4c0a788ff0cba27fc40b892b11f610dc1f5885103aa090c5ea8521044213e447a83e11196260c5fa855488cb00cc09f88b911c21f4c3804437806604fc45c88e10fa60fac0ea8436827f0e3c09f438b8c46170a0c0c50b12c104fe09f84a9093624ac019846507d607541c58521044213e40a58181136113e62678b5713ea2d3c3ad873b0e961ddc2128553163d126e495849b027e13e445688d50f8e0fac0a781d503c623dc0be865107d20c5450c882e89f312a409f86c3099e05241f581d1071631d4290822109f226c458f814b07fe2d5c4fa814f0ab72bcc3ad44f98a76139a254c13f0f86234445484a908fe23ca254c13f115223443e1814f11e224ac47787c509361974361877f07c2132c461896d079e182c48c887a893704fc24d892b11de22b446a87c710ca04841f581d503c605f41bc82f107d1126e09f892b00660fac0ea81e3071631d41f48521093612a43d1885702fa11fc0a782ed062a21a4433881b0d8619445e685e5122d126e1f4830d027e1f14454847f029e05f447988f107c20bb4361875711851256421875b023610fe3a581a3884a294a09fc13f034624ac21f41a3827e138c2ac8465092a260c4e3849b139a185c3438d570b3210340d1449b916a23741f088c8892b23f446c87cb116211fa232c5870b820fac0ea8d7707d2148423286170a622eac6ab8b7c88cb17042c38d77116a23740a7413f89c6197409f892b115a23543e3814f11ee0f84462839512d50f86495840d0baa148429883eb0442078c3ad86d50e961d8c21384bd0875053e2c385c107d607540f183e917ee05f209fc14f0ab2262c2ff86c317a219542ac813f07d60744494414f9256053c1f0843f915a23543e3847f11f10f862ac814f09c60f844c189c7087e0fac0f181d507d212540e889ff102a21a442784650936061617d818487c3053c48283e10bf621a445a88dd11fa2f1c4ec8aff07d22d9c48182f30ab50f8648283e1087f273430b868b1756355c4eb847e87c30fa445a87cf11ba23f463683e0829f24ac0a7843f105e22b446a87c70e01053e32e892b09c609fc21f86b30bca194451685b5083e0e54126814e887f262c4ff84f8829f21942ea840d07d60de40a7843e8d6724ac35988ad11aa1f1c2c385c107d22fdc1f044f997a2195438b84ff0b5a13e40e8847715721ff238bc6550ab21b0c21684fd0096072c05d82d909961ff46628ab88d6724ac47b46a3899227ba2ffc5ff09f9193e27e84470859190e27f84f68bff35bc27b455f8abe34722f9c07508b516b636184c50ab227020d1c3eb03aa0fa445e87b511920c640d1457982fe209a1f0c3eb07d207540f183e10e6515365d98b2e89cf2dc4284857e8953138c63a8121177a2a9c1bc849f0aa60bc44ce447f87d60fa40ea847e88cb1a6c1af8b390e0a0dd41b9897307320e5c27383e90a421abc08c82f50436119425444e786be0dd41b9897307d60fa408c814b05e2078c0e086e70e161a8c1cc851502e912a6163894e8937) (q (ReplayFast.packedGroup 6 0x14d440986a5109a1dd61d886230ee91eb644a88e900661fcc41887630bfe204c08687ac8ebf23a444a80330fe61d7c06e88f714c601c469b87c98a6a204a3d7c10714d11d7e47f889511d201be019806e81bb22542b5875f01ba23a23afc8ff112a1c0444a852f102604343af88310ec61eb61b686b30efe0ec4426475f821a1d7c1b647a7820e0db23d0c10f06d91dfe359884d0ed3175c3214763802604c4580475f821a1ce411f82470f191d1e1328cb314c51ce60988c0714c51c5e46c88b103271a6c1d4835f07060dd41cc800307d61abc07585150326299a381c10d0e0323a401987f28d670924120878c818b1ac41c9836f0d6620c41c380c48d6706444b1824302e6067c17082af0e0103161af836f02e20e4c34a86b1058a236445887cb1932094c359839f0d6a1fcc2fe810d018a1c060e383e28d670d7c34a85d71932093c5568973073e1ad408c85fd05562b4439787291722029c3c0832b0c8d03164b1883105da1a6c1af82c5070e3264062839f0d6a076e12781db055503164b18831070e177434a82ed058a23643e5835f19322ab41cf86b5049e2d0431a82ab0e5e0db4053822b06560a3c30b80c48cdf08143e688450359198e0dd83748cc30fec0d446438c4608d44ea45ff8a6a23a22e8c6170ba216622fbc38908422ef22f8c07302c916be08089f68b5b14c420686ee8aef01dc2f3829c8ac7185429885210eb512562c485870929072628c81c88abf0c5c19586f68aab0fe410384848a97304c60a44378a6e10da0acc15901e2274227dc6a10d6913e6212812514a513de34d869280bb01740f2815489e3173465844e986560c5c4a544a98e9a1d9a24dc0a5101911fe1d484778d2a290435a83e9136e1984526446586be0dcc1cb824d19e51106296875a886f14941f483eb03a62df21fdc3bb10ed0fbe2e78c9087cf077c04786fd037e06b21f0ca450efd0f6e1cb82f70d690e6e238847d0c5904be097810702c90d7626783570a921d6c48d874b024a10942764357899e26c427481251a050d5618f83da866309945ff432d8bca272218cc83b144a21b2178c62313a90b7e11a881e85b316e42dd86510be10b1e43283831125028e051883b075621b215ec81d0d360b7a152c46108b2178c217429b8536207c1c887e085370e3c1c687d884970ea434d8440844b1a6c357839700060fa417782c70e65083e40887c910162f5a0eec20916ca00a20e0c4210b9216aa0cec4a318ee19220a6c31116fd04fe0198847076204fc0a6892b11cd053601988470d8623ac0a5c3b1092d04fe09f8033108e0ec41e78a2510f104fe01988470762050424b803311ce218442383b1029223ac09f887906be284c472855913160a941f581d116f216b444e842d0abd04fe01988eb11ce218442383b1029204fc472812107d6074431186af0d122c442734141876224aa09fc0330ab20f441e9895101520b644ff880c81331894006405784da2842019c057027e00cc04c83a91105026602b813f006602641d98816825b04440848784813300cc02b813f0762214417d85790f0a0924088836c80af0e3c02b4093925a022405d40858ac62f22034c35f016d015e09f806900ae01fe1d9809280af01a41e7813f076601fc02b8529102101fe3fe8809100604fc3fc8b450bae240c03f836306c202140ea83e7123e32b2042cb4507de0c5450e812c80af15ac09f83b30ffa0ec44048795100600cc13f8057028203ec080814b175e0de41ba81c104b6026430b85cf010902664098815013217945024141827e0ecc3fe805703c60754404879510060ec40a0814d06f20dd40a9868b0d1e1a441b183610a62138429086ad003e246c5d78b6103820bd4300414d827e0f9c0f181d5076615ac3ca8803022a0484407855903ba10da0a0c7fb048609fc3fe8795100620541a2814106f20dd40a9824d0d220d8c02884e105361ab400f85bd0109050640a81410ff9015e09f83b3076209fc404879510060fbc02b80fb0202083c19683190c2e173c04280b706ea35044078115029a287440985590cc60672107c3ef0f2a200c40a814106f205545d782f1136a1cd41984141822a0484407898b0951015e09f83b307de09fc2b588090f2a200c1d8803302ae05444da8115023a0484407855902820c642908a1f041e015c3218806841f202413f8c8d127507762e385db1026067627d8806828320243ca880301321ccc17982f1121a0dcc1aa86910ea2138400f87c080d304fc03483a9176204fc1d48069014605040ee881d029206c40ce41dd84860db407c8b6904ca25dc629811517fe01440a9419d827e01a41d487a710ea21bc3d28141014605241f7819d103a2d6c5a2831511021b0c0ee887b041e03ec3378d0b0dae047c3a886f302aa26c4529854b050a0a0c030853b084a31ec36089e11535083e09f83a907de0c546858b4510ea1c0c0a841dd97a219541eb8a51040600020cec24306da03e45b4826516a5050609f8069014604fc1d488530f4a21bc43a87a702822074481807f06c60d8429886ef081a21cc0ee819d176107760a481b183a200020cecb4510ea21bc5ad83ef11020c3418a86c3098a287453a8aff10fd050609f83a9176204fc1d487a707ca05040ea81e307ce214c1cd856b048609fc43787a5058a06744408617041e03ec080814b010a) (ReplayFast.packedGroup 6 0x268406247159452031237fc9430189195e3ab80c48ca727140624651945a0312317cbf5018917be5f380c48bdb2f340624395872a03122f5ca830189179e37f80c48bcb2c5406245e3926a03122ddca47018916e64a080c48b6f25f4062427184e2031213ac275018909ae13580c48b6316c4062426784ce0312139c273018910a621480c48b6b194c062455b8cae0312136c26d018913d62f280c489cf179c062444f8b4617ba217c5e3018910b62d187b284f7168c13d42798b4609e213ec5a304f9053e2dd80c4816716dc06240b18b6a0312054c5b90189013e2d18904809b1944062404b8b4610ba024c5a30bd900fe2d185ea8023168c216400f921e0312003c0b3016202a44a88809009e012c01f87c5000e00cc3c9850109ea14ec2ac8a410fa9001e01f87c5101202a402587ab00921ac40038393029e14ec38a40078022001c0078871019a14ec3e640498f8a0044003804b001e1e142ac814e807f0044003800f007e1e7c01987930a6a1e2c5b18049009620240ff8164807f133c27188090f460044003800f0a6a1e2c102884d1afa0e240908aa709da14ec026803f0f0a1b1c2bf85810a12113c218862e807f2024003800f002214d43c587a3109a35f455382050f621eec01f854909ce1b243e88d631012001c00780110a6a1e2c3d1884d1afa0e24090820509ce1b242988aa70a92133c2ad84ec89cf1e8c0088d7d154e152429d84cf024213b41c484e3101215fc2738509086214c42ad462f8f462a9c287853b0f6e1f2c3e881210022001c00785310ab61e143638581095a185c33286310c5e34f4062455b8fa21e8c49987b10f7618d431c855a8f371d041db404d8f460044003800f0a6a1e2c4268d7d154e14ec4048205009a1e6c52f85dd0f961f423e6c04f1811013602680490b7a0a7c1a787cc909b07f4024804b021a0592061c28701860a2a418c0611541209e4de80270b31208e297878a90130044003800f10122012409c6170cc9202605980b1015214a44a847f3871204740eb81508f9b173c3e847a398961e8a3e5c6c916e11e3600b82c28f1303cc0e4477f8f12192a1b4c69b06d1196e185865a8e2f13643494703896e0cac33546fb92e62b9c4f386fb13b91c061a089708bff0f045b245798a06296229fc7eb07f10d4e1fd833b87f20d4c24240dd899202b42f4868318461a8a062c53f018a22543e68cf511ee037447e85ff10261c040a481ff06760ec442682fb0af202743c688ff011e1db4265834b1ad50cee2ff8813018a2254381836d11d21c042ff881319ea23dc115871706761a9446387c910991c5e29f80c5112a1c0467a88f70bfe204c0ff8703106229243bf40dd91d2037438b883081bb031444a80dd1a86236445887cb086e031444a80330fe633d447b88130e060cec352836d118e213411587c98c46335a38bc53f018a225401987f319ea23dc06e8d4311b222c43e5843710261c0c0ff85fb0762213417d857917e21e3221bc3b3086d1c060628701112914fe062889501ba219c38b887e8963187c55e40cd8d421ada010c52d0d2a25cc4f38aad1932290435a8119049e14fc31a8b8f123612c427481e515ce016c01080cc8a9b04740a881b5120d136e5058156818b23a429a8813018a175c4828831069e31fc41140c58a6a204c06280dd10ce14a447b82050a9a136c26c8c050c46185c42688fd0d92135a2a6c5210a620e2441388d911621f2c2a6869306ea162c2c481191236105408084e08a9b0e2429485210f9214c441388d911621f343e5836106c60dc41af854d10fe1c841df848511fe02f435a89ab05f2097c37989030dde06d426f81508f930e2445887cb06f20dcc08e811902420d841af854d10fe1ddc1df8551135623fa062c8e90f92031447487f303fa043465e83f90a5223dc4048831052a2c9c38f8164904f1a6c34a887f077e23fa404c0c50fe607f41fc830d197a08ac08688e90f9a202447e84ab038e069a404c5d701ba219c1c3861719ae231c282828f00a234da062c8e90fe61f3467a88f70d9223f430b80c510fe12142ff8813021a32f41158cd7118e141452d40c58fe633d447b86c911fa185c36388ff07e60fd406e8867136e0eb41d58813109a043406281a68d67188c337c3b5136d05ce20a86dc81bb03740b983b910fd159e45b83f8830304c4083807707822d940b24173830205cc67a88f70ace19bc418894711d232f43e4466f8d36037433788ff0d661b2447e818111e2037445887cd0f961ef452086b5017a15242a78c9511d11ace06e87cd0f7a08341fc87cd01ba1ef41a388088cdf0f1406e41738d3603740b983ab075a213440986b3021219bc47488238a5223da0b9c6af104605cc41848238486188c426417381ba1dfc3b48013109a23a4294853511ee204c0b9866e901321343f4c3ab0ed11d7e089836c8acf0db42ff817283031d7c1b680dd078a23fc1dc887f0d3617fc54b87cd01ba0f0c3f4883111ae1d7c3de8567102605cc44f826505320a5c03a81810d9217aa3f4c0dd07721f343de85670fd223a23afc0dd07721f343de856711d21d7c41887e98a6a204c3d6c20100011d7e06e83c511fe0ee443f8243190e21322b3c0dd078a23fc09c8a1701ba1f343de8207027205b4039856681bb225447480330fe6037447b87ad0ebe141446385d5081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f460180c3157d0e563e583b910ca20bc04882c70fe2239c109884b1566188c11a88750dda23141ca842f01511f2e048875f11ce084c3d8c5df04c714d45da40918ebe03e4473821310961ec404886230b82161c43e8c8b0b36231411585e912510246425862304c6024442586230f62084c4738bef0bd21f2c46242639096188c1d587b10ebe239c109853510222ed44db826311f621dc44647d5849a2fba3d8c90f105d1d7e42586230ebe23f4492882e8ebf1d7c43282130f6213d440488f104da1f545f7842b027a33aa3d8c75f10ca2414425475f9096188c16387f111ce084c3af88fd105e2acc11a88750dda2314477842f0f62194c69c88fa91fb1d7c425862304260d3c2dd88fd0baa231448f88fb0d2a2474357491f8d8a195a48ec36d19d61d7c10985bb10960eac1da887d102221dc52448fd9096188c47388d50f8e0db41158ceb0b42166c072841508261484421475f9096188c51789bc8ddb0e446018a128bbf08fc13384f517dd022e133808a8427084c47344a98906105c25484b88427212c16387f10066224c2ef83ab076a21f440886ed042620ba376c081077e1b2a109c8f90b9e212c30f8213058e1fc411588d5115a0e4418f89250dda199c290809f0df218645c045df842608ac47c884b0c3e176e2e789df1399084e666821311f2212c30f80130ebe23142ed85df105e33ac473836d01f2322a2efc84b058e1fc418f82350bbd1d7e00988f910960b1c3f8875f19d620bc47e83910756266c43e8893077e23ec37688e68ebf23e43af882f10960c7c2ee82c70fe20e4430f88d5115a199c47382350df233bc376809f0c96148430c87808ebf23e42e7875f102224fc48f891d09cd24fe16387f107120e3c432889312de221a48ec84b0c3e26f448e82cd0756266c333887d112618e449ec3bf11f5247e3af88f9123e247442583ab133621f4449892998c2121248ec84b0c3e0b1c3f889b70d5e23ec34d887d027e247248fc811058e1fc41c4838f10ca224c132829907e6221a47ec5cf0c851d7e0c882c70613002c009875e858f33c44258623061224a416388fd123e333435788110d0e327c65e4207840e2bba47ec5c10baa173c46288f90d8a0d3c3e28748858f24a448f830911fa219416386af0d0e1a2c1b6893d04562a1c47c493d86da08ac4de88c7011524ee44682070e9124e607a8168926b0f1c2f684ab0cad24a6667882f1252224c425831b11fa219448f81029253247c184884b03fa223447c861f0d5e1a6c1df887c923f0c2442583ab133621f448ec3bf11250c26425802907ca0c2448e8811134a32f40868ceb0d520eac524887c8d531aa447d491d90960ed44bd88fa8dff139c37f430991f6212c18486a9076a2042354c69512f2212a184c6a909c623f4432882f070e23ec4258cbd0456239c31188750dda26f4462839511f210bc18446a991fa219441788fb1096235445687c711de239c267891d076a204465e822b1566188c601853110ea1aa437c85a119de10541ae491d8ed2212a48bc69506be0eac29a8aad136e1484298877091fb212c31188fd1126245c42583b10d5d245e47e869b00520f3c43e491380e20a82487ccef109523f666788fd0262212c65e8ceb120b20bc55983b910fa0eac32148fd909623f41d583b910f923f642588fd0b82161c67888ff0ee620ba47fc3010f7923f64258809105e2acc32148f7934a04140b2405780ae1eec03b842a91e309b452287bc91d317ac641862c830f2044242808905f608040c3454b826a152a376c5dd046a186c2d08413063e177433582350f8e22b466b8287051e248c2d08b6b17b61a1c20a866909722cfc3b386ed0dba2e0c03148d9850e0934660837c91af013436045a582420e3c5de893306f2107c318824d0b4a234e27a80b284bf3264556825f02322d521ecc1d307d50bf6360867d14e2073c3b682fd14c60f62468c5ff1051233e03887bc918f09341b94567826a02ea0fac53f0aaa07d4405418b80260ad417d818a800f001c2b345ff800e17fa29fc0070a7d0d4e00383528677001c19d4181800e0602330c0070cc1077600381dc87f7001c1fd48bf800e2a521f0c00707c122ee0038c108aab001c2aa4093800e024a09dc0070275071600381c4916f001c6a646b9800e1ae2458c007116d22ae0038b648f77001c3dd4081800e020244fc00711ad225600388d2911b001c467488b800e22fa443c007113d21fe003888c8caf001c32b4877800e21da0cac00703290cf6003833c908b001c4224829800e20a2405c00710151016003840488f3001c23c447b800e11ea3f5c0070fd511be003846e8f7b001c3de47b9800e1ee23b6c0070ed91d2600387488dbf001c36f44ab800e12aa252c0070949121600384848177001c05d4875846a335a2c7c4230b1d21be30b88ea8ec721543fe8c7d10d1196e01987968be717a426485f28b47168c32d40dd8b46037216cc5a30ec5031616c80c48aef15dc062432d865a0312045c08b0189219e48980c48c9f168c327405780ae031242bcb230189214e4c780c4909b34d40624809988a03123eacc2b01890c2618480c48fa3305c06247cd97be03123e5c5a312791f165c980c48f7729dc06247b792da03123d9c9e301891ec64b380c48f57299406247a3944203123c9ca3f0189193632680c48eaf) (ReplayFast.packedGroup 6 0x22e17d886d0d3609fc1208215110a255444b8a9d17aa2b7c286808b113212843e688550a521272250c215110a1ea4250408b85f621b434d827f042a22143d4808b0943170424fc587137a3014050802708e91276017835f071214c44b98c99016e13ec06682f916a21de43bb87231a121cea042c10d08320214305810d0066044408487e505f6286c3ef41b187521aba042c10d0066044408487e505f61f7c04283a90d3606c41a289cd0fe906c6019810d0fb20e34042830d022204243f282fb0fbe0ea40d883f0810b0434019811102121f9417d8241013a1fdc17189e9055e0adc3c68085012510663ed803310750b562ac850109e50ace0fc80ba83db131c1068028831308fc1328c530f7a227c03a8296805f062425188cd093e127401782d5117900be01787b1119900be15987a1005e10bc36c88bc805f2334250849f0a861064017870109fe07b2380c8cd0942127c22f842903d9150e38084930cf601342a147b18a521312159c6d9117a1e84262842f119a12841598457885213fc22b46d98db22332380c7a10e02128a3d0c5291199128e25188dc8e031b0c2a1c54311c106262e081888947128c24e86170b9e19920c4c58703111bb612387a08db7131434246d9893e127416ac5d505a91b462ac8a8e8d9702ec25585b50d0508961d4822487030e145094141870205021edc6a107b50c6605183188b9b173441843d9874e0f6209dc0ab0275084e2f4821283bb02b40ee456b8ad61b2a367c56b0d9d141e2b585068a1715ac28542118ad608422c1c56b0da113362b584cc8acb15ac2b240298b0600a22bec57d005116062c080288aff15fc014457b8af600a22c2c585005108261048028841b083401441f383e600a20fbc1f7005107e60fc80288417082c01445758aea00a2280c501005113fe27f80288a0b141401445738ae600a2265c4cb0051131e2638028898b1314014455d8aba00a22abc557005115662ac80288983130401446c38d8600a20ffc1ff0051080e10180288d931b2401446c78d8e00a2102c20500511aa61e38876815310a405444418bc22eea16ac40d0875084e1a78a388313127c25185a6830f30b4475410584421102081c975139e10d457840918752040a014c8e70312224c01987f1030e21f401488fb012214d440882fb020a28f43b6420f8fd60b820c4c18710fa24f4014c8e7005223e435886cb030e21f40488d5f112633e41fd853e830f00a447c88e70122061c47d8d5f112606243f886cb1a0a14d4408820f197a043412081cb038e03dc40241898292239c01488f9030e23ec6af88930726084c41788d5115a1f1c29a88110312219443f8000830f084c417802911f21774473809111aa22b43e385310a6a20440c38d05197a08ac1208b19100a185c4ca80e516d632ea0c3c02911f2239c109882f030e219446a88ad0f8e1fc40c4c5310bba0e4c30b899516d600040e882d50db1061e0c383c51125061e109802919360ea437683e88053024466688110f62052401488931af223ec086818710fa062443285ad947a298a0c4c8d5115a064a0c3c7b1199a20440148893029235e447d810d01220bec1e983d1117e2c140c4402980521ec4666881101220f943768213021a24ec1b686a91a0a23ec1208865030e2a0434a887d06be215c1ba842f022a01f447b40298f62333440888e70dda084c417809100520f94354818710ca2fb443e4029842620bc2e588d5115a1f1c449802910fa1a6c1d485870a4214c4050822118ae246c11788a709b225d2014c213105e172c014809111aa22b43e383cf10ca161c62b876d0e021b6c1b185ad11891f161f483eb062a35823d8c7b110fa333447387f10066224c40886ed042620bc46a88ad0f8e1f140e888771a16212c3768213105e2354456815700b62b2c1e08864909714c42eb82d581f60b523e5cd0b13e603ec2d647b191ce1fc401987b08f8b239c3f880330f62084c000882e8f630244666818711251d7e04484848e031bb4109882f079e276443246ed842620bc1c8838d070e1fc443286a99126024466789a5072b043415dc8450359084e0488213199a20441ca87f10d520e241c788651126090c1b682bb0682221c14c86570e0219cc44546a9872a1fc466682130712219413282ba866b0d0c19a80ba8bdf233c00744658d46310c3e24213999e02440c8821310fa0bec15dc2bb0121084e34d85ef0fe20244109889303220d0445687c70486258c07c8bb511ce085435482a3044e255c14c80510b7a055c0a98521036604544bb886506be0464232839f07ba10543568c048d530244121896303222ed4114824d04ca3264432465790ee068464945ef8d4a02420d5c1ab094a069a109c2130fe20e5604886a5199d0b960388a62858f17a460e426393ca0b92048c2c70fe2024444982138066239a048c84b072a21f41d58091078a1aa2048c263072a21f404882c70fe2239c109884b11aa22b44328389122e23ec362804d0cae0d3c27a85ef11d1098e1ca887d01221d7c16387f111ce084c42588d5115a098c4328389122e23ec3d8865784261b1404888e7109620bc2f683c70956195c31188751189098e048875f04c6239a1cac0910ebe239c1ca86ed04c709cc13146ed872a093416387f10f9620bc1c8875f01f2239c42588d5115a21945598623046a)) (q (ReplayFast.packedGroup 6 0x21e440684a1111e0ea404e838f12390266112850d0cba035c43c869b0f7e229404c882b070e175c0c9888f0a3223b45f689b719320eb4129824f101a2ab427d8b4101da1d64296892f040a08ac65e800081db0d7c2c485fd13661a4c2cd839f004e03b41ee4519914a035c43c8193111e24ec28c852f101a1aa40004519844a155c3a4820d0996228204cc51911da14e41a280d710f21a6c29786af101a225404c4539844a035c43c88a50aae19b40c9888f11661d2228cc5190a721fb404e888f0416135a29cc5190712035c43c8243044a32644a389b7049a02641d68bef101a19d43834519868a090c06b88790a5e203435287ed071232644db824d01322fbc4ab89630bd228ac1fc44db877a121435a84cb0c62251206bc0d71255078626d8a9e81af14bc06b819b111d035e0f088ed01ae02721d0c38f0741035e1c780d7101a0e861d989fe83c30e8428c876d077e0f3c4478861070614e44068cd103a2078445ec4cb0b0114e61df888f07a61db41e882fb121e30fc45e82490f2e2c1410181fb12361fb21d0c2c511d60f4c1e8876d077e0f3c4478861070614e440682fb0112243c61f83eb07d20744186832912862c141d0846905c114e647583cf10c20efc44783830f7e22941df8437111d146628c894b127a14e42ab818b0eda250c40686bf079e218449f88ef111d252e49f888f0a72035c40683b303a2146425282090fda0e3c1f549478a76155c5f549458dbe1a024a1c0a514f52506487880c8a73035c29c41f983f2083405d493f877e24f623388ec8a3314ec28c8bea9257035c40645198d7e14643b649298a5e083228cc3cf10c214641df888f01ae2034477c3830f7e22941d9843711d6334c65f822511dd247e1c6838f10561a943f6491d911e26dc24586950f7e22941f583e9018e1ad459f85f505e61f3248dc38f1255245e43c810d012a06b40fe83a9111d243e1d488790762241606b884691fb2f5c29c48fb923221e247cc6231379117e262845e86ef161c13f844f11820e1c12b85cb0f7e17143b98631108e0d2433e860b044a2dac2cc850d161a23b434a863f10960d8c34980ed06ed23de26580288b9b095c03085cd09e22aec119830f063a1de2477c4cb0d0122ce10688a18d921602383c2050b01089631386251139024604883eb018e089237ec303017519b6361866d0d811b6e2f486da83bf1a1435d867e837f157435f833d0d0506ae1e98334833714fc106848481af0bec05281ab11d21c1c3cb82490dfa023c0bd819b0f720bac1708493056222cc06b80ba833722843dc82e08133223c1d983a9101a21e417d80a5035623a438387970dfa06fc0cd809903bd23a617d81a7035a05fc62e48e7871e02720d5c183035523862da867e8a9702ac2a548dd8a6a23b246ac139041605b403987bc919b081441446cb8d9208340fc86ca918b105c3a6c74d0eb522fe3848416917b0bec052836c820b0304408402f805e04123e2c02f0f891f2e01787ca915b00bc48b4437805e10da0c9c02f03250086017802086bb00bc1ae455f805e157a2b1c02f0ac51836017860c89d300bc2744225805e0892125c02f04951bbe01786ee912700bc48d417d805e05f203cc02f00f115b6017856c911b00bc691488b805e3222399c02f0e6521fe0178c6a808700bc021487d805e3392421c02f1085218e01788628e2700bc3894865805e2efa197c02f065d212e0178be2906300bc614482f805e2df23b8c02f0ee11c460178710823f00bc08f4811805e2cf2402c02f16d91fc60178abe8f9b00bc4a547c7805e2d623aec02f0eb9186601786188f6300bc5ce446b805e11aa36ac02f0da91b8601786e08e7700bc39d4761805e1d82373c02f0dcd1bde01786f68de700bc37940a7805e029a378c02f0de11d6e017875a8dc700bc37147a1805e2b923c6c02f15d51de60178a1c8e032bdc42746d9969e133c5ab8a848caf08343de4641870e2fb21b8c68f06e216aa2b0c95d0a5610242828543898e116228dc877066e195a27bc02f0bae20f43ce84e1180a134c24586ee8947048457f449d85f6222c1e187bd01120b8415b862908e21272250c87f093f0fe41e1880a88030424088810d083202143cf82410116207c14d8a31005e03e43f085210bae240c0c887a9110a0bec436849f10aa1a6c10a84a105da128c12682730b0e02845fb85a909e219042008b9889471f8407c8b0918a60df427b8c58894303e43f085d703221ea444282fb10da127c42a84a1094608a45848c5306fa316415784f7817604542ac820302a6018444484ff098e15f2251c02f0fc2175c48182fb10da1a6c10a88850f5209cc137858701421b5c37981af0176080c00044a180b6054c0ab8115018e28541be449f805e175c34d821506be240c4b989e70a422b9459e80c700b6054c1468119049a0f7468c8228893b063c0d4449584822a7442f408b810a043420c808b092a182c08481110f3e090430b8955112e2a7442f82eb05c6067c04482af0a36158405d4495811602140868419021204443cf82fb10da03e4448894710aa0d7c26784e10b2213da045c10d010a1f8420c810902221e7c07c808b05f621b434d827f042a22143d485cf093e022c2e782fb10da0854133802f0d3609fc44287a90a4230146458531082a222427380a91122125405084750b35) (ReplayFast.packedGroup 6 0x223a0f8c187004200144238cfb119a1acc406418780420014423886110ba20ac0c388ed03e2223c1a785f70fda086e2aa897b075621e20f8c5a50139061e4308005108e1efc62a82590bee1fb4076888f084217042c383b10c46166435782210d121a64425812509d903b649d8021800a211c475861b004221e4076886103e220ac10d88ed056e223c0c3838316fd0ade0028847010219bc406421b84360efc447421b91d60014423832304350a8e1c18436843721841c183e9075e25020f8c005108e1efc0d0c1a1070e245418f82350b9e186c049866b0cce0a3c04f86f90b4212cc257801f0c96105c3a7878683430e1c18f82350b9e186c0498c810cd60a3c49185a1096612bc25b801f0d0e105c384883081db008443c83b9004221e40028847111e0f3c61a88ec81d7001406bc38f027d03561e48749113e08341fc40a58f7a0834003409987562462049c5cf0c3608d418f828f0b4219ac5ed801f087212a2010c8eb000a0da44234005800a0084250880d093e24a43de4021911e03b404c80050042182c06b887910de02bc075804d0bda1b7c531894507aa035406f809305ce0adc05281ac823f013421782fc81db2034010886f0132001406b88790042182c05780eb009a1b04297855d128a132c53140eb90560e34452847f11d902be121826d09ea0d1414c4099800a008430580ed1182047c415824310de0d1417580eb071e02bc06a8491099a0262075c0210c16047c4158243000a21bc1a282eb12c6295407688c101ae21e40d081490d4a02bc40680d50922133407541a18fda0684500880c8343090c052808904ca0d6a08fc0d710f20ea400280210c1609fc437848b0342086c4064043823e010a0d0c02101ae21e41d4848b071a0682076c0d710f20ea401087bf114a07c4415838d1696122c151880d07b230f429280ec8547035c43c800503e220ac01083a9091621bc305821b8c22086c05283e70f2e0b6443c83a9071a092e4e5800084370e345a587bf114a090465e87ed00022d345b381d10f9a0fc4286830d092907c600280210c16035c121886f068a17a445b82e30cfa0a6405a82270e19068629283d90f7e22945a58c3d01db08843e640eb81ae21e450080998996298c04c40af8b920d143f68681013a18c42c388ed14c601c45b98296800b2184010886f01ae21e445280050326223a002c349000a008430580d109ad001600280d710f20d7c121882b070e2762002c0d710f222940c9888f000a0084305838701d90016010861701ae21e410d83ad101a0d7c45280210326223c1b9869b0c160b14475834903e2188430884f51056279c1278005073e0a8c15582e70e5e1ca404a846b0f021434323889d0d6a178c476400581ae21e41af88a50f7e00840c9888f03420dcc475860b0d360d240f884f51056093c4f3842f118218441ba81b701d615b400287870c8e1ad4476804d12761a043f684ad016e11042218427082202ba002c0a7000a08dc208828f0196110a10dc0d710f20d7c45287bf0042064c44781a106e60dd434d860b058a0e5c1cc81b701d6086c17a85f915a20aac395872f0e46029c6ac8053049623ac1a481f1046e10bc14788c101961044221424b8c3a145423541f18cfa17ac31886b511d90686010860b0b7a173c47582d3034232a20d8c20d0e9103b64158243068203441fc402181ae21e434d80210361026604e88ec80430084475834907f20264125802111d6068441580d710f21a6c0f88191094221dc10281fd10c20bb43f6838712e6147c29680ed078e23b2076c82b070e1efc4528641155a13ec64c8759049e32a407641f181ae21e434d81f081a30bac17180d1097d06861a4824312c60bac26b803101a2068404b402181ae21e434d80990d5e0eb440680211056090c1a08b2705c612fc1fc402181ae21e434d86af075a2034250886106be1efc452838705b60fe410281fd0fda225447689d900410b6e19b8877000232f416d83048497035c43c824b101a0eb447d424b81ae21e434d81b104961244256809905ba173c240847308e2035c43c87bf114a128443083050fda0e244b9866b061a27a442f822b0486029441581ad1632081428f84e8860b04344f8424b81320b7424080d710f20c1440684c110c2092c44780950b9e21e434d86af0932245c204851b13d20cdc1a08877000220aa28dc22b1921092e1af87bf114a247c12544c1860a203406b88790d3612840d844bf83861bf2182c0d70a310b7647584810132035c43c87bf0a3616f416e83050d0212fc24884c111820bac115824904821e5c072859b0b42147c2088842860b11cc06b88790d360264182809503e1146e47584730132035c43c82dd0cfa1a142488305860a0b9a16ec8eb0d360d240d842d38baa32a446083451411026606b88790d3602640f8c80d075a1aba04cc0990a72223c0ca889503e2202a04cc09911d614e444780d710f223b431483ad101a128443082dd0fda0e2464c824d0cda0db405282290a360b4c1fc466d8b9e0e2427d8635019a143c61c87bf114a08ac121892f105600843ae42dd997a07f416e83f88c53035c5cf88788a73035c50d887887bb09b44ed422588e211f4314409981322184112850d01ae21e434d83dd11da0f140d8c1b1111d146643c83ad12310f7606b887907ba0eb44db43dd81ae))) (q (q (ReplayFast.packedGroup 6 0xa5c17082690c0a0ee41614397872600021bbc1b1032904160a8810502a503063ca8803024215340a8815301822e3c35a435b8d2a290435a83750c6a06ec1a6c6e115810bfe2988521071202dc4b98a4109f62d4431a86e10ef5045e08b87fc8573048408e86e30ef21d2c2c7420f8f822ebc1b98119049e1b5a01bc2fb006e11cc23e82b91a021e140478249041d00de3f582ff07f600dc63281830ebe198201bc2fb012a06a40bf817b0f0a00dc236802b05d60ac424780e301750bfe1fd8c7085eb08dc5714227898a07fc0f8c5050b09033e0f887f7019e04b601988ec819f020444c825911da221c1dc888305ea0db4096810904ca1ef41f983f5052e033c50685290d92127411342f5913202041dc8883048621440a2c6230131020647682f5081a232c0a281f10fee00cc040860b0c46185c17f89551202205c29786da810307c43fb8033113214d42948817040a02041fc88830682089e04c8850828b07c43fb886b05ea10344658033113214d440b82ff06b6214404c8883057e089c1158c3706d626f42738144857f0d34242414582fe0afc1d180f7077a181c3298144844f07c43fb803311320db40968529040a1b244808369110612140cfc075098e038c14b819f044e0e8a1adc1f10fee14d440b8389082a104c3e98963025a148417d84d911061a6c1af83750d26046442142ff9132182c311861710a22554480824305c6258c2f48bef025a10b413342f585ea07bc0f887f7006622643e9852105fe03e408080fb06da258c11588510c46167c19bc53110850bfe4ae8529040a0bf448086c908c50bf62e7861718090bd629a881703e21fdc019889905ea03e41b6896304561f2442842f58baa322c31186170a522144480820505cf1b2426b419d8842161c20680b914a631542d385c3135e10ec0dd82f91366197c0ce42d3895a197c5c241f183e2232c03b88ed05a632bc0f780d7821a035a16ec5e9098a118216ac57902720b5216dc16505ab077431542d383e2232c6578504856f14a428242b384da314c3dd425991ba205a10dc5d5081a166464585a11716162c01180fd0dca148c299876083e323b42ea840d03e221443118c8b190a16820f8c8ed0d4a07be29a8816839b1cec66f4141820e04c447f40538656014c147413f8de61e343948517170d047e262845881db080c05d40dd89fe037206bc1ff02dd00862ab88d6800b0014423802101ae050444780ed186a23b408f813f0fd9047e06b8141111e047c0028847004230d447683b10c46061c41584f50d5e275434d822b0bda21e41e8833d122602ea0c3c3b10ed1047e01080d7000a211c0a0888f01da30d4476804d0b7a32a42ea813f11821fb408f839b030e073446b85ed0ac907363d1862f092618b20c3c077098a14143418461067a30c40878bfa83031f343ad8ae7063a31e407389ec82b31a541b986b51482094c5d34141800a211c01081410c4625ec47683bf11f505061da83ab101a0d4c43c40ed871a0e3c1c1882b0fda027443088ed01d70f5c404813900ad035e0e680d681bb13142ac81ed078e0acc01440d781d6223c06b802102b2230441585e90b82161c06e86850d06182c31889bd0b5208ac3ea40dd81d6223c06e815911820084264874881d7037407680eb0fd9035e06e882b01da1fb40108005069e035c44740dd9056008447680dd069e061c44740dd81da1fb4415802102b2230406e818110c2001442381ef03e2050444741f183de23b4002884712f614bc1d5880d010221e20f7c02102b223042f484c50db61a0c30185a281bb0d4406e4187800a30d4423418191da001442387bd04b103b60ac88c10042060426480ed039a20ac0c38a6311d903b60f7802102b223040c085e9030e23b407681f10cee19c417e41f180ee17a41638989053e08ac13e89bd0caa313a076c18701da23b20c3c02102920014423809d111e0d3c10d4181829205644608021030e23b404e888f039a20ac2f48077069e084c60e89890d06339c17f818104f9061e0c381ef839a20aa0c3c187016a056446085c10b0e008400285e900ee07c40f7829d049a0f5c13e800b0b5216ac318841f186619ea0f7c34f111e0c3403b884719ce0a4409783e103a207bc430880d075e26620f8c0770bd202d44c4829f07ae09f20c3c159118200840e6882b0bd201dc19e8187054202ec1158464839b00146778846830f17a44d34159830e239415b888f02b20734280820b0afe14ec2ac8bea839b0084218818711ca07c443082b7111e0ddc4158159069e23f20acc431030e23940f88011000a211c3118c630456056428581cd06d90566002884703e221843118c6304560adc44780210862061c472837710560d3c00883f906da07340ac857509f90ade0f88861000a0e0c16982b70fd90b4e2e081f110c20e0c2188011030e239400288470b0e1efc4528149013a23b41d88623029a1abc2cc8699081621fc16a42b7908e30d409f88ec83e3001442381f1111e0ec43118c350d5e23b434d82a7879e21e20f8c3c511da001442386950c4633bc357882b076a221c4064187830e07c447682a7078a223a153c18703e2008432e8005108e23b421084310b82161c3df8c55049a0f3c1be8879022a298c2d383a509de13b405e82f90d221a241cc839703720a9c0ce41f1800a211c0f88259986a) (ReplayFast.packedGroup 6 0x102409f800907ae021c20d88b7006b00d44794087807a04fc5318071011a1234249826d0096093400782c5000e2244149829103be050447985bf0646186c169400f807a04fc424800f079e30045318343011a090c043408d80121072043c47309260234131400f909200f409f88bb080a003c4fe8a62801f212409f82e5001e23cc136803d081200d62df8587176d003e01e803508120d1400785c10b0e166430582ea807b021c4798213109204fc12386a514c6203c038803d0f1e04c408381650a5e082201ec10f0079091e11e82468427084c04388f30bd2230c27a838b11c9021e109883f0b7a001c32e8087109230bc30d839b007e01dc1d2824d05a710c42c388a9184216ac2cc866b0c66108c16984830ea2141439d851d11c90e9609f8c010cba084c1cd803f00ee20fc5318ce1052e038422c8ca70a090e6e00380871092224410985bd04da0d665768792810f021c13682c1827e30041728a6318a627f4198878e810f1974109813f007e01dc1eb833119c6258a01ec0870079084e09f821314c601c40a0834312d10506160813f14c621240a0839b00120d621cdc13f14c601c43c7813119fa041c0b285070411050609f8a6300e205021acc0710156230c1ac88f3067a338415043598c36170c47242c1885616e2109c13f14c6084c479800711220b04136857718023382160c0bd00ee10c445487c30096161c2df845d08b6141425680e105822394150824d045616a42d5863b08461d443aa86190dce218c2a08570842704fc53183e10be6012c136413f800e224409f88f4840f140436840d3800e22240a4820701a6001c4448149013a232c53188c10262041c0b2873919fe0822069c2130736232c172891101a61dbc132803f0539034e003821312220e6c46582e50b8200fc14e82a104d2034c1eb833481a7161c464884106b2186c0698599021e2c921cdc0071112084c4648d5f1181091e3a3835114c5084e488821306da043c3b7826519a9084e00388890292081e0388a63013a232a0a0c265047e0a72003c8cf000e05041034007847e001a103c207074a0e6c00382470456309c57d82130edd081e1bd820706d6001a123c247000d0e96003814119cd081e1e088ab02c900c603b850502d9001e01885ff000d00c601883d9074a09a41038265078a2b5a018c39b07b20e941348207049a00c41f38115026a056c44f82a10b7a0fcc21089c287e70e9413483e7026a02ec1ec8207026200c4132824d0736043c271804b080a11ec23c846f0ede17cc5558b7487cf0f641d2826911560fca018c6b1074a09a445583d907ce00c41f9c8cf02d90f9e1ec83a504d2081c45582650736233c0b68bfd026204e405d804b11861e3c53c803908b215ac2634031873610c41ec83a504d2081c4558265026204d409c815b113e02ec3c782a1006222bc33c803e840f22ac103856702d10e961f983a487b30e6c1ec86c90a0a0fcc3de8071007e0a821ecc3d90bfe0d3c3de8071052e0a84132837b0cf2059452b8031028232f441143d9878a15aa1d7c42103821a34276439b84da22c41cd83a5919e0a5a1cdc8b10bde09b43de80ad028208fc12389db078a11ec32c879283ef08240fb80ba873308241a9c4c700510b862c0857f098a14220cdc8590d9208140cd84c50503119c2c0419b90b21b2410284e3000a0b74284857f0a762a9c0cd83ab09ae1f6a0cdc8590d920014102819b05010b7608683f9034e071c255428189c61f7c2848aa70a7615fa0cdc8590d920d4a0aac4c50b09030609287d702420e2455687951006216434a880d006603043fc85d7120605543fd82dd0d5e2dac1db873f0e821b74170836301f60a020aac0c10ff2175c09287d7101a00cc11a8154818304943eb8389101a2a9c2a480330d2a14c43ca885903361fec311897b018203e426f810101f60db4421822b0b3d030640086950242054406081d1073220520cdc80102422ab43ff896301f2066c0608aa4863b1b2c2c04155824a1f5c1c48aa70a9e04843ca880310b20e6c1d2886502aa0c7414743a5813e24ca1cdc125016e1f5a18ec31d10210b862cd892f0d1a1624370854909d50b760908aad10021a543ff860b0c2e205436484da824b21640928383070e20043fc820b05c203e4087839b0a0a01dc0b6811510b22034529895d083e10244af82dd08b216f42738815095a18e4409439b81f220344fa880685c32004406820b06ba0b84403435d8a0a2a2a170c9630ff6188c10fc40d0baa26ea092c125100204fe0a4809c824b0b8434a879510b2082c1cc881507360d7c5568c990756033427d8afd16620454093812509ca1fec31a86931a0a087c406813f0a6202f41ae816502d2258c282807c87372164170820b0732205434a87ff101a1e544018a410d6a153c2a48c95017a12121aec795100603e4087810712ba1e2c10a89f5082a0d721ccc3e50d92135c18483ab0ff50b8634a8149100621644db848b05c2200410589cd102a1b24184835f155a03342a487708613200419d87fe85c31a543ca880308ee0fa455c86b50c8a356c063871285871ac42b585290009029636480a481e31fe44b1880d0a520c2416180f105c10c264b18243061209944bb815b026a2ffa161c96304860b0c3c542e186fa20241e2824d102e02945558aa485870d04015803114aa)) (q (ReplayFast.packedGroup 6 0xdcc3b680bd007220642eb8a7d04a6093c44981230dcd077e02b8375106d05ce348836106c605cc270418981c21f6c305818900ae20dc1af884f0d8620f426287b70b0e064c41d80dd0d26133c4244189908206342ea89f7045614d465e87fa82d7213c36180e10fb6182c02b8837070e0e0c40c883b12aa05ac3a484cb010e0634280895d1091038630885210292106401980e11032185c0aec84f12aa14a436485350ff608141fc40e18c2e20f402b8837071218843ad874b109e14a403189f50242128c0d140639092175c53e814908321b2429a87fb040a13dc0c684c509fe161202bc0e1108217540ae818901c22104031822b108e015c0ef8819014a33dc42741df80ae0ee40c483c103f200020aec1df10a2015c1dc88390d421ef405e818901c22104031822b108e20f43ce800702ba206442485e1031a1ad435b85a10b3a26cc497868f150a1ab41ed41df878a015a070c18901c2015c1e283c1077221440fc883900021a8440c80fd014a1c020eec535040a1fea070c84700ae20f43ce850511aa212407086c90d8e213c0e18850823f133c28280ad00e6047c498816e83871a543de86b70d6a02f42a4854f19290386105850507f21ef4070858480c7018c02b87bd0402070c3fd406380c60626294884680c7015c1e2885100c60ee441c86a1108e0774364884f06da03e44e683ad0ff6043408882fd0efa06340c480011031077602b83c510a20ee441c86a10f7a0fe407086b70a761602031c84706da042403141c38a6a211a0d7c0ab00f505ae36486da82c7032c1974161849a26b4136413f8b4e16ac17c825c80af211c09f8056801f1414007413f9076106409f827f00660274428800b07aa297429a85290ff6141435c413f883204fc40c846900ee0adc67e413f86da1004031c5350ff5015e20c883b00ae14a4420815d109210ac031822b108220642f0838d001600cc04e836b10a22bec09f837b0189057602c89db0a02043c083877d04e600444fd4057908220ec037841910a20f5c004879d081a015c2ea819c80af00242718057109e0f3c30b85d10146274a0a0c0bd0f7904ee264813a81fb09b427383c30f7a227c52140358bd200d206bc06b021e05ba046c345058d017e433804d085e10ac0a74049809223b202cc50119d901260248059197a336202cc00b106a012402c808d119603f447a805f0812047c07e800f06060f2c44180d700da3004114878481af035c40b83a70282240426282a482830e342fd411f8176297410485431a8e05b2007c37b060e02ec52e800e81fb276c16a830714b90236206805f11ea33b408681ee80bf30944ae405980b2017c28088f500c7133c6128a2280bf0e3465e8cd3102d01664658505197a2fe2024c8350bae0e3445c87d300160524115805911960124282850311ea31ec02f8587137a315c305808d01fa045409889b11782151429e89b500c61bac374873b0de217d45c440fd86d60b6a046c05114ba114422a828f061a0ca4480830b0cfd017e465850311ea1414046805f14ba058413a837c80bf232c11588b900be240421782db0456175c63d88b9022a04c44d88a530a7a107c21287ab0ea21e1439d82490df2214202fc5d7071a31ec1948b19023e23640b2853d022a10fc3ad4049801620d402c88cb0456175c1c680fd02820454098813911ea294c5e0841f00a2035c66488170092148c02f411f83a22d6a024c9750092102408f414186d6237a07ec0fd02821f4456b88de828320d42eb838d00160f940a0805105b22f020a0c16b02da04340ee821081fb20d41c685d700160164465822b11721f4c08a813102722f0447a8051136231ec52985450a7a107c664805f12ea26f4024840908b2132405d82ed0c2226d43e6405f919622e4212842f0ea2186448040598456175c1c688b90fa610344fb80f9028233b446f88f5022a04c466b89b117821674287805100b2017c245858b0b12224c0b780fd03ba205c05d80d705da2e5a0a0c40d0456175c1c689f701f22bec45c85290a02335c47a859d0916162409f81151362143c39d87770aa606d435683ea827f0df41268275051602ec028820902c902360ae822315ad002e0a4809d07ae23b4294813506fa0f5c0e1808d026a002c3e8878515ae289c0b2400b849a073c0e18835117204d40d780ab016a09e4005813f1196152c03e850102ca23d407c81c10842133c58f858d007904fe282816d00a2172c1c6828d06522404262857c811b04d40838d4e810f08242c2403d96ae143c01dc73b178500d603b850508bd004e2f9803b0389002600480350a06004c00883dc807304346034013801204e427e8013000e00e400286bd0d9d00e62948012806b00244fd8039001200d409c8ced02c625dc67e8406807300240878cec806b002409c816d00ee01c44ed826904da00d405d4013801204e428089db04d209b4009862b017600c401ac1cf00222a3a009c071001f08240b64009827e0024009826505ca003c6708cd4801f003c01e84090069003e00482650582212409f8c53000e224402b88f30b9e0d62004c03d027e001c448800f0012300417288bb053a16f466a88f306b204fc0048c0105ca00f445d8cd5053a00fc01e813f00123004202803905ca22ec14e8297089a1ee40b74009807a0024202803911760db2004c26d007a) (ReplayFast.packedGroup 6 0x434172889703fa1a9465e80391a3e188c0958bd705de03544808a4912f60eac44042ef8ad60efc17f42e585ce23ac177806510d2240439c82e485ff026444042ef87060bbc475850111e6133c35280390292064445a87cf07620194480814d111a13ac0c981151102301c3b642ef85ce07fc0b4836d034e03d468f42e78a5223aa172cd1f06d90b76099816885630ac401c42db820e258a16ac297053201dc01f42d38d3a2f2a163c92b00710b061ff84030b550ade10582a585ce00e2053c0a717d10a763a887550dae1b9c00d8ae6852b13c400e8a7281ab1b1c06a4293813a1f82148c4c5085e1b2a048c35f07060ea40484279898600e2134c5290fd9098e34a8c3b08ed097633582f30cc900a62628028837b14b41d5835f0d360e2404c851f037909560378ca8848f1b1449a412982422ecc0944227802e003400a840684471fbc01988e4843b231c14c41b5836a06cc483421996fe0c841d8861510fa1b9c29285370ec1084e1d883ea841f1314361857a805307dc01441f18a3e0534296887e83df14841a641e985de0aaa0f3c10101f6210a0ecc0fb066d07362568580827f0d2401c4137843208ea091c54f0db22ecc37940f1898a16844de8409085e115a040c69b04fe02043fe80f1139a0eac01c40818d36185c40180810fae1abc1d58039101a14a409188170d8e0dda040c80d072614a4040896306d200e2040c0f9020e043c3c5823f0102201c20682fc8103082c1b78077006204fc05581370e3e203c3638125010104fe44f83f9052e1b1c503402f8baa04fc188802f046a0e3412a8286805f07c4206802f027e0c440e681e716fe07bc1c18860839b0ec41f6413f83e2102c1fe85870baa35dc09f85a70b5210cc21a821d03b21c840e6820f0c460ec44ea887f046209720ecc5d503e2161c09f85a70866102c1fe8d770446084c3918727044e1d8410781d903d21b8a113c587044d084e2ea85871aee07c41fe840b027e169c1118435043a16a420882130d26144439d82278c2618044de82c90c29088e28986970e75087618d838d0bb1084e10e87c104b904fe2d981f107fa102c09f420f8a1e15c20e6c1d903d21bca09fcc350762147c11081cc805f07c420583fd0b0e17546bb842118aa169c26a82f919de188c43f83b1137a00bc1188723027d07c62c385d50c4616620f7c7ed001220aa076c1f301d9077e25a866a83bb13fc2ac81ed0e91058e0eb8162837b1dc4556419b8a0a082c0b7418d87122bc4211820f0ea103fe07f87a08313161435e857c82e7171c3984163823a35442a381bc804b105c012801f02ad05762628680807300e442341538cca0bcc19740579096174201cc03901f228bc02b40e18d2e1a643ad40878d1a134c0974057810e20642eb805700721e740a9852107de14c42948535109e1fec07087db020203ec03c415389be00e2097cd750ddd006e00d80230515037629880dc80af021c40c8057107503762c3859918ae1a9c04d86ee80af175c29085290a6200e426f883d0f3a015c35685a117162dac01180dd1125015e3ce883d00ae20dc1c385d70a6a00cc01c80dd0dde315c00d82370d1e0a3c19387c503bd037602b8837070e00e41b1808b81ce0dd2043c039010e14d420c883b04fe03e43fd836d08d203e402b8837107a14a40ff8193149220e2043c03901f2021c26f8a2f07dd021e1f2815c80c714a436440398a5214d4031808b00720374428869507ca021c4278057106e20f43ce87fb025e1f6c09183b70a62148439f87410dc2162417e81730e2d04be045806303ba021c427810d06ba063417e412b913e0a54097412386be0bfa06ec6c7077e20e43a483ad164e1fea064c66702c6199201cc5350072018c043884f0192148413f883d0ff60db408481110efa085411085310d5e173c17e875b13be105438e823a819308ac2ed408b810e213c031803900ae20dc41e879d10760e0c21b84190ff607fc045835d02a5021e0438851019201bc41d40c980c60774364834f07f1021e09181b101ba21243618057106e021c3ed812b05c1021e09186c30e92132c04385050191048e06e88490d86106429a895d0ff6089c0c640dd8d86156406e84190a0214d42bf81ff0ff5037636180dd0193210401c8c8c80c7032442780390a5214d43fd806302462144361822702a7323442041238a5214d43fd80630292032442780e1013a20ea070c1ff0d920b72031c03900ae20dc40c85350ff614a4064884f0fb610641028001077e21444db819b00c5032602b883710320e1c01c883d0f3a177429485350ff603843ed84190066081400083930246183c49b83b70e821cf4064811d02a60dd402a836106c61b4a064c55f0dee19ac5ed80c902ad048e01c85350a62148441e846b0e860e4c01983b7136e0efc42840e18072015c41b88190a6a1fec29485310a42177441e879d03fe32344ca82fd16d6210426c8505021a03843ad889302e6069c0b88a7f01dd038640c85dd18a22c6201cc6170c2200e204dc363013500e642780e10fb620f43ce80390a62027441d81231032175c53e85290d92082c0b58841031a288c26986ee82d713140f841238072038404e883b0fb6255442785290d92082c1fc40398a521a9c3ce883d00ae20dc428816b0a4214c43ad81730ec203843ed8189107214d43fd81df022a)))) (q (q (q (ReplayFast.packedGroup 6 0x5430b8814802b07d43eb865d0c1603541f288030f2a17042c386230c22188409f801506b20db43fc822b048609041c8890315f61e2c40380e503961a5435a869f0c621b240ae40158fae17042c3865d07ca200c3ca852101a208ac0ee8243002a1fe4089839101ca072a068c13f01a2091a0fac60b0c460df409f81f5020e1e2c12082e3055e22ac123c529054907d61be80d506b20db43fc822b04821e2c16c87fd0c8203043ff880f15f607d4099880707ea17c424240d5902e14a406a83c50ff9035612380d50ff1091e12387d70d8e200c3ca8641039a1ffc0d88372848f091c40a86c70416065412cc61f01320efc3ff4247877e1d241e287ff041a1ff434d82a506be17042c386230e2e166202ac3b10c85011e09486c5027e011c02a8895048e0efc1f28749070a197405e852f100e1ffc3ca8d2112e6279c0534055877e05243a480bd00aa14bc11b87ff10060d7c3f84055877e1eb2023c13f02521b141f2865d0b8a011c12c8055008109663188257070a09fc32e843100c213c42278bd305e6029c3418c83017a133202ac0470b96171432e8054808f011c578405587ca0e144ec838504ae331c160868f06c216ac02a8bd3051a0bcc14e80a70846048463c405584ae1a3c2d58361070a331c160828509460a52020c5cb04ae0b041c2809f0516030c143804100aa0ccc15c8ba90e6904a66578259019e20d409688990d92175c1c888b90fa6233443588ed02521034030853112060c0c377418d8bae0e440c6825705e9068e2048974825300cc44c86c9040a068c1c888b90fa604a423141a3806622641c888b90fa6073401b8bed1105046e08d81a2824f049c1ba437f86fe24321f6c7e700662302009c0ab0d4617cc0098c3087cf0f1465786c887c3067c419400d802e00321eec5c10b9e02bc00c43db8bae103437743d990aa218401987dc802b10542d7400d802a00341e0c65b0fc90e9e29a83a58802200216dc3a9189100e616d8038811b023401c41ab835600e201bc03700710e6e4a28038872b23a401c438b894200e20fac1f5007102be057803881a3034401c437d9a0a00e20c5c18b00710cd619a803886f7127c01c43798e2a00e21bbc64d00710dce29f8038858b0b1449042bd858a0af2198c33100710dc637a803881470b140514319858a0c621b5c6a5007107ae0f5803886b3258c01c434d98e200e21a5c9fd00710d2654e8038868f311c01c4195832a00e21a2c84500710d0e1628b6e8683202c01c4339858a2ad219bc6df00710c8e4c980388643260401c431192ae00e2044c08900710abe157803885ff0d2c01c42fb867200e2047c08f00710ad615a803885d70d0401c42e9925a00e2173c2e90071025604a803885c70b8c01c42e585d600e2165c625007109263138038848b091401c423d847a00e2120c2410071090e124803884670d0c01c422d868a00e20eec243007100761a38038803323ac00e8018830b082c24286b7098e14ec2be408793b22bfc08a8ad506e1006629487f50032225c03280871201056616580990559021e0cf8833116a061c01c808710d2064c4408535102a07fc0c24087833e20cc0c380390a6a205408685ac80331fd4294801910d208b410580390a6a0e5440a40198fea077448086950a62067c41985d7116a0e1c11986230c2200e468282e50032315c347858702b100660cf8833116a1f3c377808701ca03e400c836c85cb18440cf8833116a1f3c20a85910136148444982bb86c22eb2119c19f10660e1c45a8535102a32f411589bd0b36300c2c4815883bb082c3638195079200e417f88c903ba23cc08f8748818f016c5bd401d91d628dc4758033112e00744348233007212841e2856b018e225c10282bb007108ce0198897045b08b41d583b9110108b60cf87691065072e2e5873b11261cd412885a901860a1c04f8332818f23ac01988970292067c4198535102a345c10282fb0001021e04384e0803b23ac0cf8833116a1f3c0e585cb003a103406e401d8f9e22d40cf8833039a0e4412b85cb198e17144ec890d06f20d842d58121023a108c14a875105e61b5c0198d0b003a031c05341cd8722095c2e585c5039a08b414580c3013e015415c8afe845b095c6638233045a1b5c3a8890d06f216ac0908422839b173457f41cb91d600cc44b819f106605240e58815039a0b9c1028001030a0b9401c42ff833e20cc177c62310e90b96298819f106624041c888b50bae1dcc37c868f02b10736475819f10660e440e688f30066225c1728a12839b23ac0cf88330396205417788c900c22594019889705ce0814363855905fe103c0e68442860703ec51a42ff8066225c172819f106622d43f880bd0e910b961af82e485df00cc44b819f10660e4445a87cf086204a4479852903bb1b1c0ee412982420e04529836106c6109409487511476015436b42e5877e220215fc2bf0aa908764c38038833f067c40a81cb8a6a23aa0cfc2e50fea0bbc4758529040a072c0cf836d1492347a0cfc205039631cc01c862311d60afc24280f91a2e0dac646819f1191072e17f83e505ca1fd44408303007225544b182431a2e04240888c0d093a0f8c4348a810396073c1c4835f1426326410e88f3049a111c03d895686070bfc643890085ff0b943fa88eb0066225c29480d485df225c01988ea85cb) (ReplayFast.packedGroup 6 0x1fdc1f388d080ff01fc32e8081014b14d40014081871600dc2b5820500020d14182407f8c4602641dc888280cb0a245ed84b880c7186c11a8355013e1be45b5877f04c1000e001880c8077122446283b10c29005628f8ba50f99000e00a803b00c61ffc00188011abe0e0c06a8816800701943eb80630ffe00ec00a80030c2e0ee43fe83870ff20204052807f047e15dc0188806814b020403187ff00ca1f5c01d800307721ff41c387f9057e0054083803906da08ac56d880709ce01dc14f83f70255020603187ff00ca1f5c01d800307721ff41c387f9057e005432e826b04ce22ac03f810706da08ac1df856b00722b6c1ae880680ff00ec03187ff00ca1f5c1dc87fd070e34a4696406580c61ffc01d80330712034440040638a5200ec00a80630ffa0e0c1c380811001018e031881700ca1f5c01983c51001019603188170d36005403282db1399019603f80a480c7005432e8065100200ec03187fd070e020604087f880c700ec00180b90ff20e443eb8063101e01644ed8107021e319a05cc0150cba0194040880080c7005432e80651002200c3ca81c28077005432e88030f2a00ec03288010a52185c05c87fd0062201c031850511aa070c4074063802a197401d80651002173c30b804f0a42018c3ff80810ff214a4598853110061e543eb8001168e07440f040b9802a00ec29080630ffe14a4298880301820d7c1ad406380c6005432e803b00ca200c1c980b90a62185c6078529076e14843a087530dc22e2c31a8b17081a199406584b8807714a440b806301ae200401987d701ba1ffc001837d01c21fe40ee83790075038601987d7002a185c01888070a0a173c194866b095a0f440fb818881bb035c4008ba10029035e00a83bf0ffe018c29480a501021fe40d88000814b1b1c105819480c700541b487ff00c600cc40080a5077e205a052c01506d21ffc0318033100202e405280d187721ff205cc5cf0029029606080150c3e148429889b70a52200c05282cd18060d6a052c0c1101e018c00a861f0a52000c4018795165219ac31a84ad014a1fe4018804f100e0bf427f842909ce2982052c5210a621d6c4f6836306b5018e00a87d700c6205c0a5880100ff096400a4063802a0da43ff861f0a5200c440380150a0a197403288010d2a0612027c0f909be146c1b640318b9e27e46428c8a802b00c440080330fae000c40a80150ff213d4401806f102e03ac29487fd0d86064c3ff88d70eda132c0df403b8f4e1e2a018c003102a00543fc84f5069e00c440b804d0d8a1a0c3a48529099500c600a87f9102a000c01887fd0182203c01d87d70a52082c28085df01ae1e2c08382dc807714a440a80310ffa00543fc834f000613d469c804f00761ffa027c6c90d06132c242403b8712000c34a8815002a1fe427a8856806300543fc88150a52029200ac815002a0e341c8838710021f5c3fe806311a100562eb8015102a000c40187950a5200c40e8820b05221f5c3e5880680631b2401886c907f100c62eb83e5027e1ee432183ab0611005640a8801000601bc40b85d700aa005403f852906ee013436188d70eda155c13c8ac4802b2054037881700661f5c3ca852907d20c54193888d0f8a26c440786c30a0215644e5857e801f047c05d40038a52000c00a880100661f5c4018795001e203c02580b90ffa0e0c09280d1009e1abc29085310d161a5c093803b1362045406e87f9006a00c440a81d1105e0fc206ec38313b1034600a8801076200cc3eb800f101e02e43fe8125102e000c50d87ff099e200c3ca837d0b82161c4de882704561aac1b686930136041c1b0878b08ea0ad413f822907a209ea05cc015100201bc40b800314360f3c3ff404f802a200403780031006201c25d80b914a61abc29081bb0a621a5c01d400f8006265c00a880100661f5c28084e30006200c3ca800f0ffa0e0c50d87ff01a20ec406e80e501c21fe40f58a6d009e0df42c389bd104e1e2c04d821508e9039629d85591482205a070c5cb0706021a06ec68b0d2a205c1e881f701ba27643fc40dd806204541ba40d1802a200400180330fae138c00787fd0706286c3ff84310a02200c03786af102e14c434380e10ab2083c3a58a6d102a108c2e3814b0b56093412b87f908d206ac16a400f8012002c00789da80071ab431185210a6214a400a880100de205c01987d71006000c1c683830ff21ff400481dd07aa0f5c0fb80bb066a01c414b824d023e201c0e080b9075e16340dd803a8007161c35380d10ffe148429880a100061a441b280dd082a1384011897481bb148429888030f2a18444494003802a200440180030e21034600a880100de205c06880d5879e1ff2068c60b002a200401987d710061e5406887f903ba0db430b837d020e20543c5822d043903461c1806f0b96171429885210bea1cec3c0861701ba34cc324401581a2005406a86950a52082c4bd83ab15ee1ffc40a86c90675034600a80d50d2a14a410582a515ee205200ac01501aa1a5440187950fae03443fe80c101ca17042c389bd0b86166404d8827031a136423a83610d25039606a80150d2a1f5c06887fd0d5e200c3ca83ab039a1ffc3fc89bd0b860eec1de822b100e30e40e2881481a303441dc87fe81a3005406a86950f2a17042c380a10b3214c420a84d90a421f1c31f86b4802b)) (q (ReplayFast.packedGroup 6 0x5b61eb803682bf0efc01b415d878a00da0adc6bd006d056632a8036809b013401b414b879e00da09cc6c5006d04b65a781ee807b2d3c01e410596160412009c351002504ae0ac82aa82070e1c081411f8b0e209a087c6c9063903b61fe88c480ff175c03f40eb8ba612c2014c505005102760cf8adc80df0e3c04e4011871a004200ac06f0029027e00a888e813b0e2442a408d9042064c40e40818706125a038c2f715a501ae0768002807f155c01b403b8d42027c35a402f8eda00da00ac015005e061c415402f805e21841c1803f0032005404e8037000a0204361402f807e006404e8037065a005445285c100d600bc1d886230eea275428f8027007501ae01f8019013a00dc3618004807f027401b801502960e0c43083b1007d00561f2811f0fda005400c806b00060014086858303fe2e84075406b802a006404e8037114a1efc15183b310c200fe5cf82a6802b027401b80150006001429786c2802b00fc415838d013a00dc45287bf000a1b0c482887914360ea4310861116962b3c00a403f823e1fb4096803f0032027401b8039011a21841c1806b06d6000c095809d006e043c038876c8257027401b8879000a249c361410f845a08f4150809d006e000c00286c30ce6249c10e887880d70064116879700d6091414b830704f902361168587001204e43cb806b048a0a5c046824d0382230201fc11f0fda04b401c809d006e0f9432e812b10c204e43cb8005021e160c5318073007e0d1a09cc23d04ca1d1c6298334825b047c3f6809d006e04b443088a502b601ac01c813882b7027401b812d10c204ac00c84f5064104e63cb8379032621e2095c8a50f7e04aa096c26d14c63004055807106960cc43cb412b86d60a8c0014129836e256208fc11f003204a45d088788253006404e8037114a1efc1e7886105460b1a08fc005013a00dc361852f0006047c4828878823f001404e80370d860ea448d409d986a0f9435880050d9a1974367811f0139049624184870b41027643c83a911ce02740a4824b013a0f9400286b10d9a197443c83a9114a1efc1f5826303c607543998b12823f006400286c3006e027448283a10005044e361803681d70e5443c40e58ab200da06fc0df06f1038638c86b481bf037c0c582eb044a087206fc2b5077609ec11440738a0a01ca06ec1ad000501ce039820902dd035e2da83070165035636486571051033e16b860881970cdc47080ba818b194401b40c18652357c1438037049a1eca056c8e502422182052c5890c26166a042c31b0686225a040c8610f7e22940f8406786be15443bb870b0e7605d45af405f8102207a008c82b0e6e352401b8011079e2072008c3e505361cdc0628003002235240af8037021a298c0a2837080231cdc1f2829b00be0b640088067021a20ac0018d49006e298c0568085105a04e40b6852b03ed021602f84e300960f9414d806710561cdc16c8d49006e298c086800301f200444fa85611049019e41583e505361cdc676882d00ce2094473805f0b821e640ce40678e6e017c1f2829b05b200440b78067194607fa033c36d0e6e239c01b83e50536017c16c8ced009600440b7800b0456019c1ea81f680cf0f9410880df03461162008c05f0e6e0f9414d800b00ce0214052801119da20ac0868d49000600dc2958206814b20b402f83e505361cdc0058067010a3374412408580da2974137878280cf019c02f85c107ca0a6c39b89db105a0e3c04e88250f32067441540678e6e0f9414d838f00e6021202fc73707ca0a6c00580670182017c52e827518021e0c18585e70896053a02fc0c100ce1cdc1f2829b19fa1e0c3e88273022a04e4416805f021a20ac00184cf1a9200dc531884d0d761afc295839880bf1cdc1f2829b19fa357439b83e5053633f40b781d101821e0c3e8813904e60e3c0528a6300be0f3c0fd83e106722b22060c38f014a0f9414d810f00ce01b40b780cb0e6d019e39b83e505360e3c03380c1014a032e53181fb0006031629a882a81831cdc0b787af02da043c3c18139105609cc2158d49018a00da033c737071e019c042ca630149019e39b83e505360e3c033808511be33b4098842b0f0609cc06280a5813a00da042c10702b61f443c1407f80fe095401b83cf07620af203fc737103601fc040c033105501fe1d883eb029a188c3cc88210d5e086434581b306e90086010803680ef07fc001405591b605a2024c1e517b6055a007c50500ee2ff40074037819e00dc44c807f0fee012402a886a80ff00dc096889880ab23b445c80cf106a175c01b88990326220c02a8084806f033c41a8037119623b4177807f0c2e240409487f70a520ada03fc037119623b420680cf106a175c45c87d304361684001822b197a030201bc8ed014a020444c80cf106a01fc04088ed019e20d401b85d70c46248c34782350b4221ac1c388991172105429480cb0fee034606387f0819708140678835021a14140cd816900a2236c14786c9134500de44c88ed018200dc1208cbd014900de060837d11da2b5c3c288dd000600dc0fe8529034e141454640c191da14a406080370149030647680cf106a000429a80b9840a000a03fc07f11d9020604088ed019e00cc3fb804910d622e40c98883010b32bc05280330fee0f9404281ff069902060678187106901fe03f89010252) (ReplayFast.packedGroup 6 0x27c29a806280f3173c30b82fd03ce1662011c5210a62008a031c09f001601661d28358806f01dc086835c805710bc058400b801600a629a809e802302d4014400b801600ac008881e8057027c0058011006e225c089829b00ee056c177802a806f027c00580110536043429380770056085c3b48889014614140d3817b047900ae00580110536149c03b837d021a06941b685050205002e005802b00be1f62015c02b030e002c3f0802b006e044c31185d7046a027c492804d05de2224262842f0d060c342f24037910a021444b809f0bae08d45948623137a300c031890301a100ae0058037013e00cc02c87f5005607440e581c50176068c66587de805700040f18195005e0cdc04484cb0006038c06e80f300560f0202cc0330c2e286c3ef802f011207140f1800301ba03cc08883c0806f002c02c81130fc200dc0e581c5017605640d1886d043205d444883d906be0e0202cc00b112e027c3f088850f52008411583a706d900de00081e303de00ba010c5d70c2e14845b5853112060fbc58c89d50c32137c3b088930e8a0edc1c9800103a2072c0e28157170602ec02d82ed0de5006e2068774801702cc005807f021a28bc1d882f08017027c05980770036008428280371146002a01bc11302a9002e03b810d145e04344de80371036002c1b6824508d100de0e4808c8043006c3cc8821016620942ea85310a4201e408980230c160434010808d1036002c02c8207009a00dc1cd857301b1008e20685d5191a1684011859880f3103429085d51042006445189f90ba20bf4011cb8b0046162c36a871b0475006e05980770182044c0b5810d145e043432e807702ce182c30886210116008400d885b001605d4067401b8c42184408685d700ee05242068afb13ee14842ce868f0d0e100c2c5873b08d61ab43a887210eca1cbc0d383e902e20c5419381e904c212f41ce801b08761e9403c8427111a039c4d8402182260084017844f09960bfc342408b841e073c045889b032621ca045c5d706de1974206859d0a421a3c201873b13ae1d443b2808b07d20c54193817d06fe12f409382830879073e0898021005e113c5384167937a00840b38a1b10e5059e2eb8cb68043013408981a303c6052c1bb802f04ee008413c8210818302cc03b801902ce14140868a2f0c2e0ca42eb89bd01ba286c3358089012a12b42be853b0362039401f80bb034621ec5638b1f083e03020b3c10d145e185c06e8a1b011235140178872819f089c06e40b3903e02cc16f809f00ee033c08987c902b705ac44440cf80ee225c10b88890a0a03ac256858502b615f2059c81f00ee027c0598897022605ac08680771112087c067885506fa0db4081c2410f3e1ebc06e808900f9033e3058889081a044c40f85d7110a1ea403b836f0d4e03740d38089012a023c03e81670a0210ac0678593046e026c09740cf86de044c40f8103019e008456f41678afe059c0728ab08117148429886ad081a175c66b8c8d0b3208dc347808b108502ce03b809f021a185c10b80b30d5e1a6c43681c981ba068c0ca82268167175c30b810d111214140d2885516d6265444287a900ee148429886ab01ba069c04480b30b0e171404d8633112502ce4448505034a07c442a88890a0a22143d4889115620d5c0b3853b0afa12b422984450cca18c405981c7060e02ea0d2c8df06fa0db409882410f3d066e1858195017500a60d8802881eb0fe40c4834081b703d40e4857c81b3073c03b803f02ea02ec04480db15120692016c0d900590156105850500aa066a0c0c75b03020c3c1298cc713d9083e318820e82a3041459f815084ab1a5464a86b4820314d4298835f115a32640348aad09f625cc066824f02320b4c096810100e207d20d7c1b309ce06ba125c37b03861ef2123c20d161d091660087af04ea297211ec16f02ea2972113c089017506ae086836c829f286c30b8869116a064a067c1ab019e053a10ec23f1a95086607280368423089c0a7420f8b8a0132103c82d033a20920b2c189030a02ea0a3c16f02ca14040a3406f80de34bc3f0400d801a2b7a100c20b07f20cfc10084aa840b080c14d839101aa206a101c38707121f62100c1cf00520434620836c83ff02e41fc41fd8b6a16c452280ba83f70be44d9875883eb1a841cf8b3b0d6d046e02688d28007022400140f1910a1ea42eb82351206029406388970ee6188c677853119ae1484444873b108603c43a8811b1121031e11a85d70722031c481861b15b60c7c1aa80eb13be2dac09284b90cd21d9c59f8b830db907ce29d81150ead07c621480e509e507be0f081eb81120372065c1cb038a032a0f1c2b50316060c1d1410b82fe1e7a036c06d021605ba03ac075098e022407140ff990203fa0f0c11102121e7a0eac41f0852242c44841cd867a129a0d4c2cb0735064652288e2812f064404b40038352000a0d2c1a50005069e0d38002839707cc00141c58406000a044c0890005023e04780028217042c00141118222000a0e1c201000507060fe800282130424001410d821a000a04ac0950005060e0c1800282f705ec001417982f2000a0bfc17f000506fe358856a836f1ac41ef41b38d620f8a01bc6c1006d06c62ae8036835b1b1c01b41ab8ab600da0d1c3d1006d06561e9803683130f2401b4185878e00da0bac3d5006d))) (q (q (ReplayFast.packedGroup 6 0x1c1f285290012042408888a50f7e1e5c2ef85c1028a21e41dc87630712058c01640078a52008c003804907ca32a43f688a510560704026876307721fa443c404d846a002434a86230d5e0e1c1d589bd0a3e14b40528b6b01ba11ac07080830e5e0a1c16782530559001e024836d045600243f68ce7000e21644728133060203dc242817911f216ec0d94049821a1fb2023c13d085500fe06681f3155900f637088930e1e05dc551402f93ce13ec34f8758805b188c00489b70a5a147c04c86950a52161c47c811f0b3208c416480250dc21cec07688930e1e331c08c817704b6017440240258c7e1802004c0090a5e0244004803d005a015401f80250a5205744304025804a14a4023802f10f1011e1b785d70722185c28f8d570e060d7c4f389730a5a275c3e68a2f163100962eb83910c2e355c07c810902221fcc58585290f2e078c43c8641004a018451d86fa807f00b40408091001200f40168055008e0062017c08b005d00f6004852f001200b40488055009a004c1f086170a52355c28f83e50f7e20ac01e835901f20424088879702ba045c1c481570092014418882670b0e00fa048c0090a5e002402a802d04d204340e080dd0112059203ac7ed00c620aa012c5cf0722185c34d852d0e06147c5b58529004a08dc0488075062e24dc333889305ee0d9c1cf80e91a6102460f2856f04ba01d63e686f3117e2e2a01ec1d703ca15bc01e40258c2e173c28f802500ea2c640f2825d0f99013609c813f0099022e0e181ea810b300c2cd89d7108502061f2815d0ec501d62b7802480ab002401681450a52057c43c404d87f2070c0b2404b89ce02a201fc9090fe60cbc0b9403d82a619aa012c51f0b42166c29685890e9a0092016c009004714a404f40138b9e0272007c08900061e2406e40098012059400781ad048d003e00780130012188c04c815f1039003e007801300460f840168009035a059410688bc806b13fc416402d805a0022011c009005a185c41081ad02be05740b2881d10360d7c05b882d000a008c41284ff03d900b629d80e5105a057440d8389166d004e009800e80370eb44e64013829200240b2820d02be0002007c00f001200d40168009035a057400d8012805b003c004802d006b05743ee402d805a0022007c00f001206b400dc5350009003e00780090c46057c00d80990fbd006e004836f035a004a007c009001e057c01687df075a1a6c3ec89cd0fea083c00d818503f1006e0d6818900360592016c1ad041603d200dc4cb04f206a42c0803f15b1004e05c810d06da07fc02a82c5188200b40a3400f801206b40c4834103fd002e0c7822505c9002601a809f001601d4004801b07da003c07284ff002600cc0a581450fbd004e01987dd0026067c08980b280270ec4040400f806a002404f80750066002c00d83ed0762088c0078175010a067c08984c5009a012c0098535007a02ea026c26d009a314c0e64085939a1a6c067400f8066006c1d886230f221f8c3ee806f0a6a14c40a6856304421484109846b0e9622340da872f163e222c0be8425017e23e416882310255002603a809f0016003c28080e5006a006c004819f0226034405a80b3028a21ca004c0350036002c00783b10c46138c004808b0b9e216c3da889b13aa0a8c008c22b0355003e01a800b0762004400d817503ee003c0cf811302d610ac0698084801f05d44e6800f0d36052c43940118122067c089801100360ec401988c30f6a226c69d8535021a05342b1836d111a1d2c1158b1f11f2109200dc5d5003502461d8853500ee04341ae80910102216a048c5cf003501d601a809f001602bc07280c100ea02440cf811302da05d405d84cb0a6a01ac2c04091818200d404f8033001602bc03a865d03ba05b40ba8335017614d4035808906b20b940888109044a1f940f1818f000501d604f80330f221f8c13f87dd00de03140cf809102261f7c05a8219017a18c402685c10b0e16a412d807507660fac0e9817c8183030400540d1841223da059c4c50af502be04f8033015e044c0cf80b30c2e286c3ef814b018b00cc3c887e30fba0a8c03a40af813e00cc060879104460314068819f045a07741ee80af033a0fb445b85e9098a314c341863102c1034601986171436033e0a587de818b027c29a807580661f8c3c887dd03ba09fc03a819f012208b43ef802f038a022409d82e507da182c011407580661f8c13f865d0c2e053c01187df07da00bc0e2823300e90306059809e801f07dc0078008816714d4031c1dd035500d601a806302960c6201ec1cb03620b8201ac09f0a6a018c311800b006a1f840378855013e02cc44487a90182044c04c819f10da173c2988521009e01e426c80c511220484553854d007a033c08240c581ca13fc062857d039607140d180ba819f18dc18940c5898e00ba060c063006a1f8442a809f0166222431180c11122188c04c8aa710da14ec0d181950176071426385808183039427f80c1016a026443640c1838a0d4a059c7a9016310342ea86230a42335c64685990472076201ac09f001602c404f800b011602ca008c4c5006a012c00881fd039902d60cd82188167027c29a809f1112085c44b80630c46002c059842b0b8613d406240b380ee0394280857e8163044c0cf8217011b2224045c535006d0216136811a80c7) (ReplayFast.packedGroup 6 0xa641338870803b185c2e780091aae1a5459888a704bd006e00d853500520014364886f003a0e1c43083b90a31007600485350052001434a86c910de23ac003801b0bae22943df89cd075a14dc292887916d600e41be83b910c23204019803d04560db40838797003a11c40c54033806e002452082d316ee06ec1ba868f006500e629a8029000a1b2447580090d2a27341d6887910de006c2eb8b6b0fda065c0cc88a501fe0ee4430401b8a6a20ac0148007000a1b24475801b0fda00e437680510f2d014e00381dd01bd01460048695000e273457b83ad06f221e200dc5350052001436488eb00a2002434a838910c20ee400d887880a3002429a8695005222943df80050d9223ac4e68023075a14dc29288790772218424280bd17ca2904169863d171e1cec0dd8d68809b0ee41fa80008097002455b804d0c1a1d6c5b585890d3a026c025404d8e9613e415d86dc809700241698892808b19145f2403d8bae0024640861707de2c642cd873b01da1a3c02986f30cc6290200ec007056a00f417382e3003a025a01ec007044a062a01bc32b03bd009606e81a7011e042a011cc390011007e0038529029214bc03a401384ce0c8a003c023046a001c004865d0026186c1618025006e1fb465b801e806f001c30d865d002600240118d57063e08d41c88093008a0a1a00fc0250012001c32e861b00260b0c011805f096208d44978b6b1aae34ac18f87ed0f22148400f86190e421d941308064804b0024003865d0c36004c161802300be08d449786f916d6355c3b483ab076a0c7c086807701ba020c16782ad0e5e11ac2878a408047001c32e80130c360094011882b0f32208420680610a4214c403c87d88047008c01283e500121a54003865d0026186c1618369139a0ed401887bf0172355c02f88790772218401b87ed0712014407c8109022205443cb811d042a121405e881118321de201bc10d0356012c0d3403386c6015a012c0330046002434a8007006e1e6441587d9139a148429883ab00f2207402f84df004a013441640258012001c0118033006e1a544e683ab103a0ee40118033006e209400480070cba0b0c27f882b0fb21a543cc85310a4201e426f805f004a14d41f2881b0406054408a85b6806f0024003865d0c360b0c1f28695007a23043f6802501fa21843578389076a0eac05c887900be00dc056815101f201460d3836d009705fc673403789ce00da01ec009000e197430d801305860f9434a804b0f6a226c3f38535139a148429883ab00f221cc027805f082a0ee442d8389007a0542025c3e500121a54003865d0026186c02883b50756009407e81170a4214c46ab804f00be0bf420a804b07120544585803d823a046412a8085064a08c401e404b8012001c32e801300a20eac012804f00be1a543c887df00961fbc026c48505a61adc05e86d88097002434a805c807b2c5c01e40338046001c32e80090586012c4128051076a0eac019881c8097008c00480070cba0b0c105804d00a20ed41d581ab0dda0434439823f0ede05fc0d34047837e0012011c023000e085c04f4023808e01b4004829300461a54003809f002a14d43d48889139a14c429080a300be01e426f802500de202413683cb079a012c0358b070286069a037c29300de0f640a8812100ba2242036c0470046002404f80150119011e023881e80c332dc10d801080bf001c004865d0026017a022c045018d017e31e8312803f001c18f823500121974009861b03420e1c06380eb051e1684092801e80bb13fc37f401f97b6007c3b5405192f6002201bc6950d6a18c43294033821a01cc2424025801230e4003c0190c4600243378007004a1b240028037006600240a48007004a00b4102862307ca03543b181450d2a14842988051046a175c1778b6b1206344437c80850f6a1adc55181b9007901464128799016100ce00486b30012001c26280250d9202e4140402d8d920d3c0ff4025813e009401b80330f5202c44444025813e14d401280370012001c01980f100be17a4028805d04da0acc6298191089200b202ec0370066001c02884ff11220024078805f004a17a40a4806f07b20754429405180a2001c0048037006603c402f80250b7601aa028c00700121314233857c804b00dc0048007006603c402f87a9110a1a54311858712f626f405182c9045608c411c85210a620094449809b10aa0f3445b40378c46001c01b86c900a201743ec82350bae01843f38cb700090186003803700c210bc26280090d2a2a5c087406180a2017467787d880bb00240038051006e1b24359820080a3002401b80070d920d3c35981fe806f188c0038009052600dc02e804705be01444448cb7013d0146028809e80bb175c03f881e80a3001c262850500a10156282810d00ee01b467688df02de224408a813502622974267879f0b6a09c4426405180121a54003853500ee2a5c2be4037806e027c0048623002a22242ea8535081a00442d04037800e00a401b404d80121acc01b4007800e0062023cc350011001e2978006805b035c0db40078a52008c003802d07ca002434a8623195222943df882b0722147c296809910f22ccc37c818107721d8a016c007004614a40168a2f11f213d41b683e519ce01343b1880911e2011c2dc404d914a06f443c817f090a070c0d3402d8046)) (q (ReplayFast.packedGroup 6 0xc430800d1056001c00888eb06b2177c24d401180060004004865d008d0036001800b029200041c4800902c6216447287bf07ca001c2eb800d0022095c0c685c509e210c432280a70ad2142c29d808680230f94005800100061efc1c4800d0bae002442c88e50a3e14b4007887906be13ec01f8c99005e07ec460824f0bfa1044013400f8006001c00781c30909002e00880090016000c00087bf0f7a02f40228be5148218fc2968ae88023002c00380030fda21840e080110c8221e402481eb0909002e005800700061fb40e080328017000c003800b00e9004600f80008017000c3f680110006002c430400d800200241c386950bae185c4e68c810a5a2dac28f870300522cd45bb400b800200241c386950382175c0018005009206fc0d5865d001a08ac43c803b09f6002c556400d800e000c1bb80dd034e003404a8183002d004600088590011002e34f8129004217f44a440038a52000600d8001013e02e40038003001e21e2001c00b0006175c00d8001013e02e44528007001200d40d5822b163224bc3ae850f0199002e00d8001013e02e4003800b001f078c24d800c8017000c00d8001006e027a001c0011056006c0038063000220ac0058002801b03740d3808f02fe1e5a005c0070002027c1dc801b005a0d64084811100a61e5a001c0011056027c00382eb003602e4004802d06b2077447581090222008c3cb82670026303414c8003035d000600d8009002a001c005827f0062000400685270356043412082430f3e04c460082d901ee071c13a817f036d0036004801b000201dc018800b002a001c006810d034e05c4007801110d9003e00781830315004600485d70a422dac29887a9110a001c008803b0b42166c601841509be13642c4884301de11ac3b08b410e5e1c9437382ab0186009c4de8260801b00c40048015001a000400d800700ee0072006c03100120054436869500161ea444285d7001a002c2eb800900620054436803b0002006c0868617003201dc0d3802515f6222428284c501b605a2012c01b000201dc0868007034e05c406e8089011e00c430b80190c220024005869504fe0054010885506da0154120807d0f5e1e7a010c0070012326427d81db1291003611b85930b2e0284097400180120054018800d00360004003801d83c6003e0f08024801b00c400480150036002c44280010726003c00c8007038a007412482cb001a060c252401d800e006c035803100120054005888504fe0a6c14985d700020e4c007801905f61ea4481853103a2008444482b105c600e411583cb17ca01041ec400f801214c434a85d7139a185c5b585210051000600580010062002400a800f10aa007400c800b0bae0a4c13f829b10da22143d4801b0a621a8448181d100d60bb40108889007a2dac01585870b32028426f86dd168e055c02d86e2805709d42da802a807b00c40048015001622143d4829304fe0a6c2eb89030a6207440108889003601ac176801d003221b435080070c16184401c858701421bbc2cb803d0a42224a01ec0090d42175c12888a709ba030c2688b470f6100e6262842f019500861ed80fb13e5003e00480310526002c2eb827f053614c400a886d0d42240c3d488850036001c5568c9909f6003c08c824f00e1007600480150062221400585d7052609fc14d886d0f5214c435089030036001c08080211662000411781d10a4201e426f8595168e00740ab80a100b6010a018c00b003600c41c38117007a0ee401c403d801600c4003801b070e045c05c80328073002c00d803781720002018c007003602e40188035854a0062018c0090d2a002c2eb8531003602e400a8617139a355c5b5852100520e5c00d80b9000e00c4019c10d01ba02243de40318012005400d800b0bae1a542988617139a355c5b58521005226540d5804f022e00c41158aad019a2c643828b41009604b2014c0070f36001c004872d05521b82013caad168207d200ec69502a1002e00480150016006c0038059103d003e06680290a2e2522005c01b000e02e400582a507c1002e00d80b9000e173c30b800b00c604340d588210f3211a403088250a0a05a409881331562069a005c01d0cba002434a801b017200cc00587d90772000a005c01b0172001c0048695003a00cc30b85cf0cba00544e685210a6200c4013804f076e30141c98b3109b2229c00188250f32185c2e780091aae006c05c80070f7a290416980bd098e003c09180350af9000e00382eb06b2077408487bd078602240058002806719740038009022e0e2410182eb06b2077408481110fca014c60681b3015600cc188829900f62bdc2734033801209345558266803b185c003801b01720074031810d035600c441281a708d2141449c401d8012005434a89cd000e006c2e786170a4214c401383b7003a00c402780330fb21f9c01180fc806700242e78b310c2e355c00a800716162d1c064814119290076004801500360072014c06912e62ab406684fb0232019a00ec0090d2a273400385cf0c2e14842988027076e0e4c00e8116804f355c00380090e7e1d0438e86e10b122c645c586350c02009c09b401d8c2e001c018801d0fb21f7c3f382eb03ba008c64c84e714d500762e78007009e185c0188b0b05fa008c20a84d9003a207443982eb06b2077427381090222) (q (ReplayFast.packedGroup 2 0x27c00188a50006001c415800d0006001400581490099001e00680070002002412581bf000e092c1dc82eb00060d640ee811102121e5c132821d0f7a0d2411482af0ce60224174400d8016000400480070006218442c838911ca003441582eb00220774007887919322ab4066824d022a14ec32782988023) (ReplayFast.packedGroup 0 0x614bc00040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288038 : (runProg 6 (evenMask 217) (s2288038,get4 s2288038 0) p2288038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h46 h50 h59 h60 h62 h64 h90 h92 h94 h95 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u26 := (R u90 Z1288 90)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3965,(R u1 Z10 1),(R u1 Z10 1)⟩,Z798,(R u37 (R u1 Z1677 1) 37),(R Z2722 u181 181)⟩,⟨⟨Z192,Z4061,Z192,Z192⟩,Z973,Z1905,Z2909⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,(R u71 Z1167 71),Z2256,Z3424⟩,⟨Z632,Z1400,(R Z2485 u110 110),Z3820⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z830 1),Z1773,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u7 Z311 7),Z4083,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z3118 57)⟩,⟨Z503,Z1196,(R u62 (R u46 Z2335 46) 62),Z3500⟩,⟨Z689,(R u95 Z1487 95),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 Z895 90),(R (R Z1843 u44 44) u164 164),Z2819⟩,⟨⟨(R u7 Z339 7),(R Z4105 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1073 u69 69),Z2051,(R (R Z3258 u123 123) u125 125)⟩,⟨Z540,Z1219,Z2386,Z3602⟩,⟨(R u71 Z736 71),(R u95 Z1584 95),(R u60 (R u50 Z2649 50) 60),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z161,(R Z4041 u106 106),Z161,Z161⟩,Z943,Z1870,Z2863⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1123 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3324⟩,⟨Z581,(R u57 Z1250 57),Z2421,Z3670⟩,⟨Z774,(R u95 Z1604 95),(R u60 Z2667 60),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,Z1712,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z287,Z4067,Z287,Z287⟩,(R Z993 u148 148),(R u46 (R u37 Z1910 37) 46),(R u57 Z2924 57)⟩,⟨(R u90 Z472 90),(R u71 Z1174 71),(R (R Z2273 u106 106) u124 124),Z3441⟩,⟨Z644,(R u60 Z1404 60),(R u57 (R u50 Z2493 50) 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3989,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z859 u89 89) u113 113),Z1799,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z319 71),Z4087,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),(R u62 Z3167 62)⟩,⟨Z514,Z1200,(R u62 (R u46 Z2341 46) 62),Z3519⟩,⟨(R (R Z702 u94 94) u110 110),(R u62 Z1504 62),(R (R Z2616 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z907 90),Z1853,Z2830⟩,⟨⟨(R u7 Z343 7),Z4110,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1081,Z2056,Z3310⟩,⟨Z546,Z1223,Z2394,Z3632⟩,⟨(R u71 Z746 71),(R u95 Z1589 95),(R u60 Z2655 60),Z3926⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,Z948,(R u37 Z1885 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),(R Z4135 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1127 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨(R Z595 u92 92),(R Z1256 u26 26),Z2434,Z3692⟩,⟨Z778,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2692,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,Z808,(R u50 Z1728 50),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z291,Z4071,Z291,Z291⟩,Z997,(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨(R u90 Z483 90),Z1184,(R u46 (R u37 Z2281 37) 46),Z3449⟩,⟨Z652,(R u60 Z1414 60),(R u50 Z2547 50),Z3895⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u50 Z871 50),Z1818,Z2806⟩,⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1051,Z2026,Z3211⟩,⟨Z522,Z1205,(R u62 (R u46 Z2346 46) 62),Z3525⟩,⟨(R u7 Z707 7),(R u62 Z1515 62),Z2639,Z3913⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z921,Z1862,Z2837⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1100 u150 150),(R u57 Z2070 57),(R (R Z3316 u124 124) u126 126)⟩,⟨(R (R Z569 u44 44) u140 140),Z1227,Z2404,Z3644⟩,⟨Z758,(R u95 Z1594 95),(R u50 Z2659 50),Z3932⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,Z956,(R u101 Z1891 101),Z2895⟩,⟨⟨(R u65 Z415 65),Z4142,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),Z2201,Z3382⟩,⟨Z599,Z1355,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z787,(R (R Z1632 u64 64) u160 160),(R (R Z2699 u114 114) u124 124),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z817 1),(R (R Z1759 u106 106) u114 114),(R u50 Z2765 50)⟩,⟨⟨(R Z296 u69 69),Z4078,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1018 u92 92),(R Z1957 u110 110),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z496,Z1191,(R u101 Z2317 101),Z3475⟩,⟨(R u46 Z671 46),(R (R Z1470 u31 31) u157 157),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 Z883 50),Z1831,Z2811⟩,⟨⟨(R u71 Z332 71),Z4101,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1058,Z2033,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z529,Z1212,(R u46 Z2351 46),Z3551⟩,⟨(R u7 Z720 7),(R u95 Z1580 95),(R (R Z2644 u113 113) u123 123),Z3918⟩⟩,⟨⟨⟨Z157,Z4037,Z157,Z157⟩,Z932,Z1866,Z2856⟩,⟨⟨(R u71 Z366 71),Z4122,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u46 Z2122 46),Z3320⟩,⟨Z573,Z1232,Z2414,Z3663⟩,⟨Z768,(R u95 Z1600 95),(R u50 Z2663 50),Z3940⟩⟩,⟨⟨⟨Z188,(R Z4056 u106 106),Z188,Z188⟩,Z966,(R u101 Z1898 101),Z2902⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,(R u7 Z1148 7),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z626,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2480,Z3753⟩,⟨Z794,(R (R Z1658 u92 92) u94 94),(R u37 Z2710 37),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3966,(R u1 Z15 1),(R u1 Z15 1)⟩,Z799,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101)⟩,⟨⟨Z247,Z4064,Z247,Z247⟩,Z976,(R u37 Z1906 37),Z2910⟩,⟨(R Z465 u26 26),(R u95 (R u71 Z1169 71) 95),Z2258,Z3425⟩,⟨Z635,(R u60 Z1401 60),Z2486,Z3822⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),Z1787,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u7 Z314 7),Z4084,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u57 Z3123 57)⟩,⟨Z505,Z1197,(R u46 Z2336 46),Z3501⟩,⟨(R Z699 u94 94),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2594,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 Z901 90),(R (R Z1844 u44 44) u164 164),Z2821⟩,⟨⟨(R u7 Z340 7),Z4106,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z2053,Z3298⟩,⟨Z541,Z1220,Z2388,Z3603⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1585 95),(R u50 Z2650 50),Z3923⟩⟩,⟨⟨⟨Z163,Z4042,Z163,Z163⟩,Z944,(R u37 Z1876 37),Z2875⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R Z1124 u94 94),Z2170,Z3325⟩,⟨Z583,(R u57 Z1251 57),Z2424,Z3689⟩,⟨Z775,(R u95 Z1605 95),Z2679,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,(R u50 Z1724 50),Z2753⟩,⟨⟨Z288,Z4068,Z288,Z288⟩,(R Z994 u148 148),(R u46 (R u37 Z1913 37) 46),(R u57 Z2925 57)⟩,⟨Z477,(R u95 (R u71 Z1175 71) 95),(R (R Z2275 u106 106) u124 124),Z3443⟩,⟨(R Z647 u69 69),Z1411,(R u57 (R u50 Z2497 50) 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1813,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 Z320 71),Z4088,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R u62 (R u46 Z3168 46) 62)⟩,⟨Z515,Z1201,(R u46 Z2342 46),Z3521⟩,⟨(R (R Z703 u94 94) u110 110),(R u62 Z1509 62),(R (R Z2618 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z913 u114 114),Z1854,Z2832⟩,⟨⟨(R u7 Z344 7),Z4113,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1083,Z2057,(R (R Z3311 u124 124) u126 126)⟩,⟨Z547,Z1224,Z2395,Z3633⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1590 95),(R u60 Z2656 60),Z3929⟩⟩,⟨⟨⟨Z181,Z4049,Z181,Z181⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),(R Z4136 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1128 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨(R Z596 u92 92),(R u122 (R u90 Z1334 90) 122),Z2435,Z3696⟩,⟨Z780,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,(R u50 Z1729 50),(R u50 Z2760 50)⟩,⟨⟨Z292,Z4072,Z292,Z292⟩,Z1000,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z488 u106 106),Z1186,(R u46 (R u37 Z2284 37) 46),Z3469⟩,⟨(R u46 Z656 46),Z1447,(R u50 Z2548 50),Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,Z876,Z1819,Z2807⟩,⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1053,Z2028,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z523,Z1206,(R u46 Z2347 46),Z3545⟩,⟨(R u7 Z710 7),(R u62 Z1516 62),(R (R Z2641 u113 113) u123 123),Z3914⟩⟩,⟨⟨⟨Z153,Z4034,Z153,Z153⟩,Z922,Z1863,Z2839⟩,⟨⟨(R u71 Z363 71),Z4117,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,(R u57 Z2074 57),Z3317⟩,⟨(R (R Z570 u44 44) u140 140),Z1228,Z2406,Z3645⟩,⟨Z761,(R u95 Z1595 95),(R u50 Z2660 50),Z3937⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,Z958,(R u101 Z1892 101),Z2896⟩,⟨⟨(R u65 Z418 65),Z4143,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z611,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2466,Z3745⟩,⟨Z788,(R u95 Z1641 95),Z2700,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z823 1),(R (R Z1762 u106 106) u114 114),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z303 7),Z4079,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1019,Z1958,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z497,Z1193,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3488⟩,⟨Z679,(R (R Z1471 u31 31) u157 157),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z885 u26 26),(R (R Z1839 u44 44) u164 164),Z2813⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4102,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1060,Z2034,(R u95 Z3246 95)⟩,⟨Z531,Z1213,Z2382,Z3560⟩,⟨(R u7 Z723 7),(R u95 Z1581 95),(R (R Z2646 u113 113) u123 123),Z3919⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,Z935,Z1867,Z2858⟩,⟨⟨(R u71 Z367 71),Z4123,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1114,(R u46 Z2124 46),Z3321⟩,⟨Z574,Z1233,Z2415,Z3665⟩,⟨Z769,(R u95 Z1601 95),(R u60 Z2664 60),Z3941⟩⟩,⟨⟨⟨Z189,Z4057,Z189,Z189⟩,Z968,(R u101 Z1899 101),Z2906⟩,⟨⟨Z444,Z4152,Z444,Z444⟩,(R u71 Z1161 71),(R Z2221 u123 123),Z3390⟩,⟨Z628,(R u95 Z1384 95),(R Z2482 u110 110),Z3754⟩,⟨Z795,Z1659,(R u37 Z2712 37),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z800,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101)⟩,⟨⟨Z284,Z4065,Z284,Z284⟩,Z982,(R u46 (R u37 Z1907 37) 46),Z2911⟩,⟨Z467,(R u71 Z1171 71),Z2267,Z3427⟩,⟨Z637,Z1402,(R Z2487 u110 110),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z843 65),Z1788,Z2783⟩,⟨⟨(R u7 Z316 7),(R Z4085 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1025,(R u101 (R u71 Z1988 71) 101),(R u57 Z3124 57)⟩,⟨Z509,Z1198,(R u62 (R u46 Z2339 46) 62),Z3505⟩,⟨(R Z700 u110 110),Z1502,Z2613,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z902,Z1851,Z2824⟩,⟨⟨(R u7 Z341 7),Z4107,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,Z2054,Z3299⟩,⟨Z544,Z1221,Z2389,Z3604⟩,⟨(R u71 Z742 71),(R u95 Z1586 95),(R u50 Z2651 50),Z3924⟩⟩,⟨⟨⟨Z164,Z4043,Z164,Z164⟩,Z945,(R u37 Z1880 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z387,(R Z4132 u106 106),Z387,Z387⟩,Z1125,Z2183,Z3327⟩,⟨(R Z593 u92 92),(R u57 Z1253 57),Z2430,Z3690⟩,⟨Z776,Z1606,Z2680,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3971 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,(R u50 Z1726 50),(R u50 Z2754 50)⟩,⟨⟨Z289,Z4069,Z289,Z289⟩,(R Z995 u148 148),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨(R u90 Z478 90),Z1182,Z2276,Z3445⟩,⟨(R Z649 u69 69),(R u60 Z1412 60),(R u57 Z2499 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,Z1814,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1049 u5 5),Z2011,(R u62 (R u46 Z3178 46) 62)⟩,⟨Z519,Z1202,(R u62 (R u46 Z2343 46) 62),Z3522⟩,⟨(R (R Z704 u94 94) u110 110),(R u62 Z1510 62),(R (R Z2620 u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,Z1858,Z2833⟩,⟨⟨(R Z360 u136 136),(R Z4114 u106 106),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1087,Z2059,(R (R Z3312 u124 124) u126 126)⟩,⟨Z548,Z1225,Z2398,Z3635⟩,⟨(R u71 Z749 71),(R u95 Z1591 95),Z2657,Z3930⟩⟩,⟨⟨⟨Z182,Z4050,Z182,Z182⟩,Z952,(R u101 Z1889 101),Z2888⟩,⟨⟨(R u1 Z402 1),(R Z4139 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353⟩,⟨(R Z597 u92 92),(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),(R u46 Z2439 46),Z3701⟩,⟨Z782,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2695 u114 114) u124 124),(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,(R u50 Z1732 50),(R u62 Z2762 62)⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,Z1008,(R u101 Z1938 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z493,Z1187,(R u46 (R u37 Z2285 37) 46),Z3470⟩,⟨(R u46 Z659 46),Z1452,(R u50 Z2551 50),Z3897⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z877 50),Z1822,Z2808⟩,⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z2030,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z525,Z1209,(R u62 (R u46 Z2348 46) 62),Z3546⟩,⟨(R u7 Z714 7),(R u62 Z1520 62),(R (R Z2642 u113 113) u123 123),Z3915⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,Z924,Z1864,Z2841⟩,⟨⟨(R u71 Z364 71),Z4118,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,(R u57 Z2076 57),Z3318⟩,⟨(R (R Z571 u44 44) u140 140),Z1229,Z2409,Z3651⟩,⟨Z764,(R u95 Z1597 95),(R u60 (R u50 Z2661 50) 60),Z3938⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,Z961,(R u101 Z1895 101),Z2897⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1141 7),(R Z2218 u105 105),Z3385⟩,⟨(R Z621 u5 5),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2468,Z3746⟩,⟨Z790,(R u95 Z1642 95),(R u37 Z2703 37),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z825 1),(R (R Z1763 u106 106) u114 114),(R u62 Z2767 62)⟩,⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57)⟩,⟨Z499,Z1194,(R u46 Z2330 46),Z3491⟩,⟨Z680,(R Z1472 u157 157),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨Z87,Z4003,Z87,Z87⟩,Z891,(R (R Z1840 u44 44) u164 164),Z2815⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,Z1067,Z2035,(R u95 Z3247 95)⟩,⟨Z535,Z1215,Z2383,Z3598⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 Z1582 95),Z2647,Z3920⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,Z938,Z1868,Z2859⟩,⟨⟨(R u71 Z368 71),Z4124,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1115,Z2126,Z3322⟩,⟨Z576,Z1234,Z2418,Z3666⟩,⟨Z770,(R u95 Z1602 95),(R u60 Z2665 60),Z3943⟩⟩,⟨⟨⟨Z190,Z4058,Z190,Z190⟩,Z969,(R u101 Z1901 101),Z2907⟩,⟨⟨Z447,Z4158,Z447,Z447⟩,(R u95 (R u71 Z1163 71) 95),(R (R Z2222 u105 105) u123 123),Z3417⟩,⟨Z629,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2483 u110 110),Z3756⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3968,(R u65 Z19 65),(R u65 Z19 65)⟩,Z801,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101)⟩,⟨⟨Z285,Z4066,Z285,Z285⟩,(R Z992 u148 148),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨(R u90 Z469 90),(R u95 (R u71 Z1172 71) 95),(R (R Z2270 u106 106) u124 124),Z3430⟩,⟨Z641,(R u60 Z1403 60),(R u57 (R u50 Z2490 50) 57),Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),Z1791,Z2795⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4086 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R u62 (R u46 Z3166 46) 62)⟩,⟨Z512,Z1199,(R u46 Z2340 46),Z3506⟩,⟨(R (R Z701 u94 94) u110 110),Z1503,(R (R Z2615 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z904 90),Z1852,Z2829⟩,⟨⟨(R u7 Z342 7),Z4109,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1080,Z2055,Z3300⟩,⟨Z545,Z1222,Z2392,Z3613⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1588 95),(R u60 Z2652 60),Z3925⟩⟩,⟨⟨⟨Z178,Z4045,Z178,Z178⟩,Z947,(R u37 Z1883 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),(R Z4133 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1126 u94 94),Z2188,Z3328⟩,⟨Z594,(R u57 Z1254 57),Z2432,Z3691⟩,⟨Z777,Z1620,Z2683,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,Z1727,(R u62 Z2755 62)⟩,⟨⟨Z290,(R Z4070 u106 106),Z290,Z290⟩,(R Z996 u148 148),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨(R u90 Z480 90),Z1183,(R u46 (R u37 Z2278 37) 46),Z3446⟩,⟨(R Z651 u69 69),(R u60 Z1413 60),(R u57 Z2503 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z868 50),Z1817,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 Z322 71),Z4090,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1050,Z2025,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z520,Z1203,(R u62 (R u46 Z2345 46) 62),Z3524⟩,⟨Z705,Z1514,Z2630,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,Z1861,Z2834⟩,⟨⟨(R u71 Z361 71),(R Z4115 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1099 u150 150),(R u57 Z2067 57),(R (R Z3313 u124 124) u126 126)⟩,⟨Z551,Z1226,Z2401,Z3639⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1592 95),(R u60 (R u50 Z2658 50) 60),Z3931⟩⟩,⟨⟨⟨Z183,Z4051,Z183,Z183⟩,Z954,(R u101 Z1890 101),Z2894⟩,⟨⟨(R Z410 u137 137),Z4140,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1132 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨(R Z598 u92 92),Z1341,(R u46 Z2450 46),Z3703⟩,⟨Z785,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2697 u114 114) u124 124),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3979,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z814 1),Z1734,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R Z295 u69 69),Z4075,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1017 u92 92),(R u101 Z1941 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z494,Z1189,(R u37 Z2291 37),Z3472⟩,⟨(R u46 Z668 46),(R (R Z1469 u31 31) u157 157),(R u50 Z2560 50),Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z880 50),Z1828,Z2810⟩,⟨⟨(R u71 Z331 71),Z4096,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1056,Z2031,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z526,Z1210,(R u62 (R u46 Z2349 46) 62),Z3550⟩,⟨(R u7 Z716 7),(R Z1521 u26 26),(R Z2643 u113 113),Z3916⟩⟩,⟨⟨⟨Z156,Z4036,Z156,Z156⟩,Z926,Z1865,Z2843⟩,⟨⟨(R u71 Z365 71),Z4119,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,Z2086,Z3319⟩,⟨(R (R Z572 u44 44) u140 140),Z1230,Z2411,Z3661⟩,⟨Z765,(R u95 Z1598 95),(R u60 (R u50 Z2662 50) 60),Z3939⟩⟩,⟨⟨⟨Z187,Z4055,Z187,Z187⟩,Z964,(R u101 Z1896 101),Z2901⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4148,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨(R Z623 u5 5),(R (R Z1365 u59 59) u155 155),Z2478,Z3752⟩,⟨Z791,Z1652,(R u37 Z2706 37),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z827 1),Z1765,(R u62 Z2768 62)⟩,⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57)⟩,⟨Z500,Z1195,(R u62 (R u46 Z2332 46) 62),Z3495⟩,⟨Z683,(R (R Z1473 u31 31) u157 157),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R u90 Z892 90),(R (R Z1842 u44 44) u164 164),Z2817⟩,⟨⟨(R u7 Z336 7),Z4104,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),Z2049,(R u95 Z3257 95)⟩,⟨Z538,Z1217,Z2385,Z3601⟩,⟨(R u71 Z733 71),(R u95 Z1583 95),(R u50 Z2648 50),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,Z940,Z1869,Z2862⟩,⟨⟨(R u71 Z369 71),Z4125,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1121,(R u46 Z2135 46),Z3323⟩,⟨Z579,(R u57 Z1248 57),Z2420,Z3668⟩,⟨Z772,(R u95 Z1603 95),Z2666,Z3944⟩⟩,⟨⟨⟨Z191,Z4060,Z191,Z191⟩,Z970,(R u101 (R Z1904 u69 69) 101),Z2908⟩,⟨⟨Z451,Z4161,Z451,Z451⟩,(R u71 Z1165 71),Z2254,Z3420⟩,⟨Z631,Z1399,(R Z2484 u110 110),Z3757⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37),Z3964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
