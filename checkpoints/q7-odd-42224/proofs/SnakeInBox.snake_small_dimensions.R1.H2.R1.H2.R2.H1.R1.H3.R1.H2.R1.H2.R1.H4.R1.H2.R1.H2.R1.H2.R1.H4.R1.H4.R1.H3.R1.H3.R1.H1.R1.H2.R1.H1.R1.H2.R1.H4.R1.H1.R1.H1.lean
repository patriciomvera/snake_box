import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2273791 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (lf 35736342700049) (lf 292768064666468384) (lf 6913024035)) (node (node (lf 86321394720901) (lf 13892812828) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774371) (lf 8560262142083443769480) (lf 16040943787)) (node (node (lf 99516071190661) (lf 116561118134336) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 5704933395) (lf 9445818463007429755056)) (node (lf 10537361555) (lf 855785096552431766) (lf 123709890977949) (lf 1157564758318907584))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 680003) (lf 4353927054535982366758)) (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 468400752277372964) (lf 7315529805) (lf 1957999)) (node (node (lf 30238650327059) (lf 2064451) (lf 30238650327059) (lf 30238650327059)) (lf 8781505959783715651750) (lf 47834326425623) (lf 1040503)) (node (lf 3394471143134332141580) (lf 864792845495992488) (lf 69825498701855) (lf 3195149))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 11208532131) (lf 1630279) (lf 62129454243913)) (node (node (lf 14026940553) (lf 16107536496) (lf 14026940553) (lf 14026940553)) (lf 6789194545579406164104) (lf 647239) (lf 132507192058031)) (node (node (lf 7896026205551422750854) (lf 2064463) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030849705) (lf 119311441764505) (lf 140754468831452)) (node (lf 4228128799) (lf 69823350956087) (lf 8265145767599913156766) (lf 3195163))) (node (node (node (lf 9740205143287027277828) (lf 12080840728) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 774711505958748292) (lf 360328107062231048) (lf 132506789404841)) (node (node (lf 1220629) (lf 17047126142) (lf 1220629) (lf 1220629)) (lf 15772016811) (lf 101553310987325458780586000) (lf 508967238281003056)) (node (node (lf 119307280507017) (lf 131956831289446) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 14967087323) (lf 140754602934462)) (node (lf 12819095703) (lf 12819292335) (lf 141302345490641) (lf 3178813)))) (node (node (node (node (lf 1161964990027153412) (lf 3244369) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 87045020344130017658339344) (lf 141300197744817) (lf 7315431461)) (node (node (lf 112711552868493) (lf 131951865233436) (lf 112711552868493) (lf 112711552868493)) (lf 100617059360931) (lf 876611) (lf 7584194637)) (node (node (lf 117108525670533) (lf 131954281152576) (lf 117108525670533) (lf 117108525670533)) (lf 4228243495) (lf 51132995625029) (lf 974899)) (node (lf 14698111123) (lf 855785096552431766) (lf 123709890863261) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (lf 123705863905425) (lf 1613893) (lf 130857454854342)) (node (node (lf 2214731785) (lf 1474732) (lf 2214731785) (lf 2214731785)) (lf 97318121824421) (lf 7315628109) (lf 69826572574823)) (node (node (lf 10256777031044749778962) (lf 117661166649416) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62126769446959) (lf 531472590289027094) (lf 8523800679)) (node (lf 121506840682651) (lf 864792845361676440) (lf 69825364418591) (lf 3244303))) (node (node (node (lf 1237127) (lf 1105999) (lf 1237127) (lf 1237127)) (lf 1351717) (lf 12027736550504854511682) (lf 57731273269289)) (node (node (lf 7674638256168252833928) (lf 12886376512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034123400) (lf 1695943) (lf 140203773452463)) (node (node (lf 18143619768329) (lf 126458065109076) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833321) (lf 123709622493385) (lf 69827243532351)) (node (lf 6375596059) (lf 69823216672799) (lf 53332690051153) (lf 3309861))) (node (node (node (lf 110510650499205) (lf 116558433779736) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 114912455614601) (lf 131957033582760)) (node (node (lf 46731190542357) (lf 109963377180726) (lf 46731190542357) (lf 46731190542357)) (lf 130304007577771) (lf 132506252353741) (lf 141303419363565)) (node (lf 119309428072601) (lf 101167217803412) (lf 1810525) (lf 141304359002337)) (node (lf 18144022470681) (lf 17114325151) (lf 141302345441489) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 106113677910173) (lf 869299194036617376) (lf 59380205125668)) (node (node (lf 112711552966797) (lf 100066832859176) (lf 112711552966797) (lf 112711552966797)) (lf 8486285992611741450374) (lf 1794253) (lf 139104127639725)) (node (node (lf 7822230220957885309060) (lf 14228676692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819243183) (lf 50583239802948) (lf 811091)) (node (lf 51131384569883) (lf 101717107974297) (lf 8265136760400524181660) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624741008) (lf 4899512325) (lf 1071984270166769830)) (node (node (lf 5436088337) (lf 1597612) (lf 5436088337) (lf 5436088337)) (lf 101716705222823) (lf 15906513101) (lf 69826438324271)) (node (node (lf 118207768879251) (lf 16913072200) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446929) (lf 122609976533143) (lf 7986798647)) (node (lf 121506840682637) (lf 1556634) (lf 123710025195735) (lf 3195157))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 8486466157489704943750) (lf 860233)) (node (node (lf 3422724115) (lf 1474639) (lf 3422724115) (lf 3422724115)) (lf 163834346455083) (lf 53331750395977) (lf 9372026984762097385646)) (node (node (lf 17593863946248) (lf 123159664394326) (lf 17593863946248) (lf 17593863946248)) (lf 106114751733905) (lf 1008925627905638600) (lf 572024230804963390)) (node (lf 3468267126628559306774) (lf 12953575599) (lf 53332622934096) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 11544002588) (lf 92919001391241) (lf 92919001391241)) (lf 56628003282983) (lf 128107132035269) (lf 7449976939)) (node (node (lf 86321931657363) (lf 117659958689846) (lf 86321931657363) (lf 86321931657363)) (lf 130304007577741) (lf 123709085524113) (lf 132507192074417)) (node (lf 7969822190145161576596) (lf 34638307581975) (lf 53332555767885) (lf 141304358772929)) (node (lf 53328528793625) (lf 1581121) (lf 9445746397716005191840) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 9445602264933327044768) (lf 61029808136231)) (node (node (lf 385055) (lf 109962437656616) (lf 385055) (lf 385055)) (lf 22542605918217) (lf 1925339) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 50583239688212) (lf 2072789)) (node (lf 51131384569877) (lf 106115288703145) (lf 69825498701915) (lf 3211529))) (node (node (node (lf 10000375941) (lf 11275395112) (lf 10000375941) (lf 10000375941)) (lf 6644080675) (lf 112713432342661) (lf 860263)) (node (node (lf 11879456909) (lf 14228488276) (lf 11879456909) (lf 11879456909)) (lf 97318121808009) (lf 15906611405) (lf 132507192090855)) (node (node (lf 118209782145171) (lf 14362001487) (lf 118209782145171) (lf 118209782145171)) (lf 97318524526761) (lf 118761685827734) (lf 17249050861)) (node (lf 990879889489084556) (lf 21206900764) (lf 140202833862815) (lf 3211543))) (node (node (node (lf 40133852274697) (lf 17046757502) (lf 40133852274697) (lf 40133852274697)) (lf 95119098552453) (lf 57729796874311) (lf 7584161833)) (node (node (lf 10134659219) (lf 15033860192) (lf 10134659219) (lf 10134659219)) (lf 11611234467) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 119307280507029) (lf 139652339056726) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320616) (lf 6376104027) (lf 141304358756543)) (node (lf 14966595743) (lf 106115691372703) (lf 53332488618016) (lf 3178801))) (node (node (node (lf 6198790635083801870468) (lf 10469531676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10846928735012546469922) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (lf 1062946280693907596) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (lf 1269787) (lf 531454995955236886) (lf 12839366271999406604316) (lf 141303419248833)) (node (lf 53328528777241) (lf 35738221944865) (lf 843875) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (lf 53328528744465) (lf 35738289045536) (lf 7181459491)) (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (lf 100617059377319) (lf 8560262142083443753096) (lf 130857723322538)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (lf 4228259887) (lf 6107619411) (lf 1007735)) (node (lf 14698127515) (lf 104465954168998) (lf 139103053766813) (lf 1157563658807279808))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 811075) (lf 131407277777095)) (node (node (lf 927837191354318982) (lf 126455112319016) (lf 927837191354318982) (lf 927837191354318982)) (lf 468396903785332744) (lf 6241755205) (lf 62129856929895)) (node (node (lf 47832446984211) (lf 2064579) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 52232641372183) (lf 974951)) (node (lf 3394471141484863324172) (lf 864792845495992472) (lf 69825364451415) (lf 3244301))) (node (node (node (lf 13221798021) (lf 1105987) (lf 13221798021) (lf 13221798021)) (lf 11476967587) (lf 56630687899719) (lf 62129454243881)) (node (node (lf 11879587985) (lf 2064556) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034123428) (lf 778319) (lf 140203907735727)) (node (node (lf 1253401) (lf 2064591) (lf 1253401) (lf 1253401)) (lf 132504104607919) (lf 123709622509769) (lf 2089087)) (node (lf 6375612447) (lf 69823350956079) (lf 9371954918371161129118) (lf 3277083))) (node (node (node (lf 9740205152083120300036) (lf 100065759117336) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 810740302977712260) (lf 468414498119122952) (lf 128108608430249)) (node (node (lf 46730922074131) (lf 105565330604086) (lf 46730922074131) (lf 46730922074131)) (lf 15771984035) (lf 101553901283135817486237712) (lf 508967238012370992)) (node (node (lf 119309428007063) (lf 16913317990) (lf 119309428007063) (lf 119309428007063)) (lf 12416622757) (lf 14832853147) (lf 1153061708313116862)) (node (lf 14966579351) (lf 12819292319) (lf 123709890961617) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (lf 87046200935750735069642768) (lf 141300197744801) (lf 59380608024644)) (node (node (lf 95118293049477) (lf 16912711708) (lf 95118293049477) (lf 95118293049477)) (lf 127005875298467) (lf 876635) (lf 1639371844329750604)) (node (node (lf 7822122132367603810436) (lf 16913006656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468967) (lf 51132995624981) (lf 1007715)) (node (lf 981871590655615122) (lf 104465886920854) (lf 139103322218653) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 5167980613) (lf 130857454854310)) (node (node (lf 3288473609) (lf 12215222326) (lf 3288473609) (lf 3288473609)) (lf 101716168335525) (lf 7315496973) (lf 62129856897071)) (node (node (lf 10256777044239291965458) (lf 123158724870216) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 35737416572945) (lf 531476438915268630) (lf 8523800663)) (node (lf 86322065875085) (lf 12819194011) (lf 105784551419033653416149022) (lf 3260687))) (node (node (node (lf 1368199) (lf 1695879) (lf 1368199) (lf 1368199)) (lf 2751766563) (lf 127008023060679) (lf 925801)) (node (node (lf 1204243) (lf 1474627) (lf 1204243) (lf 1204243)) (lf 8560118009301034107016) (lf 1827023) (lf 9372026984762366017742)) (node (node (lf 18143619751945) (lf 131955623329876) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766673) (lf 123709622493337) (lf 69826438225983)) (node (lf 4228112407) (lf 11732417495893667069982) (lf 53332690051105) (lf 3326245))) (node (node (node (lf 92919001325701) (lf 131951596797976) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 128107668906183) (lf 128108541313192)) (node (node (lf 46730922074117) (lf 12214460470) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125925) (lf 123709085556881) (lf 132507192107217)) (node (lf 119309428007049) (lf 1499191) (lf 53332555817045) (lf 141304359002305)) (node (lf 35736342749213) (lf 140200551833775) (lf 123709622460577) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 1153027620231119024) (lf 59380607778852)) (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486322024707362447494) (lf 1925325) (lf 139104396091597)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 50583239802900) (lf 811059)) (node (lf 33537319477269) (lf 106115288719529) (lf 9298154428528259072156) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 5704884293) (lf 130857387475110)) (node (node (lf 5436219409) (lf 13423181896) (lf 5436219409) (lf 5436219409)) (lf 97318121824393) (lf 14832738501) (lf 69826438291503)) (node (node (lf 100615985504407) (lf 139651399532616) (lf 100615985504407) (lf 100615985504407)) (lf 11215908654132681310224) (lf 122060287959238) (lf 7986667575)) (node (lf 121506572181645) (lf 12752076954) (lf 140202833862875) (lf 3277077))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 40133852209157) (lf 40133852209157)) (lf 99517145063587) (lf 1646665) (lf 860201)) (node (node (lf 1812127763) (lf 1695924) (lf 1812127763) (lf 1812127763)) (lf 96218878664867) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 17593863929864) (lf 126458199326806) (lf 17593863929864) (lf 17593863929864)) (lf 132504104607913) (lf 1008925627905638552) (lf 572024230268092478)) (node (lf 10805829787) (lf 12953575583) (lf 53332622934048) (lf 3326247))) (node (node (node (lf 110511187435657) (lf 12080873500) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 128107668906181) (lf 8255283307)) (node (node (lf 99516071190675) (lf 126456051843126) (lf 99516071190675) (lf 99516071190675)) (lf 130303739076749) (lf 132505178546321) (lf 141303419363537)) (node (lf 7969822186296669536392) (lf 279253416822489110) (lf 53332555767837) (lf 141304224686305)) (node (lf 53330676293663) (lf 35738356260913) (lf 9445746397716005126304) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (lf 88521223381137) (lf 1153027619828400288) (lf 4353927054535982596166)) (node (node (lf 1216014783430770704) (lf 11274936360) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 26940786663433) (lf 1053962173398220994) (lf 1135039063399416012)) (node (node (lf 30238650343447) (lf 15436636262) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 14832836821) (lf 2072757)) (node (lf 2213753419977885646860) (lf 106115288703129) (lf 53332690034719) (lf 3227913))) (node (node (node (lf 11074117765) (lf 1409159) (lf 11074117765) (lf 11074117765)) (lf 3422871587) (lf 117111478853765) (lf 7047274569)) (node (node (lf 14026940557) (lf 14362706006) (lf 14026940557) (lf 14026940557)) (lf 128104984289445) (lf 14832738445) (lf 140203907735787)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783085) (lf 999917878962077846) (lf 17249050845)) (node (lf 990878240020267148) (lf 1564735) (lf 140202699612375) (lf 3227927))) (node (node (node (lf 40134926016521) (lf 85772107743256) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063557) (lf 44535120453641) (lf 62129453998121)) (node (node (lf 10403094675) (lf 15436513382) (lf 10403094675) (lf 10403094675)) (lf 129204227498147) (lf 53331750363153) (lf 62129856716849)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497287824) (lf 8255168603) (lf 140203773386943)) (node (lf 10671579287) (lf 140200686117047) (lf 123710025212121) (lf 3260721))) (node (node (node (lf 7379382255801213173892) (lf 13087506460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10847144907794660253730) (lf 7969930299079227113608) (lf 4501501009324950700074)) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (lf 1062944631225090188) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (lf 1270031589472165906) (lf 531458844581478422) (lf 12839352759550854397980) (lf 1157564759124345056)) (node (lf 35736342732817) (lf 292768064666468384) (lf 876643) (lf 3162443))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 53330676293657) (lf 35738154827808) (lf 7315677253)) (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 127005338443943) (lf 630851) (lf 1941613)) (node (node (lf 117110136316053) (lf 123158187999296) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 5839151123) (lf 974947)) (node (lf 10671579283) (lf 104465954168982) (lf 123709890928797) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 1614019) (lf 128108608413863)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 468400752277372936) (lf 7315497029) (lf 69826572574827)) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 531476438915366982) (lf 974935)) (node (lf 3394471143134332092428) (lf 833265998702641304) (lf 52232909938719) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 1597575) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11476983971) (lf 12027664488512367419458) (lf 7047274569)) (node (node (lf 14027071633) (lf 17047060606) (lf 14027071633) (lf 14027071633)) (lf 8560081976655523119240) (lf 909391) (lf 140203773485287)) (node (node (lf 18143619768341) (lf 117661971955796) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766697) (lf 123709622509721) (lf 69827243663455)) (node (lf 2080595991) (lf 69823350956063) (lf 9371950412022486253726) (lf 3178785))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 810742502000967812) (lf 468418346611163144) (lf 132506789159081)) (node (node (lf 46731190509587) (lf 12214362166) (lf 46731190509587) (lf 46731190509587)) (lf 1053937981860438178) (lf 101553901350691461298487312) (lf 508966138500743216)) (node (node (lf 119307280490633) (lf 16913399920) (lf 119307280490633) (lf 119307280490633)) (lf 12416622741) (lf 14967070875) (lf 140203706269886)) (node (lf 14966841503) (lf 17114325175) (lf 141302345474257) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (lf 87046201075363972919820304) (lf 141300197695665) (lf 59380608024612)) (node (node (lf 112710479093893) (lf 11544100904) (lf 112710479093893) (lf 112710479093893)) (lf 127005875364007) (lf 12175328519692063703106) (lf 139104396091627)) (node (node (lf 7822230220957885309074) (lf 13423370312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7449600047) (lf 46734814781461) (lf 1007699)) (node (lf 1286173) (lf 106115288719541) (lf 139103053652125) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 5704851525) (lf 1071984270166769830)) (node (node (lf 5435957257) (lf 12886310976) (lf 5435957257) (lf 5435957257)) (lf 92919941079177) (lf 14027432133) (lf 69826572574767)) (node (node (lf 87421443301523) (lf 126457259802696) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 122610110881991) (lf 8523800631)) (node (lf 121506572230805) (lf 12752076954) (lf 105785658228184424664121374) (lf 3293455))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 2751766533) (lf 7896134315035445444742) (lf 7584161865)) (node (node (lf 1543675923) (lf 1597620) (lf 1543675923) (lf 1543675923)) (lf 1400875) (lf 1958095) (lf 8855513644349823500462)) (node (node (lf 17593863946260) (lf 16913170516) (lf 17593863946260) (lf 17593863946260)) (lf 132504104607917) (lf 119311307448473) (lf 572024230805094494)) (node (lf 6375596055) (lf 11732696719070564040734) (lf 53332689952801) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 16912678936) (lf 110511187370117) (lf 110511187370117)) (lf 56627600613411) (lf 119310502125705) (lf 131957033337000)) (node (node (lf 46731190509573) (lf 13893025846) (lf 46731190509573) (lf 46731190509573)) (lf 130303739125901) (lf 132505178579089) (lf 132507192107185)) (node (lf 6789122479188201341064) (lf 34638307680279) (lf 53332555816989) (lf 141304358904033)) (node (lf 53328528793629) (lf 140200551833759) (lf 9445746397716005191888) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (lf 106113677910169) (lf 1153027620231119008) (lf 1892455)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 1384489) (lf 1794243) (lf 139104396091565)) (node (node (lf 17044108140563) (lf 14362894422) (lf 17044108140563) (lf 17044108140563)) (lf 11745452199) (lf 46734747664404) (lf 679987)) (node (lf 51129505521685) (lf 106115288719513) (lf 1826911) (lf 3350935))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (lf 2617548835) (lf 5704818693) (lf 1908841)) (node (node (lf 9731940489) (lf 1409103) (lf 9731940489) (lf 9731940489)) (lf 101716168335497) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 118208171548823) (lf 14227767375) (lf 118208171548823) (lf 118208171548823)) (lf 11216124826914795094032) (lf 999917878962077846) (lf 8523833451)) (node (lf 720662262378037388) (lf 1392794) (lf 140202833862871) (lf 3326229))) (node (node (node (lf 40134925950981) (lf 16107233392) (lf 40134925950981) (lf 40134925950981)) (lf 99517413499043) (lf 44535120453701) (lf 7047028777)) (node (node (lf 3422740499) (lf 14228553812) (lf 3422740499) (lf 3422740499)) (lf 11745468587) (lf 62128917192781) (lf 1974385)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 132503030800529) (lf 977398781112287384) (lf 572022031244836926)) (node (lf 10805829783) (lf 17114341567) (lf 436900847076114464) (lf 3244331))) (node (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 56628540137507) (lf 119310502109321) (lf 7449960547)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 792728653582860428) (lf 132506252353681) (lf 132507191877809)) (node (lf 7969822190145161576584) (lf 531458844581576742) (lf 53332555702301) (lf 141304224686273)) (node (lf 18143888220177) (lf 35738356260897) (lf 9445746397715736690848) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893785) (lf 565315) (lf 4353927054535982596134)) (node (node (lf 1302673) (lf 13892911144) (lf 1302673) (lf 1302673)) (lf 26940786647049) (lf 5436448837) (lf 1135039063399415980)) (node (node (lf 47830836387863) (lf 16107044931) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 990910679573102740) (lf 1745077)) (node (lf 3394345040695296950284) (lf 101716973658265) (lf 69825498701911) (lf 3326217))) (node (node (node (lf 13221601413) (lf 1474695) (lf 13221601413) (lf 13221601413)) (lf 6644097059) (lf 954875284611965122) (lf 7047274537)) (node (node (lf 10805715081) (lf 15033794656) (lf 10805715081) (lf 10805715081)) (lf 128105521160357) (lf 8707854109071898083468) (lf 132507192090799)) (node (node (lf 6715326495144419672198) (lf 15435874383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030849709) (lf 122060220711062) (lf 141304224653533)) (node (lf 990879889489035404) (lf 35738356211759) (lf 140202699612319) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 99517413499013) (lf 44535120437257) (lf 7047028777)) (node (node (lf 10403111059) (lf 16107602032) (lf 10403111059) (lf 10403111059)) (lf 15772000427) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 101715631349911) (lf 131956428636256) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827363070096) (lf 6107586587) (lf 140754603065566)) (node (lf 12819095707) (lf 140200686117039) (lf 123710025212113) (lf 3309873))) (node (node (node (lf 7379454317793297612932) (lf 109961632350236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10847144912193109418018) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 1062946280693858444) (lf 5839167571) (lf 9445818464107209818288)) (node (lf 1270064574955216914) (lf 105015777091735) (lf 123709890978005) (lf 1157564759124345024)) (node (lf 53328528777233) (lf 35738289143856) (lf 811043) (lf 3195211))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 53330676293649) (lf 141300197744825) (lf 7315677221)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 876621) (lf 7584194667)) (node (node (lf 99516339626117) (lf 126456722931776) (lf 99516339626117) (lf 99516339626117)) (lf 4228243499) (lf 1744981) (lf 974931)) (node (lf 14698143899) (lf 101167352037526) (lf 139103322218701) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (lf 106113677861009) (lf 1630403) (lf 131407143297191)) (node (node (lf 1140957193) (lf 16912810024) (lf 1140957193) (lf 1140957193)) (lf 468400752277356552) (lf 5167947789) (lf 62129856929839)) (node (node (lf 10256632915856673923090) (lf 116561655005256) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62125695688745) (lf 531476438915366934) (lf 974903)) (node (lf 88521223397525) (lf 864792845495894168) (lf 69825364451359) (lf 3211535))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (lf 93469629776035) (lf 12027736546106405347394) (lf 7047274537)) (node (node (lf 14027202705) (lf 12215287862) (lf 14027202705) (lf 14027202705)) (lf 8560118005452542083208) (lf 1712335) (lf 140203773485231)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (lf 97318390276241) (lf 119311441666201) (lf 69827243663423)) (node (lf 4228112411) (lf 69823216672815) (lf 1843297) (lf 3178789))) (node (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 810742502202318980) (lf 468418346611146760) (lf 131957033582792)) (node (node (lf 15944596496389) (lf 13087719478) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292645) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 119309428007061) (lf 17047715966) (lf 119309428007061) (lf 119309428007061)) (lf 12148056213) (lf 122060556427418) (lf 141304359002353)) (node (lf 1318945) (lf 17114325167) (lf 123709890896033) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 141300197695649) (lf 57181181870116)) (node (node (lf 112711552835717) (lf 12080971816) (lf 112711552835717) (lf 112711552835717)) (lf 6715398561535624495238) (lf 1679555) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702695) (lf 51132995510293) (lf 1007667)) (node (lf 18143888236565) (lf 101717107974313) (lf 9298167940976811344076) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773776) (lf 46734143692805) (lf 127558852591782)) (node (node (lf 3288604689) (lf 1409091) (lf 3288604689) (lf 3288604689)) (lf 128104447402149) (lf 14832771277) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 62125695639569) (lf 122610110881943) (lf 7986798679)) (node (lf 121506572230797) (lf 1556650) (lf 105785658223678075989245982) (lf 3326223))) (node (node (node (lf 1122313) (lf 14362402902) (lf 1122313) (lf 1122313)) (lf 1315073083908046852) (lf 8486430125394151096454) (lf 7584161833)) (node (node (lf 1812111379) (lf 13423247432) (lf 1812111379) (lf 1812111379)) (lf 163830319898658) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 13745371906056) (lf 139652204838996) (lf 13745371906056) (lf 13745371906056)) (lf 132503030833297) (lf 123709622395033) (lf 572024230805094462)) (node (lf 6375858207) (lf 12953575607) (lf 53332555735073) (lf 3227943))) (node (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 30239724216359) (lf 128106595147913) (lf 1925227)) (node (node (lf 10182728842672787832836) (lf 116560447045686) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 130304007577765) (lf 132506252353737) (lf 141303419363561)) (node (lf 7969714099905612644488) (lf 30239992635415) (lf 51133398294557) (lf 141304358904001)) (node (lf 35736342749209) (lf 9371810785588483047582) (lf 8302034753247350751392) (lf 3326271)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 1153027620231053472) (lf 61029808365639)) (node (node (lf 253969) (lf 13087604776) (lf 253969) (lf 253969)) (lf 26940786663461) (lf 1925315) (lf 132507057627309)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 12819226795) (lf 414377900465750036) (lf 549504032302579762)) (node (lf 51131384602653) (lf 101717107875993) (lf 53332690034775) (lf 3178761))) (node (node (node (lf 13221568645) (lf 10470088732) (lf 13221568645) (lf 13221568645)) (lf 3422855203) (lf 117111747322053) (lf 7584161895)) (node (node (lf 10805715085) (lf 1695916) (lf 10805715085) (lf 10805715085)) (lf 128105521160359) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 118209782161559) (lf 14228774996) (lf 118209782161559) (lf 118209782161559)) (lf 11216124835161333678096) (lf 122060287959190) (lf 8523833435)) (node (lf 990879889489084564) (lf 21206925373) (lf 123710025162911) (lf 3162391))) (node (node (node (lf 22541666230281) (lf 2064519) (lf 22541666230281) (lf 22541666230281)) (lf 99517413531813) (lf 40136939708425) (lf 7584161865)) (node (node (lf 3025491222364862709779) (lf 14362771542) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 129204361732267) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 101715094462613) (lf 16913186902) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607889) (lf 1794139) (lf 141304358887615)) (node (lf 12819112095) (lf 106115691372719) (lf 53332622835744) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 128107668971721) (lf 8255299691)) (node (node (lf 99516339626131) (lf 16912924726) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693907620) (lf 8855446076609906966728) (lf 9445818464107210014928)) (node (lf 7969822190145161560200) (lf 531458844581576726) (lf 51132995575837) (lf 141304224555201)) (node (lf 35736342732825) (lf 35738356162593) (lf 9445746396616225063072) (lf 3260743)))) (node (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 581699) (lf 4353900032388126785574)) (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (lf 216195324652584968) (lf 6241787981) (lf 1135039063399170220)) (node (node (lf 47832447000599) (lf 16107724912) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 1761367) (lf 16913170612)) (node (lf 3394471143134332141588) (lf 106115288604825) (lf 53332690001951) (lf 3178765))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (lf 3615787041520735256611) (lf 954875284410613892) (lf 7584161895)) (node (node (lf 11879456905) (lf 15436447846) (lf 11879456905) (lf 11879456905)) (lf 128105521225897) (lf 663631) (lf 140203907735783)) (node (node (lf 7895918115861830975622) (lf 16107823216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783081) (lf 123709622509781) (lf 16980484317)) (node (lf 2214846487) (lf 35738356211743) (lf 140202699579551) (lf 3326231))) (node (node (node (lf 9740061028098951421956) (lf 11543969816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 810742502202319010) (lf 468418346611163204) (lf 132506789404873)) (node (node (lf 84672462880915) (lf 2064564) (lf 84672462880915) (lf 84672462880915)) (lf 11745452195) (lf 62128917192721) (lf 508967238281003088)) (node (node (lf 119307817394327) (lf 16913268832) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 4501428942933745877018) (lf 140754603065534)) (node (lf 14966579355) (lf 140200686117023) (lf 141302345490653) (lf 3326257))) (node (node (node (lf 1207006482650996740) (lf 10469629980) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 100616656707747) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 117108525703317) (lf 13893107776) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 6107603027) (lf 9445818464106941382832)) (node (lf 10671595675) (lf 105015642742935) (lf 139103322218715) (lf 1157564759124213952)) (node (lf 53330676293661) (lf 35738289143840) (lf 7181492323) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p2273791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6041d8433d869e0cf40514b4385aa0eba5a0c2d9075d265e0398996967f16543a84b3d89e217ba3fec48d0d6a1ff441988249677153c27785ee967301c45718177097600e404a4b378266285259ac5950a652cce09d838496630e541c24b2f897212ec17c4b2d8092012c1c54b2b879e1042594c6c30df92c9e09b8534964b028c591c04900960e02590c3d5075d2c7e2868510963b16542e84b1b8d421b7a3e2c7c5013511562e884550a492c66135823e962f1d3c35086328fb720a43ed4209813608243e2c7a510621f1258ac42915192c4e38885128a77112c29d47ed8fda026a3d5c8290f552c46291861e961f0924586c68505f92c2e12482c4961312e42c74b078ac60ec2582c7250e4e23c24cbc4f3132d2c0e04281b496031a5c37e443f884a10fa57fc65f0d7e1bfa57ec1e7082d2bee0c6859295f3112c2994af785ba0eba57ac1e101bd1436388850d0c1d2bce098853694070e141c1813314052bc6097816c95df00fc0874aed87761a843a74aeb8ac214ca574c1130a4d269e35089a68713044c1c44ae787b20f5c051499f933e197432288a2933f267c44c49dd86a227721f6c3eb07da028a572c13702e92b8e03880c895c31c342884adf89fa14a256ec04f05450a7e027829e95b7165429b4ad98d020b9256bc25105b20bd256ac2d9048d2b4e14286c10c552b461aa8acf80ea0b22566c5030b2e1492564c08515912b2e5148a2b1593086c0de4ac7823e053a562c07705912b0e08b814e8f3720bc3cd4ac18d7e18a24f0c39313c12afe1cc83689007200c24641d383a6075c1d84abd89b611924f1c387070a0c6c4f14abb8d021bea236c53708da14f255cc3bb07152ade2168514956b01dc23f4ab38bfe18044c04ab1889618a2557c70d0a252ab608d81170f152aae2168a8a9553165429e49b584fe26d2553c11f0e660dda1d6c17f07592a96221861e95470d2c19d80a292f70ccc4bd809a954307e42ec47a78f4e026a54fc443153b17e430d4a9b81220bea54cc09b100a20c43d24a978d32298a54ac28707052a4e2b98512952313f42894a7781d229da547c4d90bb1208609c83868fff1ffc24647fb891a20843fd4a8d89fa1442545c5f90c152a2609b8538950f10b43268612950b08140a64a838ae629f2540c60f0e22145253fc42d13b129f6216851894f704dc1c24a7987760e0a53bc1f914eb01740a94a73826e29c61cb838494df02440de4a6d86a61c02535c15b058129a63328700900309fc1c1478f891a1e3c4004a678bf22996134861e94c7024417e4a6184e6187a52fc05d029d2976089814c94b71b8c22f86a1088218ca52cc2dd05f5268610b89a094af04dc1c349938e62264a133c3cf0761097e12f800f04cd295606d8a538ac6062a528c22706a20e7c20c4a4f81360f343f6c7ab10521fb2526c1350a6d292e34686f694931ae431443418682028a523c06d087611fa522c3570686028a3c2c7850ff61232521c5070e3d290609b89f4947f1aa42ce8702947b17e43064a3b90661e1a51cc33109be1b9251bc4510cc6113251ac3b10aca1d924b9c72d07821aa43218972946702ac0548402946319c433a860a945f077c2b285c28eab13f4293475388c602b422f47038eaa1c0c3a94a2d8e121c3c3a84a2b810a28a650f80a3144f05fc1f183b0943f0b5450f4a25889614f2511c18101bd28863fe848c943f0f841d7497f87ce25fa50ec769143716d43b04a1981220bd23dbc7b70f0a1f841dc4a1785b20ed250ac3e30709279e1e889e6942716743a849ff87620ed40eb89fe94230ce40514a0f87ca0e12506c3e7075d282e14183e1070128261ee83df0145281e1648241059528161e7838494070a0c0514a0185b20bda4ffc317014527f61a486950e0127ee12b8349059527e61f6838493ef0a1c16347f790521fda4fac44b0a7127ce313876493e309fc1c349ef87b61d7a4f6c5f90c72183a4f5c01d13d31094213847e93cf0f4c05149e1850627824f2c31113c7075c05149e187ae0e024efc33f05060b224eec33f0145276e1ea8760895b120423f84ad087d276627e851493af112c31747c190661f024eac34504ae0e6416049d393a60d141a4890893a722b41a988c0938f23244e3890093a3153407a8172939f15cc28c49cd873a0e7c4644911922200724e5c4ef0901272642689370145271e082854d02e527161cd839d1125270e38d89c18e3a25324dfc3530dfd26f641887b69377077c0c549b9813612343d389b790661ff24dac383070e078409f49b38ae626c60ff85d2935f09cc32382a0935b076c06e813c935716742e949a983ee10124d3c5950e992696143862e934709cc30e49a18452028a4cfc6471259267604d80630f4a20c43cb499b82fe0ec23d7c7f90f2b026c3ca87ae933326144984997810a03224cac34d082d264e1398374932310a428a498f8e6225ca4c6c04f0191262e10283fe931313d42f94987810a0bf24c2c71b119d20863c288210d151e2e004809b0f0e20cc3d3478980121e2c3c4498388662606004848d0f1220bc3ff497f87d2028a4bec09b066a25ee3d288310fb125e61118213014525de3308287059125d62168510892f125c00e497384e625c630e871306e925be399811f0a511aae13b86ab0c3925b6092859f077e25ae293871506ed25a626a85750bb1) (q (ReplayFast.packedGroup 6 0x30643a04c1d8e4a1d5260dc4ef0be5306634a88a8982f044c1c24c15840a1012609c8a90d321a445b54c1187920f1c3d34c0f84961832606c1f11817072c0a64c09880a301e3d883b897e7015c5f94c0583fa1762601c26904920a825c7c6e5171e137c3d34c0197a2144c2bccbe10af12ffe150802305492ff607b810710691a9e3c387890f4e1a9c3ff4bfb854e052c2014bf9860a1d3a5fbc56b0ba52fd6300861e97e708040a94bf1897e13143714bef893e127428c4bed840a2f925f5c05102a52fa61938309061a0a8430486e097cf00243f44be5897e130c2eb4be389aa15c42e84be18a26128c28a45798f1e20442bc480d97a21e943d5880d103616ac27e89d90a26128c2bc4bdf866e0a825eec1970a252f6e5e885aa97b3108420e851497af205c2d54bd5865608042014bd383de07340a64bd189fe15642894bcf89fe15ac2cc855e979b13f42808a3b947604aa5e5c1c103861d42106c7c504192f2626284c30e992e3e37286e109aa2e3a5e3c6ad0e9d2f1628a84350f0d2efe5da86130866203a44ec89d177d2f0e12e836897831a243ff4bbf8022006c00c881c96371a1458d4bbd852e183a5ddc3d914892ee635487290e992ede2eb86db0e052ed634385fb0c192ece27f856b0a25101e1c3840707152ec637185cd0e052ebe35286870dc121460088850975b106c20a83d915452da61348113071523fe47f8b68975713f45cc482f802220ba5d4c4410d4218a25d3c3c3078a1e425d2c4e30f0a20125d1c4e517431e4c4054b6b91a62daa5cfc67d09992e761c1838703c2036409f4b9b840a07dc44248ed91da006c008801910892e660748a92972f0c6c1484313862613325cac42d0c1d2e4e3c98b918ad615c44014b8f8d4a203a509c72b14252d3e3948b4e971b1e443fa844697171cc45c4c273170f18f45c2c5f90c3d2e0e32a8b81885a2a025bfc4cf0dc92df60ee81e50acd2dee34a874096f316642d089b896ef015c5bac20302a52dce0a9814d00ae2ab25b8c0510545035e280811701ad2dbe45b88c10d262b4e0088ad296db14042894b6b80360064008883896d3006c00c801110752d9e137837496cb026c5b1c82b0d692d8626a89b896bf19545a84b5d888214d2569c01900362052568c32d080520be00d8019105d214600d885093bf09bc4ef4ab38b2a174a510c5950ec1277e1358aac8f5f13043d78448924b1a14306492383b603740a0491f810a0bd248dc4f50eda17da48bc4f50eda1c0248ac795103d244636286828eb317dc3ac85ee921b0b64128827f048d04b607a812f025a05b45058071014523ee1e7839508222a8c099838491cf0d141cf8410919b2bdc00c48b189e2032244bc0db076121ee03984f30191099e0c1826690cf0f941d7485980ce03221d6c33b06960eb2096c12d030a037a1d6c9e7075a028a42ac563076906260c4849490a724dc16c82dd0022214600c8836909f0be417a868f00360044131484d8e662d5a00ec8550039212e42888e6908f215c4664835906a219a422c83f116120ee4208896907320f443d4837909a2442419c84f106520c64298830905f20dc417482990b220a240ec8391039205641d88148fe3211c3f844c98992277a24dc84b0935109e026842688a31324228444d89921132227c4c9089d11262608448888f1304223444589821112224c41f0891111e20f8446888b107c222449b908a126a00dc01b09350046008849a8033006424d401d923e0072473c91700392336491801c90cf219c00e48b191ce007244bc8fb003921ee466801c9067245400e483192360072417c87b003920a6492801c903b225c00e4815916200723f8c90d0039125624a801c884f109c00e448f891e0072212c42500391e4e3f887928fdf1fc43f747eb8fe21faa3efc7f10fbd1f4e3f887d28f971fc43e547bf8fe21efa3dac7f10f691e763f8879c8137207404d4009903a00223c6c8290f191f3e41787ce8f7720bc3dd47f5905e1fd2407c83314411e1e41987868fc720cc40747b190661f8a3d6c8330f611e8641987a08f4b20c43d247a99062205204dc7ad01351e963d2809a8f231ea404d40098f2200223c6c78d00111e4e3c9800894070e5c501496d8e6625b23fec4c50ff927a62118ab2895b27a425646ab8e621aaa52cc66515a1291e2a68a46947b1a4452c4a378c7228f24efc427146d1b361c989de8d6f131435b44e3897e138a35ac4c50d6916be26185ae8b57130c2d545ad898616b2270c4bf09c1139625f84e48b87198456944f987ca1d9203cc04700f101ee023807a898f131c27c44fb898e13ea27bc4c709ed04fe024813e828301240a0413d809204f2149c04b05250a460258290899b1334366428f80960a3a265c4cb0b8510f6212843c8d97133436546cf899a1b3a368c4cd0da1171626585c48b83132c2e04451884e1142226c42708991b4e26686d2889f109c227407d808e01f256cc31915b129560d68a54945f132c51749ad809226b25adc6a916b317e430e4b5789fa047c2934ab588962ad23d5c7ab013528ee0048a3b0f711fb6280871687971fb41e549b78b56123624689b7102d1e1e3c3800896ab019c1604b53809e2d462168462969f1aa43a742db85b60bda5a6c42d08bd2d2e216861293cb030c4f24b498e2618325a3c07711f927ce4f9838a968b) (ReplayFast.packedGroup 6 0x1a5c68840d786c2035a5aac34716a92aae31d8aaa9a971dbc6a54bcf8e6e2f3a68bc65f1a2d2ff607e8bfc927f1a4449f4ad38eea2dea45bc8b715a518960258624899301342644451809a1142227c04d089d36162a78c90986b13fc28087931869360e1228290986b1fe44018445186933e6321832d0541014602b805119f12e562fc863b1729360607081729a7b0b741da4531888624ca175c6dd1a790b9e34887408353020c0068043006a0b9c17583b1019212f40d4818a8a5f14c4297847a9aff19042218cb9997214a26bec3511a7d35ee1e7838296ab09645aa4d0f850e275e33189d6992b16742cc8c949953343c6548ae6889b01342264d7985060f841c14d0f8826105419f8d0e9aef19043548d309aeb03a45414b858c762e126b9c1390a7935c626d82070bb135be26d85d69adb06040dd4d6b8c762a962fc8aa49ad3136c2334431885610c44c04d678b3a284c38685249acb0e1c0f083829ac7079429e4d61945e14f26afc56f13713576024804b070d356e14183eb070535661a380671aaf09641654c5f98be14a26aac4f308f9354e1438386827f037409f49a788962ac44d385329aa315cc2e94d4f95b21d92664c59d1a9e1aa41348cc89a9f1aa43958d429a9b1f7c4014d4b87ba3526361875e9a8f1cb460887a70b421d426a2c72916b5350e2fc8d418c6e187269fc075059534f65b086db0cf504fe0ed813e88d718ac23586329a7716cc3b04d3985160e1a69bc171006605d2312c625089d00de01b843e9a6b003400b82629103126434083b501ba062a417c881105d34ce19683fc9a63110c395859d0c361c2c3a646318cc6112c3184d2f862e0c6c1234d2d8032006c21388330b6a14f4299854502790b6e34782da99f733ec1bc4d2b8a2a34a6388860a8adb15b42cc85d29a4f13642e84c578bf6315a692c6a90c39348e09789d09a4304dc2a085389a3f15a43a04d1d8ada16642e849f7872e27da68dc397026605d268cc17703aa05ca4fec77313f9343e1108d0e9a2f1ae45584d158d7218aa689c441198934461a48a629a1f08440514d0d815602b43724d0b83ce0532684c5b50eda1d72683c6bf0eba07943af4d05815a02a42eb49f9826627e2681c4430a4934060748a9099ff0d2437c4cfd840605423c5c26f04d61e2a67dc299029d33e664387a699ef1c542944cf58e62047c679c44315bd33c60a78cef81c603ac3c34ced81c6053a629cc5302a133ae643837899d30cac103840499cf167c2cb89b8990316546404ce583aa0e12671c5a30e561aa43a64ce18786337e1e289b899bb1ab435289b8824f03340934cdb8c6e1ca43548a9c96b718dc5ad4a9f8e561aa454f4cd9888e2b3266bc28b0715335626c85d699a714e429981e301b204f2668c4b3087d333e5a7870b0c35333636d8b610e6a1d3a665c4030e06284c0f982070d5a1a9439b89b9171e2d8425485d099930e0c1dd8702997b1cd465e4cc78ff21fd43ca8ba70d5a1c0a662c4fd0a49330e516837499830f0c194840297831a1c5e04cbf81aa049a5bcc7030e6a2de265ec7371371071e307804f038d32ee60387a68a6b044c29a4cb98e22186a65bc7370e992d8626f8b60996b047c55387150a4d32ce220852a99631c543838c30995f110c30d465b89b2196c3714cad8b3a1742655c205080504463868c7e821b04340068110995308841a8841a994f15cc54849b5871e26d2530c44314c1329612d8496990332043ae4ca386f20dd43c681cb0f7a04a2087c17502e6086c0874ca186360c743af4c9f8e0e13f4280861f0f0e1fcc2224c9b862a326a64ecb451682211a64dc24505c90d061aa83409933116c37141c7885211ea0d2c19f034a071c03f87a10f4d325e1348a78992b1114649c7f50ffd3246277848281cf01440738152991f1c3c3a74c8d87220e1a645c2e3048d16963ff85a50f21322608e81190f15321e1af83610f0d321608f837a94c319245308713132529863988a6096030d3c2768b008d8f1b1c3af4c8387821cb43a84c818d42186a63fc72b0b3a1d325d4c72b0a4a2ea43a64c7d869a106a63dc60b0e22144263cc0e903ee29d263bc875020e211263ac13913e931ce19689a898e317cc23b85f08127024c0de4c6f81c22762636c6bd0df931ae1d3836898d306fc0e685d298cf0c2c18282a098cb0c143fe4c638bf6182a630ca5f037e29d262fc7110c3d317635d875c98b70a84134838298b303ac3c44c578ffe17f43c44c55888214f2629c37105492f1e4078c11178e26e2628c11b0299313e19283c307f9313621a824d15011ac6358874e98970cac624c2010809311e0f8811b02a131162ca86810ec9310e352874e988310445998aa2987f0f6c1c24885910a03dc083884a987b108420e8510987720142704c39897e131436f4c0f8bfa303a61bcbd91371264607089908c07180c38b4c358d46186a5ddc38d08362eec20a4c338fb20cda618c37513be0dda617c2010f2130966128150985b111430f4c2b80a209341534c29854e08d41524c2784fa0a92612cb690549308e1c688f6977f2ed45df8689101d045607181150299308634486870c12200c3c9850101c6145260fc6e10dca0c2c54cca9909c124de4a1801b002200644234851926e21420fac05703ea054a5b7cb6f127f1a5434c893f0036004400c801c9833))) (q (q (ReplayFast.packedGroup 6 0xcb432d4e3d872e354a69bc06b1a6e05cc4f2803f058138ee34c858d128538e63b4875c9c6f18cc264862a9c6b198435f862c9c6713ac49b4e318026002c4184a178cae285a717c5830b1a23b2716c3470d32261a4cdc99b014538ae391872512a538a638c890a9c4f192c328892e9c4b1c644af4e238e3223da710c3e50715387e14180a29c3b021c0de4e1b8022006400d88329c331b143194e1781c2053a57cc54315f1385635f8d089c271da43b689649b630f946d84ac18cbe2b0228ec43b0a39384600d87f09c1f1a4c27386f69c1b0fb43b0875f0b7e382e36180a29c131ee40954e078b061a4444e4e0584d2380e1dd83809c0304fc1d84dff8d7e18aa4dec07f025626f43cf4b35865a1012469c8d316692c864698b2093bb234c4ee484f91a6213a0e1c8d3038534b64698d2c9953234c654434191a60d02620c8d318812eee4698bba975b234c5d6401191a6004200cc8d30031233646988cc825b234c0964aa391a62a8a00dc8d3003523ee46988fa95cf234c57349e591a627921f6c8d307d925fe469897e9413234c5044a0391a6280a592c8d316490cf6469833c93c7234c4f14acb91a62b2a522c8d3148928ae4698a2a9343234c4d049ff91a627fa514c8d31451279e46989e68147234c051497991a625e26fec8e30e62241a6fdca2f0a6d37e62ca8702818f02945d340c18182031c1644df78b0233326fac04108f5250e3c08740893f174c24f85d691a7250c4694df3885211f2624c331189137c619884029bdf081c1988404980b137c602438984d20e226f6c7930ff11f2600487c9049d37ae219860a9bd3092421486129bcf09cc5ad4de5872a378e10e84109bc316743aa4ddf83f2174a4dbc7350e6e12844db4ddd99de20325eec19317b9376e3868bb89bb316744d94dd78bfa08fa6eac245051d374e34488029ba3044c2954dcf88862d426e6c12f070d372e2c587409b93143c30749438e36250a6e3c181168a0df406f4dc5840e1e526dbc27306e5367612c8d9c8073096401c82fc957f095c55f4db58a42187a6d8cc17029936be1248a36987703341bc4bb186c2045c1bc4b358b1a160c00d4b219aca35e40514a1789b21b7a508c653111d1c26089837286f703f41b4414982920a921b9c37b0e120dca4c6c28b19ae055c1c147598e56235a1d6c7130e0a0dd2179ccdb1772110459a42ef9762100a0e1ca1703860bbc6da8d8712c90bbe0e182d905e60bec12a8db711b9070e00a83ad05b20ebc4bf80a505e60fa450883bb10ce2c846df8a17031a0bbc6da82fb05f2092412a832313ca031c44788c903861c9c46341c38c962fc415083bb07fa100c0c688cb11aa0ee446387e50fce09bc6d787ab10c2070c0df81f3183a236446b858b0a8a1d62177c64b05b2242c45388f7065a1c9c20181e707fa26341778c3b05f50bbe49082d904660bbc6e2824d07721f943c483611b620dd26e2c2a11b6309a4123498d85f20bd434282490dca0a9c267898c875b285c16c82f3075a371261dc25511bd0eb66df83231b8e095446a83231b8e095447083ad07762d021d6cdc90cb20c8c6e38249075a0a9c150840307fa28cc61d86ad0d520b6400a8233031a0ebc1da81dd1b620dac13e8c070f9930ee5f88bb50e421b84665874f17621a2438587370c1e10742168785187537261918dc704aa09444474dc7875a285c16c82f305f61a146da89671b8e229c508817f0769371e390864b1242250437286e10d5a1aa44b1824704d20a2c1528bff11ee02b41e0837506f6100c64381bf0f4d0eb61d68a1705b20bcc4858db505f6095446443ad802a285c16c82f3075a371617c82f504aa36d446f42f385e62d026e1c2811b15284600a8ad7068e28426e0c2f905ea1a14124860c9b7f1c646dec71d11bd36ee56889649b732374196888e9b6f0b641d783b503ba0bcc00a8a17067a36dc42742f385b2005450b8091010a006c4f3897f076a077451483ef1a5e0c7c17986829b6f0b6400a8251123e0ed469781dd014536d634c8691003526be19689ae909f0be434b884e9b6723745a788da9b630c446d846378c6e18f432789608c6f229431b88a29b630eb41f74daf98560a84153826b00ae1e241b08c30957b016c55e4a178306285a6d6c0eb18992db60718b6c9b571c6c47b4da981c2369e1248368936b26d430d4da585c60ed26d1c6511b4310b46954d9f8d1a1d026cec08b05f9366e3a8830d0e99366612e88aa9b2f026c4154d9591ee364e38d88c69b23060c1d847c58f561ef4095420b8f8a082a6c7c25504ba211a6c6ca2d1325362e1288ad49b1332841c54d878d2e1a3c49b4cfd85ba1a3c35c8682999b060c2b34ccb8c961b8a64fc4bf19992f1e3968bc6992b015c67e4c0197b230025e6c421193d04b6009812c936b107c64a469f802a26d234ec4211799035e07180d686bb1a74249869e86b30d6404f835c979316746654bc797922f1a175c4bf05d5307e5f88c1e901b130c4064c018986300264fc711193d1a9e26286a697d3193c5f44431883a10c26b3c72b1acd33762628cdc96c312fc5b04ce78986339a4b5c73312d532c62108cb0996b1ccc65a4c858e6632122d2c4c30b4904b61cb812c99731cbc65c4c9589863252654c3931951338e39b8ce2936b005c4da49e39aba278a520c54714812a7e31b8a9e9a23) (ReplayFast.packedGroup 6 0x1544229816104c639041488acb07020eec7528bc91d4e16745098d671d921c0c38687350e6e130454d8ba503ce07cc103816d01c203c407d8be110621acc4dc4bc991762f242ce8a131ace05b439a87370982079c54d8ba49c830f841c08315075d2f260788e6e974b100c24f85d706562e92565c0471c81098e0b08a270a3615440b381691152287c581846b07763a947538d670b3a130438186a11536098c1d582dd036e06d42c1858d093628aa131ca27076a060c1314a9b865a19645e44263943e24fc341826301462b2c4cb858d00220072131c00b0936098c54d4b038026060458180a29d9325244e48a3f132e252a753c9530c8e254c753832d0d520bba762c69316d53a463dd8ba68a37146c1c38161070a0c6c6c18547089e32966b083b4945f0e2c12283ae8d9f021c00d451b82c2151c22785410a3614f4439859503fe174c2b988d48a37059c0b08547089e05a4513853d145e132c2c181b688d70e2c1d783150521058628d83911aba11ac1438c8d0706359409b812f02c2393471b831f0d9e3a441298ca49d230a1c6468161026e3a42645c0f3020220ea235c46b1cf2146a235c51b1d3a322c28d871b08d6044c38e8de09d83167460e4de192ae37844a6446b8a3611ac645871b0a360e441c283bb0c2a3b02761c0f30202211a760cec1098a3a9438e855108a6222c4e189570ae6324a74ec71b12cd322e28d8137072234e42a3846b191639e638d895e99171c6c1c88137070a35741f18c8b06d2092445386531386222c4988573163d322e07981011d3911ae28d846b051639e407e839106d2322c425825d117939e6235828b0a3639e407e839106d2322c414825d118939e6235851b1d863b14229854d1cf13b1e0898c1c9cf30a2c13480fd072218541b48c8b049239e4089837f075e0b34763859d0a4e307429587150842141441b84471bae007c6f64ec79066097445d4ec59d863a3c28d4ec388d60a2c28d81370a8239e61c88e8d01fa05b438d8d5d1d0e322c05a8065037a123c24a858e88d7146c38d895f0a3611ac646812f072203f473c836888d7146c1c883830776323409b871b0e3a154476086a108d53b063818ebf8b3a255a75ec9030b3a3ade1438eb68a37146c46c4d8b872e0a1c4548d8b070e357475dcb21025e38f65aa88388a37146c71e88e09d7303ec41c4e3d872e0a1c71e88d70b3a3ade53c870d15d20e1a75ac9e5058129e61438a7914253ace38c89009adf07f46b74813902620b42bd848b0d69146e464851b11b13ac6751840507fe0cac5d34ea383d607ec3c8451b8c2a0dac0a1851b08a6151c2a688cb11a2238444788d711aa167427e8ea9183a111c3f987f90fea1efc65f8eaf03e6081c7518c4f17193abe2e9849f0ad6203a65fc73518fe284c33a83c5197e1c5a756c5fb1d5719c43064ea98b3a33125c6c4c1171938ee1d8818315ee3a9c70d86d51c753a9e0e18955132e28a4009800b10653a9620f8d671225324e2ce8a131ace2a342e887350e6e111c24e8c929d4713f40f983f5024e284c5d98be10e6a1ffa28dc8df0a36223c4398e9b1d431c6446a4e9b919e19740ff88e111a2232c2b98d710ba61684749c8d31ce715cc5418b1f01ca03b4125878891a71e445d383250805146e73988d3129a146c46180ff10ae2b2a739c8d31ce63a6c74981371d3f1c642a84e939a723a4c07f8cd69d273a045138e929d37289c0b381631d023a4e38c865b924e272445c8ac90b061634428885319fa1a44341865b1295234e47085070aa204dc4698e9302ce34e47454e9391a6141c2a881371cfe3a4c0b58e9a91a7141c2a881371cfe289c469816701e203ec69c8d5d1d3b109c24a84cb0a79234e09b8e9d0386097c4694e9d826e371c6ae816d1d0e019405a81b5145e0604213853c9b8f371c41c850700163a1c0408e85037a092412f85690b06163439f801119fa0b7457b8e2705f21a0c1dd83230d420bbc58f892e9d373a6c0e188c29d37141c6458551026e3a6c4534c0398060e2a74dc507118624c442b88470cba3a1c0458ac9036a15a42b1858f096601141248b1e9d33163474bc08d03792c7e2168b1f14f910be21785109d2b07cc2e94e938a0e154409b8d5d1d1a0e1c1c2816d051a0a2c1f18c8b014601944234e9193ee198c747c71d0aa13a360af8e7c9d1703c407d88469d1303c407d883299af03c407d8836991704bc51148d38516091c66b8c8b0756234a742c21b1d093a1e7408a2701453a1603280811d0706f4022858d08793a0614683e10715234e46981b69cff05a473ec21b13c539ee09c80df145e35ca73cc8c504aa09744144e77827237ec06f47598eb2238273ac4630ea6017a739c719113d39c626c84669cdf03ec40a4e6d8b1a2b22735c0fb1cc139a62b485d29ccf16340084e65930e28a2731c0fb00ca398610d816e9c7b04dc71e4e5f872e0a1c1c04e5d8f5e119257fc4f315fd396e1ab87009cb312cc2c74e57844e0854051452d8eba14b43144cff8cc233fa72ac17102ee04d403880a29ca70ef419483fc9ca3086c051491185ba2442696c0111a59393e2c089369c0f21bc703888c8cb71a8432d4e4d868225da723c3971c8d265e1a7821b132d392e145862e9c93028c1f68b329c8f35741f68a029c8b01940bb4e4380e638fa720c073014538fe10d81768cb7)) (q (ReplayFast.packedGroup 6 0x60c38c88b910a639b45144621994a14e428d804d0e7901b61c8806d1191055e41d81c3115901b61c8806d02ae05640a18ae90c4221cc04988d695d30e4407d80f11072070c4544a679d12070c45d406d80da0e44464477f8e1a2cfc29b473d87c60f84051846f95963982036c06d0b3a13f4574846e8c43167428f861513662f24437446f80da0e442ce8c1d1d5218541b58143111e3544368406d872201b446b425f8762060c1d78243106600ec0de858d00222bdc12f406d8722056409b806d08d321cc049cadb136501b60ac8391026e223c323806d151211041f1809280db056430a8ca5072204dc44786471cee14e4220804d0c422374036821b01460f84049ca67071501b60b7807308de2b2c234806d10720a241c58311063e1bfc37d877f0d261cf434a8092957316645fb46218d52186c310870b04d22ae45a74d518776146a652c44f151105660ac8b0f9d3a2382554c25105820ce4549c3470145282e14182c084c704044f8884a82b3056473c826292eb094c12d884a85df096c1b4426382b223620b0cb0f14150566177815902c2044c09b89030b3a3554769416182b20bbc131816112063a3c2a6890109fa25d407080fd152621da4bac54d120201dc2ce839702da079c4ba8d5110ed25d61cb80771cfd05860b08263072e15042a383851202113c47e83bb194a21dc2b98e7b12e9056617782631552044c09b812f02b20e5c747854d1db53b761cb8edb9d4e3b041b48ed984a6096c41b4ea786d23816129825b10652aa61778e0504c62aa4753859d1daf1c6c4ab4ed581e604044194ea780ee15341cb8e7f0e36253474fc9b3111539fe07e8e7f02d938161778e8f1553098c1cb81610a82151c1c2844f194a2aa41dd8e051d1b1c6c4a64e059c0a394638d89629c0b1c6c38184c5124224c444585731d4d329607e8ca49aab307448142ef85de2322698c5250e1a1c443a88e050c3d337e03580fb161e05b4505c20f01450bbe17781611a62337c5058113026e3afc4b18957147e14aa66fc54d1299282e69882ef04c605846aa85511d7e282c66f8962947f110c4984a0b872e03fc5878a0b147e0f8c42b80a2947f0e5c5878a15147d1f763ee83349a630bbc698854d11a934c61778d551d3d337e46588d1119e21cc46b84430c8a07fc69886af0d66359c5668d6f093e337a6aac54111a92c3e038821b02d9265e1078e5085df098c5878997009204bc09981610a8e044c43d815f05dd21ee760895285df35542ce84c300ee114c1cb8d790146029443d89550d5218fc17783bb174e0e0c3fa8269088a1882177c6a90b3a0e5c5a782ef1ac60c8c45d82690582243412c88329aab0e5c6aa8d79014535560528421183a24e443d89550d522ee45f187030e6a1cdc670487b80ee19941a0887b140e0b2c01d88329a9b243445d4997961e098c0b08996947f2c8c70f8380932f151c2288077072e0a546ae8385070e0eec13f831b132e235c46d859d1a9a05b407089b307c6028c51f89d9111210a43328d549a9b0e141dd859d03ce278c2e980a50ae6167443c887f147e1d443818403093e1cd439b86b31a9a0cd24cbc385070e0c6c1dd8d5d0a8e3a340b680f101f620cc41883e3014628fc00e899710292c3e283816104c60e5c58780e10aa204dc1c283bb089e233c55b8e7b8e1a2cfc29e4d638e161d1430e4b0f84c60e5c2838551026e0e141c3827f02c2113c73d8d5d1ac620e4035816d03ce278c4f280b711b6233c76a8573085a27b45558b0f10e13b5655485d29ac7141c2a88137089e0e5c6b180f101f635741c2838704fe125429e83e30995358e2838551089e329609b83971aba0e141c38e8d063605b40388d630145098e6528e9d04c53b4e38e8900994b32941318d838e36242a652cca51cf2098a652cca51da6229a652c2631386098c0b08ed3194a16741c8836b02863aa460e81131b060eec1c24d838da2258a652ced304c605844ab8391026e151c6468385089e0c6c6c18ca49da71c6c1314ed1867a0bf25cbc387172e0e12767c3af07063b3618a8d8295932b240514ecb814a28a2764c3fd07fe0cac105426384c6237a758cd05054d108620f8421122616742924ea79ae2174c2e887510e0607cc26886b31979098e13188c89cdf083c0da426391b223841318137022605847374e678b06399a737c8db11ae16742958c1d088623542a688ce84c7098c46c4e07989e3ac2443c0a90415098e13188e08a3728bc2354263911e098c28d81610286381c2a6899f11ae167444383c50786232c46888db119e21cc69884431ade07fc3578acd0f2a127c40148878b3a3a945098d670e061cd439b84c1153622940ff8887088621f2703c8d5179322a446b8ea911b6167460e836b0da20eec5a0846a8da3130420f84fd0b3a28fc50987030e6a1cdc35986d11149098e38c8262914b1304201849f174a0c9422187fc8da307cc10386d084c7146c2a8845302c20dac0a18263038628bc1dd888d11723a9445d8a131ace167427e87350e6e13043818c1d15362e940f982070da21acc46d46d1997a1eac5f087bd024d098e513851b0aa2058413188a31142223450f86d1070a0eec51f88a5132e28a4009800b10391b46446818d02ce05a4581881d0016022c05181b5037a265c0c1858d1c0e1b4444e829185ba1a0a131ca270a36) (ReplayFast.packedGroup 6 0x196c22889030b3a22fc47e891319922422023c06d00ca0e5c087804700e21c7413182871641098e032810f00e201b41cb815904c603cc09789e302e1098e0ac8065021e01dc2278a89009e01b4131895b128e24ac4a886391b9d098e03b807100d6011c131859d072e21ec4a488bf124d21ee1cb887b106209fc590487b8b3a0e5c45f87f1125a271c4f8426380d60e5c41989f102aa3a9a087c06d00ca0e5c0ac89c90e3a098c6ae810f0cc626944fb825304b6109a087c397050e0e0c4e4877f0e3a043c4a3892b12a225d416089e502ee038453f410f872e0a1c3bf8c8d02260e0c4e4871d021e25144948e05058227940bb80e101fa2a0c441426384c60564032839700da27246ae865b08a2244c43d895d12b625d43548d4304d20b045908347117921ee43d8e51072e33244c6c71b12c924e630e870b1771244e1cb8665131a12b412d82ca90f711442298397139224e44898953128a17e431c887b1d4e220c070810103fe15cc25688330a32199411985130bb2127421a8c3512a9196e1cb8137194a2a244f8865a925b03f44d9887c84c7113c0ac8065072e01b44e48a89125a256c4a3892b12a2110c56f811304c605ca496c15900ca0e5c2278a891aba01b44968ed71ca22854664892e925b0e5c4e4892d131a0b2c503825b1c0a20c450a87f0939303cc0978172931b0e5c1a083550266278c68d492d872e26344a98949125a16742168c1d13b2044c6c0498d8c6a3b5c2ce898d139221f44d9892693930e5c4e880f314ca04cc6b58341139129966468269154927461cb8d1902e60d040978d6b139309a41608249172a3b624c6c39701fa26340b989c782263b7243dc39701fa2634753406d80da2362310cddb0a4d01b603688de817b2744081842680db232405e806c821f1674293870d14f102f60ac8065072e357405e810f11ad10061918400821f167403283971d6d02f61438397026e2a244108e5f13e234dc213406d8e3201941cb815900da188446d86390bf204dc544838708822992036c06502b2271c589859d08a21c641cb80bd00ee043c0898133183a149c3868d79139225245dc806d1295043e73e8174817b167438c8397021e2524496887b085a044c5138c6f0179043e1cb8d5d0e32299c089838507c60f840518cdf017a01c4078810e96270e5c6ae8d79144e028c45d80710436070c7448176938f0e5c65280f1138d299e60e852b0886249a520c66511b901b6332806c942b18e4221859d10a5271e1cb8137194a2a244f880fb084d263609780f102e522fe322844310a521de6bb87f090a73744698406d89e61202032c0651cf22364032c0651b0601b23bfc391026e329429c8d390e7b03cc32dc101084d11a60e5852682bb3414152406d91920196032806d02b205741c880f30202041438d896308d237840898d391d8511a609b85391a72109a0aec8df0e320574032806d08d2188646a88d70b3a26cc439446990a603ec078846914ce167475484411072263414583bb0c661a8438144699062070c45f415d8e32235409b815908d204dc03280e100da056407d80f10a72109c0e18a2f077622fc52088cf0efe2ada032c06502ba11be38d88a6851313f422a8a8c82bb01944474093997e3aba032c15900ca0e446528ed7138616741c8871b0eaa215c0898a1480cb01940ac88df012616744d98ea08127235c09b80931d410196439806511be22a4036851f0e32057451384210b3a056450f82890226012460e8a290cb6390c1be873c8513287c513846f051202f66ae80bc88df196c23789c8851316741448047009605bc1c581e70776127c55c840315a2284c381873518c90a260e18a29043605bc0398dc682bb289c0ac894910f6044c45f81c3143e38c4514821b1cc62c0c418406590e601b40ac828902ba289c6528d5d017a04bc45d8ca51452019471f428992ae056409b8e7717923a0446181c310ae211c0458e630146097e0bf8e6e82bb0a244a987191176070c3108049025e05741be8a29106638ec12f8e848c43287c0e18a270c4220cc0098b0304363a1a310c00d00163a1c0328e6a8513289c09b86210a723a0402680a3043605bc05a8dfb036901b6036820f9cf22362036c20f170e01b448188c901c203f40828877194e2402036cb87041e01b430a8159026e14e4220844f026e03844498647108218541c38b97070a09a414483e301462b2c0ba821b10ee271c2b98b130c3d2e1e107806d02b23294481859d170e240438e820f11912e1e6528903183a044c5fb4a15942a02f2107c20f1b7a1c64107ccd7041e01b40ac8b87129a237c07e89570b3a3a7a5c3c1370a720e1c2208269170e229a66bccd71aa31c6c46a4cd78e36056430a806d19ae083c1b5814311ae223c2ce87551d5226cc08986d110e60eec07d80f1145e20e266bc1370a7235745cb8387070a113c00b800f05120f8c0518acb0e36043a107c06d02b2083c4a688df194a185466b859d1d521d5474f8443022624c40b88e4313c5335e1b488bb04ba09545cb812f1065083e03681590e36235465288d70b3a1d544d9811310e605cc0b88047041e02f60b981711c8202f405140659452070c0328832994b04dc5fbc17302e202f44f14bc9826e188259fc71911bd01b61c888df072201b47504ae98166175a429ccd7038622e239ec3b1075e)))) (q (q (q (ReplayFast.packedGroup 6 0x58a368c71b02cd18ae225853b022618aa0b1c4c304de09ac0b1842f8b961724201832b053639720b1cd7102c61e9c1bb8c870e2a10ba0b3c88f11aa21f41e081671d4a011c0a188a30ca6233c46b88d10f1a167450986d110f5228e1e080470286114c49e884b0cb6254a43fc5710ff9059e46f888f10fa147c1e0806d0286196c0b388db089618ac08989f48c570dcc1bb82690e1e2c5a0b3c87d11aa147c1e081430ca6059c46786530782232c315487d808e23dc41dc71b107521be51b89ed08661fea41dc047118d043e078810e83e71d44381870d0e6a1cdc35986a9174a07cc480406d9076389441d8e29107615342a0806d008e21bc43e889b112a224445088990b3a0f040ff8c830e1e0dd44b684031ade127c1808cbc90fb011c41d85411c4621f4452895690fb1c6441d486f90ea21bc43f8879110621f41e0859d14c22a6c4b68d67142628b438187350e6e228c1ba494986be1e2241dc83b041d24b619581fb080520ee41d89059216210638d88c889a31d446c68a2d0e06174469387350e6e0dd42688840907720ec478c46f111d23ae0f98dc4907701b4023883b111623ac1e088f691d707fc5f284030656253449089b30b42167446989570a8e24c432e8e72907701b441d48e595c21d3a41dc71b10760f04023814311ca147c2a8845310962352472c8d70a8e235474d88729077011c47288eb11de21d40ff8573136616842ce88f10a8e23a432e8d711d2501b6036883b1b7922962ce83c11d4a055c4b68a131ace28b438189410e6a1cdc1ba8a9b114709bc4848207114920ee38c806d80da257c036816b8e362362049c25d106d01b603688a70e36024a0acc9ed02b1024e447806d812601b40b583bb119203f41b48b45075e090c41d416b80da360c0b5483b90760974456406d8126011c03683bb0782231c07e8369168a0ebc1218d99108901b6049804702d63a34036854708a6050c4258ed680db03f42a8806d11720da412e8255106e043e0988a2280db36ac38d893101fa0da412481430ca6147c08789631146097412a884701fa0da412e813100da11042e6890482d723240b5892d11aa151c49e49479bda111a49ec4530c2a130446b492d925a235249ac6a11bf124b6329804702d6231c2a881430e3e063446588cf0c571e3445485690ae215ac496826904de24d4315862f0d4211042e68702926b185433686d50d2a1d0437786330882173464187030e6a1ff2496c37506e628b4089859518aa17323d9c1d707dd1e362168b1f14fa1444125824d0a0219263c687b301dd05ae023814302d6114c2a3864910961b444a44901840e1e5465e8b910ba223ce24e851090971b4426046498c92254a0b5c99f008e231c2a8851f0286059e08788da82c735c463487a70f2223cc3dd80010251024e049804702c605ac0b48167074222f448081c31446212a487c7030e9e168c387870b0e6a0ddc3078123086a260a1d6c0b10415055e13986471b1a36dc1d68b10817b0f0413989931b1a36dc4c7835f06c2073435981290f721ef405e87868127011c1d0809302ad0d8e0578ae882af058c0b5816902ce288c0ab89011159024e049804708de0e820acc42d0c262c7c30784a90ad61c2c2fd85fd075a1ffc3a7830b0f9e09ea049c1590c2a011c0a183630a3e16742a88453121e0f041e283c311ca23ac47784fd0eaa3aa42238b8d0fe61fe410387bf0125243e1b1851f0aa20564023890e9203097438d890092570dd41bb81230f15246635082690c59243e2298615098223bc30a8453098224d4487859d19061c3c3868a9b06ea1494381894b04d21104350865f0c59130628f8ea51d52284c26084470e6a1cdc64987f30ae2203a1b1c0470742058c0b5816902ce0d8c1e088f11446151c45581c3108a0974480891381163a0a1b1c159008e0d8c1d0490999061c0c39a84c516c90d8e1b18ed6920f10d430743639b56058c0b5816902ce151c38d83631386194c4618901120a165429e84410b9a288c0e187f08b9b10b422f84630b9a1724201829d163d2416516870306ea1a8413486331446070c2134901811606f40da80450ac63962479cc3d0f0e321c2808377019a144a451c653116a22bc459889304c6183c3858c82912710b445942638b421664216860f163e1c2c2fd85710b961d3c407840318ce0cac3d34159808e056428f859d0aa2114c1318919127a228c483894911e60f046418c9310f72a6c38787350e6e15c43818375108309bc3fe426382b21674023826311c6224c48082730c8e13f46c6875506da17e43bfc7170e8e1872131c04702b21dfc1d0804704c621023bfc59d1122227c1e0877e9083050c368477f99061c3c1ba8ea90c321c0a368c59d1426359c516870d1326149c36888ee82b3011c1d08e51008e056432488fd0a8e240a324c1430c92151c47888a10cb7191c1e0810e8c9323a444c83c1133e043a0acc0470742360c02383a1028611bc0ac8263878236aa0acc6491b56043e13989931b6e263c1d6861f06c228b426286b3083e168409487b90f7a321c05ec7ab06562ffa036cd6101bd01961cb81371a4232944f880bc808f2c3c036871d008e2414032839700da0564087877f1d79043e023890500ca0e5c0ac8907021e01dc47e844f142a2a24481410f82b201941cb806d1392011c48389051082) (ReplayFast.packedGroup 6 0x235c3848b6b1a1e1a4c37d83190da51c263468aba8983223c46786650daa236446888cb0f6a236c26088d70e1224d455847b5957228dc3da85d70e0619c449e47098896343c3178a25118e09a438449b591b223444658157085a19443078a810bfa17ec07580e3172506a650a88d903e606a24bac3bb0782098e1c288c683e7081446880e90ae631e40fa8dd9136605345b6889f119e234c46b859502261fd43dd8a25088a04ac5c488da8353000414a83a9142a23641028a11035215c41318ad103e62372131c571040a2ae446888cb07760f041e283c3118e23941c28ce9022626e454285fb1b9107ce46888cb1956098c0f983250656233c26088db11ae197c55886a116f21d3a0d4cdad040a2ae414a88d11196227c2ec8157119e06a46dc88dd054e330426f8974835308142e9859d11ae17642678873052a20f436a8a6507760f044638b331d9e0e0c1d783b1168a345c122828d030622a441c80a316d62dbc0d489b494cb081444f88d107fe32ac3d68325197529862c68a238d261d02131c42d04c6183c385875083e71ed40f94a158002280638d886093c714642ec8153015a2fbc22e84e300c627463ce880a8d4f135435349c79a0a05424daca29069e261a4c7c4ed0df5260e34882dd05ed001e20f80071d5204aa4bac79512ea2e3c5d78dd292eb1934327899c92db10cc28c495d8ae213542ec49519982100c45285a1176d244e44f869d0a2519ee65e89b919ba17ec33d490980c230a2237c46f0e9d23ae3868735180123961dd83f318b500060008967000201b638d88e080b7016c3c54001800201b44af416b8d52333a036c00102d5011e1858cbc8003000438e88df0e320002016c2dd05f10006000894d000201b4023802d12150fbe16c8b41076a34bc0ee83ee805b23dc01687cb9186237c1ce87ca91370da40708a82805b230c2b98295028600b446f8715073a095c289883b81c20da23fec25706d11f2e46f825706d203f444540018da2000442045cb8306160c2b3456d8c722a720abc651163d000638d8000805b0f040ac8157187a00b20abc169083a2a32000c83b0782055c0368295008e050c4658169115215b42b9887300020d7c1b08a2d0b9610f41ff801f000b2f9c1dc400191ae234446583c106ea0ddc089889b17221efc3e588e5025222540028001019a093c28a842d119e1ff42ca87b511d51ff62b5870306161ff2472c56b013216843fe489b8e6a2b6c641456d91a2232c1e08295113e00b43878361145a1d3c472859903fe11ba016c3c10f5a227c1ba802d03fe15b4201889b0bb105a61e0859d02d2330a475c62b11b500b61ba802d06ed239638a835f0a26144421a8648913f168474a446f88061764182846e91370c042374169878205642ce895102d225b47548703040e110c185889f12111ff6381815917221ff43ef88eb0d52100c1b183348ffb15c4381815917221ff4475889a8f5b081c20180b30bb1055e0ab86d1938623520abc8411076055c2a8845302d2058638d88d682af1c6c41d83c102b201b414a88cb02ae21cc0ff86d082af151c46788cb10760f040ac80ef00da0a54023842d02ae092421e806b01f6244c0af8160887b070c3d9883882d30f042ce84c11d521c0c516861906e903be38d88a8805b056401685130e1a22543a787bd06161eaa016c159019a04a43dc87bd0f5a1eac077830b005a23920b0c25900d6022c022800b122605a40b0843d06722a5a4adc501156d056626284c30e05055e328815880db01b44af806d02d502f61e0864702ae02f24a9c59d1a4d21fe1d7887f076925462ce83c119061c3c38687350e6e0dd44b685250e06175c185861909af2d8435a87fd105a135c3ca493986ee0dd44968403024a09bc04d832d16c501b649c8dbd00d9058e14b8162927b12843fd49398e3201b2483c6a9127124063268b4c914b337465e874e91471c0c3a8873719b9227e38187510d5a2f8c65e489b976e100a44ac4fd0a0204a243fc1dd031521f60808bc28f6703c40c08b45076a0b7416a87b3036a06dc0488583003121ee3468b6e9097060469e80188fbb20fc1d783b105ba0b540bf8e2f159114d6220853480db01b4482410f84e62d62036c047021e07fc036889b112a224444f83c10da315cc20189b30ada17642d0846f0cb70c0418285cd991e0dd2237c0b30136327c3ee428984aa2802036c10f10fa050c036894d078207fc2b9894115a224b420189b30bb20c942d0859d0f2a196c40587af0ca61734144406d8e3601b4087887d028623541e089b30b2a167446b865b11b618ac74d428989c610cc2508c7a821f043c368888a82cf1c6c439410f82ce11bc087887d008e050c368894d1d7e0f047528d8d145a255c5b38703098a1d4439b873510962a6c43f8288821f059c087846e8f6b17e431c859913da10b421987b50e9e2d3c357886e8f6b1cd43a289b4886312b4021847e885f0934483410f82ce043c74641638e1e1c4c1af836116921d3c30786710861043e43e806d0da2050c28f865b0782043c217859502c618ac4b141638a3e196c329816312611e3615284d197fe01820b1c5a10b2a0f0428f816306e6044c29b442f8a3e196c1e08c83145a24844a089630e1a1cd41bb811313ea230c49881c309a210b44238b910a2a007c3da80cd01dd058e137842f187a)) (q (ReplayFast.packedGroup 6 0x142644580f70a112a660db81bd0302022c00e4a97883a108c3054a89838606f40db808b030220e253cc181109606da53acd91126d190e321832d19f20a9c138805700ba2a62533c08513fd212e2c08589109525ce4b988f694cb044c09b8cf312ad28562c481bc942319941a08d3f0145272e2a7807711e605cc09b84509393087c07e8176858f34a428b41358cca01dc2a782c705960c3c1a089a1026a05d2429c07102ed1d16385874510a526d60788eb892eb153c4d0817102ee04cc56547098c2a1d0c39e845110ae24c42a7807711e625943548b5b0e0609a42ca870902ee08a4590494384a6211a384c54f00ee23cc3be89c910ae141c0708101155e12b4423856904a631c475a87088e7b151409b8ca5128627c439e49518aee10cc28849438a8a2a223a2c7450c3523ce33289ca913f1514593481d89fa340a320c4430d52190467186e30dc2186c25084dd0bfe26e23dac8bf0c8a110c3a58cb88e1304040798801108d172605287aa8abb00cc0208c908a171574280817c85370a6c237c25704a6096c40a429b911a097412a881c846f05a4591836901fa04041c2838307620ebc0998245092a062a0b4c12f07090016002820e81ab0c144be400784021e9a002c74307e20004003800510c2232c46880d5053608141ff816901d2038c075846f0f9215c42858237047224d438b429b800a1d0c1f880d5111e000443088d111be001c12483bb0782231c1d88179053621cc45481f387622bdc0f9429b840a03a42b9819d139e00a43da41f3907a060c5148e2d16d503561f88743000200144308205119620f446f800704920a540f9806f10e60354201829b064636e445488c70d2a399206ac74307e200140008861040a07cc14a83a911a2001c1e183c512ea044c64a81510f4e0a7460440c78f2e018a002c007018e227c002871b01a905a610283ff02b22f642e440d5840a0924490894107fe100c55c85c901c203a407180eb06d2244c0b4846f0ae2142c38489350ea216844a18a3301aa0542237c46f11e617622e4c2051572100c0a98a3312a215cc2b889350e121d442d085c892a32abc2374005800e031c44f871b040a24841ff8cab00de0a740a980e901c6092c002489f8e862542284c5091115031e1f887430002001c44f83c1018e1c6c48947b5840a1ed44f1491391ee0e3c45340c78e86001c1f88001113e254414a83a70e36081442b8921128201bc48980e901c6222c12588c30f12031c5144913840a01bc1e283c307822a145bb81530f4e0a743d8840504960ee42b9891292a30fc4000871b10d9227e1e083bb0e3621b444f8c1711ed227e124883b150919761ba87150a21130e1258cee800f1d0c1f88507000d0bbe21c84bc85370cac192865c80df03ac5f54007800201bc46f80070536130a09cc38f070a20040898139150a211c07082ee853721b41e088c3053623dc12b8573071e222c1b487b78386180e07b8509820e211a26ac36903862ff2261c4d510d911be3a88599098630f423744d5840a0a54490894109aa0ffc2b985710ad61edc509875108061c242d085c90156054c0a880eb01c6142c06ac6030771001e000806f113e21b445380070ae60a6a003c20507860f141e089211282215c461888b053623dc2b8856b12a226d46748405166a2e9c4dc87950f76202c00385d70b3a194c2fd860f0a1e1424542871701aa04aa003c571000e29d427149b587721f9c76587aa92a324d46748cbc913f0004037886d114e227c2b984d4913f32ac192832b131605643db87510b4232ea3dbc92109aa15c449a446f913e11ba023c70f0e1a23ac1ba8be1008e1c0a2bcc579155d19ee1538c6702962032260c1530982146232ec159186208ec3878d468b9305644a1423b990e30c2037c71b00dd001e2858be50f2a202c3d3856b0ae21724271867b0e9a19740a882a3000e26e4677867504761c5a14dc3c5078208145b68be50ba617642ce829b01d205340a9812b015a3a4214dc2050ba616742ec8b6d078a0f0414d80ad0166054420287b702550a6e10285d30b3a17645f28b6d187a0f0c1e283c1174e1eac04d87a70f761f9c3eb812b07722a140a8840519de25444be867b0536121c24e82d10a221c54388823e92a3081459a87b48cf71e54405897d00ba138a26ac2051572056461e85d90cf61354384467b840a2ae40ac8c3d12a2227c2ec87ad01d2273c5f7815308ba19ea4a8c2050bb2227c3d6840302b20ffc479874f060a32ea479cc3d0e1a23cc49a46038fca1f9c3dd87890f1e04ac1af8602928724d45fc897c926b1cd439b86b187721fac40146558caa2c7a33dc4e3100e201440787a50e6a1ac20d4c4e3180e201a037c8d9142a081455c81a911a2232c03788dd1982257438483bb078a0ebc16687b50ad2250c342864b147219ea3dac3c50782081466085d30bb22db4547859d09be2e9c3dd812b02a20534010899c8e13100c198895080df236450a81a9040a1b54037887301d21b4e2b989cf02a6130601289e280df236450a81a9111e081400089b5119e199426083bb07820f141e188c7168a0ebc1d881830da61c2446b8553027e16747548a2f0bae110441c84cf00de1202384ca27119e223c468883d1a1e236c4f6850f086a05340a98113133a0e2c0528e1e8da720f451383410cca174c2ec859d099e) (ReplayFast.packedGroup 6 0xfdc09347b58f4a201435486410abf1b8437184a109c1049e1e283c311a21e9c3d08ba70f760eec59183c1000a22a450f83b102f2134c070812712ea1ed446744d389fa27645f0819b005201fa255c3bb008e0fc4500871b111e20f46dc8659095602944548af7143e2d041d8835b014604cc0c281871072004434c808f18060bf2255c3bb14021c6c4478659107a234446583c507860f040028ba70f361eec3e784d307ea22a450f89a10abe19ec07680e5033212aa2afc3b102f2223c32c88d11196171c46b8545026e146c30a8a9b009e05bc07084a689a71f3c3dd879b0e36223c32c88cb000a10140f3855f09a619ee27e88d111962a445f0856f175e26e22afc3b102f2223c32c88d11196171c46b8545026e146c30a8a9b009e05bc070838889a703b407281950957049c3c48a8d15be30a422b8060894f1eac40d829b17b61d342538cdd0aee2fbc0ce84ab0dc90e263d5881b05362f6c3a684a719ba15dc1c48518894f13fc2b7855e88cb0cc40fd8404875b01dc1cb8a1f076226844ba8d1b01b6062c0518a530aca2cf21c4c4a703450a6e386829a823315e43a88bd30cf5011e29a8965128224841d688df0712239408c88f70a46011c0758465023e2a9c4b5870f190e16a43a786ad0f4d1196490894111be0e24291804701d623ac4728465023605146608cba88cb24844a088e509a6148c02380eb052a0dcc1bb826906be321c23287cd065209ea475c3ff1ca6001c0a2883b990e0dda291c8e5000a171c0fb80e90e12330408f811b0f56206c5ed8751114615dc557404791ca00142e3804703de3142023c0470cf5134e354863f169e25c4387870d04ee09d41bb8aad023603ac14dcbe1197904661d689650a6a0e240a1838f0232258c143838702261c2414d84650a3e2e7454c4465880607bc4b188e51282248400289570a461d4438188a3198e1c343508be1089218c40a589310c96134c232452392ae258c4a089210b8e275c49886570a461d3c37089b70dc5148e32b86ad0f5e20340a58b5085370c8c461825705820da40278e1682330eb41c789650a6a0e244a080050b8e1aa431f8b4f0e0605ac39b8d63088209a414d89570232148a14dc595071e0a546b9838702261c2414d88ea8e1307dc074814c8a47230c475825710750e264a08295000a171c1dd83c107860f1447b8913152a258c354863f0e120e243a685a30232222c57488c2823313f40fb80e913b205340a98be10232148c01289e90c351c2654a89630d52215c4a0892112ae2ccc6bc8383014609a4052861d120e1eac3d38601103633bc5ed453591be0eb44b28a6f10da001438488f70a6a2a7a54cc36904ae230a321c54f0c8514d6354863f02d61d3c381870f0b2a0ddc29189570a8a14d2384c3ad12ca21b453783f1000a2a7c1ce873d15321d3c4ab863f0e8a110c3844b11969e1c0c0b5870f0e6e0ddc29185aa953f258c4618257073a370c761836895331a843548963050e38da537c86d07760f0447b89c911bd0e2635483bb0e161d2430e83890c4127261cb82950d3924d65e98bd1186d23961008df0910f044c56f477d8116285214dc29b1075190e03b89c889ab0a5426a83970d3a21cc454821f1b22243457b89b50c851a7611b816905351356430885b10be0e3c12b84d48af31cd439b85788cf71d3c3a886ad101915e63868578875b229c490894112ca0cb432c83ad0d3a0ff420181f70cf61ab4370874f0dc6128449a467b914e250434e832d080607dc1fe8c07000d130e32c832d080608040f781f707fa00142e388870e9e1d44356880d0cf6130c003469d91be250449083c111ee1df41e283c3065a19641dd83f5184a015c3d387b100de2ebc1dc8ba7078a0f041dd80e9029a044c1c582690542092c3c4869d16da2f842b78ce08efb0eec196800518e610143a5c1e70c6f230c2c9c88b03862bdc2848a750b1229ba1d6c8a712ca237c31b89630e860fc43be886d0e96196419683fd11be250449083ad0e1a1cdc2c98887910e1a2449a48878e161b94305849d1269164e32c832d175e100c1fe80050b8e064c0cb892d03d6145c5488433101e2f5c45143ad8cb20cb420181e707fa21b44a080050b8e1d3c3a88bcb0d5a16542c9888b110e0eb407e82a70dca09243048369072223dc4728467126123962a7862b0be2255c2b48a8c8b2716540f389410b8e141c0c68193032e24b4548879512ae207c2a285ab0be217d42ab84af0b251d2e32c832d07760f041e183c511ee0e44472838507061014089813704d2255c1528c1d15be02a43a58c99171925ce0e18a988c87190c54448e587760e4411b824911c9190e2c48b6a8c6f25cc30a8637000a171c45389211282259419686a91b5a2d6c5d786e30dc209c413684a1153e1cdc3ff880f18421e2400381150c852a7e2508b4f17720f143218609184213fc2ac851088d738042354973953e229c4b98964953f185431b8669000a229c4b2886d11be0cb4354839116b61b8c13484cf153e295c4ab4a9f99b6110427e8a9f1262153c23c842913da36a428a4ae990ae28a41a38a1f12f228ac64e8af71b2238cc42c453582d614d41bb4ae1901e1f3413d400783de001a4e8c06113a2138256dc01900223842564c5870d321d0255dc57f16d52ae61d581b4954b2ac44984a9d83de30ba54dcc29184d))) (q (q (ReplayFast.packedGroup 6 0x1d1221ec9cb0a9e19942ae84ac84c706343908535000a18e4131425b84b6250a093c7210a6a191c09382950c2a1c8421e8004824f1c84002810d031a248442b8941118604741f083e304c6268419e87350e6e21bc124836901e60404093884705b221fc2b283b4887b215c44580fd06d23b3c12483e1172a25d4498438981520a9a131c8c310ae1c8408e83bb07c20f8c3a889a1067a1654093836912ea09245ca8930824f03840798101108e0b64144887f0d0a21546d08b3b1261047611b81691b1d04664ab813710d904364eb843d024e04343908005023a04640ac88e501c220f446588730b16098c14a864b11522a244bc81e705fe287c1ff88c70a2e0ee2131c72113ae049c08e88cb02b2130c44741f3850e0e2a08ec3c10776043421e89d710e6231c5a2811d1152070c0c8c1f304b220e208ec9d7087a1c84002810d10e6162c1dd83c1118e192c1d883af168a289c468883d0786049c0a186d507e20ea46dc888f070609a47668315048a0a946a28979164a20e41c286ad009e020409f88cf037a150c22584f11be9043609381f701d2098c14a87211982054c0a68bd9021a239420181590a46192c08e8bd30ea21c0c38687350e6e1b645f085150f0a00943cb8da100c504760748bd9023a05640c88b6d0f8904361e283bb024e07dc074872102a6013c66080050b8e098c4eb850702860634086883d07120fcc1d783b10c9622a416a82dd05b205e425380a500b2028c4678185030e20e45b582590872023c02244a791a21c845ec867b094d0e264eb88d1078a0eec09381f7198203a420283310f4e1e841d8817909a60e22131c12703ee275c1318ad1111d098e09389d701d207dc0a183f107760f041d4814d0226098a4ebc71b0879272620e84230c96183a28bc7e70f56071428b811b03a104665ec81270e4223940ac80050b8e0462480c38f152922961c78d52823b03a408e8191152114ee2a1853a87130f14390812701d22f640fb8cc1000a171c19883f307111f3e1c783848f931cb46478aa68db7150c22746ad80ba0dac6128a9b0f9e2a72246c0e90e1207d4150824b191110f636a8721008d049e390812684172b2c23d4127891a1b5400281270e86011c10589c9043e0fc438d843c891b1b54023812702cd10f643988a90b1610f407d8a88837f06fc5e5870f06ed07ee356826f0b9907160e481c5145a0dda0c8c56f0aee2292093c90104161b5409389c90322100c0fd848c83231b540238329065a1b6c325819101ca03b438d88c71196145c51687510e060dd438586d90c1a18c611a87c88a2f073428b83770d1210cc389860a83231b54023832d0c961b6c1fc832913ae15dc0c8871b118e223c4658517145a1c0c0e883750d421aa436c812504d2236c6d0863111ad275e36a8047065a192c19482c70e36231c4658517155e1d42318c631119d145e0ac85a7039a0ddc1b9870f06be1d3c5a786a515c1123648080050b8e1b5409380470806064c0cb81eb0c962a4428b86ad0919145e5488159058e1c6c46587951146207c5ed448d82b21c0c3a786e10dc61c3439a87370942145c2d5841d09190b1e2198689058d240610586d5024e0ff41ff81eb13921b6e36a804706520cc40028d930e36192c46586db0ea21c0c451870b0db237aa36dc8cb0b8e27a448087370db61d3a480c5950b8e05643ca881f13ae236c46589e90b46235c3d785450c56240446749e982b21e5440f88a50b5615dc2198a8c93af1aa4588420b8daa082a4e4c6d51402011a4b8c4fd12e107ce38d81f2895b01dc25649b78ca22d2a087c731021d1f3633187cc936b12bc258874092e31c1c61a48a582b22292495c733125518ae396862a89af131426b44ad8e3a12b249ecb2318811a761c8869c8e7b0e4439e44bf897e24f2483c729120d05ae394816a921b108c62b489f8e5e35fa11bc391046d18f60058cde821f18f4087481d8e563aa23eec01515511f362a38ab48f771ca46f34169872205a23dac72f103919063978d6a86f70e6c1bd44d58d2a361a255c3151ba9082e1058047000a2804077871b10e6162c10f81c3136a2a2214dc71b111d082e3258047024e0014500820b09561c6c6c588db0d5205ac3a7870308821c342ca889f11ae16a45ee840319820cc414d44ab808e049c500820b000a0ff41ff8331065207ac14d43f780e20b0214dc159072e0a5438d88cb107a22a43d287a7143e1e5c14d80e101da03944ba878700be233c2fe842d0c161b74233429b921a20f41cb829b050e3aec1c3429b82b2232c14d8db285f31c4428b420b808e0014105871b1b72223c201892d032e064c0f58a9111ae151409b83f6816b02d417c43f7919614dc2ca875111461c2c3448dea8417011c1fe871b1b71049e02383bb0782049c1058875168a218c4558b410fba03ec422420b8416049c1dd84d50009082e09380470416001432583f317e20eec1d78a010e3620f4439858b043e36445a28a2707ee029405182df05c226d441c8e9700210fde1e283c31975082e09383c50786011c00285c70e3636e420288d110e620f410580a5145222a2093c3c1008e049c6c943ad8cb20a92093c047095606341e283c307760014500839714e62c8c54a89c91196234446b88db024e0cc432088cf0a9e0eb445441278c7e234446583c5078600142e387b507e6) (ReplayFast.packedGroup 6 0x31e4498865303ee01bc4a08709022603a45ec80050716146c134848d12ae150c4fa42e184ba194c4a080e917b207dc0a9810d08060a741928a8108660b8438587350e6e1fec30642e18e42194c540843317e61d3c3a88ead12690b1603a80c884bb058c38d825c8063215c1a08081011a00c405189370d7a0b842e18683075e258c342831b15560b143328930891713fc4dc425d9186097444540d597a6035212ec721008e058c002825d0d1e1a5c20e4489815625f2242c30b000d10760e188570a1224dc2c0818304a909763908163000a09742c0858910960fbe0e189371b1e211c16e808b05f50976390804704ba058a132c01301ee35b45338a7884bb070c42b850904aa05fc0c08193108d09560dd8a67036d064e005808b04ba3b420b1c721000a04340b180e911be237445487730d2a306456485690afe2dac55782dd075e2bb434141638e4200140868a43024f058c46e40bd838622aa05ac39d0cca049a049c6d1005b095405e802d0e86043405a813501261c6c0b1c77312e9024e1f888891182087c2c587b30386249a016c0bd012602d4016810d04aa250c3b9829b0e3622a460c8ac90ad215fc5b58163119e13bc26141638ca210b40c983230a2214643a2850c8243236c22588d6817b024c05a802d026a1d0c1f888a71186237c1ce825706d2040407983ef108d00b609a8721021a09542e38653005a04840b184ad090a02f43a787030e1e1c2c39b837706ea10bc13583b9039a1f943f087890f52048c2d540bd8e4209540868135005a04842e38163090a056405e84ad083a1c3c39a837504de0992242c91d10f222bc02dc77300b5107639087510b2a1a8412a85c7024204d40168163021a10742538942883b1c8432984ad083a056405e810d085a28c4132441d84de0c94633837517fe0ee4125836117cd099635a8c071049058e08688f510ea1dcc2c58b7b1155048612a8135005a1c843298159021a171c4968d93017a04843a787030e1e1c2c39a873706ee0dd421781cd04de1eac04d881b104616ac49584850d162a5a090c1630e42194c4968159021a1c3c385873506ee0dd4217826f04d61ad4416882b0f2a07ac090840300120a5c20e860e82c71a843908163021a171c3a8859504ca129c48e84890915129e3b989850a9e13bc2fa85ed03ce15fc201832310f5122e4b086d912aa153c31544898e42194c3a8892d02b2043427e85a917ba100c192809b0f4e20ac35a85fb085e321c38b42658ca624b40ac810d189e0ffc0f587ab01361e9c40d882b0d6a122424585fb0b5610bc253402d84ca1c840168534817b1c8405e841f171512b60ac8721189e0ffc0df8ec884cb1c8429a8159124223dc05e826502c624c42a784ef0e42194c4b18163126224840ac84ad0e1e1c3439a837706ea2f74089826b080627d414b89571272243a256c7210ca6258c0b189310cbe24844968159021a1d3c3a886a11562255c27e85a917ba234c20187f506460c9422386fb01362b7c342882b0246303c35a8789086a28c20b1c7210ca624b4086842d03260c940b1870f0e162ef41ba41638e42194c0ac874f0ea228c435a882d0f2a07342d3837702c60dca132c72102b2248447b80bd12c624b429a810d0b8e313c1ff826503ce07ac498809b0f4e153c277882b095a16543a887030e6a1ad2256c92102b218ac2f789570ad22a4407684a7990e24aa132c72107fa056449088f7017a190a09aca0110d902d647980b5012609544b98773134221bc38d888f107a0e5c4db88cf0a9e13bc3328077026a27f42538d85095a010c13249b7911e1dcc21681930646362c60c88a911b6161c2bf8b950e8a2daa437c77310de268638d897590e6162c60c486f852a1dcc0c6871b107a22a434a8ac90e8221bc1f1857f067a2dac16e89831a6a21fa321c325085a24b4329810d07fe381c0f587f5032e112422f84630c860a7425089b6832f10b453f81951519064e1fe84030326065c28c487b90f61bf24b9c10d016a250e38d88dc91e7280405a402d90ae222c461821f03863a2c53c8847011606d40de818302fe162426a833d005a24da049c8f31aa2024a479c0930e3623ca437c77310dd249e4b980fb003924666cf87410d2a2dbc6c8887091e709544348773077621be4548c1915922bdc55d4869821a237205ac0b511bd0956390874307e200040028868824f01dc4fd409391be0f0447b83bb016a21a445c8169046e095404940b590da0e4409380b48f8b0e4453d427586ea0ddc13b827515591e860bc819e8e8b09244c1473d8b3a32d236cc927021a24ba356c53d135a159a33dc0851572247a321c7a5100a13922ffc5ff0c35145e08f85168abb364453a84d514c5148e34b87008a3b363c461451799ee2a9a269c11f0f9224641b944c38cca27f2256c6650682281a253c2171a3510f6081851c8517010c21241358a9e01dc479839713ee04d4228405b8d2a372a02ac05500b5098e0818e44823b0d7434140b590da1c8429a89630e42001442b88c3023a0f8c1f0833d1342028c131824906ce095412e8975108e24c409780df136e05b41d586850169098e461836901e60404423828b15a9049e3908535000a21b4093843d04c6229c445873d01fa087c32189571262110c3228a6516a605b221ec6150e42229c39e845112ae10f449886450886)) (q (ReplayFast.packedGroup 6 0x1d842ca83f103e60ea4763838483e7162c3b4875f0ec2165441e8507091230742468113013e07cc45482e7099912262c587690ebe34ec41e86bb09862daa069c0d5018e1c6c08f83bb047a30742ca87610e121d9c06988dc847b1da429a40d38e4a31242d484fd000a0ef408f83ef109a2b7c3d38795083e207c11e820512ba2a1459a815119ce03ac069899d0ce619dc50b423d823e1c9427e880d0b5a03ac2ad80d282931a0418c84cc818f03541dd83f111be122406386d5029230742ca823d0b8e1e0c3b0423d8b2a0eec11e895e82930dac08983850716244c134832d166a19640a440c78e4a147c1dd850702862594063850b1c2630744af85530b2a08143b28adf02a21bbc37986bf0882013c28a40c792ca12241b5872512820eec002811303960e141c5891304d2194c291875f1c26312c4af8205018d148e35086bf16b2258a28ac481147e258a244c85707760fc447b811f09121b5460e85950e121d843b2888b0f060ebc461868106322d0464e8a7512f214243be448991ee047c1dd89650a6a384c4af8205029a038428a83bb0286122228ac7091115122e27f85128327222c2c4895e81ab03541dd80050326237c46888d7143a23641028b35111e122c4638def182a22a41818b41149e072c3848873168a0642245c1930776237c46b8a1d11b2081406a8b35111e234400283bd077e1014191833111522d0416780e910e62d1441c808b04b2367451e869916d60bae2dd85ca859f026c3eb87ab10361e443cd815317660bac2d782cf19aa000c03141939dae035438d819285d71eac40d8bb302a62f642d785d719aa267401285150e1a1c4417541938326257c10283bb075e1b544af885707e21e0c59a87610ebe101445385950b7616fc3408319064624dc05184cd1186022412b8cd50bae0bf449884cf096a198c03a844b08f9064e1dd8ed7143616d40c98769047b1d9436a83af0d020c642668901114e2cd40f381f70c6d064e1dd8a1b0ed2215c2da8765075e0ec4340831903260384074888b02fe08f453a41938776286c3b485b502860ec44d686d50eca0ebc3408319099a14ec498865711ee0efc1de8921128214f4220842d1b421a243a985150d0e122a06ac3bb0c1a035432185df0776148c074819311be21cc3b38d910d2e1d7a0c9c71b1116364451388c309aa064c64e452387760014596836b0d7a237c46888d90ece081470680a5080a0c0c29146bd9cf21c6c10283bb000a0dac35e88a714ba1f3a35ec941040a2fcc60680c7818e293a06ac0d50c87250c4b240d58776177c30683ef01aa0384074864311be21cc3b387610ebe16ec34bc6bb0d1729845b546438776050c38d888b091336445a283af0c86122449b82dd1185190e1f883a70c5714741b4448984b6344446140d5877618346ca8bd90776122406a88df11b21d9c10287610b2a39a460c40d59cf21c6c10283bd0776229c2028ce9075e2a140a9806f059a0dc41b6829d01a912261df83bd052a18ac24488d88c570a541df83bd1cf2122610284050912054a306ce131436177e0b089568a47170c52744ed89da0d3c29145a783e6169a2e1c1c1181516a60e581cf1839169e1d48a0e8a6b047c285ca211839034e6778c8701a61c5a261c4e90eda1d7c36187610b72286c20e8979010e246c1628554895b25e42c48988894f0e3c4008257110a0da2246c7610b2a16e460e80a30226362220ec76d0ec21d7c2dc8e0a858b0d0416243ef97da24ea1e2c72519890f0e2b289ba85bf0b7c171801b047b25e405185891c3908ee0708c7706ca36c2040c6970325011e1d783b111562cb4023851f027e388418a89790101011e4558d91075e0ec41f8823b1176011c2da831909f108ee45e88bb0b6a1d9418c8ad9002a25e20b1c4f9146a26ea040c3b102fe2d141d788bd11562cb47108a2f0146049c0408814808f05fc45e8047117622ac36a85b5165a1d9405181270d022b641c188b7001e0e3c2c484eb010e0d642f780c90a8601f2040c4f90ebe041c04085df0379049e3408c9a81ab375c55640d38e0a08f41bc40c786061012023c8c5117a230445d876d1435001606a88df018e1c8406983ff03de07dc0f383fd015e03544a08047000a171c445892102c6229c6278127153a001c46180e101c603ac3c4823b038629e447b8637108e0f8c329824b0bfa24940c9416381aa031c39080d307fe07dc0f38047000a230c445825703863444284841d14f2126434783ee81a7034c0b142e195ee2daa12ec0e1034b21cc0acca891151034e1dd80d301aa1c84002874b02b1067e486860e82b3031c390840506460eec06980d5008e222c4618b4515ee363c2ae40d381aa031c08681f701d20ffc202815312820f141e180ab12fa031c0fb80e907fe0f1406a8941078610140a980ab0f561f0c0ac870900de034a0acc57717c2142c0cf40d38f4a1e7c3d587c3034a01fc2b7819b01a605f2093c15917b21c842bc880d0ea10356077871b0e42001408681270e36031c390800503ee03a41ff83bb10d21dcc34a87410ad21e841d840c782c61c6c170825d12821c2408980e917b207dc0a98163021a0a5424684031466035438687350e6e14545f08785085a10d406340d58e421d3c06a8750891b0a541dd83c111ee244c1c242e184ba229c17083c111ee0fcc1e183bb0e42) (ReplayFast.packedGroup 6 0xb7c1d4404985be16d43b68e151a121d841fa86c303c2044c02480a311be1c2443989790b16262216fc0290e360b7c1b58857095a259469988a71226356c72483ff07fa07dc191888b1186021412b836905ea0b6428444ad8e360b7c256813912bd12b642b876d0b6a3854684841d18ba258c35086c309ea1c8c2fc86390c36110429e81130e12222c11184ad1c9e17ca16fc71b0272257c16f871b005216d447b89651282248439384571a66192c62481911116229c0f383fd1ca60c8c00388c30386142453c8847003e36744758c8704ea1a146d0896315f224c216fc71b0272257c38d84570eda16d46848a1b0d86222c42b82df095a25fa285ca77114d130e1258dd6891b14ec498448989aa230a20ec3ed083911a6555893087eb0fd429e445783ee06421f9c3f307eb1b6c29b43f38a7a044c38443cd8ae225b21d4c13911b10e2e2dd86ac86cb1ccc28b42ef80ea11f2172c5950f690b7e2da851f0eda37dc50d8d09024f0fa409342b7814a018a158c24b0f0d09960c0884b04c90aae6778bc48463165429341a9823e00a460e8aa706e60ffc1fe835f060207bc10082051bba001a0cecc1b0aaa17c20c8c02907fd04e6014898a824f1aec69640d5809e37ca014c029000a2c3a063c76716f502361c2838b056e0ea2018c867141e0ea47108283144e364401881270eca1d7c3b485c080630ebc16e83b102fe169c5078e210a362cb426682ab0562028c3af8739130d00a604680c710e622a4074802909fa147c01883bb07e2050c1d783b105ba0b5409f870917322a4408f88d90ad2231c3b48c190b4e13343af40c7877600c4063808d0052147c1f88143075e0ec45a28d91027e05fc2e080d5118e169c7108a2f09f2146c0c88126818f023401480310776050c0f9823d118d029e26f85d8805302341dd803111ae287446c80c707ea04e40d4887301d215cc1d88179015a237438485c302a606744e78b6d12ba00a405389bc815b0ebc3b38c19160e02b20d4c08d00620eec06383f307ea001446b8a1d11b204e44638d91168a0ebc0c688cb11a202b40d488dd0c96257416f8231039e045460685d301d6143c2b5890d0c161a1c35842df907a0eec18686e30dc222a426784d90d0a2d0457b8a2b119e20e41778b6a84630fd452783cd09be28e43f785d90d0e2e420d4c5690b1a174c6228b6a827302341dd80c70062001446b8a1d11b223441fa83bd077e035443980e90ae608c206ac3bb018e02341d883af077e0ef4468883d031a05fc45483b905aa1f9c2e480a2815b1d9c3b0875f0b2a1a042e98b6b0ad2288a046c71b006300c427e851f11be031c1fa83bb07e202344af8b99111602b447b83bb1b22289c2e0876102721d92056c51f0a0e050c2a984fd023e21344b781510b2a110402787610eca1e0c35f86ef0de6258c2408cf5126102362d4894110ae0eec002808d111603a438488c313b2044c08f83af11ee0e141c58913071e3b3463c81f51262293c5f489651c2610741a78afe811b147c1fa83bb0286023447b818d10ae0ebc1d8813f07160c544bc8636811b215c1dd811f109a05342ca83af07622d146c880e10eca05fc16f83190d02211c4bc8a75011a2852018c95711be031c1fa83bb07e200c444580e901aa02b44af878305ca23dc0d487650d7e053408987cf0a350b962b980e9128200141de83bf046308c40a940ad818e255c018888b01aa230c1dd83af05aa0b74074892112820fd41f9860d0b6a1db43258765099a05343508113039614ec29e81530dc61b8449889f3015a2fbc343842d11ee14641de8d5e856b297428d4231976626cc2ec85af015a24520d4c5950b6a26cc4af40d58776286c3b0895f01a716544d9403191be031c1fa80d50062034c09cc36b1282215c1dd800507e20ebc5138681063229d405180a5010e04e44af87830d7e0ad44b181cf0e4618e452783090a4504e63408a750632063442b89790b1206f42c98365024e0e0a069c031018e255c06a818d07760fc43b284570b2a16d44af87830daa0fd42eb849f11be0fcc1dd8139114e309402e8057035100c646f80c712ae03540c6894110ae0fd41f983bb07e223dc1de83bf075e0ec40bf80d311ee0eec1d8817901ae05fc5a283af031a24844a081430eca16542da895f0f06127c2e985690ad6115c1188509108e00c400f88a7074e314c1b4805704921e2c150423185b2230a018c8570682096c6c8818d124225042848847006206f411880a5013e26e4337855d05c9115e31a86390ca22a944b140d5831a255c46f89211282031c1fa83f30776286c3b0875f12be16542df86a101aa0ad44b2864b0ba61b843438b910fd60ee215ac8f707761afc4b187230c72148c2e9826907160e0c0898913029a0544287829913d903564a0885707760ef41df83af01a70c6405180a51975031e00285070286035428f80c70e362344069845711b2154c10285a9080a0c0c15a876711ba312452742b5918e0eec1f887610b2a30741e285d702261104267838507160ea415b82b5050e120446d87b5119d115e06a80c70e361c9406988c711a220f427e83bb07e2050c3b48d3b0ec21d7c2ca81f310e6149c089845711ba107435d8b6b0d260e141c583a9056e0ac448b44578e4a13f4074846903ee31241e289a90606054c4ec8457004a2cd44ce41f38ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x22a403688c680fb1da42c5800b15920b9c476406d831a001c01287690b162b24173800b16d500961f787270052012446588d907721f943f387ab023604541bb80251509016e02388dd000e011c031876700b62dec2b4858d0b0623645b585d30b2a3172031c047115101363b38dcb001606a2023c71b000d00961af8c58800f001c0148143111607dc07488c3004a0f9450f83b1008e229c568896500c6257c2018323056a0f9444588570d7e142c27c8163146a24c40ef88cd09aa197c4c780a2808f237c1c78db0804b001c44580e903ee24844a0802911ee1c9c01288a715a225943298dad03ea1c2465889df023e2e6429189571a12257a012c00711ee222c07481f7128200a414a804712be15cc201870902a6273c3d685d90236009422e806d13c5011e003888b052a23dc39380e903ee24844a08029009a2394201870902a60ca4089811b022e047c3d389570b6a011c03e8c870f0e26741ba8235170101f602989310a760fca026c00711ee222c38489650226047c026895680c70f945a0876d14361d7c35f846a809b38541fa404b8ae215ac287819e808f18fc32b848d12c5004e37287271b4634ac5f782de800f141c003871e801716cc6fb40078052001c00583e5144e230c57b8013114e257c64e8a75040a02046dd401387ca0634253820507ca2d141b5818d071e11bc400823b06d1002e0c6804900520fc40a188c30386002c4a0892111ee229c1dc85090e4e194c3f28c6b1b1e36b40658bd5129230c2005c8c30386001c0c6804900520014283829504ae002c1f383e910ae23dc4af83b90a12028c10287e70fc202941a38987123e1f6c3d4867f075609542018569161212e42e985570d361b5419a8099060232142d7400b838606341d883af1b2205fc16a82dd10ae327428489370146022c03384b5034d001e0c680070016004c50f83e5165a25e42c9401384ca070c1f881430c06363c635400b8b8e00140a180470026001c1f8814311560e9c11e81f312f2002c1f4897f00960da4124806304c2005c1198243027a0ed40bc818301ae021c2b48589035e006c3378c3d014a00a40a1888d116a194c6d68789009a32c4027807d08da144415388bb08660c9408ec5a51099021e0de80870176006c2f9876d0eae0472031c14307e20e9c1b482491156007c01d8035037a15a4026c0a50052223445a8cb10ca6144c2888bfb11260c8c458404b8026050c1f8800b12fe0fa40f98979115600a41b3810701ee205409e804d0096091c1da8269052606ac1b9811f117614f429b853b1c2a1894313807d06b214b42f480c880970eac171804a809b16242c081ac809706e466686ce801707cc4bc83af1b220ec415b876105c605fc007876d0036028c1ac835d0b12021c27585ef019212f423a807c800f063446181c304ae001c1c7850906d1001e461825704ca070c14a81430f6e0da41a083e707d204f4200800b1092210c025804d107e10741da81790306035c0038e190c5e126c15f8a18800f00a441883f5106613f408f8aa719ea0dcc1af827705561e64003814d02a203ac519806287eb16d41fa441d85ba0eac20e81bb0122126c2d98ccc883b16242c0849a8803028c4bc83470cf50d0646187b707620ebc6c8817f05aa0b7442b80a312f202140de8589126d0b7e60f843509c20dd46438806856f353c1d7423d8b2a16d442688ba80df2344463806f1962144a118c1bb016e06da023c36b07ca011a0d6c10701ee06b440a8da5003507ce1f383af06321d9200ac3410692004e009800b002a20520d4c93f16de1a3446041a783862d141d783b1091e0b540bf8a931b3906460e1883d168a0ebc6c883b110720b5416e8b6b02fe022c05183471b3a12c425a8859034e019a036c3291339019e033825900890126002804900da0014024896682732e8427140498352012409c823105be236402481a9047a08c416f88dd032207dc43981e7005234cc44788df107a141c0a182b708ae1da41438e3703e6162c3ad83ed0be617c4278855485bf0dac01481430e3625940c88d3303ee229c16f869f0a110b7e38d89651a66229c4898a98856f08f439281a90c7217e427e82df11be1da415b42df83521c6c0c881e703ee0f9431b42318272083c11e872509fa06a402480290a0e050c3b682df08ae1afc3ae875f0b2a0fac25680e9046220f446f8873083a162c4bc891b0aaa344c56042318eda1afc3ae85b30e4a1c6c42b841d09ea08c40a2840109121bf2256c76d0d7e1d742ca8725095a331453f84411582233a256c76d0d7e1d742ca87250e36331453f8441158224c222bc9630e36236a16fc76d047a1c9427e81a90c7217e415bc3e505bd08f602485de835301242ef823d0e36234446581a9118d08f64a0892111ee06a622b81a8833b177c27e8b0500520fc40a1819d0e360e8c463811f047a0adc46d86bf046238e215bc11f107a0dcc6db8cf504d2223c4678a5912fd06763b684fd160a23dc08f8535033a03ac15b89630d7e08c43ae42b7823e215c490894100520dcc6db883b19ea09dc3cc800712fe0adc0a8419d823e1db4283814316ae165454885691a16067216fc7610ebe1654350852716d21872024c02905be012446e88df0c960ffc0f381f7040a21cc46c858b0b6a1da42f98e390e82133c58d43a9814625fc6a440498092) (q (ReplayFast.packedGroup 6 0x8c611885a5036d1ab60978a0e89db089c42944a787de129a003c397000e13b403b844c890712cc25784828d47352c051467b873e2b1210ac67b042a169a1fec40317ba0ff2098c44b02611a7e1a0875c86530ca41de84028d2f0fdc34141e18c5205d2032c0650632348209ec13d03c2075420b467f8b260ec233dc67308260f5c31446778b9610620fdc3db03f519ce1ca841508360d5c2e5466b8ad22b4a334c39f08121894333c1330701198e26e87ae8cc310441d8817f0c49148e1cb85228c7b18f432fc1330145051611e8145042a183231bc35115c518ce00b82d9038621fa15fc5930146074c20841ad857e06b212ac2bf04a90ad615f82b482bf0afc0af423d857e08f2102c2bf0409080615f820080030afc0004081857e0202317c2bf132d0a2e15f828a828b0afc0a242c5857e0b12316c2bf142118a615f8e568c4f0afc72a44ed857e13b2312c2bf13b9188e15f8ca88c430afc5dd4615857e2eb20c4c2bf0311183615f8aa2884b0afc2124495857e1252301c2bf13d5125e15f8496891f0afc24745ff857e23ea2e5c2bf15cd172615f89e487db0afc1f645bf857e25fa2d6c2bf141116a615f8a02867b0afc19e45a7857e29122d2c2bf13fd164e15f89e681470afc051430f861e0a3a2c4c44517e902f605e88748abb16845e585d28ab7001441b8719108d0bbe33284f305dd05ae22186450d52227c0898e0302d511ae1f9846a88af1b0c1ee87628627185418941498c2a05220bcc17908ad15066ff84568a7718545cf4007800e115a29aca4908ad134e26984568a5b229422b45299202115a291ca9508ad146e69c84568a2f185471545159222115a285ccff08ad13b6726845689d718546fe44cd9c96115a262c7cd08ad130671b8456896f185476644b599fa115a258ca2508ad12b66e18456894f269c22b449b9562115a246cd1708ad122668a8456890b341c22b44759752115a237cc7508ad11b630a899e88d7269422b445d94b6115a228c9f508ad0a361468456850b0a1422b444f8c4e115a140c28108ad112e2258456883b1b0422b44018d92115a1fcc6c508ad0fde35c8456850f0a1c22b43f58c46115a1f9c66108ad0fbe33184568773185433543a98cbe115a149c61505250e9e30a84cc874718cc22b438f8c5a115a1b3c62f08ad0d76314845686b3185436543418d7e115a19ac61508a10cc630a8668864b185433343198c2a113a180c97708ad0b9e20b8415068a0e92055c2a101560a8a171c203138d0b7e51b802f0c150b3e08d81f102990afe41e871b10ad095603b813704aa278472b42b787b61dac3b042b591f6287c72b42ab879e0eba137c4df065e1b92132c0711c8d00a626c8d1d12a616742ba85d71ade07b466e80290dc5057e72b815f13c1098603b839f0595077e2b981de84bb337401486e084ab151c572423d883610541a589e684770f3c1d2420593ce266a100c39f028907ee3b78a511c8d07de1e78de483e70f1c0fd4035806a03220f7c11b03d205320efc1ed0ba5072e2b98aa0835b106c20a83d913b906a60798af0834f1c74049402d800a00b20cec39704fe0fdc723419189b61742075c0eb150105e632f86b90df1019603b854100c9058e18c831f0765054601e84b7087d04c60988538828b106c209822713cd04fe1bc8375039604a2093c72511ad035e3958620818f0cbc15240ad8ebe0c5c3414099888e048c56f408d8492274c1654087823e13f4294884d06f22a9c135827304de073c5c6844700ae33c43f9408192fe0ea43b081df076101f61978327137101be27986fe80db1674295406387a22d0a02dc6a30bfd013627e8c1d0a4a048c4a340478a4e14940928b8c8063351464b8b4e80531d3438183031979009613f87dc800308a472b8000802713146cb86b6800f0a1c71a4005800a001c4708007000a3a72005c38f0ff9001e003800b07ca0ec40238013004a2e6c03188a8804b004c102804700160f9400383f10286009436a8031143a2362009c047000e002c1f283b1165a0fc40a1804d1152016c46e806300522b44002887311a22364074801280c71da45648d3b0ec223341e1405b943e0f941d887670ec215940ef83c30146233406e808d09d90136023800b07ca00a40128ad100c60644447403187ca0ec409f8030804b002c1f28d91008e001c0128af70092031c46e40498b1a2daa012cd91031a23043b389190ebe163435d88b6802715cc548814d080623946348329059d002e003800b002607dc0b34013801600a40238049009a100c01280e9118e004c46c40258052100c19488e5004a21d2026c0490016011c4548007005223743b386950e8215a443980e9107a2364056897f014a01bc260404987e2050c02383a30016001c014804915a2100c191887301d21c240a988c7111e044c08f804f11ae16d41fa8e390a7a189c31182c88093011c00388a90ed22b2446e819d1832147c50e8d090afe049a009c331065200a4568800507de053408d811f059d002e003805b040a1c6c46c804900b600a400381ef040208141fc871b03ce06343b4858b1b961a14005804d002601f412e8bd900d9004e02483f9040a08040f7802911561c9c3258bf1152e1b8400980eb028a0dcc41d8484809b24fc026406d8c96004a026c8c1009a22f202dc0470052100c02d88e50652) (ReplayFast.packedGroup 6 0xf24171809b10561f445c685030e22147c21083c104f608d430c895319ba12a43f087d68c3318d475586b481af000c2ce872701ae047c1b685270a560de4386861918fd035e001859d0e4e035c13986470cc218fc1b6c71506da149a31fc63f06f119862ce87110616149231fcdb50efd035e06b84fd000616743938c1d103a0db41b8830b0c721dfa30bc39f043a1982185c70b0c2e31fa06bc0030782167409280d70c7e0dc448341259386218444788c90402237204bc0770a9a05da001c73d0b3a147c393842112d6284c3818a2d024a048c38687370e6a1a841ba852504d20c2c2208619071e135c31a85d1012e1e9404d80470ff61e5c3e884a308ce015402f800304f5025e2ce872714261cdc28f84210e061cd44b58125145a0dd4185870d0a4a186426b85d10bae09a43508441071e18d404b8d0503fa119c251878f102210b42bd48a58162174204bc0970b3a147c2108a130e060d8c38687370e6a149426b84470ba21fcc3fa87ad104e12a437286b4913f13646938cdd0946119a0aec59d06c60572421c6f3045610621b1c59d06c520ee1c986cb035a210c10c8625082502a60a680a9029d1a9e1c982871af5162608f811b0f221e7c3fa8588885f321c41d8375022e09ac3c342f98cfe0614051414b81da10d417c842e828f1e243f7824b06be2c62063c593082d015e1268b7080a3193c3938dad00a20a841258bb10f12031c02b8791029613fc5d9856b028e14445f4837282971f6c37286a70dc1014639380c70c9e015c6d68327053a2ed4452805117660f34167807c80a3051c0a5804b06f20dcc2e981cf00a1031e32780571b5a311c44f82a504960c9c3cf8cf10f4d015e02b80c6914b14040718be117660b3c3d9489f988e0a9c1518327065e09ac3cf8ced0f1520fe249883e8cef1bcc33b48938c4a0d440bf867e8daf1bcc63e4013888617e421687b515be190430d8aab0ea6117c0e6830b14621b5c009488d8a021ff2442c001014521fe288851901c2369c286487b8ca210b43058da10c26318c38885fd0056039428887930ade15dc3d548798616004a43ac645195d21be11180a28eef150c3bb48698b260eba433c5b30d3d1de62bf858710a11dde27785b50eee115c3bc820e8d8f0c4436341c7838e0a9a42bc595136216d2429c59d0381212e1cc8849882610540e986249087172c11681ac907f12642c8483d869229a205bc2fd05ee02dc406c1d710191a6e24884990d3520c62258aea9047150c2f6481f87360512387c3cf071a08f4209870f0c19206e19e86fc9033086411680a2902b13d4107467789ea17ac33b480f866e0a9a406c31701451d8e3328762900716d43b04231830608c23a2c137072a08ac0ba80730b9629ea395c6f3045a0864395420d8f121e42054c0a9041900a63a280288fff1d145e0407d8e8a01f2025c74500951ff63a28980833f1d140cf42758e8a09d202ac74500a915e63a285788ff71d1465e47ef8e8a24321e5c745079508263a282088fd71d1475147e78e8a25c2028c74500a11f863a2897a8fbb1d145c8478b8e8a1e2a3edc74518411f5e3a28b8e841b1d1410647cf8e8a30c23e6c74518211f0e3a289b88f6f1d145df47b38e8a30da3c2c7450f091e3e3a2878e8f5b1d1440747ab8e8a200a3cac7450f291e9e3a287a681371d1404d47a58e8a1e923d4c7450ffd1e463a287908f431d145b9479f8e8a2ab23c1c74513391e0627485f68ed31b2c3b4477d845a172a339c6cb0e81085610a86728ef71c4c1b7861e8b5f13c423d43fd89fa0ff202dc5af0e8a206440b87f5101e111402d47798432028a3bbc4f1045a083a3b9c44b0a651d163a289408ee317c406285ec8edb16d462e47698b0e1d023b1c4ef0e011d2e2da875c8e8b1c6c468472b8146169c20e86fe8e3f153c11585f684bb30e412e404d8e66013213ac73104e9070639488be808f1ccc02341bf838206fa0f9c72d03e5071639681c48d630e7c3584215872a0852036c72b00d90b1604e82c48d7b199435e470f83ae3392276c39f09d904c62a381308c6f089c31b4255872a09520d6c3930359115e3b784568003027c000443d8a9a10f22e3c5c70ef515462e385508aa7171c2a9422f8b8e08ba2c8c5c70b21163e2e3858e8e13171c3c045f58b8e1e0a27dc5c709f513de2e384f68997171c26545c18b8e1702107c5f5041d17be2f7820e8be717cc10745f18be2083a2f6c5ed041d17de2fb820e845308a4107422d845a083a109c213041d085e10b820e8433086410745b18b62083a2c0c581041d15fe2bf820e8afb15f4107422b8456083a29fc53f041d15162a2820e8a87150c107454f8a9e083a2f2c5e5041d179e2f3820e8bc7178c10745eb8bd6083a27ac4f5041d17a62f4820e89e313c410744ef89de083a2eec5dd041d16de2db820e8bc3178410745b98b72083a2d9c5b3041d16d62da820e89d313a410745878b0e083a382c76d041d16162c2820e843f087c10742238446083a2c5c58b041d176e2ed820e8de71de4107454b8a96083a36dc773041d1b663b4820e8d9f1dc41074225844a083a365c777041d15262a4820e8d930fdc52546c5865a332a100c77506a60802360c71901251afe22583668d7b0d4c33d45158d22145235cc39b10f91ade1a3833901451ac6314828314d627822d2c44b19a5))) (q (q (ReplayFast.packedGroup 6 0x44c11a8c3f033505ae07f825b0d4e01943668629072e025c68d81130c4a281c16487f1106609a40fe40ff8d4e019419a825b0d9a18a41cb854d148e346c3018625140d02563538029072e0aec157816b04aa199419a823904f61534691809508f603fc0f083cf044e05720f0c5cb09f6200424740ff8d4e095419a854d08f60e5c27885cb0705025e1cb81e0812b0e5c691802905760a2c23884370486094404a82270b960eba04ac397012e03fc04a8637040909ee15a88b884730cd4021803f04b222e42a6843d04f613b423d84af09f505ae01482af05761a9c1cb823902d60a6c159803f00760c9411a81fb026e253c4a288530456210c0bb85cb0cee2b8a159c029106e094445c429b872e04bc1e7838082d71a9c12d829b02d60acc41481fb06490c2e1ed83970ec210642e0822a85671a9c0148251064a07ec462416b8536096c35383191a4208e4014816b1066094445d416b8e86096c35383191a4200a415782bb072e0acc115854b04f6346c07f830b092a171419b816b00390cde11588430de620542e5430b845600a415d86a7072e094419288430de6172c27a8b390bed0ace353839710a50a6e11c8029072e00fc13d86a700520c940fd82590536231214fcc5f10f232e214dc6a70052096418c8d21072e214c45d427b8456152c0bb425b825e03d411a423980520abc1cb8dcd04721fc412888b2847300a412c88b283c327840f04235872e2784314816c82fb00a41cb82ad00e2172c1c0402982fa00a40d6420990ee20a2014c0290d6107f622186450e46317a0d1c071040905f60d1817d050618a41cb81fd02ea01c415982058b9610420fec17d050618a41cb813306fe189420841a78c520e5c276865f02e105f61cb8669058201c42e5817c83370c64690819a8347068c1a884090b51068e0af83971655066e07a819190661fc4429882882fb1ac4208415d872e10420a3c229042e028a092c54510061dc42df412389e2028a088c5bf0ec103c611484f1041d035e0788b450b7e0f9c1f4821b1605026e14086be811b17cc2f884ef0aa9015627a8592805f13bc2fb40278286069a001c59d011a2134001802f0782026c01383bb183a044c1b8890b111621b45a2837b043a015407e839b04b609240b68323053e229a046c08d005d026e01789c30e4e1674001836d0a3e10841e383c909fa15cc1e2809b0a2202c42e8830b093a1fec38b408d804e270202ac39b1bc500be01388de80530cfc3144027804e0a6c00183c11082167400183bb0782035c11a80270e4e00a401783c70b3a08040468055013702c427e851108aa011a046c2010c2e22242b980558e32252a017c86510ba015443540298e4e00bc11a80d700060f1c1e483c10776167428f87430daa00a405283630162137c2b486e30bae1b9435081e703fa1a1404d8111011a216c1d78205062a1302088c0270535026e3848740811b0e7c20888e7112621c2017c003046a009c1e0802f0e36167431a83bb0136223c4e681110c9619445a3808c8223167400183c1005e0eec11a80270e36026c44782010c9604442298e268223092431a892f13a6098204dc86510ba0154325886a80ab1dd41a9841703ce217c33585d2805f08d406b8003078e0f241e0859d0a3e1c9c210805518fe1c2c38687370e6a149401780b10ca2111c3f981250f5900be5c687fb08b200ba02ac59d01ae18d439380030e8e0f241e3836d0d4201541bc809b0c96167428f84210c6a1ad44138825105a1fd43f187950222051c091852108e9048e0588d05198a2b3423084a30245051e0588447198a149456681230e22049625484a30c2104464168795104e1fd426b84db19b102c645285d28137000c1e080270e4e1674352874706da19d438b84fd046a0492013c653004d0156134837119660e3a013c7270a3e108411a80d700060f1c1e483c10b3a009c014815d065e137c1b886e30ba21b9460e85270ce212a4281878f1022048a014c59d0a3e10840148b8d008e2b3408886a519ba2d84017c49f0ba215d410440298b3a147c210802904123352013c0550b3a1c9c28f8421046a035c00183c707920f0404d815d1a0a0dc41358c1d0a4e14ac38685050a0631fc01387f3104a111c35a8d6f032235a42438813005e1e4a013cd050f821ec43f1878702fa00bc0158027076e35a422387f5104e1ad424381230162174c0cd857a824717442eb81fd0af5026e2ce836d0a3e10841e383c907821f343d287d90c32026c293852502460dc419b8bff054a1e1c22d82390ba2175c38b82090aea1fea04dc09b10561e943ec87e30f621f043c8859d0e1a13f4282850318fe0cdc0be86b5090e19e413d8147054a1e2c017802b004e119c1db81a2828f14142818023028d068e0d185cf033518661e483c70f4a1f643cb83c1171a01b41b883370f19015600183c707920f0430c87a50fb22f7c00183c70792167439386190a3e108406b83710a4e14ac2828055171918662ce83631d61015600183c707920f0402a82a706c60b8e3d28c3284f708242bd85d2846b035c00183c707920f042ce851f0e4e047c210836d0a4e14ac17183790e1a14142818441171a1e941348c7f0fb21a841c78635046a01743c58a5f113e00ac40742358b3a047c393852b0882000c1b6837904d2035c293870d18fe1a841c78635078e) (ReplayFast.packedGroup 6 0x25605987e080db1dbc22b88190be501ae1348b59050d019e1f7809a802b153c00a406583fe2a3a021c4fd0b3a11d201ec39307b2172c3128ace807716cc2bf85f2805315041a083a9089a0e8a012c0a3159608a42d781750882221a00ac37f0636028c565803a800f0e4459b4001872e000400388a9002a009401e4015800e22a4000822900e2005400588d509fa0e5c2a788cf004a05b40708ab6804b01c41cb809d004a1adc114812f008620e41438d59010601ac0644007828600540498006802b0e5c00a810301ea20e4014806702660192035c4f101fd019e0148015020603d441c80010a960e5c0ba821700c900a600a810301ea20e411988cb0016147c1cb836b052a013c03b807102aa233c723851b0eb223842fc863b088607042d18b850c36118c35986af085609e43e987aa802b00042a58397002a01c401480a30266085c0b84029802a01ac1cb82831152019c141825105a6091a00ac0010a960e5c0b98d19025e030c04a83970002152c68c81770452028c04b88a8800f391c4704001801600040998113000e238401480a3018200541438367088201b2060c00b000e23842ce87250002044c1cb85270e1a31fc3a883bb018100a6005800711c216743928001026604bc08983970052149c3868c7f07c2030629188530d52290446740298016147c1cb802900ee01ac22688cf1072214c266402985060e5c16486b71151001e72380070002005414380c0802b002c0148001025e147c19a8015119e190413480c1808622a200ac071072e15345238481107209fc0604007801600a40008133025e147c1cb84c9000e01dc2a683ef1c8e005413180c380ca20e200ac54d00ee030c062847b085210ec4f6883904920672003c00b0e4a18d43a180010266044c28f8397119e037c46e8007002a19042218269197214ac2cf8e47014a01c414f82c10ce236ba06fc0010daa0c9445482871c8e010e099812f072e01c45aa8025107100a6000812f072e00a4021837f1152037c71e40438052050c00088d50016024c4708725022604bc1cb88011072010c46e87550b2a1d9435088a916aa09a46a18286808700a404f814300022354005809311c21c94099851f072e001c19a86390026233c17780430c59037e0148071000204cc1cb8065804a22a2014c0010266028c1cb81430126356c470400194e20e5c507800b00ca0a1c3978283005200040058065050e1cbc13f8283072e20e4035810307c622140b6406580ca0e5c0ad80679b9a20e2000c0f501be07740518001025901961cb8065072e01ac005851f0eb200a4081816d03ae00041f080a280cb0fb45aa88a88053235401688e08017002c014403d80e200ee114817480170e5c09b89f1001e00ec01e8c8b001622b201ec03b001e232201dc137072e050c01d871d0126283c74e403b872e04dc0a18a0f070e0a1c032809311c100a66a6815d072e1ab445d802902ba0e5c132828b084a00ec1608b550d6e0fb4333403b91760574132803d005201041cb8097050e00ec441862f02be05dc6ac8473064900ee45d815d04ca00f4143818d07ca0ebc1d883c3007500f6014803d08520e5c1a483010c7217e4586860a805305ac4aa88bb02ba00a41cb88d71c8e019c356883280cf0404033402984a200a20b5c8bb02d60a1c0ae83971b9a09947238d6516aa0094419416b8daa05ac0ae8397064a01dc46b89f9004a3b5400540678106019a0b5c15d072e391c03888bb068e0b2c12b88d682bf0e5c31e415d801e240c4ac81430d82255a0adc39713e1025e19c8a0a8077052427c4029833a0d54723401d80d6355a007c029001e0ae41cb817d02b6068a007c3970076295c01d839702d6189400e802902ba025c089812f02be003c0c8803f092a20cc7608829108e1dac185419182ba0e5c007801d02be025c097811300761a9c014824903361af40fd819104b2078445d419b82ba13b41cb8177043a00a404b812f001e0a2c0af86a7066a00ec0b5862505920c9423d84fb0922062c33f400f82be0574353833500760e5c0b58625059200742838029001e090c0fb86650336069c27683d71ab60c841ac8493087e13ec23d419b80760e5c0b586250052094c00e815d012e04bc283819a83ef00a4121801d02be057404b811300760e5c0b58625059218d4353872304920c940fd81f70dde07f40bb80e1040a2b7c7608530840b2e0449441fd8c52102c19041f780760e5c0b5862505921a9c10a832483c32e54760893282bf05740af801d00760e5c0b58625005208ac0bb8097025e141c129819b83ee2bba0afc02902ba0e5c1158177007e025c09786a7066a00ec0b58625003a09241458b950fe211ec278820482bb057c01d839702d6189459540ff89ea0c9204ac259115100ee1e78029050618a407f401d872e025436686290336007401d8837025e0f3c1c0802901ff0aa40ae403b812a0074366862900521a9c1cb8043007e00ec11a81a7026604dc31280a3066a0b2442c837f14a217a42a882ef047100760cd80290d4e0e5c03280ff003a00fc12c8235022604cc31282c904d222ec0fe88b2833700a41cb8241140e18940b5c3d90ccd00760b5854b01fe096c35380650052125c419819b06a60aa4189801d0cd227bc104419b81fe05ac2a58397059209a412d86a700ca20cc3f8839703fa)) (q (ReplayFast.packedGroup 6 0x10ee2c2816685a70b4c1234437858a1a0a112c22502cd10be1f8839f138a223a215c3330821108e3258a871b523682033c3ef00ee019c0988602884313a4157415f82be1ff21dfc3bf0f8506a61c881a88833346c012c02501450f5e04e802482cf059c4454339872a090431483d70672104a0e4c31f028d02ae03180a280af194c055827300ad06860e481a0881721b4002894c88131e240f88790846b006c11a43298a02039428940a7814e2ed41948ce687eb238c477800510c5012e5da86131502183c344804b0bfa05d2075c43501d50fb60fc89aa846b0064008823487cf1bc437382f6846b156c41a41fd8bf208d20c7c42d03f903be0c780ee85230a44077425b84b603ba12ac25501dd07ee0fd80ee803b007407740d781ae03ba1f1c83d01dd0f8640f80ee87b31c3c07740b7816e03ba1e1c51501dd05160a280ee878321f407743ad8d7203ba1c7c63301dd0e1e35b80ee870312b407742b5856a03ba1bfc4b501dd0dee28580ee85cf0b9c077423d847a03ba031c06301dd0dc669e80ee86db367407740b5816a03ba1b2c98301dd070e0e180ee807300e4077436389aa03ba1accdc101dd0d5e5a080ee85b70b6c0774355927a03ba1a7c8e701dd0d3630680ee86972cbc077434995ae03ba1a3ca3d01dd0d1650f80ee867f27ec077433d93aa03ba041c08301dd0b5e16b80ee85db0bb407742d385a603ba178c2f101dd0cee1a780ee85d30ba40774339867603ba045c08b01dd0b6616c80ee85f70bec0774091812203ba047c08f01dd022604480ee85ef0bdc07742fd85fa03ba19bc68f01dd094612880ee866b0d240774333869603ba192c9931b6e044c5ae877a802b0e443e28a57000e0052190c5ff01dd08c62c182308637038c561431386ca110426943118d0a0a2614480ee861b17e443a42f58a8a17c216ac31f074d095e12b80ee810b0214077425985aa03ba0c7c0f3157d05ee17a80ee819f096407740af89be1b8c05785d48163166439b8721179e15740588bb30ba61f040c780cf02f50c2e39a8c42860b107c211861e8603265407742eb8e26180465142e1867a03ba16ec22b07360b2e36b80ee85931e5440542c585ba03ba160c44b06ce126c13486a10b99066e2fc86a90e5a336c355819b088a1fe43fa87df0ffe1b7c37084df0665068e0d18448843303bc30a8219045a18342e584128207040c43242bb8d2203ba15cc6db0e810ade221821684cb2b4c07741d1960203ba0b6c3a90935040e360886c81bf1a6407740498dca0c1436f402991be1d74350869f0ec21c6446a863901be276c4648049119e00a42b9810281bf1a7c38c875d0d861a843b0887303a221cc31c85f911aa0cd406f88c9000a012443088cf07ca16fc31784f3118e043c0b6888e81bf235c19a87230b5a08841ab82b7118e037c43a888f119e0bbc03a84f302a203220e8c76718ba074210bc7230ad907463b382eb0d150716277826482071d9c0ff85d901de133c34a83e5107a231c087888e809323543b3810311ae012409bcb7b01dd01263918029085a114c18c8767000a218446585690a2213fc55581c5026e215c2dd804910e504de38a87610a7a0eec089813706ee231a0e2c6d50cde317425f8b1c820723543918743002500a63918743000a218401485690afe161c1028b6b0206235c19a84fd0a2210a40e286bb0ece085c277847b0dfa01cc36380a3028e09e2014c0291d41049634a80ee805300a436d86390e461d0c002886103a213bc467801311ae16d409241d1800a218436d80290e461d0c0e881470d861b6c3ae875f0b66172410286fc80531b6c34f8485068216d42d9820500523284159c0a309ea0abe40d80ee83a318e447085f30bee16d410b88d7038b004c46741bf8b420f2463481c5037e0742154c2090e010a7e2c0827a853715841074291869a1a5405b8412851713bc38f42878036004400c8426850b123c24a858e84ff12cc24183f508f509ee13d81938b0e064a13dc9370b1620ba13cc5b9041d085e2a78549042d09960a3820e84c71944467425b8d220a4212acd9105c1094e57b80ee8163366c05887a6825704ac51d87bd0c0209b43fb8c2c848718041368d248483185407742398e5a0f243e6878b19d507863c5837303c20de211ac72f088632043da421791aa00144304209869a03ba103c3ed0ec108163468ec483fb01743268b5f0cc6119a0fdc33d109d07de188875e83c3321c3e641d7957e03ba0eac6cb0383106c0d3c34501dd068e3fa87fe833b141c0168012832306442ec419b8b3232da0c8c5590bad05f62b5851082eb144428084ff0ff905ce27f856f0a2105c6109886e82db0b140a882ee81df03bc461416b97661ff20afc5970099057625583ae82b70a1433d40ff83e20f2407f41558a9e08ac0bb412f83f2039c055c6530e4e09cc0878b8b176211143f9842f0f0e321c186824b06f202ac2c44123903217c42fb85b9024504b636a89d30cca1be2081c7050ed9011e6738046814f081c053410189a20eb207fc11b038a16840e84021804200ac15140f586c230ea04ac6e1012a1b7a06fc7270c8e268a062c4ef0a9e083a061c3610fd903063a6874f079216aa04dc6f3082a026c209402589fa153c04f8073004a26440bb40b383aa028a04dc2190b4d00f614383ef0079025e25284a108cd) (ReplayFast.packedGroup 6 0xa7e1ee8b0e85230fac587428d88022c3a145c3d5161d09fe1ed8b0e84f71b0c58742678d762c3a12fc341161d096e1f28b0e84b31dbc58742558ed62c3a012c1470049094638887e684871cc419241bf8e5a06fa080c659020105d661e8174810f1ccc043419d8e5e0672060c72d0181004e3978012846317e416f41fb878e196a0e2c7231a81070e32b8e70830f1dd414841858a9e07120bec729048504ee257827e81e313fc0be40d78e362a7a05fc54f0e8902e62a780f0816f172405b409d8d1a1a5a016c02d0da1024e01d8942811f16cc5874089827616dc29b40818db22c3a032c0bf06b500a6325814b0f16040200fc6d101ae059c2b988df136616540028093161e00a43218065119e07fc4b4864b01021764267832910c2023c39d8739003e02741dd87570806096c1918db90dba02245b585670756062412880b88113022425e8de905f90276014835707620ebc3b2883903120b140a4813116d6235c0448b150979007e325809d014a232c006801f014e223c6dc8ad107760ec43b2818b0d42155c37086870ffe1ff43cd8908814f02741c38184811f237c36880d702ce26cc2ca800501262c3c0148081013a070c0ff87610eba0eec1f28403118e0c8c6dc808f07860e0405380df0e7e2dac2b383ab0312020c0bd40a78da2035c0b3857311be26cc2ca800501262c3c014864300ca233c0e1875d011e0fbc1c088610102027456581ff12d2192c2ec84cf11961d040c2883919a204c423e88d7089e2c2c05341858106033c17e408f8a760e9c41f874080531d9c014408191be1b440028093161e023c3b38080811f237c368800501262c3c2df83570386028c06b81670ae607fc2ec84cf136616543218065119e0ebc1d88761058a06140c3883916d6023c06f84390e7612f20e1c6d1000a024c0acc259161d035e0ac86d1000a21840498b0f0386035c41c415991be1b44002886101f608c4045825f01262c3c12c862f02b23a64733825505760b141e1834707ca099c0fd8249118e223c4d7864284b3096450642798e0a2c3a13ac5b5161d099e1c3836c847702942c9861702ce15cc60240b18ad602c2114cd9102cd02e61d782fb05ee02e42df420b84160e3c0d3869b0511082e16c80630526091a0dec1bd02cd06de0db8166840f150c2d8820e83fb0e3437986210efa026a0fbc4f31cb5060e255868282e3099c0b3415d85821afc1dd815c826f160c0b340918122059a091c29f02cd02ce0c18166815b102c485409f8b620bd2039cda1119d01562d8882280771b6c01d857f026d014e1c18385051a02ca01dc05300762c3c38c86d1005a2102029c05500a501b61348adc80ab01b436d868d0e361d0402a8209013e105c20d80ad140201cc2f1854f0dfa1c041dc83f6822315142db8a4c80e7027c20b859307a613d437e870107ee1a0444083b9076a01cc52a816e815b050c11d405586a61b6c3468741013e106c20b80550dfa1c0434082bd07cd027e40c85e718d901b636d858b1b3d014e2388264807704940888053013e08ac38d80ad0db600ec04686db00a6048c04f806d051616e42d380a30dfa1c041a0875b14a20ee2088c05309ea16b436d8110813f014c36d809f09ea16b4088c7610b721a8a04fc09f00a61c6c38c80ad0db6048c40c803b011a01b42fb85b50aa9027e0298719015a027c3bc8264813f13bc36d80530246206401d87771402027c08885db04c9044602980ad00da15a413d8d0108e5027e36d805309de048c04f811082470d0c59441118146206413c409f80a61b6c277871b015a027c1168123007602362c38b6a80a71b6c02981250e3202342c384e90f0207dc38d814714021b4400288c8811b049415c8125022216e436d85dd011a02b40b8805311fe08d400c801b0022109421381110b72177436d812503ee082c56d871910a216d41728e1a83ef1b0c0fb86fc8223044436d869f015a05c438c88510022006c00c842711fe08d4029875d0a661b0c23981c515b619140fe411180a61b6c088417180a61b6c2d9857f02231dc40884053824a1b6c02985db0e8102361a082ae80a702b436d869f00a613a427a84ef0bc6081c04685451332145c3b0875d0d421b0c05181dd0ace0c3470d408d8db6014c2f185eb02e21a843a5808c82e31b6c02985e30d3e13bc18c84e9015a05c447f88fd09d617e443a838b120505c636d869f00a613bc18c85e309d202b411a838b00a61b6c2f185eb011b1c6404640538db61d8436d80ad0b7e027c21083170be6079c11481711d66059c50086db0d3e18e42fc872311f202941dd850701d20f941fa814d02a6047c15989030d42150c30e88fd06de014c13a44218b7e1b6c0568421000a280411485f3007611c62c3871b16d5108605686db024a1c643bc8740862f15fc2c388fe815b1b6c35d875d0d1a1aec36d85b9055e16e434686db09ea02b405142b388e216cc2dc86db0e960acc70d869308410ace36d85b90d1a1a0c3af8317056511ce2bf85871c3511c636d875c8603164c180429f831a0a7a231c5450bdd05ee1c380cf02f5043647188ef021a23d2230c0e101fa2a0c0b3445b81c203f4548857302cd11664338b0e843f087c0b34457814a164a22acd0d0f05053e3c1814e8887080c6868152887f070c0b340678a8e019a21ec62302cd10662a780770831)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c40c82e9082d0b5e15e8565069a0f7c0d9c1d9082d06c610482db05ee0bf416b81b1036606bc042808b0146105c57a849685f304ac25842e387360f8403183430c520be4145842a854b1e2c15281fb83f60b8a0b2c6a102c90c3e0ac829f069a028c1108416815302a45e5814c85df00f4294415d87520572175c67f02fe028a15bc22101450a4614883828553099c15b423784b608da14fc2b905310a6e1608436846b08d4222429982fe0ec2149c08501450a1e1dd82f484c70b9418640218c8e09cc07a8021046a1114175861e846b1fcc3fc8c870f7e04fa103c27f05e905b613f816c82c707640b1418381fa0da20b6c26705e9020e1608183074500d604184b9095e00d417e416384be096417a40fb811603ec0de415b82b618a2062c0850116164c1ab8847030219fa013c54f0a8605b200dc363002600ec2be802d00361bcc485401b8036004c2be802d0ac200ec485802704560312013c57d0469006e2be86850ad200ec0c3857d00762534009803b004e21b4277836d0d0a15a407481630312006c01d88a709de114c31a83a900f228dc1038dad0496079c0a9851305322f320b1c56302c615a401d836d01d213bc40c820700f1004e131803b0026237a131c27904c60cdc01d84b9126d098e2b08316846b00ec2b48685030f24c44a68651085a31ea0bdc275062d04f6436893101d2368a081c2870745006e10486fe8027004c00d839b07320e34375867d0dd21b9c35084b90d0a00ec4368937020a0db439589c3027a03a41038da31261009e08180051215004e00981fd00371c740bd801b00761ba434289c3005a09ec12f83630ac20614234401b807619f425c818680271bb433e86e7097200ec009801b004e0c740fb8187830e15f4056401b802619f425c803b003607dc0c3857d13860fd448586a1000a00b442e8165821e097a00dc6a10076041420e40138dda1b9c350803b00260c7420e80270209004e37686e7028e006c009802784ae0b0a009c2dd0dd619f437486a109721a14009820f0ac223b444e88ff021e009c12f401380761a842a585450a9e270c0b2825f08da004c0878aab11d1004e450801311310416453810f11ed006e16e867d097200ec082828f0526006c12f857d02cb00b44854105828e1bac37486e7097200ec12b833f06d2041407e816505362bea0fbc81905950796112841a83b30acc14f80a28313199427786f3137d061e11a88fe82f309fc186413d93860e6c2b4803b027a05b603c80e910d904f625c803b06da0cdc49b409d85da032203cca9112ad010e006877504be00de14582f4801b049402183a9001a1dd40fb87410ac619fa008c479006e1202006c04307521dd404e8011001a04f429a801909ce1a4c70781f70e820d2420e84b308fa01e410a828f06cd04f602183a90eea04f42278e0f050e1a341048178827b0274008804307521dd4244816d0031027602187750752061c04e8489027902761d48245089e0274707801a830f010c1d4835d00860ea43ba83f7027b05b400d40118e32010c3ba83a9027a06240088489030d00461d4877503b2139c00883f70d1a082437c41d9875200ec3ba86c900221a4c21c83490e021bdc187844f042a154c23c418980861dd41d4848d030f00440b6c4e70d260aa209ec71900861dd41d48497084e1094247818702da1afc20e8189051e0bbc1a98067014604f429e81e503b2105a0c4c41d075200ec3ba821508d604940fb87410b9601e405181b508fa084437a8416830f1c6402183a900761dd470d800311da0854235855308f211fc279807880871c64021803b130a1dd4368818915060f943428da280871b441da89850312010c38d8262808700ec2ab8775030e0f9438d8685111e232c21683f30c26318c305802b0e161c4402185110ae21f743f787a90f3a038c3fa84491ce9061e01d877507e215cc074871b111e21841a98157139a09240c3841a876b26140c4803b0ca61b441da857307d203b407480e50da200ec3908c3d0eea10b40ab8a8d0a22092c38a870d0e36157443087930f0e08543fc87b9118e112444a8abd04720dda1f4c03b15061b421f3cd1f163d0f9609b8740876b04dc132418983121a341fb843683131c6c0c4434987e629b2102c35b0e81062646a8b6b119e08143ba87410ad212ec0ab824904120bf2037c3a900dd05ee01d890a81770ed42b285f301760d240bd818887bf02140dc43dd8166159a1edc7190da10f5612d825283bb0b1424c8371075e07740c543d384b60bd21a0c595062d078e29c81e306810f0e0c08370874f11243a9409181220bf216ac31705aa0c321c5c5dd056f0cdc157422f8d420adc12f418d831a08ba0dac18d0b21042e0c6810a831706340c54167836a059a0dcc1b902cd06ee0dd81668427084c0b342238446059a1b7c58b02cd0db62c08166842308440b34085810a059a0d8c1b102cd06ce0d981668117022c0b340fb81f6059a084c10902cd041e0838166844308840b3421b8436059a10ec21d02cd03e607c816681ef03dc0b340fd81fa059a1adc58d02cd06ae0d58166835f06bc0b3417f82fe059a0c0c18102cd0d0e3a185c686831d0c26543258eca2c3a18bc75d161d0c363b08b0e85eb1d7c58742e58b722c3a16fc6cf161d0b061fc8b0e857b16f458742b987d22c3a159c3df161d) (ReplayFast.packedGroup 6 0x83c26786a10076190c32586df0d0a0054040854504ea05ec186831f028e083c06e85870afe2bcc01d84c70e360e3c05388388027002c6c98007120a1b4400580051402004c48286d1000a002c500803b0c8605840128985010200bc05c808101f100be00589050da2001c01d8643000a28040b08025130a165417283c5070e11040ac80770a9e051c05184f10b5e054457140258c9610b40cb8127004a101420f8a970dba117a012c1270201004e040808d06de1d0415d80df018e2daa005c9050da2001409a8007120a002c13a86d10a8a2bcc3e588df073a004c49882750a8a2bcc0ac83c10222051c051884709e20b641c788550bdd004e49088df10f61a141ce83c10222211c1c3828880171b44002801304f2190c09a8025072e002c392864b000200bc050810312610096582892112ae23dc46f8257073a023404781010049023e093802586d20f0449880f302b2009442382b906ad004e3688005026a1b44047800b0026002c39283970c96000401780a1034a040e0ce80d68143051c00583970831023e582895711ee0284009c643011e0cd42a784ef00261d8a050c7cb12421b5446f839d014204040d28159004a0b9415c830c8203394c23284fd12a210b443d819702e61a1c1df83fe81430e7412b812706d2069407980d702b2077401282e505a9023e4988651045e06741bd845906c5023612b839d030500be1418290802b02e408882da802303f44e28368800f23c4003871d167e001e48286d1000a04d404686d1120a0044017808104f2001c13a8545131a193c047801511ee02841d7832502921dca050c54504ea0eec1218772811f24843368931085a05cc43d86870d12023c59a8d3308ca07ac1dd87c30f8a0ef447b408f9262248443d86890d0e10b40b987ff065a05640a381d1049a092c0ba87890332256a003c98d065a193c4ab83fd011e2cd423281eb032e24c400388f70142394c35087a5100a157a003c32d07fa0eec39280050722001c1c182ff04d21fac3cd810081430eec0ac80a10761023e4c68957065a0ff41dd84fd0e4a193c093893102b20ebc1d8854f028e001c49180a1011e1a840a486e10d8a133c2f78569160e2bec09d8511009e182415340078722001c01240a192460c94047c1470a9e0b940478acb02de062a017c08d0da2241400881090e36190c017817b0a8a09d4350827b04be04145938185063100be4ab802f1262153c27780a10206004c15741038e4a059413d88f707220092009c01306c6023c2f6402f8ca600bc27e8951124210b453f822f151a05cc07280ed032a067c125878910120a1c1fd832b053a1394233402f82b2051c093893109de02845658185005e028c170808f0206032425d89368213064c2a281590211064e0c9832d0e36153c4ab83fd02b20eec186814707621654172808f183a062c565811302df03cc0b74193834a064c59a81971dad064e0c981a58e3624c20c9ced7024f10b453f819915190236046808111bd0236482808d04ea151446f809302f60c3418f8109828e076a046c9050da20044329810911be235c01d80931b720ff41dd812705ea0c34350808f0dc21a141ea808d0e81049e46b812707420c340ac82e50049042636888d70212058e321803b11bd042627e88cf085a2adc5468199032a2cd2081c26705ca0e2a050c0a105d103e60ac816306190376040827502f617c40e4830c805f153c01740118022241408186d10e3a037408188610da210ec0d280f9021210fc2ad41419386237a081c507000a280405640dd8426088c16d40838ca61a8414686e10e460a5c6a140118022229c040836f0e820aec06f80c71139004610f8dbf0da2004401d827911be020c2a784ef0bee083c09182e50551020e07e803b010609241b48391035e23da041c03b12622e540814011920a194c10f8643065a0044040836f0e821a1415d80df0e362dac0478b7f0be5004610f88df01fa0a4c07e824f08a6153c06e824906d20e4447b8507043e15a4091819302821a143048a8d12ae076c2f2808306622e2c22080108107112c04141db84ea083c0bd84cf0d421b120a0c1230ca6050206ec0fd065a194c10f8143051e1a1414d82a70542048c0278269037a06dc0b78085011603740ed851d108e0b4c051429b865a0a9c0278177072223dc4d7829a851f0cb43298613086610d415386e51a1a2742127c0fd065a087c336893103a209341258293030f24c421685070ad2048c0c3866f0d1205d20e8c42d0ca62e5454082a10a1a09a4288836708ba15a422684cf04ea118a015c42d0ca2368c309860b18c600ac2fe87850f8e093a0d7c16504f2040c17683b909ea0cec37f410384be09e40ac843f07a60dfc176828f08b20744081414181fa0da41c8854f043e056421f829f07860dc45658497035e05bc0228141085209d42998a8b08950bb60ac829f01450a4e0de8159053e0a4a0b1c2b9014501be12c806f02c508a61c983cf045235e440c413382660d32174c2e503090b6e0ac80a2806b02140de8167016606042c7834b006a0b641424229834e0e4c20840c7811e0f7201fc08504420d6c048803f0379024606f8090817702cc1ef81b90b260bb41d9409d851608a203ac57f034e20ec031881905ce031c5be80bb09e201d404e406980d2011204fc57f0456027a155c0630556)) (q (ReplayFast.packedGroup 6 0x1438d8043002e001c01288f704fe0e14089804703f2053407489c2809310fc2844025804a011e4e08507087e0bb42848333006b088401a4007871a23dc0038025938607e407389210ae603a453b8bab16da07bc5bb8931025e1e2c012805112c9001e003840d081e270c283843f05da142401a402996ee0f345d987b30f3e33ec5da4017803e001438d886d00021c744a6839b002e23dc13f8b3102d2046422d862a802f000400f80050e36010c0248653008e21b438e894d0ae6052c12c8965075a005c1718846802f21b438e894d0ae60ca41cd892107e2005c119862b0f121e1c07087e50f322ecc3ff80288093011c12c886d073603f4171862a808f0f844364043800a1c6c00f8001114e075c070871d129a010c4368047009209644b280151aea24c42b981f9124205345d58ddf022607344ab859517320f345d9870700b50126145884a808f001438d88a7008621b400f81d707320004053850904b2259400a8047001223da023c27f10010026453839903ae1c744a6823301c2095c0d38921059e0024140833d0586013c1f78ac7009224c2004c2cf17660f342fc86ab00b2002411880eb0d0e008c5ba87b280870004002871b003e075c38e894d01c2095c0d38921011a0eb40778573108e08cc02182591506259400a8931006e273c21a843304a2144a021c1a70732212c032841a800b2cfc002403787de0982004c00904061e7c03f4009829a045c3cf87890886137c0c887fe800b237c46a80050012000400f82550ae600dc50081790b2a377a01bc0010ae6007c12a828b05ce0c340f38ab28013007c12a800507e200040a1833900da194c46588d5118e15cc0a58329006e010c46e80090086237446a8573180a0ca4329814b1196050c32a8bb500c2012c46780470d0a181446b81210e82151c29988310b2a06d42e889b50dba071a01bc01f04aa00da036c01f111e0e7c12a81c11092019611381d8800b001446f402584be08240374005803e0954036829500ca01cc04183a504fe05e40028025011e095409b80ac811f304c1028b6a810709540518333011e0d32039c06500da23542fc8653052a007c12a8001119621846d68073006e1b54463820702f21a842ca81c504e209b404e8d1f0d0a14ec0418a36813b2db405784090ba501ce12a88dd024a082410283e501460e940b68b6a80cb01b405c80c711aa007c12a865300ca04dc1ad809d16d5019600f821d04aa1d04069868501be0aec0708b6b00e60b5c18b830d0ace1a8414682b303561b7c1a684cf00c9034e12a8741037a021417881b2818f007c05c804311b9027604e80048173007c12a833900da00dc463409d8516007a01bc01f021e1a8401b406d803e223c04e835b026e01b45b5409d84aa1d0415d80df013a2daa056c2d7057a0ada03bc07707de05dc68c862502b5023e0ec8211011d029e1cc80a306a218940ec82110829028e209841b04420762050c57301d20ca40b5401187e20042047c255082901fe167814e80db10fc01783c3092d00be04580cf068d007e00f8719003e00bc0368000805710b40788c7b0ae200aa02cc42d155603c40e186870d1201643e140498c9610b426c80f10386117c02c84490f5e1fd43ff8048805f210400fc08f1b7a00bc436890b00021b4400f8257073a060c03f8643016a226c498407f8da20004436802f1216007c1ce825703061b542fa89b30b2a0e7412b818301ae0da407981dd05a901b638d801e80b7016c258402f805e0f6c017871b0a0e01b40504009849600243c387890fd21e64014860901e21ffa014c7a30ae6194c602814b065221ec63d843300fe028c3c883270051028e2b981ed03be0edc0d040478e4e10cc27e815f008e0d7c1358be906e90186329857302960ca40258433176a19546028a37181e00243c387fd0fa21e6403082a705460c9c13e878b0b36077a050c841005f00bc047c8df02861c740564081816606ea017cdbd114e00bc485806d015a096c11b81690a3901b600f8000805f00bc000890b0da223dc056808f02ca1c9c329892103ce01b4052821b0ae60ca44d9814b0bb202041dd81cf077a0ebc3d3878b059a321c2618786811f1b4405681e70c8617d456883bb00da0c34069821a80db0bb40e9818c80cb028c56580c8805f00bc485800100ca217400f825b0d390196017890b0002007c0568653046e01161c882490a3a06a40368dcc805f0114017890b000217d445386d10ca6000447b81650e4e01942b981ff136617642ca808107760c92040c4cf0ae6052c19481ff12421b54496840306460204498808f0d0a128437d84e30752201c6438992811f31ec60784330271020632a842d052e1972022c001005e242c02288a7131a1b4447b816500ca0d044d9406585da10fc19d803501ee041c07e8834808b000401788a712161b4436a806507760114069830c80cb1b5456881ff008b02b407e815905da10fc042803502ce06f403281810166163c14284b30a3a0112017c001003e242a012c28d05e9005632586428027255c2a1853f1262063c4a6400b844a105a002c2c105e9000600082df0516056440c8004800f0a2c1874005882e098c1a6400180021c6446f871d0003001c00589050da2001450080130e360002009c0070016241436880051402004c040854504ea05ec186831f028e) (ReplayFast.packedGroup 6 0x9c4ab88f7006208642378451089618ac08585330066178429740378002003c09a80e9003e2f6403d80110ad215bc2bb80370d0a1a1c339803b184600f201bc5770ade000401c8453001e04d4074801f0ca62f640fa8dad006d00f62bb856f0002003c09a80e9003e194c5ec8dad00f61a1c01d88f7079e00f420883551af60c8c4ab8269054218244ec403d8aee15bc07481f5103208b417f80530f8605f4036403b83ea07cc0f787c28073003c09a80e9003e194c5ec81f51b5a00440d2842d00ba2e0c53e8da3156e119c04b824b007214045d14039801e04d4074801f0ca62f646d680110ade06945c1887b04961f6a00fc0110e3601ec008800f026a03a400f8a7d034a229c1cc80450022229c12b807b07320004007813501d2007c53e81a50c962abc28c848b086a00e401d88f700620bba00fc07b0022007c38d88a7007a0e64022c643013607dc18f8188807b003c09a864b003e15bc074807b0022229c1cc8257007234ac21a803b045223da01dc8a7034e114c0008dbf005a07bc022806f08220fbc6be85928073004412b807b034e0e640eb800f026a03a40008bd90c961c846df86850ffe0bdc01c87f502160364026804f08220eec0258407007600f2025c1350002114c47b804b0d52336c3e48444809723dc09a80011b7e0fbc025831312ad013e0f3881902a60c54027833c809b095c0d38399109602dc20d401f801e04d4074807b0022069400f86511702190c38d82490de6229c09e884b07321a1405b82ca803f10b42bb856f0ad2003c09a80e900f6004400087211b7e192c5ec887b14fe2adc34286870ffe1c3433987f5114e255c0eb8399034e00e408580d9003e23dc410852d00771aa4035401f8f5a205c0f780c1178e1aa41d3401182c6003c09a8001003e194c07480110a3210b4219848b155e2db45488bd91b5a01ec46f88cf11ae1b2c2a18015118e086404482f3069a1144089837d15fa053200ac00103ea194c390808303de2f1c3438c0e8023058c2b4801508a615dc2b7800f026a03a4000801f0ca62f640fa8dad00f6004401bcc0f00da337436f86e109c20c9c164401f801e04d4074807b003e00dc026864300761bcc27788a707c6006c1b1805500f1013601b800f026a03a40008aaf003e2a44390888f11ae150c17984a6806f058c00f800f026a237c2b4807b0d9619cc01b82ab00f619cc15d80df0d96003c448807511d900de32580e9000201ec2b486730d0a34ac21a86cb08a6003c6df802d06d607bc037804505ce0eec01b831307de223a022c1e71032054c17f8454806f03a40008bd90aee15bc03d872107760c2c3d6881717b6115c451401f803e003c09a80e90a3210b4467401f8ad20056007813501d201ec4678da300231a1433988de801f01ec02682dd002a263400783ad073600440d2801f011e2484115803712ae052c27e8a9112a20ca4070836902aa0924022804f11ee0a8c135807e811f0e6c3658144803f01ec026822b07361c6c1d689210aee15bc000872105ba263400a800f0022069401b895707ae023400f88f70b962cc40998410803f000439087bb003e1ffc3d48c0f0bf61cd40618082803f000439087f50132007a01bc54f000202fc47b87bb089604c429988470b620e3a008c42d08460234342868710fe10b42b4856f0aee19cc490801117062adc125888c8023038407283690492067a007c04d00f61c6c16e800f114e075c0d382571d860044498820b006d004638d88a703ae3b0c0d3892105ba00541888010809b023c329807b000201340a588df11961b2c0498339118e1eec0f98095119e027427e89510652007c3ea807f0bfa092c1af826b176a0b4411f407f80021eec329872100fe020a00fc4fd00021c843fa8789088e17f41af826b003e331204ec6cb11ae027c0988c130ed207745b540958ca6052c0008721085a21ec19481730d12067c1258082809b023c329800100f608ac2b488df11961b2c04983390e82231c3428c130f7621ec607809f119e235c2a785f1011a1654026408f80f600046df802d011d003e115800f072a229c3658240811f08ac44788df139a0752046c0ed1899020e00087fd0f0e0c2c5d7832f0f9901fe2d1804c80f7000403bcdbf005a2412039cdbf000200b46c1406f800217e435486ab012901b6074872103d2170c08a830b0ff9019e32980010e4207ec615805d14be045c152406586f20dcc1b0823880c302f44224059837a06dc042817f0155005e00b86d080932bac0f18532802f000401688f10c86274c00b84530092241402d886d11be01646ba81d704ae1a14284810705fa0bdc122808500f60cf202dc42d0ca20494132877507ce15a438d82490a32218407481370362023a024c9050402237c23081d6802f190c02d890500c221b446f81d7002e0122030c0010e4204941328775001a15a438d85f90c722184467812d07c61a8426782170c3a32b42ec844503ce080c0f887f5035a1e4413b88c680b724141008931016a237a02cc651152e00aa008cb4b10f609240084041939a13142a38067008201da025c3ef0a86112c2d286bf06d20ab42184029805207c43d0404788921ebc3f98cef18c1010e379839906a60792012c63904e60c1402b401f8e2e1d241ba401781d207e4369400782263b0408c400586d60572000c01f0002))) (q (q (ReplayFast.packedGroup 6 0xca4436839b00c60afc31480a508221e2c03283bb02520dd464387b8800b002c2838009002e00046ca8003000a003c0a18643001a016c02b400f8e36002c2838009002e000400187210ca6003c626864310c2099400680370ad209cc5c58a7d0469003e000800b0006141c00480170e42190c1048265001a04942b48021003a09240ab40059b2a004c0008507005a002c00480170e4203fc4b2800312ae0a540078b7700ce00940028930801f141c005800912ca08240708035001d00260008507005a006c482800906d6005400087210016192c283802d016200442b981f901d22e644e78c05155e25a438a84350aba33743a783cb06120c0c1838baf0dc202843048dd68023002400f800900321b540058001068610f445340098002141c016890500360054000872100160024008857303f203a46028aaf12d215746c9800b00021c8432580b119ba1d3c00c8507005a2f1c1e387e1175d0046004871b0012006400a80010e42002c3258507005a231c447800301fe235c21f801101c20f340118249019e2e0441c819b119e036c06c88970cfe12c41dd80a50b2a228a011c0010e42002c3258019111e004407083cd034e0054058809106ca00745b58685026e02cc2b384430b2a0972008c1a70022022c067802f01222dac09b8080802310fc0088838803b009c17e40098016192c00080b10032005439086d5068623dc45380ff11be013442581d700121a141dd80e10a12110c18583cd0ae62abc5e340198002141c01689050032006e01989208033006c1b580010016192c00a8dad0daa02c400e801f0ae60ca40fc80e91756377c00c814d0b42382200fc71b079e0d1412983b105320d5c0b882eb03020d3441c803f16d50076005800106860f6446f401b803a1c6c00d4011830219fc042801080370004390800b0c9600546d688cb0036231a00ec0010e42002c32580151b5a248447b801b816203fc0f9805104d6006c07183610051006e135800b0f161e243ff826e802b04d40008507005a241415a801480330ac43db4015826a0004283802d120a007c00a8001001600642b98c3d1b2a000c00d871b0039006e0058001003215cc61e80b106521364541801b02ae03b42fc86a90c62071200ac42f0daa002c0008343114e237c0d381d704ae212c20d8ec3044e203400a8246803f008c00f813480470004390800b0c9600640468573180a30f419486d50a0e04340588022803f007c38d800b00021c8432580190ae630f4058808d180a0ca44638023800600e40df81f30419007e000800b0daa0d0c1f088de80330004283802d120a04d400c821d064100660008507005a0064482401b8016192c216802b0346117a00cc01b1402007c00d871b111e069c10e834f0b2601c404280c9099e0004390800b0c960eec185823b1b2a00645ec83cd17661eb43cc801d085a119c540802300bd0076000800b0006192c283802d0336223c46b8041119d006600f821d0002002c6ca800300361b54070801d030206dc1ad81370786006200ec42f043a002c38d888f11ae069c1a7803107a2164c04580cf10b20074313809108ee13da00fc01b0002141c016884100360004390800b0c96280400f8c4d17b20f345d980371b2a000c04180398c9600e412587b70f7100e6135835f027d00de10e80cb0a02144c2b480fb006310fc38d8838803f006c5008033003e092c12686490062032c46383ad00c100ce38d88ca80630004390800b0c9607cc125824d0162192406880cd01ea0ddc14b83c9175e2d843eb8ccb0c0e1d1c061401f9b2a0874325850d01c2007c288856900b1009e042800e803f0004005864b03e627240588bb50866143c3d581bf0f2a2d8403e83890bb1006e0008507005a242c009c86d043a009a008c22102cd003e03182ea801736fc368800100ee003c112800b004e004c049400b8026003c11280110ca6000439081351b5a024c490896504121bcc00f80c502c6002c1808d95077602943e7871306b20b641d5850902cd004e00782250026009c1b7871b0035009e46f80c5073603f40b381810c55004e0078013003f08941e782530246006c1c6871b082203141a6817f0371004e007822500220a5400988df074a1b2c11e401380261c6c4904013826a1c6c47b80110ca636b400780c5003e303c009856902460db40c38c7b058a0e3c1e1842910d2142424b851d00d1004e00780c5044a06f400980e11b46069200fc00f018a000400881f30f76194c6d68685003e06940098123058a0f0c28e82fa8027003c0628001002207cc3dd82251b7e00b400981bd01c21c842bc80a88027044c08d811f002611444ab401f8d0e1a24216805d16be0c6c23386dd09ba30a402387890239004600080111b7e00b44648011001e237c1b7801b844a237c33980bb182500460088072802b00041348d4505010046007871b114e010c4c68001001e089449088a7034e075c1cc841101c214241dd8579169e0e02007cdbf0da2007c32982950022003c03d80010e4204d40748dad03ea2f6401c8453002a263438d82090de607f427788f703de009c1b18031003601544ab4031810e047c1b081e0804f1c0437e83a90d42041200ac039001e04d4074801f0ca62f646d6807b002200dc5578a910652146424582c7002a10a4013838d1b55009e38d8dbf0002) (ReplayFast.packedGroup 3 0x174c0a685a10255001e00087210016141c00480170ca6001404685730652000c1b5800714ee07e407483ed1262174c0a689570b2a168408982f8800f000c00588df071a00040038a04800b000c00f800311be0e3400489650412002c28380170ca60a541e780c51af6104411080530bf212dc1ac4003800a141c0048643041200040058017052a1c6c132800d024a1dd4463810f1716000c35084410bbe1bf437c804908ee0ee2002c5070012002c00b80050c86000447b800312ae003c53b81f901d2072c097893102a6273c267844b07520352007c00b0a0e002400b865311be00043908573037e000c3218209011a)) (q (ReplayFast.packedGroup 1 0x240018921123a30f42b4826480070004390800b0a0e002400b865300060dac00285730652023432180070e3600343ba821510c2016c0fc80e907da) (ReplayFast.packedGroup 0 0x1871900021b42001c14100030004283802d120a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2273791 : (runProg 6 (evenMask 217) (s2273791,get4 s2273791 0) p2273791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h44 h50 h58 h60 h62 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2273791 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,Z775,(R (R Z1630 u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨Z284,Z3970,Z284,Z284⟩,Z947,Z1869,(R u101 Z2742 101)⟩,⟨⟨Z480,Z4070,Z480,Z480⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2911⟩,⟨(R u93 Z631 93),(R Z1388 u89 89),Z2359,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,Z798,(R u37 (R u1 Z1677 1) 37),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z330 71),Z3991,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),Z2806⟩,⟨⟨Z505,(R Z4099 u62 62),Z505,Z505⟩,Z1177,Z2185,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z676 u142 142),(R Z1442 u124 124),Z2392,Z3373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z840 65),Z1765,Z2653⟩,⟨⟨(R u71 Z367 71),(R Z4013 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1017,(R u37 (R u7 Z1971 7) 37),Z2839⟩,⟨⟨Z545,(R Z4128 u62 62),Z545,Z545⟩,Z1215,Z2253,(R (R Z3208 u94 94) u125 125)⟩,⟨(R u7 Z713 7),Z1560,Z2430,Z3443⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z3942 u26 26),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z913 u114 114),(R (R Z1840 u44 44) u164 164),Z2680⟩,⟨⟨Z440,(R Z4033 u26 26),Z440,Z440⟩,(R u93 Z1064 93),Z2033,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z581,Z4158,Z581,Z581⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z748 71),(R u93 Z1590 93),Z2469,Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3691,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z779,Z1641,(R u50 Z2560 50)⟩,⟨⟨Z289,Z3976,Z289,Z289⟩,Z954,(R u37 Z1883 37),(R u50 Z2765 50)⟩,⟨⟨Z484,Z4075,Z484,Z484⟩,(R u7 Z1146 7),Z2122,(R u57 Z2922 57)⟩,⟨(R u93 Z644 93),(R Z1392 u123 123),Z2370,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,Z802,Z1712,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z339 7),(R (R Z3999 u22 22) u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,Z997,(R u37 Z1913 37),Z2811⟩,⟨⟨(R Z515 u3 3),Z4106,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1191,(R (R Z2194 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨Z682,(R Z1446 u124 124),Z2401,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z864,(R Z1791 u3 3),Z2657⟩,⟨⟨Z386,(R Z4019 u26 26),Z386,Z386⟩,Z1021,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1221,Z2260,Z3227⟩,⟨(R u7 Z720 7),Z1572,Z2437,Z3495⟩⟩,⟨⟨⟨Z180,Z3951,Z180,Z180⟩,Z917,Z1851,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z453,Z4038,Z453,Z453⟩,Z1106,Z2051,Z2887⟩,⟨Z591,(R (R Z1335 u89 89) u94 94),Z2329,Z3293⟩,⟨Z759,(R u93 Z1595 93),Z2478,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,Z787,(R Z1653 u94 94),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z293,Z3982,Z293,Z293⟩,Z966,(R u101 Z1891 101),Z2788⟩,⟨⟨Z492,Z4086,Z492,Z492⟩,(R u71 Z1163 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z662,Z1423,Z2377,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,Z809,(R u50 Z1728 50),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z343 7),(R Z4004 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1001,(R u101 Z1934 101),Z2821⟩,⟨⟨Z523,(R Z4112 u62 62),Z523,Z523⟩,Z1202,Z2214,(R u57 Z3014 57)⟩,⟨Z693,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2409,Z3413⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,Z891,Z1817,(R u60 (R u50 Z2661 50) 60)⟩,⟨⟨(R u1 Z395 1),(R Z4023 u26 26),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2022,Z2857⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4140,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1225,(R Z2270 u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z728 u143 143),(R u93 Z1581 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨Z184,(R Z3961 u22 22),Z184,Z184⟩,Z924,Z1856,(R u37 Z2703 37)⟩,⟨⟨Z467,Z4042,Z467,Z467⟩,Z1118,Z2055,Z2892⟩,⟨Z595,Z1358,Z2340,Z3300⟩,⟨Z765,Z1606,Z2484,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,Z794,Z1657,Z2613⟩,⟨⟨(R u7 Z314 7),Z3987,(R u7 Z314 7),(R u7 Z314 7)⟩,Z973,(R u101 Z1901 101),Z2799⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R u71 Z1171 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z671,Z1431,Z2385,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z821 1),Z1751,(R u60 (R u50 Z2649 50) 60)⟩,⟨⟨(R u71 Z363 71),(R Z4008 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1008,(R u101 Z1939 101),Z2833⟩,⟨⟨Z535,Z4116,Z535,Z535⟩,Z1209,(R (R Z2220 u105 105) u123 123),(R u122 Z3195 122)⟩,⟨(R Z702 u94 94),(R (R (R (R Z1525 u22 22) u26 26) u29 29) u62 62),Z2418,Z3424⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,Z902,Z1824,(R u60 Z2665 60)⟩,⟨⟨(R u65 Z415 65),(R Z4027 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u93 Z1054 93),Z2028,Z2863⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,Z1230,(R u37 Z2278 37),Z3247⟩,⟨(R u71 Z740 71),Z1585,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨Z188,Z3966,Z188,Z188⟩,(R Z938 u3 3),Z1865,(R u37 Z2716 37)⟩,⟨⟨Z473,Z4065,Z473,Z473⟩,(R Z1126 u94 94),Z2060,Z2907⟩,⟨Z599,(R (R Z1365 u28 28) u155 155),(R Z2353 u62 62),Z3310⟩,⟨Z771,Z1620,(R u57 (R u50 Z2490 50) 57),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2506 57)⟩,⟨⟨Z285,Z3972,Z285,Z285⟩,Z948,Z1870,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨(R u93 Z635 93),(R (R Z1389 u89 89) u123 123),Z2365,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,Z799,(R u37 (R u1 Z1678 1) 37),Z2626⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3994,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1910 37),Z2807⟩,⟨⟨Z509,(R Z4100 u62 62),Z509,Z509⟩,Z1182,Z2188,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z677 u142 142),(R Z1443 u124 124),Z2394,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z843 65),Z1773,Z2654⟩,⟨⟨(R u71 Z368 71),(R (R Z4015 u22 22) u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1018,(R u37 (R u7 Z1973 7) 37),Z2841⟩,⟨⟨Z546,(R Z4129 u62 62),Z546,Z546⟩,Z1217,Z2254,Z3211⟩,⟨(R u7 Z714 7),Z1562,Z2432,Z3446⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3943,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z914 u114 114),(R (R Z1842 u44 44) u164 164),Z2683⟩,⟨⟨Z444,Z4035,Z444,Z444⟩,(R u93 Z1067 93),Z2034,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z582,(R Z4160 u62 62),Z582,Z582⟩,(R u122 Z1329 122),(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨(R u71 Z749 71),(R u93 Z1591 93),Z2472,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,Z780,Z1642,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z290,(R Z3978 u62 62),Z290,Z290⟩,Z958,(R u37 Z1885 37),(R (R Z2777 u22 22) u62 62)⟩,⟨⟨Z488,(R Z4077 u62 62),Z488,Z488⟩,(R u7 Z1148 7),Z2124,(R u57 Z2923 57)⟩,⟨(R Z647 u69 69),(R (R Z1393 u89 89) u123 123),Z2371,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,(R u50 Z1724 50),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z340 7),(R Z4000 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,Z998,(R u37 Z1915 37),Z2813⟩,⟨⟨(R Z519 u3 3),Z4107,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1199,(R (R Z2195 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨Z683,(R u93 Z1487 93),Z2404,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u50 Z868 50),Z1799,(R u60 (R u50 Z2658 50) 60)⟩,⟨⟨Z387,(R Z4020 u26 26),Z387,Z387⟩,Z1022,(R u101 (R u71 Z1999 71) 101),Z2853⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,Z1222,Z2262,Z3231⟩,⟨(R u7 Z722 7),(R Z1574 u29 29),Z2439,Z3496⟩⟩,⟨⟨⟨Z181,Z3956,Z181,Z181⟩,Z919,Z1852,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,Z1109,Z2052,Z2888⟩,⟨Z592,Z1341,Z2330,Z3294⟩,⟨Z761,Z1597,Z2479,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R Z1654 u94 94),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z3984,(R Z296 u69 69),(R Z296 u69 69)⟩,Z968,(R u101 Z1892 101),Z2793⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u71 Z1165 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z664,Z1425,Z2380,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,(R u50 Z1729 50),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z344 7),(R Z4005 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1002,(R u101 Z1936 101),Z2824⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,(R Z1203 u22 22),(R (R Z2217 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨Z696,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2411,Z3417⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,Z892,Z1818,(R u60 (R u50 Z2662 50) 60)⟩,⟨⟨(R u1 Z398 1),(R Z4024 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1050,Z2023,Z2858⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4142,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1226,(R Z2272 u124 124),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z733 71),(R u93 Z1582 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨Z185,(R Z3962 u26 26),Z185,Z185⟩,Z926,Z1858,(R u37 Z2708 37)⟩,⟨⟨Z469,Z4045,Z469,Z469⟩,Z1121,Z2056,Z2893⟩,⟨Z596,(R (R Z1362 u28 28) u155 155),Z2342,Z3304⟩,⟨Z768,Z1608,Z2485,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,Z795,(R Z1658 u94 94),(R Z2615 u179 179)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3988,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z976,(R u101 (R Z1904 u69 69) 101),(R Z2800 u114 114)⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,(R u71 Z1172 71),(R u122 Z2155 122),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R Z673 u142 142),Z1432,Z2386,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3902 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z825 1),Z1753,(R u50 Z2650 50)⟩,⟨⟨(R u71 Z364 71),(R Z4009 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1009,(R u101 Z1940 101),Z2834⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,Z1210,(R Z2221 u123 123),(R u122 Z3196 122)⟩,⟨(R Z703 u94 94),Z1553,Z2420,Z3425⟩⟩,⟨⟨⟨Z160,Z3939,Z160,Z160⟩,Z904,Z1825,Z2666⟩,⟨⟨(R u65 Z418 65),(R Z4029 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1056,Z2029,Z2869⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,Z1233,(R u37 Z2290 37),Z3257⟩,⟨(R u71 Z742 71),Z1586,Z2462,Z3548⟩⟩,⟨⟨⟨Z189,Z3967,Z189,Z189⟩,(R Z940 u3 3),Z1866,(R Z2722 u181 181)⟩,⟨⟨Z477,Z4066,Z477,Z477⟩,(R Z1127 u94 94),Z2061,Z2908⟩,⟨(R (R Z620 u5 5) u29 29),(R (R Z1366 u28 28) u155 155),(R Z2354 u62 62),(R Z3311 u124 124)⟩,⟨Z772,(R (R Z1627 u28 28) u160 160),(R u57 (R u50 Z2493 50) 57),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u50 Z2547 50)⟩,⟨⟨Z287,Z3973,Z287,Z287⟩,Z950,(R u37 Z1874 37),Z2753⟩,⟨⟨Z482,Z4072,Z482,Z482⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨(R u93 Z637 93),(R (R Z1390 u89 89) u123 123),Z2368,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,Z800,(R u101 (R u65 Z1692 65) 101),Z2630⟩,⟨⟨Z334,Z3995,Z334,Z334⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1911 37),Z2808⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1187,(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z678 u142 142),(R Z1444 u124 124),Z2395,Z3382⟩⟩,⟨⟨⟨Z87,Z3914,Z87,Z87⟩,(R u65 Z849 65),(R Z1787 u3 3),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z369 71),(R Z4016 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1019,(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,Z1219,Z2256,Z3225⟩,⟨(R u7 Z716 7),Z1563,Z2434,Z3469⟩⟩,⟨⟨⟨Z178,Z3945,Z178,Z178⟩,(R Z915 u114 114),(R (R Z1843 u44 44) u164 164),Z2692⟩,⟨⟨Z447,Z4036,Z447,Z447⟩,(R Z1072 u69 69),Z2035,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z587,(R Z4163 u62 62),Z587,Z587⟩,(R u122 Z1330 122),(R u101 Z2317 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z751 71),(R u93 Z1592 93),Z2475,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,Z782,Z1650,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z291,(R Z3980 u22 22),Z291,Z291⟩,Z961,(R u37 (R Z1888 u5 5) 37),Z2781⟩,⟨⟨Z489,Z4080,Z489,Z489⟩,(R u7 Z1149 7),Z2126,(R u57 Z2924 57)⟩,⟨Z652,Z1421,Z2375,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,(R u50 Z1726 50),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z341 7),(R Z4002 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,Z999,(R u101 Z1932 101),Z2815⟩,⟨⟨Z520,Z4109,Z520,Z520⟩,Z1200,Z2201,(R u57 Z3012 57)⟩,⟨Z685,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2406,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u50 Z880 50),Z1813,(R u50 Z2659 50)⟩,⟨⟨(R u1 Z389 1),(R Z4021 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),Z2855⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4138 u62 62),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1223,Z2264,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R Z1579 u29 29),Z2444,Z3500⟩⟩,⟨⟨⟨Z182,(R Z3958 u62 62),Z182,Z182⟩,Z921,Z1853,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z458,Z4040,Z458,Z458⟩,Z1112,Z2053,Z2889⟩,⟨Z593,Z1353,Z2333,Z3298⟩,⟨Z762,Z1598,Z2482,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,(R Z1655 u94 94),Z2594⟩,⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,Z970,(R u101 Z1898 101),Z2794⟩,⟨⟨Z494,Z4088,Z494,Z494⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z665,Z1426,Z2382,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z814 1),(R u50 Z1732 50),Z2647⟩,⟨⟨(R u71 Z361 71),(R Z4006 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1004,(R u101 Z1937 101),Z2829⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,(R Z1205 u22 22),(R Z2218 u105 105),(R u57 Z3116 57)⟩,⟨(R Z699 u94 94),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2414,Z3420⟩⟩,⟨⟨⟨Z157,Z3932,Z157,Z157⟩,Z895,Z1819,(R u50 Z2663 50)⟩,⟨⟨(R u1 Z401 1),(R Z4025 u26 26),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u93 Z1051 93),Z2025,Z2859⟩,⟨⟨Z574,Z4143,Z574,Z574⟩,Z1227,(R Z2273 u124 124),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z736 71),(R u93 Z1583 93),(R (R Z2459 u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨Z186,Z3963,Z186,Z186⟩,Z932,Z1859,(R u37 Z2712 37)⟩,⟨⟨Z470,Z4046,Z470,Z470⟩,(R Z1123 u94 94),Z2057,Z2895⟩,⟨Z597,(R (R Z1363 u28 28) u155 155),Z2344,Z3305⟩,⟨Z769,Z1609,Z2486,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z796,(R u37 (R u1 Z1666 1) 37),(R Z2616 u179 179)⟩,⟨⟨(R u71 Z320 71),Z3989,(R u71 Z320 71),(R u71 Z320 71)⟩,Z982,(R u37 Z1906 37),(R Z2801 u114 114)⟩,⟨⟨Z500,Z4095,Z500,Z500⟩,(R u71 Z1174 71),(R Z2165 u105 105),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z674 u142 142),Z1434,Z2388,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3904 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z827 1),(R Z1759 u114 114),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z365 71),(R Z4010 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1011,Z1957,Z2836⟩,⟨⟨Z540,Z4122,Z540,Z540⟩,Z1212,(R (R Z2222 u105 105) u123 123),Z3198⟩,⟨(R Z704 u94 94),Z1558,Z2424,Z3427⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,Z907,Z1831,(R u60 Z2667 60)⟩,⟨⟨(R u65 Z424 65),(R Z4030 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u93 Z1058 93),Z2030,Z2875⟩,⟨⟨Z578,Z4149,Z578,Z578⟩,Z1234,(R u37 Z2294 37),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z745 71),Z1588,Z2463,Z3550⟩⟩,⟨⟨⟨Z191,Z3968,Z191,Z191⟩,(R Z943 u3 3),Z1867,(R u101 Z2729 101)⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,(R Z1128 u94 94),(R u57 Z2067 57),Z2909⟩,⟨(R (R Z625 u5 5) u29 29),Z1373,Z2356,(R Z3312 u124 124)⟩,⟨Z773,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 (R u50 Z2497 50) 57),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,Z778,Z1639,(R u50 Z2548 50)⟩,⟨⟨Z288,Z3975,Z288,Z288⟩,Z952,(R u37 Z1876 37),(R u50 Z2754 50)⟩,⟨⟨Z483,Z4074,Z483,Z483⟩,(R u7 Z1143 7),Z2117,(R u57 Z2921 57)⟩,⟨(R u93 Z641 93),(R (R Z1391 u89 89) u123 123),Z2369,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,Z801,(R u101 (R u65 Z1698 65) 101),Z2639⟩,⟨⟨(R u7 Z335 7),(R Z3997 u62 62),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1912 37),Z2810⟩,⟨⟨(R Z514 u3 3),Z4105,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1189,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z679,(R Z1445 u124 124),Z2398,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z859 u89 89) u113 113),(R Z1788 u3 3),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z370 71),(R Z4017 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1020,(R u101 (R u71 Z1988 71) 101),Z2847⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,Z1220,Z2258,Z3226⟩,⟨(R u7 Z719 7),Z1571,Z2435,Z3488⟩⟩,⟨⟨⟨Z179,Z3947,Z179,Z179⟩,(R Z916 u114 114),(R (R Z1844 u44 44) u164 164),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z451,Z4037,Z451,Z451⟩,Z1103,Z2049,Z2886⟩,⟨⟨Z588,(R Z4167 u62 62),Z588,Z588⟩,(R u122 Z1334 122),(R (R Z2325 u105 105) u125 125),Z3292⟩,⟨Z758,(R u93 Z1594 93),Z2476,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,Z785,Z1651,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z292,(R Z3981 u26 26),Z292,Z292⟩,Z964,(R u101 Z1890 101),Z2783⟩,⟨⟨Z491,Z4085,Z491,Z491⟩,(R u71 Z1161 71),Z2135,(R u57 Z2925 57)⟩,⟨Z653,Z1422,Z2376,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,Z1727,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z342 7),(R Z4003 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1000,(R u101 Z1933 101),Z2817⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1201,Z2203,(R u57 Z3013 57)⟩,⟨Z687,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2408,Z3390⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,(R (R Z885 u22 22) u26 26),Z1814,(R u50 Z2660 50)⟩,⟨⟨(R u1 Z392 1),(R Z4022 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2011,Z2856⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4139,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1224,Z2267,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z725 7),(R u93 Z1580 93),Z2450,Z3501⟩⟩,⟨⟨⟨Z183,Z3960,Z183,Z183⟩,Z922,Z1854,Z2700⟩,⟨⟨(R Z461 u26 26),Z4041,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1115,Z2054,Z2890⟩,⟨Z594,Z1355,Z2336,Z3299⟩,⟨Z764,Z1604,Z2483,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R Z1656 u94 94),Z2606⟩,⟨⟨(R u7 Z304 7),Z3986,(R u7 Z304 7),(R u7 Z304 7)⟩,Z971,(R u101 Z1899 101),Z2795⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,(R u71 Z1169 71),(R (R Z2142 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z668,Z1428,Z2383,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3898,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z819 1),Z1749,(R u50 Z2648 50)⟩,⟨⟨(R u71 Z362 71),(R Z4007 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1005,(R u101 Z1938 101),Z2830⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,(R Z1206 u22 22),(R (R Z2219 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨(R Z701 u94 94),(R (R (R (R Z1522 u22 22) u26 26) u29 29) u62 62),Z2415,Z3422⟩⟩,⟨⟨⟨Z158,(R Z3936 u62 62),Z158,Z158⟩,Z901,Z1822,(R u60 Z2664 60)⟩,⟨⟨(R Z410 u137 137),(R Z4026 u26 26),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1053,Z2026,Z2862⟩,⟨⟨Z575,(R Z4145 u62 62),Z575,Z575⟩,Z1228,Z2276,Z3246⟩,⟨(R u71 Z739 71),Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨Z187,Z3965,Z187,Z187⟩,Z935,Z1861,(R u37 Z2714 37)⟩,⟨⟨Z472,(R Z4048 u62 62),Z472,Z472⟩,(R Z1124 u94 94),Z2058,Z2906⟩,⟨Z598,(R (R Z1364 u28 28) u155 155),Z2347,Z3306⟩,⟨Z770,Z1614,Z2487,Z3647⟩⟩⟩,⟨⟨⟨⟨Z35,Z3757,Z35,Z35⟩,Z797,(R u37 (R u1 Z1672 1) 37),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1907 37),(R Z2805 u114 114)⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,(R u71 Z1175 71),Z2170,(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩,⟨(R Z675 u142 142),Z1437,Z2389,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z833 u145 145),(R Z1763 u114 114),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z366 71),(R Z4012 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1014,(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,Z1213,Z2250,(R u122 Z3201 122)⟩,⟨(R u7 Z710 7),Z1559,Z2427,Z3430⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z3941 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z912 u114 114),(R (R Z1839 u44 44) u164 164),Z2679⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4032 u26 26) u62 62),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u93 Z1060 93),Z2031,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z579,(R Z4151 u62 62),Z579,Z579⟩,(R u57 Z1250 57),(R Z2299 u173 173),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z746 71),Z1589,Z2464,Z3551⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3969,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z945,Z1868,(R u101 Z2736 101)⟩,⟨⟨Z479,Z4069,Z479,Z479⟩,Z1129,(R u57 Z2070 57),Z2910⟩,⟨(R u93 Z628 93),Z1384,Z2358,(R Z3313 u124 124)⟩,⟨Z774,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2273791 ok2273791)
