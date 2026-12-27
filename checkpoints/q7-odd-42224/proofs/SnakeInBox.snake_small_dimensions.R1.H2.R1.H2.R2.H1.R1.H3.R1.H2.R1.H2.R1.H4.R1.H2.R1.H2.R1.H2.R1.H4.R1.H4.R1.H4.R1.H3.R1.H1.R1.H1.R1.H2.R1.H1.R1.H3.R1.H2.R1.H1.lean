import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (lf 1335331) (lf 1026937276964839556) (lf 130307766132933)) (node (node (lf 11678236816) (lf 109961363914776) (lf 11678236816) (lf 11678236816)) (lf 102816082649251) (lf 62128917192721) (lf 62129722662957)) (node (node (lf 10256777031044749778962) (lf 117661971955796) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751766673) (lf 123709622493385) (lf 141303419363561)) (node (lf 121506572181645) (lf 34638576148511) (lf 69825498701915) (lf 141304359002337))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 468414498119122952) (lf 1071984270166769830)) (node (node (lf 14026940553) (lf 139648446742556) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 5839167571) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 131956831289446) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 6376104027) (lf 679987)) (node (lf 3468267126628559306774) (lf 140200686117039) (lf 140202833862815) (lf 9482770506747171700960))) (node (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (lf 11745419427) (lf 876635) (lf 132506789404873)) (node (node (lf 84672462880915) (lf 1884262) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 121510599237829) (lf 69826438324327)) (node (lf 972865490711117960) (lf 4228341803) (lf 68725718605909) (lf 8389615675)) (node (lf 53328528793625) (lf 4362477601) (lf 53332488618016) (lf 3178761))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 127555161342116) (lf 14027432077) (lf 8255299691)) (node (node (lf 117108257235077) (lf 131953878499386) (lf 117108257235077) (lf 117108257235077)) (lf 62126769446959) (lf 122060287959238) (lf 1144046262788374702)) (node (lf 981871590655615122) (lf 8389140509) (lf 123709890978005) (lf 69827243663455)) (node (lf 106113677910173) (lf 55531042086981) (lf 7181475939) (lf 3162391)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 179227241021511) (lf 61029808136231)) (node (node (lf 3288473609) (lf 131951596797976) (lf 3288473609) (lf 3288473609)) (lf 1053937981860438178) (lf 114912724066449) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 136353669906516) (lf 118207768879251) (lf 118207768879251)) (lf 16174817457) (lf 119311307448473) (lf 141303419117745)) (node (lf 990879889489084556) (lf 69823216672815) (lf 69825498701855) (lf 141304358969537))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (lf 15369281699) (lf 114912455614601) (lf 66527500755045)) (node (node (lf 7674638256168252833928) (lf 105564659515436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792728653582860428) (lf 5839151123) (lf 130307497500845)) (node (lf 17593863946248) (lf 30239925518358) (lf 8255168603) (lf 2040021)) (node (lf 14966595743) (lf 140200551866551) (lf 140202699579551) (lf 9482770504547611443392))) (node (node (node (lf 110511187370117) (lf 3342673) (lf 110511187370117) (lf 110511187370117)) (lf 15503581351) (lf 1925339) (lf 132506789388489)) (node (node (lf 46731190509587) (lf 2080894) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 121510330671253) (lf 13503584177088541573166)) (node (lf 10404368998033204142098) (lf 12752216234) (lf 68725987057749) (lf 8255266875)) (node (lf 53328528777241) (lf 106115624206496) (lf 123710025113761) (lf 3178765))) (node (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (lf 127555161325704) (lf 15906611405) (lf 15906726059)) (node (node (lf 954848892909928580) (lf 117660629778496) (lf 954848892909928580) (lf 954848892909928580)) (lf 62126769446929) (lf 999917878962077846) (lf 62129856946225)) (node (lf 2214830107) (lf 1423205655862673436) (lf 139103053766813) (lf 69827176546398)) (node (lf 123708011454623) (lf 11953940565911115702276) (lf 7181459491) (lf 3326231)))) (node (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (lf 6644129827) (lf 15436677319) (lf 495453140528185382)) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (lf 3020251173) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 136904298930329) (lf 9445818464107209818288)) (node (lf 2214846487) (lf 96114251522628260181950494) (lf 12913153249393756520478) (lf 141304224751809))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 128107668971721) (lf 66527500755017)) (node (node (lf 3422724115) (lf 1490998) (lf 3422724115) (lf 3422724115)) (lf 1062944631225090188) (lf 51132995624981) (lf 9298226494919463764140)) (node (lf 88520954929289) (lf 104465886920854) (lf 14967087323) (lf 138555109966036)) (node (lf 12819095703) (lf 140200551833759) (lf 1843297) (lf 3195139))) (node (node (node (lf 13490069641) (lf 3178845) (lf 13490069641) (lf 13490069641)) (lf 1035927981531652258) (lf 6241787981) (lf 136905372803273)) (node (node (lf 46731190509573) (lf 116560447045686) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 52232641372183) (lf 140203907735783)) (node (lf 102815008792731) (lf 4362559533) (lf 68725987057693) (lf 8389615709)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 141302345441441) (lf 3260687))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994520702001000833058) (lf 1712209) (lf 62129722712165)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 136903762043093) (lf 508967238281003088)) (node (lf 6241361941) (lf 35738356244511) (lf 123709890863261) (lf 141304358887615)) (node (lf 106113677893777) (lf 125908377215173) (lf 55531981545509) (lf 3326235)))) (node (node (node (node (lf 4630585349) (lf 3244349) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 40136939708425) (lf 130857454854342)) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (lf 7315234853) (lf 1080987069898653896) (lf 130307900350637)) (node (node (lf 963857191877664914) (lf 126459138850916) (lf 963857191877664914) (lf 963857191877664914)) (lf 11289668611578869858322) (lf 9150593986187843240088) (lf 1007699)) (node (lf 6375596059) (lf 140200686117051) (lf 140202833862875) (lf 141303956250849))) (node (node (node (lf 40133852209157) (lf 3195211) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 8560262138234951729288) (lf 66528037642313)) (node (node (lf 3025491222364862709779) (lf 1736788) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228259887) (lf 50583239802900) (lf 62129856929839)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 1810525) (lf 140754200363224)) (node (lf 18144022470681) (lf 9371806279240076607646) (lf 53332622934096) (lf 3285391))) (node (node (node (lf 9887797112474236461060) (lf 3162463) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879637129) (lf 7315496973) (lf 9150666052579048063176)) (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 51682885550102) (lf 140203773485231)) (node (lf 120409073885339) (lf 8389091373) (lf 68725718491165) (lf 17249050845)) (node (lf 87045020344130017658339344) (lf 42336097181701) (lf 9445746397716005126304) (lf 3195157))) (node (node (node (lf 148437157003280) (lf 94568200896536) (lf 148437157003280) (lf 148437157003280)) (lf 129204361732267) (lf 53331750395921) (lf 59930565189677)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 123709622509721) (lf 508967238012370992)) (node (lf 121506840682651) (lf 69823350956087) (lf 9298167940976811344076) (lf 140754602934462)) (node (lf 123705863905425) (lf 125908377182341) (lf 486445941139456036) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (lf 2617548835) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 12396644407632368042000) (lf 68727060930637)) (node (node (lf 10256777044239291965458) (lf 125358553464916) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607917) (lf 136904298930389) (lf 141303419363505)) (node (lf 720662262378037388) (lf 69823216705591) (lf 53332690034719) (lf 141304359002305))) (node (node (node (lf 10000343173) (lf 3326271) (lf 10000343173) (lf 10000343173)) (lf 1315075282931302404) (lf 468418346611163144) (lf 130857387475110)) (node (node (lf 11879587985) (lf 1409068) (lf 11879587985) (lf 11879587985)) (lf 95119232770189) (lf 6107603027) (lf 139104396091597)) (node (node (lf 18143619751945) (lf 138554572243056) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 6241869907) (lf 67076786634802)) (node (lf 10805829787) (lf 140200686117023) (lf 140202699612375) (lf 9482770506747171700928))) (node (node (node (lf 9731907717) (lf 3178833) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 181426532859980) (lf 16175145191)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 14832836821) (lf 69826438324271)) (node (lf 1269787) (lf 8254906427) (lf 51133398294557) (lf 8523833451)) (node (lf 53330676293663) (lf 35738289045536) (lf 123710025212121) (lf 3211529))) (node (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881714614408) (lf 14832738501) (lf 7449960491)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605713) (lf 999917878962077846) (lf 1144045712696983726)) (node (lf 981886983952621714) (lf 8388976669) (lf 139103322218715) (lf 69827243663423)) (node (lf 123705863954589) (lf 55531042021381) (lf 6778806307) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 179227241136199) (lf 495453140528414790)) (node (node (lf 5435957257) (lf 138548666662936) (lf 5435957257) (lf 5435957257)) (lf 1053944578930204834) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 16174686353) (lf 136903762026649) (lf 9445818464107210014928)) (node (lf 990878240020267148) (lf 69823216672799) (lf 69825364451415) (lf 141304358904033))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (lf 11611185285) (lf 119310502125705) (lf 57731273498697)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (lf 1062946280693907620) (lf 12470404365078758055954) (lf 139104127393965)) (node (lf 17593863929864) (lf 34088551759894) (lf 6376087579) (lf 2072805)) (node (lf 10671579287) (lf 140200551866543) (lf 1008928926708973726) (lf 9482761497348356702400))) (node (node (node (lf 13490004101) (lf 3227987) (lf 13490004101) (lf 13490004101)) (lf 15503646887) (lf 15705260236) (lf 16175145189)) (node (node (lf 15944596496389) (lf 102266795671606) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 990910679573102740) (lf 13503584176538450182190)) (node (lf 10404369013426501156891) (lf 12752216218) (lf 53332555767837) (lf 8255135803)) (node (lf 35736342732817) (lf 140750441922736) (lf 141302345490593) (lf 3162383))) (node (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (lf 1400875) (lf 14832738445) (lf 16040943787)) (node (node (lf 954848893111279748) (lf 125357211287616) (lf 954848893111279748) (lf 954848893111279748)) (lf 11215908654132681342992) (lf 122060220711062) (lf 62129856913457)) (node (lf 6241361947) (lf 1564735) (lf 123709890928845) (lf 69827176546366)) (node (lf 88521223381137) (lf 117111747322053) (lf 1876069) (lf 3195163)))) (node (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (lf 3615787041520735256611) (lf 15436792007) (lf 131407277777095)) (node (node (lf 2951695242168969035784) (lf 102265050841116) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288703013) (lf 123709085524113) (lf 132507057873125)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 136903761928345) (lf 9445818464106941382832)) (node (lf 4228128799) (lf 106115691405495) (lf 12913288357932669026334) (lf 141304224686305))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (lf 1026915284114751620) (lf 8560262142083443769540) (lf 66528037642341)) (node (node (lf 5570207763) (lf 1523770) (lf 5570207763) (lf 5570207763)) (lf 1062946280693858444) (lf 46734814781461) (lf 1957999)) (node (lf 119307817394327) (lf 12752183462) (lf 14832853147) (lf 2039929)) (node (lf 14966579351) (lf 7084410014100092207262) (lf 53332690051105) (lf 3227907))) (node (node (node (lf 13490135177) (lf 3195229) (lf 13490135177) (lf 13490135177)) (lf 11879637157) (lf 7315529805) (lf 16712081641)) (node (node (lf 10182728842672787832836) (lf 138550679928886) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226791) (lf 51682885648454) (lf 132507192058031)) (node (lf 120407194837147) (lf 4362559517) (lf 68725718556749) (lf 8389501021)) (node (lf 53328528744465) (lf 140750441808032) (lf 9445746397716005191888) (lf 3293455))) (node (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736874783114616866) (lf 53331750395977) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 116561655005256) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 119311441764505) (lf 508967238281003056)) (node (lf 3394345040695296950284) (lf 69823350956091) (lf 139103322218653) (lf 140203773386943)) (node (lf 123705863938193) (lf 117111478853765) (lf 57731139018789) (lf 3178785)))) (node (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (lf 93469629776035) (lf 44535120437257) (lf 130857454854310)) (node (node (lf 14026940557) (lf 126454307012636) (lf 14026940557) (lf 14026940557)) (lf 7315234829) (lf 1008921229187940496) (lf 139104127639725)) (node (node (lf 963870386419851410) (lf 131956697071716) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 9150562459341049888920) (lf 1007667)) (node (lf 4228112407) (lf 106115691372719) (lf 123710025195679) (lf 141303956250817))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 10134659219) (lf 1753174) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 46734747664404) (lf 69826572574823)) (node (lf 972865490711134356) (lf 104465886920854) (lf 53332555817045) (lf 8523849851)) (node (lf 35736342749213) (lf 1581121) (lf 436900847076114464) (lf 3293443))) (node (node (node (lf 9887797121270329483268) (lf 3211615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15637815463) (lf 14027432133) (lf 1925227)) (node (node (lf 117108525670547) (lf 117660227125306) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 122610110881943) (lf 140203773452463)) (node (lf 102815008776339) (lf 8389091357) (lf 105180088500219139439820828) (lf 16980484317)) (node (lf 87046200935750735069642768) (lf 55531042054213) (lf 9445746397715736690848) (lf 3227925))) (node (node (node (lf 1302673) (lf 1245208) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 62128917192777) (lf 68726792478765)) (node (node (lf 30238650327059) (lf 131954818023496) (lf 30238650327059) (lf 30238650327059)) (lf 12953460909) (lf 136903762043081) (lf 508966138500743216)) (node (lf 86322065875085) (lf 69823350956079) (lf 8265136760400524181660) (lf 1153061708313116862)) (node (lf 123708011454617) (lf 1026937276964864197) (lf 468429893160960036) (lf 3260709))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (lf 2885984291) (lf 56630687899719) (lf 1892455)) (node (node (lf 1140957193) (lf 117657945423896) (lf 1140957193) (lf 1140957193)) (lf 129205167022243) (lf 12396716465226405969936) (lf 68727060930605)) (node (node (lf 87421443301523) (lf 126458065109076) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 123709622493337) (lf 132507057660081)) (node (lf 8117288054694580748428) (lf 69823216705583) (lf 69825498701911) (lf 141304358969585))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (lf 10773348923200854310916) (lf 468418346611146760) (lf 1908841)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 5704933395) (lf 139104396091565)) (node (node (lf 17593863946260) (lf 139654083887216) (lf 17593863946260) (lf 17593863946260)) (lf 34088551858214) (lf 8255152219) (lf 2072825)) (node (lf 10805829783) (lf 105015911309487) (lf 122610245099679) (lf 9482770506747171569856))) (node (node (node (lf 110510650499205) (lf 3211601) (lf 110510650499205) (lf 110510650499205)) (lf 15503515811) (lf 1794253) (lf 16712016103)) (node (node (lf 15944596496403) (lf 2031736) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 14564368533) (lf 69826438291503)) (node (lf 50031738724379) (lf 4501284809600976371738) (lf 68725718605853) (lf 8523833435)) (node (lf 18143888220177) (lf 141300197744817) (lf 123710025212113) (lf 3227913))) (node (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (lf 127554490237064) (lf 15906480325) (lf 4501501009324950700074)) (node (node (lf 954848893111279762) (lf 109964048269376) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446957) (lf 122060287959190) (lf 1974385)) (node (lf 1286173) (lf 1423172670513840156) (lf 123709890977949) (lf 69827243532351)) (node (lf 106113677910169) (lf 11953868503918762827780) (lf 7181492323) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 3422871587) (lf 127008023060679) (lf 495453140528414758)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (lf 1053944579064422562) (lf 123709085556881) (lf 59930162339885)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 136904298930377) (lf 9445818464107210014896)) (node (lf 990879889489035404) (lf 96111964126363120197550110) (lf 69825364451359) (lf 141304358904001))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (lf 15369347237) (lf 128107132035269) (lf 66528037642343)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 1744981) (lf 9298240007368016167116)) (node (lf 84122774184073) (lf 279253416822489110) (lf 6107586587) (lf 2072789)) (node (lf 12819095707) (lf 140200551866527) (lf 1144037465621479582) (lf 3162371))) (node (node (node (lf 10268844169) (lf 3277139) (lf 10268844169) (lf 10268844169)) (lf 127005875298467) (lf 1679437) (lf 16712016101)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 1761367) (lf 132507192090855)) (node (lf 10404369013426501148690) (lf 104466155389082) (lf 68725987057741) (lf 2072701)) (node (lf 53328528777233) (lf 140750441922720) (lf 123709890961617) (lf 3211535))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 15906480269) (lf 130857723322538)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 11216124826914795126800) (lf 123709622509781) (lf 62129856716849)) (node (lf 2214830101) (lf 35738356244535) (lf 123709890928797) (lf 69827176415294)) (node (lf 106113677893785) (lf 125907840344261) (lf 59930162520133) (lf 3244315)))) (node (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 1646665) (lf 131407277777063)) (node (node (lf 9731940489) (lf 109961632350236) (lf 9731940489) (lf 9731940489)) (lf 7315267629) (lf 132505178546321) (lf 139104396091627)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 9150593986187843240136) (lf 9445818463007429755056)) (node (lf 6375612447) (lf 106115691405487) (lf 12913288357382577635358) (lf 141304224686273))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 7969930299079227113608) (lf 62129454227529)) (node (node (lf 3422740499) (lf 1572928) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 51132995510293) (lf 62129856929895)) (node (lf 119307280507017) (lf 12752183446) (lf 14967070875) (lf 17249018073)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 900803498022609028) (lf 3244381) (lf 900803498022609028) (lf 900803498022609028)) (lf 11208532105) (lf 6241755205) (lf 16175145161)) (node (node (lf 10182981046450943836164) (lf 105565599039546) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16040452263) (lf 51682885648406) (lf 140203907735727)) (node (lf 102814874558611) (lf 8389140539) (lf 51132995575837) (lf 68727664902236)) (node (lf 53330676293657) (lf 1613893) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 62127843418185) (lf 62129722712109)) (node (node (lf 30238650343447) (lf 117661166649416) (lf 30238650343447) (lf 30238650343447)) (lf 12953460911) (lf 123709622509769) (lf 4169459615997977296944)) (node (lf 88521223397525) (lf 35738356211759) (lf 121510330736797) (lf 140754603065566)) (node (lf 123708011454621) (lf 125907571875973) (lf 59930162274341) (lf 3326241)))) (node (node (node (node (lf 2483200005) (lf 3309885) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 468418346611163204) (lf 1071984270166769830)) (node (node (lf 10805715081) (lf 131951865233436) (lf 10805715081) (lf 10805715081)) (lf 3984712917445207425036) (lf 1080978823225868432) (lf 139104396091621)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 9150593986187708924056) (lf 811091)) (node (lf 6375596055) (lf 106115691372703) (lf 140202833862871) (lf 141303956119745))) (node (node (node (lf 1188963496839159812) (lf 3260747) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1324087980348203042) (lf 8560262142083443753096) (lf 15638257893)) (node (node (lf 10403094675) (lf 1835104) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 414377900465750036) (lf 62129856897071)) (node (lf 972861642219094152) (lf 1531963) (lf 68725987057755) (lf 8389615723)) (node (lf 53328528793629) (lf 4362592305) (lf 53332622934048) (lf 3326211))) (node (node (node (lf 86321394720901) (lf 3244383) (lf 86321394720901) (lf 86321394720901)) (lf 15637815461) (lf 14832771277) (lf 7449976939)) (node (node (lf 86321931657349) (lf 125356808634426) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 119311441649815) (lf 1144046262788374758)) (node (lf 120409073901723) (lf 4362444829) (lf 105181121531399715726917660) (lf 140754468831452)) (node (lf 87046201075363972919820304) (lf 46734143692805) (lf 9445746396616225063072) (lf 3277077))) (node (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 53331750363153) (lf 68727060930661)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 119311441666201) (lf 141303419363565)) (node (lf 121506572230797) (lf 69823350956063) (lf 1826911) (lf 140203706269886)) (node (lf 123708011454609) (lf 954875284611965060) (lf 486444291670442020) (lf 3309861))))) (node (node (node (node (node (lf 141839281831940) (lf 3326247) (lf 141839281831940) (lf 141839281831940)) (lf 3422855203) (lf 179226167279687) (lf 61029808365639)) (node (node (lf 2214731785) (lf 125354526933016) (lf 2214731785) (lf 2214731785)) (lf 837765199746654370) (lf 132505178579145) (lf 62129722466349)) (node (node (lf 100615582834835) (lf 131955623329876) (lf 100615582834835) (lf 100615582834835)) (lf 12953460881) (lf 136903762026697) (lf 141303419314385)) (node (lf 990879889489084564) (lf 69823216705567) (lf 53332690001951) (lf 141304358969569))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (lf 11611185315) (lf 110514274869385) (lf 62129454243941)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (lf 130303739125901) (lf 6107619411) (lf 132507057627309)) (node (node (lf 13745371906056) (lf 139654889193596) (lf 13745371906056) (lf 13745371906056)) (lf 34088551858198) (lf 6376087635) (lf 2040037)) (node (lf 12819112095) (lf 105015911309471) (lf 140202699612319) (lf 9482770506746634698944))) (node (node (node (lf 10268778629) (lf 3244369) (lf 10268778629) (lf 10268778629)) (lf 12282355879) (lf 1925325) (lf 15638257865)) (node (node (lf 46730922074131) (lf 2064508) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 14832804037) (lf 13503521126143666995246)) (node (lf 10404224882845128286226) (lf 105015911211163) (lf 53332555767885) (lf 8523833403)) (node (lf 35736342732825) (lf 141300197744801) (lf 123710025212065) (lf 3326217))) (node (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (lf 127555161342088) (lf 13758931085) (lf 16040960235)) (node (node (lf 954846693886673028) (lf 116561118134336) (lf 954846693886673028) (lf 954846693886673028)) (lf 62125695672337) (lf 118761685827734) (lf 62129856946257)) (node (lf 18143888236565) (lf 1423205656265441308) (lf 121510733455517) (lf 69826438225983)) (node (lf 123705863954585) (lf 11953940561512800755716) (lf 6913024035) (lf 3277079)))) (node (node (node (node (lf 10872832132) (lf 3211569) (lf 10872832132) (lf 10872832132)) (lf 6644097059) (lf 14362935495) (lf 468430992672604198)) (node (node (lf 5436088337) (lf 1277980) (lf 5436088337) (lf 5436088337)) (lf 1417261) (lf 132505178579089) (lf 68726792233005)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 123709622395033) (lf 8892402629997261095088)) (node (lf 1302559) (lf 96114251527134608856825886) (lf 69825364418591) (lf 141304358772929))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 119310502109321) (lf 62129454243913)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (lf 1062946280693907596) (lf 51132995625029) (lf 9298240007368015970476)) (node (lf 119307280507029) (lf 105015642742935) (lf 4501428942933745877018) (lf 1876181)) (node (lf 14966579355) (lf 140200551833775) (lf 1144036915530088606) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 3342675) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 5436448837) (lf 15638241481)) (node (node (lf 46730922074117) (lf 109963377180726) (lf 46730922074117) (lf 46730922074117)) (lf 12819226795) (lf 47834326425623) (lf 140203907735787)) (node (lf 87421711769747) (lf 12550750362) (lf 53332555702301) (lf 8389615725)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 123709622460577) (lf 3244303))) (node (node (node (lf 918820095555379332) (lf 3342703) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827831861283) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 17044108140563) (lf 136352327729216) (lf 17044108140563) (lf 17044108140563)) (lf 11879702701) (lf 119311441764553) (lf 62129722499121)) (node (lf 6241394717) (lf 35738356244527) (lf 139103322218701) (lf 69826371108926)) (node (lf 123705863938201) (lf 112713432342661) (lf 59930162520101) (lf 3277083)))) (node (node (node (node (lf 2483101701) (lf 3195197) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 10805715085) (lf 117658213859356) (lf 10805715085) (lf 10805715085)) (lf 3020201997) (lf 132506252353681) (lf 132507057873069)) (node (node (lf 819742003801809042) (lf 139652339056726) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959840787) (lf 8265118743802991411352) (lf 1007715)) (node (lf 2080595991) (lf 106115691405471) (lf 123710025195735) (lf 141304224555201))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 30239724199971) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 5570224147) (lf 1638472) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 50583239802948) (lf 69826572574827)) (node (lf 720660063086346376) (lf 12282282134) (lf 122060556427418) (lf 141303956185305)) (node (lf 1318945) (lf 9371810785588483047582) (lf 53332555735073) (lf 3260675))) (node (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (lf 15637733541) (lf 7315628109) (lf 16712016073)) (node (node (lf 86321931657363) (lf 109963645616186) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 47834259308566) (lf 140203773485287)) (node (lf 120407060603027) (lf 3959791645) (lf 68725718556701) (lf 17249050861)) (node (lf 53330676293649) (lf 55530505183301) (lf 9445746397716005191840) (lf 3178773))) (node (node (node (lf 385055) (lf 85772107743256) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 62128917192781) (lf 68726792478821)) (node (node (lf 47830836387863) (lf 125357748158536) (lf 47830836387863) (lf 47830836387863)) (lf 16174686383) (lf 136904298930391) (lf 508967238280806448)) (node (lf 88521223397517) (lf 35738356211743) (lf 139103053652125) (lf 140754603065534)) (node (lf 106113677861009) (lf 117111747289221) (lf 486445941139456068) (lf 3178789)))) (node (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (lf 55528357404707) (lf 360328107062231048) (lf 127558852591782)) (node (node (lf 11879456905) (lf 138548935098396) (lf 11879456905) (lf 11879456905)) (lf 97318390292645) (lf 1080987069898653840) (lf 132507057823949)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 1794139) (lf 811059)) (node (lf 6375858207) (lf 140200686117047) (lf 123710025162911) (lf 141303419248833))) (node (node (node (lf 1188989885118226436) (lf 3293515) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1324114368627269666) (lf 745549) (lf 136905372803303)) (node (node (lf 10403111059) (lf 1867876) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 50583239688212) (lf 69826572574767)) (node (lf 972865490711134344) (lf 4228341811) (lf 53332555816989) (lf 8389615707)) (node (lf 35736342749209) (lf 4362592289) (lf 53332622835744) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (lf 96768164659336) (lf 15906513101) (lf 7449960547)) (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688749) (lf 122609976533143) (lf 1080995317913796782)) (node (lf 120409073868947) (lf 8389140525) (lf 105181121517887267174711324) (lf 2089087)) (node (lf 88521357631641) (lf 55530236715013) (lf 6913040483) (lf 3326229))) (node (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 62127843385361) (lf 62129722662989)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 16174686381) (lf 136903762043033) (lf 132507192107217)) (node (lf 121506840682637) (lf 34638576148527) (lf 53332690034775) (lf 141304359002353)) (node (lf 8265006124671624741008) (lf 1026932878649892996) (lf 486445941139210276) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1a44b2185fa020258fc4930ba920e622186c7107221d44334b1d808e04fa58dc04d15720504235802900e52c662be84e0962f045419a4b1588d211ac1574b1389f21392271c10f09c52c4639d8754961f11742348710961b020c4b74b0b8d42180a584c04d026d2c1e0b0834a960b01844a34b038b1e162c4b74b01896612da57fc57d0b711fce3f9807895fb16e420b84d295f701e40ec87f38f9621cc3f94af98d422b5257bc07d00f60ee257ac27f06912bce1ea8a4889d31034274438f871e208641080788fa321ac3e84af1843a098a577c58515292bb6201843695d714cc1a54ae980c2060a573c6a70e212b961b583ce95c71904368871295c301440544adf806e10ea56ec0ed06512b6e0d880c095b31c643aa44b38e3a12cc2fd4ad78212139256ac22d0c052b4e23184690c052b4601780e8959f0dac359876a959b14c42704acb81da13524afc6b312bd2b260768338958f014c0a04ac5879a0f4c0d8898a95870e741cd808095830c1c4c54abf875e0ec40404abd821e04fa55dc40515652ae602680a8956f1c6425b4ab588062ace25084d6956311ec37d4aaf8666091c040810b06692ab612583389557092c19b4aa981da2a9e2be84e4954b19ac1444aa3844e09ec1544aa1844e091454fc27b04352a7612486d30c352a6e1858a9980a2099a54bc4a70afe134a54ac73b0ed92a4e03081eb03191eb643987ad000d20ae438882a9523092c30d877106652a3e07c8126951b014c1334a8b81da135a544c0f1024d1f1643887c4950f144c32b805308792a16368861895070bec1e547a78e721c943d348419082110a540c47d084529fe335870e94f729ec123833694fb091c1994a7b8102069c19a4a798a26195c53bc053087129d62a484b894e71944286873894e3103430c4a6f8e3212e2536c0f501e21ed2535c235066d291e1ed8a4694d311ec2124a678afa13aa532c0f9064d298e202860e94c3090c4b542f186020bc4040480d85d6203403c4a5f839217023e6c7cd00f129762028a5b8bbe182a0b1c1af02c5296603682b094af01e442188730f9529563558a2894a7092c1994a51894212e2527c47b0b81293611a84030c3d292e0898336907720ec2214a49894212da523c5df0bed291608784e694870f6c31a85fe948307540924a3f8316289605f8a24947b0f6c51dc9850bf528e61ed8988946f152c51ac3db097d28ce1b583329463043c19a4a2f86121c52098c13104bd28b61218332907b215c3dcc4430f7220f2515c2350c1d28a603682b2944f0b3410c828c944b06ac0b14a2384fe0ac24acc1e712b1288608783368c77103431d861e943f18f41304a1d87260d2a50dc53302c128660fb830707a1285e03c839110431f444358820942b06a4509c0a30101284634a870a941f042c0404a0d85ee0202505c04907e610e2504c6550e29281e18682f9010120de24a80808597028c16580808f5f1ebc41b8442940b1aec2c2876e9407177c2fc4a0190ea1ec24ffc2e913fb120437d49fb8826191c20749f98112021c1e149f78cba197c2fb49f5835e14d42d649f3894213524f8c421011610724f7c5df0c1927b638d876c93d701844f249e985aa0b2c13349cb85f6272a4f3c383064d27964eb808113c705441d3834a93af09dc4eb49e185a6099a4efc6bb0de1277620684ea93b7055406049d99072110a4ebc3a5069127561a888e293a70eac1d6808093a31e044e7c59d0ef12736113821a9397089c12f49c984f60d3a4cac3951329271e2c2876c938b068c4e1c34b069e26a60d389a893830ea419a49bf848e0e9419849bd8cae26aa4ddc57303de124428785dc93730e841d18080936f099c10a8268936b15242e049b387260cd24d8c2f704cd26be17f822d04d126b61b5834a9357144c39c49a9859e02024d3c22904c9269617f86a50e29268e125826493431b443bb499f881a139a4cec3d3034e0f2a4cdc243066d26662ef86290bf5265e1cf8776932b0e5c040498f848e263a4c9c5df0bf5264616481a70101263e1cd8330931b0bd4123826693170bd4040445b887610e422d84009313128425d4987881a187a3f5c8750fd5261638e84ba91db261417d82ff11d9261645483091155260e116864f04c5260628480d9027925fe2a584be92fb124421d497b86121c324bcc8b5118e1e44462497786121c4a3f0c8730fc125d60d7816092e70e0c3b649718d7a1ad44b7c07908861f344b6c875107125ae1998337036204624b4c54b12cf073c2de49658c7a186a4b1c1ab017e045a4b0c5850b79257e2be876892bb092c30f495b843a09a24acc1f9010124fe1cf893e92af12842ab84b892ab01e401f87cb10e61f024a9c1510695254603082b28fab20d43dfc0790f7e1f524a7c5510b79253610c8250929708d4131493f87460c24040804d127d25263298714928f0acc15782170519251624b85d88f6b001c03c87b110ea1f323d9c0070f6a1eca4a1c07b00fa0eca4a0c00708861ecc438883a927f099c134821504a124f624b830b0e251ef600387bf0f7924ee17f870c927301e4176880d8f9621cc406493783e6078c04049358daa1dda499c6430496099a498c3db096d24be38f8324925b08ec35e860c925703fc2c38377125313543908326924311dc2a785c09233248448c862d1235248631986291241) (q (ReplayFast.packedGroup 6 0x1b443114c8185e20f2a63fc463080131f62da86f898f72cc438b860a98f31bb45b087430ed531de20984fb082101663e587c900b131d623d85be98d71d0c6354c738942134a638c9ed064931be1bd82e107852eb63388bac98db1aec598876f0e862daa635c74512dd31a638e860a98cf1d143b44b6189022d82632c0a704d1318e07c8a650e421352630c40309b1317e34086f298bb16142dc4c278e3230ca075c0cd146d0396072800901d5262e62d8c27158607844c583ca98b707c462cc30707a5315e4968a6c98ab07240924c5386aa22ca628c13f027a07ac0744c4f85a60b543bb4c4d890e11ba625c2cd04320a22506c30b1419312611a8a32988f101c622c8311075310e248843c98831c6c3b5424f95860ccc19a824f141d30fe142821a987b03dc07987b498770c4418987b098730f9441487c295cf0c142478ae68db31b643bb4c3786f21db261ac303079d30ce2c28768971b134c5c68768960b1b3c5824c3186060f4a617c5f70e3a12da616c799092214342ee4c2b8902074c4da4c298cbe1c8a4b8c6fb0de6120423b897094eb1524250858514ea135408f85bc984f2b0c1e6438187020dfc3dd4c2581862622611c191033a16f242cc31510b10c5e18b8c21894a1c8a60fc5e10bed307618780f517e1306e38e860e98331b3c3ba4c17819e1eca60ac83b0bc61eca5fcc59d17f12ece4258bdf176625ba609c24d0c3530461878c0a981f0d5445a4c0d87061daa605c383068921962218864981302340954c07894612da602c6c30ed5300e0e080f5025130062be866b0ef920f635b876a8ab720f42ad4bff8aa62ff6341875497f7066c0cb834497f313d42eb4bf78d6a182a5d4c3d317520f325fac7190e921d2c5e3884097e7019c01a4bf187020c9a5d8cb9f176219fc4254bef818e03bc0924bed873e0cca5f5c39f06692fa637986fb0582295e52b848297cf15f43b64be58d46112a34ec8c30d3a22fa5f1c8a30d561a6c2254be197be29b43e68589038206825efc38b07121f325eec1c117b7066c0924bd9839a17025b9c6fb16e612043e64bd7978e15725eac7b10f661f3435c883a97a70aec3b54bd18a7616f25e7c451089e12fa40ec00710392f3642087af0f7a209c5e5c31510b20f9a5e4c4770a8e16e25e3c4b908aa12ea2aec7b910ae1572428cbbb0f961f44428885f0b2212844c484b908aa15725e2c7b110012f0e0b784b8828b128c0a28543177614ba5e0cbbb0b212efe464878311690e1e3a38195070e04925dec1bf033a04925ddc4a30a4212e25dcc4a30a7616042974a01894212945008102870f1d1c0ce8386832b064c0ca876c83bb1fcc0ee4bb78e8e16241c34b738df61bcc23b8b72976b1d1c1c28bb38d7e1daa5d8cb9f0bfe0f844254baf8d66186a5d6c67f10752eae1b9876c97530e745034ba78016039a5d2c6bb0ed12e8e05e80e6974316fc376876e973f19c42f085f8973b03b40924b9b894614ec25c4b998d6e2e5e33886f2870f0e1c3b64b9587aa11ba5c9c3d3079a0e741784b9189ba0cda5c7c4a117052e3620186b30c312e2e1bd837d0f752e2624287af10852e1e3a38373138d2e1633386de970703342a584b897031d1c4e34b7f8e8e2cc25bec3db0bf52dee3de8b798a76151c4204b7788e217625bac47d08e62daa5b9c6b710952dc63dd883108112dbe2ef860e96db1a943ae4b6b8b0216244b740b9894a03c405c4b69894a12e25b3c68114852d9603c886d0d8d2d8e07689e696c311dc4b74b5f881a10d23f6c7ed02912d7639288c696b70f7425f47d58faa102a5acc2e50df52d5e0d580bf02352d5603082a896a7125c3c585dc96a3125c3c58714969f1efc4314b4d8dae19b25a5c2fd05de02025a4c27b044e090c10d4b4781b2041c0828137137e2d16026808096870bec1e44b4195ea112a4ecc0bd069524fe0278495015121d615382a5006921ce427834a90e30ea41a4486b808602a2430c5e10e4521662f18722820b04140ad80c090a714cc1a7484f82be003a112c7ad0f661fdc41d8689044921361d0893e904b0b5c5a04823904a208a40fc825103d204e4128812901720944054807904a201a3ffc8250ffd1fd641287f48fe320943f847e9904a1fa23efc8250fbd1f1e41287c688872184221407990c201e2003c861000d20ce43088328f6f21ac3db47fb90d61fea255c8710955200e43888028ff321c43fc47e590e21f923edc8710fb520c64388830909721d44ec47b190ea1ec241fc87510a520a643a8828902f21d440b47d990ea1f623e5c8730f9520b64398858902b21cc41644ab909612aa3e9c84f09551f3e42684aa888720fc2214319902a0c6203cc7d300f11f2e3e580788f771f3c03c40078f76001a3dbc7b7000d2d063b886670dfa1b8254dc65515352b5631e8ad4941714245054a238d36288a59fc6291405279e18789e6935f192c4d74a9d8c862a7259ec3a90ef929ce3cc8a72929b0b344a64aa585a22a9259dc6bb13dd2ce625080f909a929de2068a768fa31f4403c4a01800e28043f148218d661df21c6c82107192cde12482d892db110c4b6885a8f631ec40034b358086097a599c73b16552cc635d876a84fb09f41554b2f8d661832596c57d0ef92cae2a487549323028c4c84b2982260cd2593c15506950bce18282f301012c9613b83489647) (ReplayFast.packedGroup 6 0x37a610e8b3e9bcf1d7c1db4de5862603c41944dcd861e37326f1c5771bc315a42254d698de6137c3784c5b98b626546b44ddf9aaa35c40404ddd8a1a13dc2074ddb85e61a9c1574dd999122e942018b189baf2aa43b64b5f89f62d7a4e4c9c91645341615782a90cde2c8610e85f89393341416489c9035a2c826eac3c303aa21ea682c27b044e2d541a78d05035a02026e9c8c3166223026e8c67d0bfd373e0c3818b012e01c26e6c38306492da60638b689b971d142c087690dce16e26e4c3950699371e623860a9b8b1c4c22f870c9b871e6c6d34dc18d9e1c426dfc6371b7b0f6c6804dbb82b206226dcc549097d36de18483c89b6b0c241e74db38d2a1d726d8c067056536be3b682c30ed136b603c886c9b530e546d44dab87a60f3418689b89b530a0c1a44da786120f4a6d2c2770551368e0ac834a9b430fec01a4d9f8fa21f9c0814b9197221ce23f9c7c71069076e3f981da953f089c54f4d91869e06d46c84c4f989e0cea5d7c235175d367635386970895366e13f86970d9a19b26ccc5111a15365e0ac8536999f0bfc66740b9818e02e2646c62f191905163a58144993f1d1464f4a5d8c4e29726cac3591165335e3538cd681730c4c05c4b3585fa2cd2523c62b148d34ee3278d3a9a63193c6984d218f1a348231fc63f15092ee63a28bb8938b01ec4e24cdb8c82336a6c9c79516d9041606c81049887143c6214bf7894612943de88351082101c5fb4d91859e0eda6c7c74b0e45363613f834e9b17073c5274c5581f2315247fc40511fd342e32987990e71137e3778d0a82f31a6c3ae402580be00240198025053e0a941a580a908de05e40b044db89be136c21a4d25872a0d3c10b828890e7057c0068009089221cc692834e9b1318bc2028c6998d2135a6c3c24b1aed36161838d0c9b070e4c1994b3584562cd24c3c24b0c8e261a623c5850b02311a6c0c24b0c8e186a6bfc68105be1bca06dc0e301b6003a6bec06d128d35ee35986229af31cb44634d778c7a187a6bac98d048e0bd46ba802504c135d603e8055131935ce5618b17010135c612383a5066535be3c8898a9adb2b3c1994d6b8e4e22fa6b4c3cb079a0bd46694d678c5e1aec6834d65848a186a5b7c62b16dd29860068a609ac72f9c2754d618e761daa6afc11309d52df631585df16f9357623e81d70b81356e23e85be94c718ac2ef8a629ab30f5c1ef89409aaf16144e3871909a5355619b81b10665354e0da84ea972332941258b91081d354639d87689a9f0ea43bb4d4d8d6a09b613686649a970f4c1e583a119a535261b587789a8f091c1d783329a8b098401282669a870bf40218d41845609a260dcc1b09ad34fe24a84369a7b1c944854d3b80960fd421b4d39918e349e1ac88a2823302fc08c41ab87260cd419982471a4e0c1c04081ab143934de35d867d0c4e1bca69ac40d14e2257c2704d3386f61b143b54d31809634be11782689a5b1cec5984d2b87062e02694c4650801349e66983c89a4b0b3c1444d2387260f2a690c3a11269347e33e8d1a9a3b2f7c3e685890ed9346e2ef86270bf1346633e8b109a2f02044dc83d103521de268ac5df0c4e1832689c7291171344632b8d0f80a609a2686c05104d1342e5b086ed0cc904660d581189923037c28484ca952316643bc496b849a0cda26ec027080110ae322824b0e52257430d833706660b5c0d88081013e10ac083810f009a103c133851313222b440a0409f84c2027c132442b8c8a092c393895d0666186c16b833703620204215873915221ca43928c911166137417e8aa104c2099c0128051001e044c20744dd89ba1b843cc88bd1192228c45f88b9118e1a2c59944dd889219ac1a780bf02c110ae19b84dd085625ac13282670012003417e823299230cf412583330c8a186c19b81b10e6632441dd888f06b625e2684c22f0452003a215c42b081d341e20285850c161c5c3b44a138346284a310c647081a1882682c2cf05a6086a13ec69704f9340e53787549a0312ec67fc71d0bed33f638f85f88a7f14fc2c085bc99f7041c19b4cf988f616e260ac5e1182933de18382f51586020419cc10b067133d6083898099e7043c27984e699e31e0c3bc4cef8a721d72676c16d02e21702675c53f0b0216e2674c7ad104e0f92673c681114d3396085813e99c705040d2813c99c30f6c25d4cdf849628824d0c77f134133763c989a499a707c46694cdb8d9a29c266cc6cd0c35335e17f8a2899ab095421b4cd383c20202668c4ef09c1333e350822d15aa0acc016872f08ce0ff2666c72b11b920de5718cc7106d332e044808b0df533260f683d2994f0e7c1e683cb194e0b2a663c6d10eea06d43bb4cc58116021c2df4cc382a614da660c6550e2532fe0288436997b0c1c17a878913720f3450a8778997706cc08b4cb981f2101426b8721065132de0ea8cb58a9216f2659c72109ad32c607c8aba995f049c656c0c7019e1ec2655c6530f361ce2654c5870afe25ba653c1a5066932060f881e115863202652c64512b9328e64385f69943194c39c4c9f8b162e9264ec37b19370df44b74c998d7e1adc4b74c97804600bc1324c9588f618bc4ef4c938392253a648c77105ae0ed2647c2350c21323633e8a46991718bc20284229913189c35d8a5a9677189c59d4a5d8d762972643c7170ea932161ea85f69907))) (q (q (ReplayFast.packedGroup 6 0x241475c88f912220f6c07689e3184a3b1a628c72d0c52326c3f080ed080a0cd446b83a7074a02045d58ec7009a035c6284d679d8a035c6b343f180a60fc432784389daf28341334dfb8c6237ea64dc9f319353b5632a88c29da319547684ed39176161445c8969111d3aee46085df0c52183a6fdc4050b0a1f826b3c10f1d763b1244dc10701ae04f23f0cdfb0fc1225644d889d1ace2252768c49508753b3e25d8ecd87b63b2e39588be9d5305447544ec986a622ca763c13d027626fc04e80809d8b043c09e813b013a29ea761c0910b7d3b0638784710b812f462c08bd085a70b4c4644cdf844e2d2c12f42d385a622f264dcc9b11e50b4e1698cdf1182142c28984ff1d6f22ec45b8eb71171053e6b389068183053c0604ebf86a6223a759c7251d293a5e0238bab05de08ac745c24704bd354e3a3876a85a70b4c45e49f5927e27d2683c7b1100208f2169c2d311691f8626987190e3a1db43f0860e9757011c06e8d5293eb077c04042d3918a0b4c66f8e8b13ea03b40878bab118222dc45d8c9b880a13624facd0705a6337c4fa851517561f5c74b8c9b11813a5e06f893f137e0cd41d380809a0f0b4c6838e8b8a1222e2683c2d313ea3aca64dc8b7111e22ec2028631039e341c36086c51aae2a5c6ad8e15193527d627988b8927f01340f5813685a70b4c49f84fd1cc222ec2c289f501da27ca730c88f1ac70d8446349f580a627d406b8d5f026d27d602989f49aa704dc533c1df1cc127d64cd8e8b1d0e04da49fc4ad19be104428a810f14ce12b428a82d314620dac54a88c685a727d416981070216337c27e80ed122204cc49f49119bfe244249fc93f1757161445d493f927e02044f98d711756236a49fc08313e624fc48986bb174a2f243b787430e8a327249fc0530caa283449f89b704d200ac00742d393ea337c1694d3f9c6a0cc2169c4fd0826014c19a833706d6090c1698d53117623042c28d63026e030c4b48e97074e02045028989113a0f5432a8d3e9ac716140db8ebf0b79354e7458e89026d27d62568cdf1aa627d40618515021e0cd41b58411116e358c25c84bb0a960f6c39588989ac71c646b14ebd8ed634cc3608b6a93eb12b428a810f066e090c66f841113ea354c0078047026e06dc75e8ebf8a96223a75eca670b79354e2568515021e354c06b8ebb81ba0cdc121800e9aa712b428a84111aa53ae646f8bab8e8e2eaa6a9c10f066a0cdc74582d3026e01346a980809d6f101474d4eb58d420bcc1594eb38e5a1452758c27f0cd93abe1df85bc9d5b31ac3914eab9866181c3914ea983be060a753c40511292ba60aa8ae901013a9619d821906913a8e2b48186946716141258a3299bf337c45e4a9f84960d741a988a311662a7c6efc3371bbe041c750cb35001d337e12588c919be22ec2c28a329d3f092c19b8d55020e28346848acb9d3e230a519ca330e322b2c19b4e9f8c6622fa519c24b1466271a6adc1cd1ab520ce41988049d3b16f470a853b10953a6e2c28c72988b16144e38d57149216e43a187450812113c6224e998e8620ea74bc897170e224a74ac8c706be228a1a8c8b306a2228a580c3db160228d2749c3dd096d3a460e185bc8faf314c46347ad8f5a1f5a747c24b0c86187a746cdaf10721da2745c1331abd3a2606b8e8781ba003a742c18d006a15dc1fd4e839bc6061a6afc1eb14f527d608980c113ea357a740c5670aea112a50cca191ca939fe08489da9cfb10844f8803c9ce339c43bc4e7b8aee018c0c64e798aee112a73bc3d50e1e11c420e4e7580160ff2571c49515c539ce1258cf69ce316a40404e6f83ee2b0c19a4e6d861a1c52735c24b19ee099a734c5a30ef9399e0fb81e5010124ee321893a9ccb168c3ba4bf381ba2fca70cc63d09fa1034029863b133e10e412281091c31398e27f8738968b04ec0a0810d168939860f580809cbf09fc5a64e5d821a0eca72dca0d12651c2e38580a70e19396641086f69caf093430f4e55957e2aba4d3c243134d394e1b586b30afa1dea728c041028139360278e4c9c9f013c0404e4d83d6050258ec047163a04f44c8802f04bd392e3228657082132961258645194a1e9c54e840f1aaa392654d80809c8f1e043ba4e458c4627ec30d4e4385fa1aac4a84e418f06329a71fc953010138f639688f09c6f1bbc2fb48fb9c6e246c31b88fa9c77115420e4e3987520cea71bc6390c6623da71ac247010138ce0c3818b034a025c0ff4e31890a16e2717c0ed02512a163208a849c5b0fcc2654e2b8d46121c3854e29957e1de43bb85a91c4f1b540404c8199022e4a653cca7132d1f8611a87c986d60cc202dc05b02061f843e44e2590c6165265dccbb09c1388e2e085210b29388602283ef091210f250fcd09143d387e2be876e804f08ac13180270046132a70ec0a1014e099a70dc5651b2d38661fa800e9c2f1d7439287a89c2b16f422885be9c2700644aa4e1187aa10da5ecc48117b12b2611a8ac89c1f1ef441a4e0d83da2d0a705c67d16551ff600387fd0445382602a825e9c0f10142694e0587c217da701c7dd01a93496692834a9c0307b41e44dff8b0a27ca5e1c16d178537f638c8ba48427178c1094dfb81da13626fcccad0f9937de2b9875c9beb0efc3b64df383ae1efa6f8c22b1b61133e267860e9bdf13cc2704ded87b617fa6f5c0ed0655) (ReplayFast.packedGroup 6 0x4394889505a6225c1698001112a2a9c45888c5118e0de41b0888f01be1cec1af8c531d2a39fc4e4800f0022011c11580670e5e00d445f83d507e622dc31b8c370b022aa43b5871f06220c4c6bd89f7044a17da553c4f3112f3b9445848958e5a00023d3c895112d000600088b881f72ebc3b5400180020b4c07d8d63116903ee45a88b11dca3a5408e88c7111e152407d8c530e420c4c75d89c9096e003c74383d5008e1e9c45f4a5b9186295631a868108f62d62000c7251172000445a49f582b215a429b481d8c52296a1fdc637160103ee1bc89f51a22314452a835d16c900066d283fb0e9a0b4c08e88c513ea22ec07d828f18e2152c447872b117e00041888313061e22cc1db8011103a0da2000c8bb06f20c9419380ed154e2de43f487ff193604047638005000202b411184bb07b622dc63c857d0ec23b4a63cc53b0ede0b0463c4c9b8a7601dc2c48c78954f1d0c5538c3698e30a3c1bc8d110e5622fc5b2871b062627b43b58e870b02073c4084b6586f23144688832514aa073c29f83c3193617024fac3790b0a2d9463840fb86f2231445182e3023a3bac74885470e5622fc75e8325064e27d405684a501f612ec1ea8ead1182191c53b4ead8bbe08ec75649f581da1334451899f118208e44fa83e30442266275ec3790e3627b475e857d1da713a44604e91899a0de445182e306ba04746888a5506263a1c7654a55864a29541934e878e420c4425c84b707c63a1a688c5891d2120461e185c10576204264dc2b710212d961bc85851dc63bbc4958e9b0ede075c20282c11dae2d9263cc76f16f231e44098df30d760f0c6b382ec98f3151c3b78b79107237cc7694c5183ae0f0c04885c087f722e445a88c51b4a3bc46d283791dda0a3c1fd888f039e152c4b483c317a231e42e043fb89fa22dc2668da506f23bb4169811d0e5622fc1ed8d11043a314445983b7008e037464d813307f5314631b83db06f21d1c6e68bb7186e1dac10182c113ee31445ba8b79084a27e43df43b793920edc0074eed9b4a3bb4778c515082a22ec777c3790b0a311474d876f13da18241924eed9b4a13f44628eeb8e5613341bc811d1dd6228c45b88bf07b6344410f822113ea129405684ba9dd70de419389ed0b021c7c45188b7117e35ec31b83db1d730a642fb4d7b916e22fc31b8d7a94ab295425c87191d8e1dac3f382c10fa1295605681010fc61f9c3ec87d101a60b0400f8eb887f708ac0238067006a0fec64d49f58f7a1edc3d887e7020201dc03a8c231a3a1d0c5bc43fb93ea0fec1778a549a2318dc6884da585a622c2429c2ef1b490a8e0c1818700da0a8c42985789dd3161467c4ee7894e14ba749c3491d260d3a772c8c711761cec2c28c369dc716141bc8c370e361c643a18745064a24ac269876f0b7e0b04304847996c21b1c41c886f08f21efa554c32715522a52456c8ad06aa229a348c4530d213b861fa86028e131aec3844edf8c6a3b761ed841c9db73264635876a9db31dbc3b6874519313b5e3b7876d0d7e2f246354ed397420f0a763c4a1094a0402749c1ad02c1378634a844a876f035c0aa8b27069e09fc13b83b70306061c0368de09b8f05546c6844a98f316244088865856e0aec62083249023024403c8c7910220bb23b0c5df0c5216044cc83db07c21d843b58b311d7a1b0443282e383ae0b8c1e147618e861d846e3443988b600cc21c4d7b8e361c7c188831319fa1dac2fd865d1ab113a620684e901da35ea628cd5d18a21f341938c3b0e423a4a762c2c106493b0e3f181009af70cac19382350e3635ec3b5489b8092226a432cb3f13320f84348c8650d213aee06b8e7e9be7070c6f94eb9956e1daa75bc02d07fd34464cc8d109c1f383c2044e1f8d66387a751c73b17fe32621dbc1a7076d3a1e3db87dd01a53a1622784b698a3357461187cd0f7631443f280010201393622b85fe9c9705647514dfd811e076a6b3c08d1d85357e25b883b003a12943ed80d29a230f6c2ff8b010bf6115c29d87170bc2178c497883b0ed60b04401823e994b1acc11a861c988b3a6c4e384090e861d14622882f0a8e212a64dc0671d092d9661b876f0e862d92628c7b11876129419380ad09712fce39187630c192c761bc837311952a1e1ed89989303043c762899b130129e65be891e948b19c45b042d385a62322482c7d90fc5226e1fa87a784622fca384c60d0e2e2e92169c2d311361e9c38488bc8f4f2414652470991360b4c46087290e12014c2088a451d6d1c2644d82d30e4e2a1c2098b1d137a195c53c87a708b610ec01987091a212c7675b88c0950f1c9c0878a45027e392c2088a7b09ca01ec05180a50b5a09a4543844500661002519c6531dad226e44d88bc91f337f426a489b916a23141698a3311f2398447c8b1d05a6226a488c22b001d226e45d85851182231c3f088b718a63a540298d711392226c4888e87021639340404b1d85a6359c73049819302038400748f991f222d23f0c631080a1f8247ccb1d11f1309631e8d0913452c761698a33920a28cc45d49058496043c5258aad13362c7400748f9918a1cac39682d311f222fc769810f148a0cdc20182351d7523e61698d6711761614209872d170e23e4029891101da042c4f984d511b21c646b88081120a2e9476889069223357c09f48f9970e3b2c2c2872d18a2)) (q (ReplayFast.packedGroup 6 0x22ea539cb91118129ae1da8a6b0c0a34dc32980070f321d7c4588361111e314c74a82ff1a16366453984910e2a1c4c35386970dc6112c16b8da29b330bfc30284ad1176104c65888b7092210cc4be87150d4e1372685c50d09ee22dc65888ba94e722c41bc860508223a62535c00714e6342c45b84f7117612842028a8b14d534de0038d9910f52e46329879914e62e421dac8c3117e231c69b8ee3000e23041da8edc949b0f6c31a8d0112bb17dc06380cf1829209625080f90656293426b43b58c8a1d7c1dd842b049625741998d550c36377416b87390dc20ed404088250cd60d7c45189eb05fa0aba69bcd37118d3b8e46380071dc6314a77cc5f7183e178c4978ef790963bc6400823e9dbb22c41bc8ef11182191433e873b0ed62a5435986b70d7e2ffc3aa8541109620bc17b8ef705d21bac3768b031176102c76e8a71116d3bde1bc83c285ef06fc17b4ef587b6290c21285f71a0200e4779c5e3018e1ff2778c73b11623bbe1bc8b309a6f34b41de8d369dc70d8474a887b111e14444e481ef1d12050472180471a1a003a767c56f0d561d7275ec56308953abe02080a89d3313842be8a949d0b24dc0c44e43939206340c3806702aa003a6f5c8630b2134362b285711b8d044632a8a0d19fe091c13040c18222030267fc655141a343404044bd99fe12f262fc41312f92f4e32a80530a1e099413482c7141a2564086813e974301340a04b0785ca317a553c72b118d29ae5358b6e94ff143c4ac813b0282042c7274a758d022cfa500c66f167d25f632a897c89c713e427148118942381a3b0c4050d7618bc64f86f90de6182c229847f0bca25ba2f9cc4b08922c1a296c0830fa1053629684a50299001e00388bc8633119401a42f783a21f3207dc0fb1b99001e3af83bb00021d8453a887b000e07545e98ba1019a031c06788110ffa151c258820704123abc39140078ebe0eec000887b03aa29d44638761043a0dac1b9837906f60df445988b106960d240a18aa7111e278c6d888a3000e04940958037002e1cac45f821f14023b3c25d88b712aa17cc2fa808313fe020446182f7059a195413140078ebe0eec3b0821d14ea231c1b5837311660de4458800110f60d2c0a18aa7111e36c445181d517a2031c0678a7f0a8e12c439588bf043e30543d9800706323a643914a7f819e031c10e836b06e622cc1bc88b11b62228c1a58159069207543af8deb118629fc45b8d5d17161ecc10f8eca9b630d2c57a8db0954f0754066854b02e625fc00d8aa69b6305644f28e4308952e865d08bd383aa0a4c1e1481190223a142e04ba183aa2f441e1812b13f236c42a585471d5e2e843b6858917a536c65378810954f07546f58e4c94eb0eec3af800110f607542a4873b0e9a1d8410e8b1106c23a54629835f111e29d46888aa70b8222ec40889c90cde0dac1bc837b11623af419a8b171186044c1798db1001d357e01683fc962b357c25f47618ebe0eec2568b150ec23b8a775c3ef08dd3b8e4638549000221ec775836b06f20dcc1be837b116222cc39383351ae228b445f8d191186194c0ea8cb70b0a22ec58b8113141a0204007808300863b8c134822f117d3ad61188eb49ddb1a8438a4eeb918e00042a4835f118e21ec0ea873b10213b9608984e4962b00043b087a5162920463b6858110213b8e2a4873b17a23b4c4b78ed78cee1d52769c6890ea93af63398b60962b21ec46388c503aa1cec2a48b2b1d2a0d7c3378aa70b8211c44088deb11860bfc38a86550c9622dc1fd88be902334444084b0f962a11ac58782d1128d2f5e5eb8a6e80b30ba41e140138026016220fc41f084a18c42054b7b82562dec25f4e858e323a147574bd39d5e2f4c49c4eaf8e8e1d0c3a28e1f86d2385e40f88408ec31c943b04b65847623023b0c8bd1d5e07544628bd10ec2230c6378baf17420dac1b9837d11660d241358deb0a72385c395866f117e18cc4ff8b649bd70df41bc81d518de16f42e08b69149e16142408b8b0fca040c0948125002a25525d0c3c305d22e823b0c8bd1d5e07543728761111e0334622c54b12fe04ac5bdc0191c991d8645e8eaf118a07540008b7b116e19543b0836b06f20dcc1be837b116222cc59383490696056453f872b117e311445d85190232161474d8ea50b7e100c0078471009610ea622c9e3116e261c4608999096a0f8c092812b01da255419d80831c6929fe4f18a0d0caa16f42e0858508e222ec53f844b130e1a8c38782d10dc529fe34a8a7e8ec322dc32a86e5118a22f43a683c30e5622fc3b088c1188a22ec6f58e1f14e11d865e88b3f0ec20a542df876f0cba1a426f5c40d130e187c4ee88b1046a37aa5bdc8bd118a3af439588bf07b618dc2fd8a3b0bc6178406780c716f53af646283fb1d953abe000887a9d5b15dc748c6a30eb938c664c86f090931efc5b588491c613a1e15f860c9cff1acc3874e4d897e1704095808b179e106c242803f0f8e21226ddc7af0f81369666281289af727941828950993700dc1314c7b8d3609fc1554c798ad236ea638c3e1097d2ebe2a384770b812e8663783c31db616245d04b6598d625bc64c85e10cc92046408876a96b31d142c0876c955311547264aa78e8a1604757876c800300044644897956620bc20448958d7631ea169c227048a098a112c719178e31aa000c8bd116a) (ReplayFast.packedGroup 6 0x22c439588bf0c660d2c1bd837d02d6047417284e9160e1bec35986bb1182092c19d80ed02321d8431088b716ce11fc10f8df881cb06440b581c7019a342c637812b024a039402c83c3159237740dd8bbd0eda1dbc38c87430e8a1ba45e384bb0f5e00643e0872b007e36f445f41bb89a206ec5b48d9e81cb0df41b5816b1a16071c066812b006e31bc00385b1095a04740b280e503220ef41ae834906963774451827704fe09ec0a18459010600ec04088b702b60574007844b04560fbc035803488b3286c22c445390361f440cb845301ea0682428c16b00b2001c2d881910e9a21423b0c125024e34046de81d11c25134606680f7037629421dbc0f914ca0894195831118761afc7784225988229920e5c4f508210646372863a82d71b943b0816b000e0edc43d88b30e8e37344f3876d0ed6374c11a80ed0afa1acc5898e4482d70ed4372863b118a3774372863b0ec2001c2d8816b076e13440c886e5000e05ac3af863b044a21ec0f783bb0395064617283c309d2064435f86f289d31a0476544d182d6223a0c8c1911bfa1bea1dbc2251161072e44788a30ae60edc06e8e42832306440ca871b064d065e0cc819713da0c9a0ddc5430aaa3b6a0b5cd0b044a1b943b0887b02d60f0c0e581ba82d70d74372863b05c213446ee8ecb02d6032406888b108a627b43b6876f064a1c5c37485f9097b080c3fe4453833a114c193867f07c21c7c2fb416b8dca18ec7658ddd09a20f0417084bd0aaa05ac458845313da1dbc0d083250d661aec37480ff046a23046de84e9117512f6372863b1bba0b8425e88b108a629bc3b6458d918213a631088b688a716340ce832706561c6c188876b16621adc77b41bb9a16001c2d886e50ec218ec1e1816d02de06ec6ee8a5109d21afc22944e99d96294425e87bf1db2218c5e044538ede1dac37986f90e861d14229896d0b2112f61f0867f09791346372863b05c20ba400388b11bba1cac45f84d10eda1dbc76c87170dd23812268c5b1152613443a286ed0ed513462be85b10f7e218c26888c11526162c45d87d509f213a476f88b695271efc4318edb0b2215541f08a4889a31aec2688b30844b089443d86e50ec22a4c4594ddd8c663b2a549c7470dca1dac6e986b30496288472244e38186392a112c007076a1b9431d876110f608944628e99074e0e9454982e50786020402684e30c4a18b4460824b13463a7c13344e390f61b9431d8007076a08944628e99074e0e94040804d01062a4c2d88ddd1182092c19b80ed020e043c61288bb117e27cc2c784e3160d377635d8ddc9527228c44789c913ca15cc7448a92844b1b941128ec897ef12845fb4025888a00926efc6371bd9353633a8d4c94ef191c53b402580f600925c8c73b1721004e04280129a9b1d246a64a7789fa29da6d5c78d1b552c260288ed092b307dc58448df88ce3ada271c6bf03b508961da822510f623143168a9f1181089631d8761000e21ec1ae8a9f11821aec44a876b0ede100c38c857d09c622ec2c78bc3078631bc17482248ecb013412f422591461f2c3e689d70f82089406180d1019229fc3d8803d116e3b2c2f183db0bee1bbc2124225969208941258dde844b08946e9476186f222c44ac8d0b06e60dac31d8eb10ec218b452988de8ec30dcc43e8893000e07bc2b9837d06f60ef41b58a531462237c46d86bb0df21d943b08471174a235c2be850f0ba93ac64ac8d0b0c760dac74cc00714a6230435d862d14e637765838eca92b30de44ac88b0963f050c1a549599a160dcc459816506fa0dec1b5800710f628c452988bb11822c7c1748761116e0d74287895911452c7e316837d06f6001c2d883bd0f96210c35d87610de61be42298482943712845288bc70a861cac4b78b99117d14be08a808088b31f4442f822517821da42978c990aaa2f3c0b984590df514be25185430a5d256602989d70696256453f8ce5017a05840408a1b0a6a2c7a428cb910eda2ef44284d99894616425ebcc3b064d2b2602c80070b62071c06688fb18de03e407a87d110be2f043b68ed90aaa29ba47dc1c7019a049231dc63b118d13463b788950e361d1419384d10b211d9635d836b0e2e1d943068ac911f118ee461873b17ae18ec1af8d0b152a1dac5ff86b30d6e1afc02c8d37018e033c6e98b03117623ec11a824b11620cac192831114d923ee310896511f622dc45f83db0cfa290c2fb85e30ff934de5de8bbb12dd01660e880588c770dcc4598d0b06f20dac69b862d0c6618e445888c1117e22dc1258d870c760cec20188bb01da2aca69bc35f06c20de41b5873b0ebe0ed41dd87a3000e223c45188b1077a2bd46d1844b0ae21d7c52988c10dba1aec5d286f90afa11c42ec81e3126e2d2c123827705b1342e1da88c497af2f5c43d87d7000e0d8439d876b06be1acc44788a303de27247448e430a7215942b88755089619bc7584bd786d60de41b0800706be22c43eb8a7390f6223c45181ef1b462d2457a8e8914e52e463a18745172121463b5876d0d7e21425c8c71917ad29ce7218571089529ae2a98ed2876b1c9c1da47998d521a6422543b58e4a22fc5ae83b51a6e001c3cc8a6b14e622c44608361111e2a7449b8b9109ee314c74a8d9b1b32176c2eb848b1a15366649b859f0b2e020422584970ae21772685c56508952e461bc8653104a)))) (q (q (q (ReplayFast.packedGroup 6 0x66e0cd819f13e5164e6168811116d08c63a6836b07762c3439983bf06c2314c74a888f13922c9c0078231117a32d42be87790f563a543bc877d0dfa1c0c6f8423186d62c346298361111e22c43a68e9513922c9c0078c43118616c41bb8375077e0ef411887190e7a1cfc3a78751096e164c45d80f913e629fc2be844f1cb1164e2ce88210ded08c66298361111e1d3474a89c9164e003c62188c30b62004400382311176128407c89f315660494094857d018e32dc3be8593105e1acc045803b0df218b4204423198a60d84447874d1d2a2724593800f1886230c033859d0efa1acc37b866f0cfa22fc11882b1056609fc13b89370dbe0bf40338231056209dc040815115aa00c40c146f78de61bdc31686330c7211c446088bf116e103469d4c438f16273c6a44b0d86d6310c46288b106ea0ddc1df88bd0a92357c39e873f161a230c5b085c0961b1e143bc87770afa1b3c36a8b391176168c2d4844b010211345864d5f917a15246af88c30eaa19f46b54d5f8f0a2c5658a87789a9322ec66ecb530ef132de6568c4f9876083c3914949941a2522621c36b118a22c44ea87871a9222ec5a9c57d16712d46245878b0eee1b543bc85a1139e2c74506893716a2018c5a98ae10ca6146a603c9370ae225125c8c7790afa16844f9808101da313a58ec78b0ef21ddc2d08e2695c3283457049758a6a25d258ac57d196d2b3e08c89c08b271f443dd87cd10be1ecc61d8593041e1cfc3914a9f8cd6312a53fc00706ee2ce4539c96d0b25083e107832893ab1e1c4e749bb911e268e72188a287eb30542fd42f78ae60fd2120c241043506ee16082f6800f001c07281bb06ba03347648d631186228c3c986a50dd23b3c29c8563089629bc13f8349159e19b20ddc00701ca06ec3eb8351051e13421fac79316d906ee0dd80070b620394461888f0f2615cc6fb8db30d462c74225836b02b2365c1a7857d059e1db449b8b9101863a0a0ddc1bb095a286c39987308377001c3af84ad07761cac31d87d71d2a358c4be822d111e2724350864916160fd41f6800f1b8e05546868da31af606ea456c8ad06be27524bece950c961a8411682ff05662c2c488c4671abd1bae73f876884670fb46c0416d917222fc11980e51c261d7c375816d122213464618793111e1344451491187760a3c4618793111e0d442b98df71b661a8c58e844b02b206ee6c88d9682db1bac0dd80e51c260d7476488c30f26228c3748ecf0a72158c225816d116e12444d1416d943618dc1ed816d05b612dc25f8dd7096523de460840d11751bae0dd887b1c26358c37588c690f30a3c74a46eb943618ec375862906be21e2375c35f0e7618ec3b586eb10f31f5c44788a31bfa23042b285711b36112a375ca1b0e7629ac2ef86c10dd622dc287865500a625f4621840307aa183c4cc8235043a0992375c3db148e2a1c27187531629138e2a08c06846722fc43d88790376384c5398793143608cc44781ef0ae626ec5b688b70c6e0f6c1a8875d1b6619bc351844b09c63402119ca7f116e143c248865500a61bac66e88f718862444019823294ff1e4c50d83db02da0b6c764835d153e1ba445188c10ade158c5438dd7089505b61e1816d02de12fa539c0e5118521e63eb8d6310f6384c463888f1d2a0d7c6fe89c914e615c46868e89001e0e9453f80470456019c6d041bb91720dcc4598879037526ee3c989ba90f303941b58e1310f22c76461888f0f2615cc6fb8da3114b36cc5f2487981ca0dac709835d0692230c451827f0f263b3c75e86e996da228a0ddc379037623441b988d91216384c1b588788377384c70283790376234c58e837906d60d84448835f0aca15c45a088a4837722fc3eb863b0376384c1b586e90376384c702853906d621e447e83db149228c448a487986be0d8453941bb9c2638141b5837310fa222c1b0887706be15c40dd88789c271d7c1dd8001000e220a702c87b1bfb3a5414787d7118e0d84451888f03de27247448e429bf30c94193823b047229b26ebc21d18f5269632a89a498c716146314db18cd20d3a6ccc30f14c9360634f86029a171a3c33d88409437286c4624cb380da3a12652c235065531be2f2860a977b03e45de4c5f8d4e1c5250dc729143531063a38dd713cd2f4e46f84ca977b32cc5324b138ece1832564c4a709a92a4e29084a709a5286e1da88b8844b03e41128ca50655268e32a8cdc9223195450689b691ef079c672485181c238b2317c6bb0c5e182a3b0c033001d1bae287805312fa268c5e984128dd3143c0298a3114a6317a268c6a51bed114e0708e50876f144400041bb95ea368c22541918c6218a447b40e5837603940b588b30e8e001c59885b111822ed43b5876d00b20d4c3598851032206fc08f82f70f7e279c65688631162092c4b288bf10b212846cc419182d6064407281bb11660d4c42880cf0e8e1dac3598b3111820f0c17286e90dda1bac39588bf1dea22dc6c088b1076e373445d82350c4106ee0728373116503960c8874d02d60cf40728d0b000e06ec42880590186031c067888f0ae613446ee88a31c861cac49b81b7117e0ad44eb88b108a60da2268c05905ca13a41e181bf0e5622fc3198b070d7e1eec3d9821f0bc617e20ddc37906d603940c8888f11622c9c0dd88a3139211664888db08377342c0c8836b06f2) (ReplayFast.packedGroup 6 0x7fa0bac023081e22dc45d88c50c7e32c4460402593922c9c1a48da30696003c13b827f08960544033808105fa37c422f846510d605d402140239d2a1f5c6b1888f1392008c46287271d2a1f5c6b1888f139212b4012865709f60a841d589d305fa01441518439081a094413342a380a20bf413442a193922c9c1a48da30696003c13b827f02a2112c7108080804b358c44788c51d2a1f5c08e88b7004a230c2c988bd0f0e13dc4e7859d1c3613941d68945022d00964e488c5095a194c17f8785054226844e9802513aa08ac00781551b8e0d3c2d18e65054a1b4438a8751014a02ec15149d58ca61e144d089d3004a018417f82b316aa1a5c2258e650da2253404f49a193922c9c1a48da3001e09fc225822b19ad0a8646287850541008e1d489e513c62bd45938da30696112c011800e929308ac0338853126e0aa4159827f0d5a117c2b8886b0bb21684040494582aa34345938dc7075632ca2c9c54903aa293a021c043045600d2150c2a10b2524f66cc88b2926b3b2c46342a193a607cc24b83ab075a1e2c3298949127a199c3b98c070542112a42fcb5d1189208e04089d312691d462728c7709d51d3e21e89fb08691bd624a8a08813b264404e8266839713ac0e584e4867f0cfc09544598a8e31c21b7c9d10b3a0dbc0d38e4705ae0eca1b7c9d10b3a2fe44a18e470bb21bfc1b743918ae616645488e47075e1acc49b8b770de90dbe22f849c8687069c1d9433f807600e46fc431987520cca150c565128907fe6868188833700dc70840138026001c464405b8c5a1832022c77f16d9008e02281750631004e011888f06ba228c0668ebf1166004c25084cd0e9e0dac08e8349069609fc13b811911f62e0c52880f9117a14e445887810dd22ab436f87768047004c250874f077e0ef4011836b16ba23140cd81ff117a0a844598343067e0dbc391872b117e177c2f088c11342230c5d78ddd0ea2120402d42a186d6008c3a78b5d03fe004c266811d06920d2c5938da3023205442d582a1116238e47528b3d08b22a7a150c36b00461d3c5ae81ff1b46004c266834b02a216ac1a488bd118a066c1df83bd06ea2ce42bf872b14fe1df445f88c30d6618cc37c8a450de507fe009874f06d604744fa89d51161016e42f87cc803712042e0401386d61d3c45d89d1117a0efc00981ff1d7e223c459835d019a152c1a581430722230c47d82a1025605cc4bf8b69175e006c042805a87230d243bf86e915d629fa0ffc01311620dac011874f11762d7446289d1117a0efc1de83bb07220cf41a1836f06e20d4439588bf1046230c6ee8baf0ea212040ff851f1cd225bc3598b968ea31be42df852d8d662cb20ffc8bd175e0cf408e87cd0a5a1d440618cad0346112c32d896f094621620d1c5770d5601b40c682af0316068c05181fe8ea31f345cd896f1762196c10e844b0d562962296c7cd0a5a1d4406189eb0cb619ac5968e9c93d7112c513806d147e0cea3a8c125173625bc076865b0ea1208e3bf8e290d4a0c143bb807d16090e463a7836b077a0efc00388bb13a222f40118b5d002622c4459872b117e368c593834902ca231453f852d118618cc5d788230722067c5f78bdd0b7a033c25a853b182a17dc27486711c3d208e1b582c31afe1be437988a308e211ec3378b2315ea27ac45b800f1dd6112a1c8c3bf142e0e4424089ff104617043388b788a5b14e42bb85bd1802112a009c36b0e9e001c45d89d1117a0efc1ba83770026223c066854b1451004e3a7836b06da22cc1a5834904d60ddc1ba88bb13a222f41df83bd004605946d1815116ba231439588bf14fe230c319801311460da413b881b0a5a0202009c0070d022c1c4ff86b30f9a1efc3be88630afa004c2de8e9d096a27da53fc77f0ef21ddc2be866b0b7a112c29c8e9080272ebc0958b9b14fe004c4b780170cea0a7253fc12b173625542ca8c74945304ac5cd89690b8216540458b4e93eb231439588bf0ae61e043bb86b30ef215f425689f5118618cc4f98b9101da01f45838aad114605e436f49f58ae61e043bb8a910d9e112c3518b5093ab1e0466e485f99523a72410c66b05a21b7a404c4a309711d46513833a8e9f008c46347038b4627d2138c07910121f4442f87bb0f8a04ac5cd84df0b2a09c463a8003007d137e3e8885f173604ac2ca85bf18ea255400c84bb0e321c7426f42319d5a112a011c00711920d5401184cd04620dac08e88b30696046419a404580ca2d2c6f8845f10d50096247830518bd008e1aa802311761c0c01288c3117a15240ea82310e9a0dac45983611d2a0d2c57a89d71646223c0ac815102aa112c040800f196a1704527857d08e222dc3be83ef008a2d7c36f431980c2010c5a5822b063228a2012c23106d61e143bc87771c52168c367844b06aa123c1b582310e9a22cc1b08e9510e20d2c44789c90d4e35ec0aa8025001d1c0e01188bd0e9a0dac1dd87030f562c52381c35504621d341b588b306c23a54438834b111e2bd44f289c902b205542258305001e123c353802512a10a860c98bda804708c41b5874d06c2314c74a8871111e275c4f28af5139201845938da3126e112c0078571091a390c018802308de0a840544593918a2a444ea87790eee22ec2be86d10d9e230422585930dfb223c37bc0cd12ad164e46289d511762c742b881f30b25)) (q (ReplayFast.packedGroup 6 0x4ac092897f173629bc2de88a90836022c07a8019089e0f9c413882d0f961ebc2ca8389180922b62ab8d1885f30be41e548a98a96297a452c3d3079a0e74560489187aa17fa3b2c2430eca3952429c67d0c6a17da22fc631080a117a423cc870bf120de02984f3130120963278ee082c714d40b14467805a119c20041098212139a411c3d3079607dc4ca47518ca226aa376c3eb08951ab6463835b111d18fe10a8e448c030e0c62045a78e8e30322c9c5570ea9137e3a0872289a300ec0e98128891b033c5ad446593a6208c3bc81af0695117e07c8bbd18d2394c26c43d98b0a2ce21d7c73d1dad0e46415884686df125438943698b0a13621a2c39516490c5635a8c6e85ef033462a42ed8d02346a150c4a113e6134c07e8e0e84e3135426980ff16e109be59d8c491661072e3b4876f057231aa0e3c24319bd06ee3258eec802b0494094801501aa02cc0588722834722b447888a906b22352000c1f91cce00020ccc03907b210920bcc4550bed047e6d686c881df1a7c38a4025918a001c68940238496320a009c22904c1001e00388c9004a004c764888e802700941508023023e004c0ea88bd07820d443c085731d9e06ec0bc875d0cde37741c8844a802700941a8811f0542008c00983bb038e072c4598ddd117a0f0c02c82e10e5622fc07780c30346378c0cc41a39166377445e80ef019e031c00983c305c20b6c5d7805906a20c6c39984ad023a196c34d8df1034604a4137853b149e16f42c1895484df22f43d789410f82080401f800f082a31d428e857d19523b9445d41a3975e068c29d85bd19520bb20d1cbaf182a25bc611819d096a38dc2df4199917a0b6c39588bf175e04740d184450a3e09c4137866f149a0662137cdf105ee091c1d7826f1c6604640ab8e69001e0b444e642f7928e018404042718b4e330a0d1c27108960ebc4f581a281df004c1e182e1175e01645cd82f71a6e19c452680ee85ef2e6c2df8c750dde03ba138c44b0d5635f2137c247075e0cea0cccbaf051e19bc34d844b0a3e03bc06380cf182a17dc2fc84b50ffa16f42e08315040a1bb41378c23033204a41a2803f0e9236ea137cd690e9225ba077c1250256340400c803f12aa1f0c3e380ef0f622ec45fa8315040a2fea0e5c3510f0215cc76781790eba19bc6ee844b0b322a4472383af0d6624dc5bb86f0823f009415083bb023e07540e582711179047e0128165000e0a8401180130776071c1e1805905c2072c13882f7116222f4137830f183a0c9c19280cf0f9a29b4101872b023e22fa17bc01307860b8402c8351051e0da446542718f0215cc1b7875c8397004c45988b11b3222ea0e3c2a1004a06ec1a888c30efe164a0ddc351051e0594268411f8c662ec4259874b10b1009601281d5023e0ea4150811d038e274445e40258542047c1d4833d004a0a8c0dd88c30396004c0df8007111e22f4066854b07860164528812505c2308c13841cb8f023b3c5488b4083770ea41a5877f0ef225d405f8334804b047c1d48025002606ec45182e50785071e1d48acf069506ee08f83a91b460a8443888c314fe117a08fc11f0376071c44741bb823e0cf41508013037e072c17b83c308ca033445881bb1179119600983c305c201640df836911210bde0e5811f05460a84461877f0d4a1d7429c888f019a2dec45e41cb823e0a8400983c305b6223c06688fb025622c407680f9006e22ec2ce81cb1c8e13ac30b861304cd0a8e45181bf86ba223a0ddc2e905c2001c09280f501f209c208fc2f703aa22f417b8023054207543a687811bee19bc22f83c103aa07440df8013116224d431986f30546033c08f832b17ae06ea22fc8c3091a22f217bc01307860bdc02c82e505c2228c4588165067a0a841b487810ae63b3c0bc845f08950da6009874d117a0da440c881b0fa203d45f7832708ca290217bc8c30542137c3bf82f70b272db429c85770ad222f422585bd0afa306226fc8b11186004c1e182a10e9a008c451893505260a5459f8ddf118222dc321882511ee2a12246c77f0ae637dc22f88a488cb0c4460b42a1854239821fac361111d0cfe2a3853b096a0fd2150c2a10fad0bb66118d9e84df2ebc1878325056e307403c88050f761f345328b9b09be25bc137866310620c9c078832514ca32b43d9823f02560cfc3168019080e261430542a38df636fc6808bcf05d90a861518e950542117e2cc8e1a839716740e542ed97d20f8c241832518762112152c6811b7d0a8e45e8e95004a231c2a481d51d2a27241478013023a0eac1d489d31162020c17e80611baa170415180c3019e0a9407689db001e08ac0218d43166a37c45aa860104a2119433486430d590a96195832717ae0adc38d880f16561bbc17642a38a92170425f8d03025600643778e4c854327244a2800f00ce08ac42989370542274c01242a18456019c17e895110d62d54334848d089507fe0c58097030d008e01181758e9a217a011c85f1ac6223c74a87d7004a0ea474a87d71ac6223c01289d305fa018404183ad0756008c45d89c9118a1c9c00988b101f205d432b82a103fe22f42a48b3914a2161c067832b17ae20945b287cc8543195c3c28495106e2b84128809c82eb3a543eb8d63111e00944e982fd00c20eac4628727116e05d446181ff0b2622f20ffc9c90f0e24dc4a4800f02aa) (ReplayFast.packedGroup 6 0x322c26b84d9007212a42c387b4997f1acc30c41dd810e077265dc48b0bb932de59e824b1496103a65ac24b12c931c63cb8c7086431c7c190860e9967124c21a4bc389422f0a073c17b005211b407388731b62112a647c30907951af635e82df0df1321e24885010b2e103452c86ed0865320e2068cd098ef175c05285d298e315bc3ae4c6f89221c5262fc24518a931262e985dd035207f40408a070da61c4a1f3c1c907cd2b8603d8ae096cb1954624410989fa042257cc1f716c922f62b38d96800301f400048518c962be23d0c50910a116c62d887a08f4b16c43d245158b62145228ec5b10a3914662d885188af716c42bd45798b6215e228bc5b10a2d1ea62d887a88f5716c43d5449b8b62126a24fc5b1093d12662d884988b5b16c42d645ab8b6216aa2edc5db117917562ea88bc8bb3176445e45d78bae22f22e9c5d3117917762ee88bc83f307e445e41fd83fa22f20f1c1e31179079e0f388bc83d307a445e45978b2e22f22b2c5651179158e2b188bc8ac3158445e41fb83f622f2276c4ed117917462e888bc89f313e445e44f589ea22f2287c50f117917362e688bc8b9f173c45e4497892e22f22e4c5c91179124e24988bc8923124445e45c78b8e22f22e2c5c51179167e2cf88bc8b97172c45e45a18b4222f22cdc59b117916662cc88bc8b3b167445e448b891622f22b5c56b117915c62b888bc8adf15bc45e478b8f1622f22b6c56d117907be0f788bc83e707cc45e45738ae622f22e1c5c311791e7e3cf88bc8a0b141445e45118a2222f23c9c79311791e063c088bc8f3b1e7445e478f8f1e22f227bc4f71179140e28188bc83eb07d445e47878f0e22f23cbc7971179140628088bc94231b345084b058f2a2c1262ac40d0c3d143628688bc98930c245464b0d8d362c32621c4730a9a170207dc38301f531063b385bc95c71e241cf83d08263399c1238131131d24ce5c8893294031bd45008ae2929334844a449c383fe270c0c34c2d8102299c4354c25820e270260bc6551a1d304e13f869905610e4622783e50722120a606c7170bf1137e18784de974307dc5d04b058612208a4d5c647152117ce2f989aa947f191c51f402380462c14029840e980f043c5554a9b84962a6c5618a52980b0a0c0404bc397860f0a084c40d02113006368877497f70b841ba83c297f3190c30e4bef89de267a5f4c2950bfd2f76366866c97b7190c3ca83090d2a1b343864bcf9cce04fa5e2cdcd13ce08fc0788bc4975f20dc2088cf28e171b4432187770eea1c3438581b513a60b2455f83b29753045c0d881a5079d284e4ca834a858b0e4c1a48a1d114a348c1628a12972f0c245d483cb0736399a5c8ca53009a2b0a5c6cac307a1251e1cf894685330a6414986f2970b0f1419c8ac08f931aec3168405191e1f225bdc6bb0b4d2dde1e4834b02a22b025b6c0f913cd28fe127804f15a909361268d6d147d2a0601d8a8086030c0441181e505e10906140824096cb0c1c55c4b5f801a09ec4e48e9296b72b041e44b5584c2097c028865896a314e45884ad98b1206542de49eb8caa125465f47c9880a18c435d8d8901da1f2444a48c19976139a410c5490cfa2b644f546058c0a208231fc63f11812d3e3028b848047008c46040fb81f62302112c22511812ab655688c0969b35944604b3d9b0e2302169c2d311811e9e30287a6966f3a3c4604b25984a23024b5c96b11812c7673988c0962b3864460496592ca2302529ca5311812c3672f88c095c72b8c460493b92762302582ce5b11812bae72b88c094ef29dc4604ad59cd62302555caab11812b3e72288c0943f287c4604987930e230255ecd9b118127764ee88c0954318146e94a9d95422302548cd351181188631088c0950b35dc460442b8856230253fcccf118129c653888c094b3336c4604a4d99b22302522ccc7118129065c688c0849f093c4604a3f98262302514cb4d1181286654e88c0942f2cdc46049f595aa23024cfc99f1181092612488c08c2f185c4604245848a2302126c24d1181103620688c08da71b4c46046158c2a230236dc6db11811b5e36b88c08d9b1b34460424b84962302309c61311812136302884c8c87190c460463d8c7a2302322c6451181191e32388c08c831904460494d8c0a253236fc6050dbd094630282508c47188c460461d8c3a230230dc61b1181187e30f88c08c33186446046dd8c0a1b7248cc60512311b4636888c08827181420946e38c0a1b8a32cc6050cb110463028410926724cc46049eb8a9224c24f2c2fb079d20262a0880888c3118424e49e391f625c2419c409106608fa4edc1d31b49275659f80210bed27460e985c0939f03d40e0812482c702f40b149cd90460f3418389949303014c0878e6f130113261cf8cf089831304264814093570e4c1a449a18cae1ce20e5c67d1a0506f623d8ceb1dd216142a785bf1ab606f464c81cb0df104ce7338133131d0fc628483f0930b32640e586f2930313f455e430187a60f34180899492eb0e4c51642f992a207c4669899505f125461e6895107a525ce4ca8e3e92a30c344ca4949937239c24a3c78d143125161c98e00926f011c69740138486004a437c7c710dd23ee39f853d0ea9232e3a38972905b1b1c43785810b1211e441c854d0b82074c3df41b981ea06e4092441b993235fa1f3c54b019a))) (q (q (ReplayFast.packedGroup 6 0x93c113863f0d662b543128b251c3e1f2c45f88c910731dac606874719cd093e1258a2114a60e7c19b810706d6093c0fb807d15aa18945928b1d1266387c51f800f005e00ac115886b028211c441b86b30dc2111c2248499144a17340c288390de2210c48f8d5311b9210e46486810ed61d1c453483991c222ac1ab889c906f092c56747cb963a24cc1258e1f11c2301c529836b073e24943a3876b0d662b3a3e0cb3d164a32d45558a53081e013416b852e8edf014c51f8cd9145a104c6598ac28d8f07e40f3808087e3014c41b83f108262c92304c4f919d61dd463b86090bad197e3ba87790c132afc4e982d70685181e0fc84930bb5153e06b8b2713a60eac1d681eb15d1134e2ec85d70922146a267c445091617640da85ae890b1e7c6da431f8a1e2b1a0e6cba1132906f6395872d02d905a60ae834c81fb12a407e84d480eb0f6c5244015837a231c18f88b70e7630cc03a838b071205a424285490a9a14f4447838311660de41b585850ebe133c2df847d17be25bc3ec865f039a21ec07c8014839b22d439981ed0399133e0de88c7063e22dc39d8c3300ea0e2c1c48169111e0de445a838311660dac3af8733036e0732242c07507120e2c1bc8585162216f422b85b90cba2bec23980f9159225ba0b4c73b0b0a15444a78d5b162216e40b4865d08e63b9c4b7436785ea399a18fc1bd118e10541b388b90e5e22fc39d807507120e2c1bc85851866181c29c85510a7a153444784851c4e0c7c267867d0c662dca267c3891186153c41c431f8b0a01d418f84d30c52133c191860909b1153e1c188b30d660c7c32d86c10c82153c19480f910f6324406f89c30dd912162c287cb0f7e32644b78843106a1b0424284090b7e0da407c8afa8c0f0ebc58884570cfa1a2442443678e7601d41c4838b0b0a12842a4831f1d363aac639845716e1073662d83c9061216c20dec07506f222d403a836b06f20e0c3038367037a07341c486c70b0a2c143b787c108ae128425b8afd04e11dbe582876f113a152c3e0c72d120d1ea60c380290311073643f887d11121e544e241bd8f820d9c303807507120e2c1c1837906d61614266875f0e661b940de80831c4e115c24085390df216fc37d86b3036e073433787a9111a21f443b834912e60b3456747a98f521d72446c89307922d0c3958e05111a1a0444c489391263834453868119991f0603a8383116601d41bc83671bba1f02436c245001d1b1e46a88e10f2a323a22bc4570b7918763e088b28a9f08d41918c610c3906f62c281bd16e209c454b8c270d6e32645b08e150b72153c57d41bd8b0a06f457d8c7486cf161407c84d9080601d418f8329046a181c26a871918661acc30e862507120e2c4ed807910da20145ef881716e21c743a6838306f208fc10186c7037a0d9a363c6250d8e19742fc863d0c86246a303c0750b0a23e407c831f09aa136419487190c1230ca18fc721063e1352267c4cf0651134e2c2871d0c0e134a267c4cf17e5181e38b8607186523e603a83790706161476588b311f21f0643d87c1116923e659d832311f124a645c887b116e0fc445f47c1960a230a3b7c1ed16ed11e60298509028101d663185851252271c3b789ed01fe1c643a287430d660c9426982350582100c304861d08f218942dc80750f9601e41388c6b0f82201422a8425007a000c11f40758b0a271c3a2876f0e8624a407f89ed064a0b0438c84d30c1211e42dc85bf046a1acc201861d0c4a2bbc6958075198a07340eb842508aa210440f836688af023c2dc407580ea16144e3876f1c4e1c643a2874309a611e420485b9105e20c4425886908ae1bec3634e298f3e07ec1e84e278b0a359a6bdc797114a35ec0f48ac1079538861848e210f3e0f2a710c79f1af5077609281dd024d25ee3cf897a9c3f092c6c14e1b9426056c0404e1987c22502657ca6d195e1f32709c6170e1d285e3698a169c231be414a86f08af7111c2bd4e0f958629f46b945cf8f3e173a163c2c704a13816560830702a2284a618c6330cfa34024fbc79f18611b9e20285df07b620445598a630c16291c4f8841d033a0b044fb86e7023d10f632a84910879375e0008080936309244d84dbd8d1a19e46eb47bd8c6e0f6c2fb8dbd0bfe307c38e85e3003a032425b87bd0a8615544204e018aae12fa6fec643049629326fbc2c1023d378625b84bf0946129406884b31baf087c4a04dd3820e035c49f80c10101371e2ce84f709c12c965558107164936ee3188dad880a182a6d2c57d08e2174a6d0c1f30101367e2b1856f0895366e56183ca8db30b2436c4d99810637e24b3c57d12ce16726cbc22107be17ea6c8c0fd09ad361e32b850d0e7136060c78ac0938b0f2c1e689c5158135f61d189b9158207f41e94d7b958607f44524d7787960f340f48ac08af711242bd4a0985fe28226b6c2b30556025c4d44d6989ea174a6b2c2f30e21357e0f481fd010135263518de09a6f19543864d358d162cfa697cdb30af636a44b94d0d892210ea5c6c4970bb5173e24b85cf171933c624b871098df19546374ceb8b3a1de266fc05104c53376506871299b70bec3898dc5093602946e149c382b2270a66cc10f03f604fc0278ac31461321e2068cd10c82321a66bc1fd061a0f3a667c3e5198f20ac41d4c39987200fa661c59d0f163062645c40508f6) (ReplayFast.packedGroup 6 0x4c403983c5020e085c099802f001d04ce10b8073078a041c0988133045e003a099c135042a04cc129824f0262087412e8b65128e053c45d425d80e62e840a081ed036e1f2c09883c5020e085c3b08135042a04cc127841304a60cc456082670e66196421a8471093e1114223800f02c208ac12e88db0f0617042a58549113d09761cd86dd05b2284c1454217826601cc127841304a60cc45608267042a12b4098800b042e08a412e865506721f2c5d0839b1a8e0b6436e84470802127c21a433984a60cc4560826704ba19540988229044e08540998073078a041c0768625095a093c10e8ad1145a25141b5839f098223243d08dff122509760988229042e04d410a813300e60f14076825306622b041338625049e1ccc10e8659128e097438083390282030c2168ab31bfe23fa216c90f147a23d219cce67078e0b6212ec25306622b0413381310452093c09a8733172e19620a7c8b71bf629e2099c07304a60cc45608267026a1ccc098824f03f604cc114814f0cb2251c46a8e290f3e16bc2988ac3092e17720a7c073026622ec10a81fb0282030c4c483d50edd04ce098807303f6050401783c5020e003a039c25300e633ec0a740738266094c1988ac104ce085425681350e6604c4127800b044e08a412e8b65128e145431f85cf0f3e2b0c55c84cf199201ca12ec1310452094c1988ac104ce04d412787330cb2143c516836b073e0e4c38488c9170228144704257892e19620a7c00f04a604d410a824f02620874117802f045622ec45f814f114603b40858abb158222dc133865514ea230a129c131048e094c7338737048e399c0a78335114a090c7448393073e0dac12788c911661d1c59888c30f2a1ab210ac257117208544c68e6702620974017814f02162b0439b8266842b04c410a8cf7136d0cc61ce833884bb142c0074257849e04c431282570662260432a864f0826117445c850919ea097421a847117da003c09a8131043a093c1138a2d06d60e4c21684c111861a0445787a18d7620e2260c91f12362dfc46e442d967e247c4ef891a84bb33d4284864f0caa2604098825704ba18941ea8761085a0fac10b822709821e841cf8a2c8f4326041278131043a1e840fb8e6715860b6435983491326247c48788dd0e8e30ca3d0c47901be01cc57c889c8983093c0fd87a719ca130406f85dd0baa01cc3c785af15f2112456180810dba0b6222ec413006600bc45c85090f421e9c5d0843508ba127a198c13104ae097409a8733049e22dc44c8331111208bc017802b0cb2053c4a3810f121a24046fd81fb1c52050456185cf15712226098813504ae0974399824f001e089c1148a210cb224044a3890d1bf607ec714879f1586262c24b888915f10cc609a824f020e292c1988beb12020dac1c9890d11b237ec3a38e211662241a44cc50b11322284455800e91b70e7c3bc83d10b5607ea455c135049e1ccc09882290cb2251c46448a19132093c2088cf3116e22ec28588a10a0a1e9c06f88ab001d23560fd8e290f3e2e3456148ab83f604c412e81350e66093c11382290cb238a43cf8ac3092e229e58d85dc914304d46fd824e9133093c2088cf3116e04d43998131045e00bc32c89470f4e22ec6fd88c89127306c6fb8c688f4f07ec28281408a17041c06c814e878b263c5e74135918a0f1409a88b6878b04c412780531302195c39487270a26104c21c414f931e399c09b4135826a043c4c788931cce04fc27f88c4826b23143d3810b078a04cc09a8899049e2b0457185110a1603b445d8abb029d2266560879b14660cbc1e843c58e0e22640fb83c4913b2b0c1e448998262050401787a702162b040838415049e2274450800f113226da450c131028200bc3d3810b1582041c45082571b0622cc4538d6f1d12089c69c48a7826200bc3d381070e5203a2450c9b70e523a24074489d9956231244cc00f045219623d3c98f1cce224c09f88c51126142c3d38510912704c412a804d15860cc23d3c98f1cce04dc3d3879b172d1e9e5f5824f0f4e24040a7c14f12191e9e4cd824f082a3a243d3854b0186223652888ba8f4f1e9c450488980e6133e23584ce90ff230c32588be84b3014c287813e826309644528367026121de18383c88e6f0cbc1e4425984b21cdc1238e6710ee1c1c09f48778e6e091c733810b065e2d6a3e5ce671742283c09d4737970a097c383c04d078b2b0c557425984b21c1c56183c5009a09a439b88c48e0f04cc19a810b16b50966099824f04b213e43c7879f0a1e14143cb887707920dac5618393009a097c1348243065e189409b80c30f961c24744870711e6241c3e4890c8e0f255c38388a1112a2272384c913122e2dfc46d470792ae3a9a12cc73302661c243838ac1060e2e140858e0f0486096409b85151087038442147078e0e093c384873302660f24561839f009a16c4134872b0cb11c1e3998133061236dc3ca8ac3009a097c1348243065e192c3838137157200a442187308e131c241848c168e131c2443bc307078a2aba384c98100a6093c399813307760f24687825f073e189432782350b6221dc3848bbe90ef244c43b891690fb1c2448988779676243a384c5850e12230a421c0d9001d1f2e491892711fa1f2448a463f9c52143c32c424f84962c741278b9104bd093e5c8821d0496294c510836b073e)) (q (ReplayFast.packedGroup 6 0x27445c80e101b23acc46286330d0213342fb8b070bbe1acc41b40e18026047404e816d02650306009811d013a05b446488b9117e00043c3878b0f02231446188c70c66030472a867d042e133402682fd01b237442fb821d0bbe092c12f40d9809a0f541ed88b70a1e124c3a740c18026027408e816d119200043c08e94814f124c12b40a5843a224204ec0a5013a038406c800f014e042c0e380df0545029e05280010a0a0bbc53d813e814b027407080d9001e080400988bf042e0c6c01b8053009a04b445b8e5512d623242ef862b080a286c3f0858b16de182c21086c50d820f5c11e80a3900e210204ec0010a0a027402680a30102042c0f3813a8147027402380010026091c05182a30736091c11382750435028e02380530a0a07bc2b6813b0996237c1ff81851ae21114512409d8002141409e8ce30282041c0f7809d001e071c151409d800214140a081ef013a08ac151409d80021414671814103f202040f782150545004e04e80a70146085c0528047164a000400986250c9e22dc2028253117205ac25080e5031e079c09b80c310220c5406042538a0a038409e416b8146004c32788b7042e02940238b25080a189400088b9094203941e288c910220c540ce80c1018604dc0fc8abf1a7d03065e38bbb14e5004e0528047045e00242f5801304ca091c0b58b4b0102228c06088c9138222cc1ac893482d7029402380a3000201ec0f3813701c222e407281339caa2322051c0a5008e00242f588c310fe26bc051810b066102962f58133020e042c05288c310fe028a052c0a51436085c266811d02d622e41f8840f116e1f2459e4133814a286c2f58217099a04745558413026605ac3e489288267085c2668aab082617ac00088c310fe04c439781328263014c2878d0c81831d7c2f58001023a013417785051172039412e88c310fe04c412940a591920294121800f020e309472a8ec904a5029667d800f1336029c04ec72f1171000604e872f0001004e49b8013001d028e5068131126e003a000c2170002042c07680a311920bb404080c1014a092c30f840306d1030610b80a31192161406088c5000203b426a871918661db41b5831885db085c05188c90b0a22fc06088c50002042c08380ed05da13545c38719116630cc1d2831994a637ec35d8ed5116d0bb610b84cd05da014c023840f116e003c6fd8aea85db091c10b84cd13d20994133821d141a2d2c46188a305da2b3a051ce55014622fc06088c5042e000408584cd014a092c011814f1186228c3198b070d66186a052c04d117e085c04e8001020e133420980a5116e298c11a814f04ce228c1858a5a814b01342848a0b0876003c1218e1c814722fc06088c5042e0274000810b020e13344fd832f00a614243238e550146114c00782430631028e28480530146029421a83d507e62664007821d0ec90cbe10b80c1118a18943af88bf0002042c07684cd116e0cbc4618023141a298c202823518d213642c38e5501060134449825f0cba37a2197c8b7018222fc00086e514aa1964451824b1caa053e0858107009a2cd40e3800e81831ca404ec001021622e419c83b5119210b4023845d117e03041978abf1466230c1db88b70a26195c64b809d0281030622e842d008e0ce400080ed0182092c2158645192e053a060c2171172133420980c10a26195c557843b0872319222ec727067110b645c8339076a23240008107001e3954026842d0c9a269a216c001020e003c121810b067222e41da88c91caa013451988c3042e28b426688bf076e22dc28989bd0cae116c3b8841316990ce645c8001020e0474053816d0672127c197845d085a3a8224fc339023a000445c8217118a029c0b688c9117e03b40838a2d001e127c461863313e615f43be86b3160e228c59a82351a2a092a24fc33900fa047400088b9042e2314053816d119222fc08584cd0046104c31486e7116e27ac0198cfe88bb23241d48350885b0ce4026811d000222e4053816d1192042c18cc1c706320d4219cc0011172029c08583390101029e085810701da085c26683c500a6193c59289a70826003c11780a71c6a09921e2c4cd081e22dc55d8b3c876f20845ae414f8002041c516800f029e07ac557414f829e0cca19cc11d02da0cd66a388c8829f011c0a082171172000408580ed099a047411a8247049602042098335118a1454053816d117e232431485df029d0cd610b851301832aec45b4001866a0cdc1238243076e03040b28ec90546270400080090671030644782531756036c04080c1001d0ede19b8243048e085c2668073078a223c1298a671d122afc09d8137076e014c28a43c5823a059476482a313820004023825c86730cdc1218247001e0ce402380e1074e375c09b439b99f6003a19cc21711922e1c4594001823a3afc44788b313822d241d3800f010201340008b4704b90cc61a882a3137e2eaa177c04d03f204fa145c4030c1d085e45d821700e622d210bc10f13360a2c19e8ebf06a2085c74b800e851722cc087899b023a28c44e08d71066e0e9c040824b009a2ebc129825d82ca0a8c46488b902da03944d788c284a7223c744893e849f125c05440a79a62029c69d42179442091c6e9421585de3a2a0a7c9f30a5a183209ac0471a8104ce395897c8263090c0098d55141901ce38382531442) (ReplayFast.packedGroup 6 0x3a240c145238a46314a12ec25d0de5036e06d888e8a471d341b08e95111e226c4e4854f001d0dde399885f0e4a0ddc45a8a1b1192314c74a852304ee14961d583488a470ddc45a8d13000e21ec399885f0e4a286c46488b71d2a0d844478a670a9e2724744800f00920502164c2c90eed0dde655837687d3115c6d7884886ef0ddc3c488c907761ccc4bc873b0f3a230c3938d131c1622fa1bbc9a1116d0cae27b82f9865621ec399885f1a261c9c45f88211186194c184879b082a370c1e580eb111e0be466988b305ae336c693432b8e66217c6898727117e208446186530f3615241ed8e63149222ea137c74111921aec137832a83cf1e740f3432b9192169c45842dd8f1232f46a542c58bbe0f6c1f08bf6835720c45d641619c82232206cc72b058a1e541c98333046a39043c88e1f118a24646bd80d910fa232206cc393143a0ccc12382c5035625d46b98b17060e2ca41e481610be6025c427822b01b1085e30e88c6841b331c1f4408f8076108c047812881ef101470384d9094e03dc4b741d78cf21a3442540b78c6e365a05ac42b109501e61ae86370e020f6c03c80b705ba177c32683c303aa01dc1ef835f0d96085c458823b06560c9405a8c3b1d8502de38083d707b6177c31b80b70c16105c20c81d710021c242e0831d06be157c42b87b90cf22cfc10f870b052e0f0c04983770f99075e31b87010bbe02dc305841700f20f5c1ed8525041a200c403852310820c740e181d70f750c7618e85c08a47177c293420d8c6e177c38083db07ae01e405b860b082e149430683df041a1c8c291884b0a4f19e43328291167d149641f852510961cf43a1855f0b8216e40e18df31c49148e29385230b7108361068c3b0479149629485250b71047e2c08c66816f295405b84410b06070c0eb811f0b021d146fa45838e0229542c1870b0785160e31b87070882177c38c88030b06047c3b3876306f216f42df8523082e1c8c5b7820d026d160e31b85df0b060ddc2de85bf0a4a148c20b8723041a2dba38cc86917161b22383cd5d08fa0c7629085be816f295438083d706be0f6c38580b710961ee4433870910ae1b241e1855f0e0d02de38083db00f218dc1eb835f0e160f7c2ef86790d822cfc10f8297016e200442d870907860ddc3e6859506390dde0cf83770b7e105c09b47098386075c3e640b78d8220fc3d8855f1aba1c241df81c31be61eec43188030b2a02dc2dc47098b7a0f0c0cf87bf1c4902de20b813718762f5c05b842a863b11f4662809280f30d7c31b8a550bbe1c041ed83d7080a182c54b8a6305821c6433c8b3f043e0f7c38587370b0e0c7441f87b10abe12a46ae842b062601e218ec2c110021f3411e8d5d03ae157c1e18855063a1c243d94737880a381c26c84a90f62341c495832305c61f3238cc84b0f72210443388571be61b242af8c411aad1c2e14a8293167d1c26254842a80f3101430582c1026e341c40284a900f2135c0ce8e068e0f357464e47018bbe18dc75c85fa8dbb14ec25b46cb9116198639688828caf12dc25284a3128119361618e868c7f0afc11e46018d1a19e431b83db1bc1173e52286d10c861c2c560870c8b5f13b430041e383c636822bfc2e713f914b624a8ae108ce27aa28ac6bb080e20d4418851513be1bcc04884770f7e0e2c63645158cea1a1c6238c671075142e480801511a114264588015117503ee3a380fa899f11fc37d44c197362502150c57f05410d9e4118367139912ae1ca834a893f092454641a183820e2c0d0445d8aa2297a229c6e511da34da216c62d12e110ae3308c2888430dd476243ff83860ddc1e143f1894218cc4ff83e107c609c45fd837505c21bcc37d82c10b6a0c9418882a084e332a413843c5925a08ec1ba892e876f308c1dac377064d006e0eb801a834303d40cb858903410e761f2801f003204aa1cdc00718a2308c3dd87db0fca3b1c25b84b9003e02b40694339800e05b2198c7970eb90cbe1b58b5a86331bc415d880c85df18dc00a8b6b071216043b5883b05821b144188de5064a102c18887b31ab200e421042ed875e1d5434488408547200c3dd427582e205bc09242659ab2214a12ec5f7183e177c365414f8de6053c3784257940e2b92129c313184108563cf81f983f60f4a0f3c1f507a5071e3b4876b0716164204ec74706d62cc404e41858f3e0f341e581e9140d02761258647013905ae3cf8c6e829f0244406413d846a27bc125413b8bbe1aec64485f7082e1bc209bc60b0c1e0b0411e41338c8e317a098c5810e8a2f446d7845715b22bea097c4a1025b1614520410b816e03e425541078f3e357c1e840e189da138206cc757056503062cd85d8814f092c3238a53013b0e745618ac1153100a632a813080470bfc60b40138b32158c2ec4001842e000400988bf01820384011809d05de053c01482350496361c53188b6813b0384011800103f20134009809d042e22e425088bf0a22143c45b8029026e030c6704029809a01ec0e38b4b03f2041c0a7800f0496350c02f80a70151008e00080e103f2013403d80c10026047404e816d1192085c45c84a1117e133406c88c30046283424b84130152119c4f588b7080a042c0148a8b026d00a610b812f0052298c4cd800f046a33ea085c1f9009a02a40a088a70302177206cc8a3042e13340008013117e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc45f8075118a18a42ef839911660e7c458830f1372020c186836b0caa1bd4426866f10f62cfc2fb80211bf108c603c8779021e22d41cc88b3137212541868075095a1cc432487150d4234e2087c079118e01d408788b90e62001c291887a821f01e43bc8c19118e0d844478e811d2a1f5c45e89d308961bb403086a7189901e66008075118a1d343968935117218a40878231116a01e445b84350a9613fa118cc010e9a24d439688b90ef213241188075118a22dc45886290ebe1b9c17188ba84631de41cc88b3099222c418789b9061a01d4462874d126a0dac32a8a01064a087411a8cde821f01d44628c010e9a24d4314872d0e561dd436a86b30ef2223c118810f116a25240f88daa85c7104427580ed0c25043e0878079116d08c64478075118a18a42ef88b91176104c17188b5000e01e4118887b116e274c533852c85c701d446288bb082626e40f8830d1b7622dc4f58051092a119c0544231916622e4250836b000e10d443d860d0462063c1d888b1061e08ec391832707361d243a585390a8e01144b782e3114508c61dd80010765043e3bf83bb18321dd436a82310e5a22e4003887b09fa13940878e5c84631dfc381823089f7124427d44ff8efe073c1ae85c1114611c44d2407980ea231445c84350efe13fc45d850d0e5622fc03c86e88a1b01d446284351d9a1054208877f0e9a001c43d8539096e128c7658079148e143432889670b4639e444746518e421de4275836b01da043c304c32711611436372865b18321a4457f44ff91721d7c27f44358ebe001c43d86090a72158c2b78d490896330c45d8413094212dc1ea8435116e13fe3738eca886b1b3c3bf84ff092210d4388804f0db20204363850c8c131824322c72d1171182603a88c50ca21e4c39588bf0c521d7c1dd800710f6191424888b70dce22ec2ce86088c8b001c43d87930e5622fc328875f0c8a1b1c36a87930eea1ddc2cc89911a921c42328c793180216646a485ce8c8b01d44628629119217642ee859d09fe22ec37388b6872f0004458422d8c9e08b46874169872e05a2315c0f9195a225a30ec30d0e1d0c0e18186a51ada0f2a30ac007110d179644280071201164e11688a28a531c4c6e2849b1c3a01f40508513936e0942288c6850de514362d085da8a0f17946a645038c722ac227fc50f0a02182a27dc6c70bb513de45f8637116d13c61af88b487b31a6c33682cf04fe0eca1bbca511492007c069420d8a7a372c47d40898a9a2ff2043c47b109625bc417840b13e2108c0448019010e145c4da820c865720244b68bc085f313b46ec42dd9b5e115c3e6426f9616228a0f3cb93114501d639980751192286c45a87270e4a217c68988bf0e760b7443d81e7116e0ddc27d850d0e6a22ec1ec8b2b116219f434588c311460c0c6408d230d5a22ca0f3c2dd10f601d4464873310be344c50d88b505f21e7413788c319420cac45d86fd0e6601d44648a1b116a0be413788c30612079a137c73300ea232450d88b505f21e7468982dd10f61c9c45f885f0e7619f42c9888f18b622cc13786450e720cac28388ba85f301d4464873314360be445a42dd8e4e1ccc03a88c9143613dc45a407585ba21ec278872700e913c616e887b09fe144439284f089ff22dc289837689e3344c27888c3118e20846b544f780ea14a428982f9116d0b7627f82dd06ee0be427b88bb05ba0ddc27f878909e2230c2ce872911721de44dc81fd0bb611c43938dc7117e100c76f44f79a260b7427f878909ee191439c44f789ee22c416e8cb106ed13de16e837709fe1e2427888c30e660e7c393885f0e720ccc4cb88bf0cfa291c30a42dd85ba13dc45d850d116e140c45c84f111861c9c45f8b5d0a0f0f6c2508a39096e138c42980cf018e154c60a42dd8c3a22dc28384fb117618ac45882dd117118ae27f8789194d0b7627f82f705ba223a30ec2f909fd184e1b58399064e0c3c4594583880a2a0465c80f9047208ec64545178cfa2ac227fc7330b0513c63c28ca11a2613fc45b84f1116a184c256862b0c3a13fc27888b5099a145c1848d21020d18ae27f88b709e218ac45a461d89fe22dc27888b50c3a21ec315c2f90a21187627888b5073e22c41cc88b3061e0dac27f88b714ca184e19588ba89ff1e1427888b509f61d4432888bb10f6348427f8d17092a1c4c309877906d60e7c1cc893d1161184e3b983ca89ff13c418488b489e31e1427f88b709e222ec39388bf0e66009442f8d1310f612841ed85110a9212da27fc5070ea2182a278c4f109fe182e45c800710f517ce18188a28b07009445a45298a2201d2182c73b0eaa1bc43b485391b4901d645f83770e66217c6898075116a0be43ce8739060a191445f8c8d11850c1603a8cab116901d639287d7060a0ddc3998a1b119214a4689885f0e4a160c03a88ba8b071ccc50d88c906ee10542ce8dc70eea1044309873880eb01d42ab888f03de01d42ab888f0a7228e40618e431d290c161bb8733143623242948d1310be105441088c30b060c142be8c010eea18ac20885df0d6613846d688ba8b071c943eb43058e4a1ccc42f8d13143623242c184711042230c29483611d2a1194447830500c207ac4e4854f0152010400745838a9216e2294cd130e66217c29487871042230a2afc205044514a6399879b0f0a22d450d88c88a4f) (q (ReplayFast.packedGroup 6 0x144c0fd80c18a2600942b187930eba0f4c5038705018117360c487a900e1144e3958512804b1cac01241bf844236f2012c645004a004c46484ad037d144e00988c90e5a0b3e45c81bf867222d2012c0250e5a22e418487930d2a1d740fc887b037e14e439582cf111e117e06684bf117e0f6c45b42cf8f2615cc6d942c987b60f841f18bcc837f0c2463741ad8bc219e42fc4145819a0512012cbe518e2112a009c45f0f26004c167872d037e15bc395848b197606b448182c9035228542ce86b30da21b1c0408715082621ec58486250c2a144c2ef875f004a239c37388e8804b17946dd802485931b541648710835b004c3c981ac8b8722e452388b6859f1a8c0dfc013059e1e4c22585990ac606b62eb8c770cbd004e16780130b322f943c980130b861d72009c2cf0f26004c24584970b9a1de43ba86d5010206b429b844a802722d416787930026367c3ae401391ca01f43c982cf0d461a94225801303c606fa472c2cf1b3e1e4c32f85d8859f1e4c16745138a262392481c7930d4615bc3888cbb05922852480c075118923fe17a83c891f32154115816691df13c446347eb943623ba2c8c30f0b22216c3f5884b0292198c60548f588fa0bba300c6010f7907be0f7888e91e7103465f48eb81062652326c64d033e053a470c5390aa2132c06fc0df111d23766658954824f255409348db83a6332c09548d58f42223a45ec56d111d22be23a86f8915707d444748a79192232c45947518f3e357c3a843b58caa0dba0c2c79f076a061239cc5f90bee088410f8ce882bf0d241a5827702be056c040873910aa019415944519526156c2288e3a9147103c59b422d85f608b2450c1330212003a44fc73d0ce62caa150c2a1128121863a488608e971c5c3a58e190bf5227670b8364913707044b7489985ae1b1a24dc7131b8a020c24d48978bba17642cb851a81df122c07741078612192c6ba810691271e7c27685610b2e175c6af84e11123104450c43b5932a07f44a840ff81fe0ed2444c48f0af1220644580071215144e440800711e50e063d9838084cf144c13347cf81661f3a443c30f18462fc2064c4a5019212e2442c5b70df5006e00d8b9f17f632a233fc2fb07a5185630a8902858b0f8c162433f973e17fc51d85fb0cfe0cfc2f1865690ff0f8c0678a3a8c2b1854475422d845a228a181c30311450f661ec88a2826b04d445147998f32228a011c023114521f658788a2851f0a3c69c48759aca228a2a7c54f114521ce50488a290cf304c451485d961a228a180c3011145215e5af88a290ab2d2c45140e7851e039a428c9f511450b4e16988a2909b2a744514849957a228a41fc93b114520f64f288a2907329fc4514345868a228a41bc28f1b9d20d670688a2837706ec45141a3851e068a021c043114520a642888a2808b011445148139b1a228a408cdf11145201e1478a9e8fd331ec45147e19d6a228a1a8c28f06a11f6e44d88a28f972ba445147a79bb6228a3d0c9c91145009e01388a28f3b3674451479b9a0a228a3c8cb2311451e1e59a88a28f0b0a3c6924773851e21ca13ec27d11451dbe6a188a28ecb2a0c4514763851e312a3a8cc3511451d3e43a88a28e732d0445147379686228a178c2f111451cd66c988a28e4f2a8c4514725851e2a92179c2f311451c6657a88a28e0f288c451470193ae228a37ec9cb11451ba64d788a28db3260c451406180c2228a02fc05f114509e613c88a2854f0a9c451429f853e228a13fc27f11451abe14786ae8d371a6c45146998d32228a358c28f0d61019e03388a284f709ec45142fb85f6228a038c28f00e10a261478288850f0a3c14342b18562228a156c2ad11450abe15788a280db01b4451406b80d6228a032c06511451aa635488a28d571aac45142ab8556228a159c2b311451a5e34b88a28d4f1a9c45146a58d4a228a115c22b1145089e11388a285fb0bf445142ff85fe228a365c56913851ab60638a888d432ef4201822489ff145427f4691893a176a329c36b1b322652328c2d70dbd184e0668a50887f26541e441e580fe07945a2427784ee228a154c25f04c2014c32c41678552228a0a3c109081a191c0998a0b001d02be25185810e8a10fc3b486bf17722b6416e8b9b0dba33e422b85bd0f7620a43f5801f02ce02bc3d98bcb028d14b63a1883c89ff2d5c08d831d80f6284a12bc79f0afa167c12b876c816b03e427f85c1063a217442d854d0a92042c05a452389463b1c3f488408a2b04fc05d81408a1b27dc45144ff9c4616fa22fc78f08bd133e2ef86bb191224b408f84070a2a20d44188813175a1bc4379848105d506ae0d5840a899318dc1ed8de10c02307a262c6551402130e10e8cde88bf35f46bb44358b2e175a1d8c2e7099d0b3e34a86cf0cda30643bb82cf0b4202045068cf085c72b9c451423187c22adc53541ff8d42228a087c6fb05761bc203cc075118a1dd43bc8c010d661b5403c810f116e1044118887b03fe1cbc45c8007116a0e7c45882e308be22ea0ffc075118a231c45f87310bbe36ec45d84e109d6131426180ed036202041d888b506c2223c3eb81ff0752258a1d8c39f0c2622c2118cc01021e22dc20880790ef21dd435982310bd61cbc1d886e510fe21321d8c97d116908c603a88c5117e1cc42ef8dbb1bde22ea087cc010ef2043c45a82311172) (ReplayFast.packedGroup 6 0xf0c00788b70df616dc100847108ee02a414f821d0442086c32b8235048a096c2f88aed0c1d026645c800710f6299c45f80b1118e15dc73d80c31d122e6c04c866f0d4636fc46188b705ca18cc1e183ff160e1bec2db89710d66294447b82450c45025605888c71172001c43d816d119201f402e8a6718f200d41a48b27001e1e841428de3089606340618095013102ae4618e4f14aa22da04cc8b9000e05b446488bf0162231c3ae877f11861a0452a8633116e34042448b94812b025445c80b1118e001c43d8a6700ba0d2401a8b27001e0a146f1818d01862e6c63c844b0f4222fc33786a31a52230c1728a55116e00044588a7707fe10b204ac8b90162231c003887b14ce01741a4803502da2324593800f050a378c0c680c318f2112c03e807b117e16ac45d8a39131222dc1ea848908de1d5c3bc407d8102274c4a9405d806a22e400380b1118e01f402e807b02a21cac1a5816d13a6232203ec8b9000e01f4395816d1192274c034c349164e0a04007405d8162231c395805c80c702c4553405d8102026403180611172001c43d80b1118e05b445f88c900ba112c3818da30d96056445d836b01863a241a78a511472086445b806911860b943408633110a0f0a034c77f0989017645c800702da232401a808100c6100445f809b012a0264030887b14ce015c05888c70156230c02e887106920d3c458836b02aa05ec007820100d1017645c800710f60a14744805c815711243bf8d491b8101a632d88b90162231c003887b05ca13a452a863307861bcc37d88b70d6616dc2da866d00d222ec52480fd07c60fc43d883c50e1101a627e81390eae136c3ba405d889222e4003816d119222fc01a80b1118e059443d826b0cd60a1400780ab1d7605542d588bb106e1dd425085390efe12e425b82f31186007c3ee82e50d021edc10f829c806b22e4003887b0162231c06e86cb006a01a402e844b0e5605b446489d306960d240a88c04806b02c446388b9000e00d4020c1bd119100d645c800710f6037405888c701ca1b2c0058041031a1cac0f58a67117e274c1a4872505061ddc225877f1186295431988b700920fbc01a821d173e000414f88b0808302c446380e50016010443887250eb2353a020c0b1118e0394005804106921c943ac8776808322c405888c71bc614e445c800710f6037475480e50d9600440b2836b13a6010417e803507aa12fc52484b70e4212941db832701a6241408042fd9172001c43d80411162196c00580090162231c10e8761045e22fc14f83fb118622dc3bf8d49141a1bd214fc2e50d022d9c31986fb140617fc45b847107e2191c47b843681cb22e4003887b01ba019c3958ea902da23242928a671346378c34d8614816322e40038c5306c20d7c447887b0f423a2414f800f00ce039475482fd016223ec337861485fb152439e83af165622fc33987e111850a7e43d888f0a923aec2a782f3117623243ec873b15b2161416e40e59172152411888bf06c2223c003887b18a60d7c3d08e8900ce1f6c75488b70fc2310c46183c10d06140a058c361111e22e4003887b18a60d7c3d08e890a9221043ef829f05e6003c0338ea901ca0ad40588a67031903960338c511be61efc2e083c31a2211c416d88c90a4a30b2058cc5306be0d8444787a11172001c2a488410fbe0bcc007829f1096216c43d8e890e9a01dc15a837501ca0bf446180b10b710bce43d888f01563aec1bb88ba81cb299c0338ea903060204179815911123aba058c57d000e15243a6873307761b9407287ab119216543bc8a5106ee0ea405880ad0c110bf61b0888f1172001c43d8c5306be1e847448a6708e216d454a88c90a9e003c0338ea901020bf4757437591721524629835f06c2223c420829f18a2001c43d874d0b820f0c17082b711862e240008415116225f419288bf0e4224c214fc8b9000e21ec3d08e8906d60efc6d187190b8216f42258471033e01b4754878b056a0dec1ba8a670f96020446488b11346003c438846300823abc14f80348f171efc5b080831186020413b87a6855b2534156452584ee1492373c22b00691a3e13f866c8cbf1e2c464461d89de1904641840d133e15f407685bf025211c456f459d8b3a232230ac855102117960418995106a223c2a58bd8815f14ec05742578aa61a3c3aa40c18e761e7c24b81fd19ae095c1b585d90ed614e43598b110cde030210ac309042917366d1888e85630d2415882ab0132274a2e1c6350ffa17fc5cf8d588b370634447426d8cf209b22b6c4f50b2e176a08dc4951cd9013e03d8493009e10ec09f8515081a046a2b4c915002a234a2b3c4950c3914d62b4888e8a271cec61943f58ada0fd2269c567111d055e13b8d5f1079030624b830d0e21009613c866c8027144c0608d5f14321e4c01285630eba19bc009872d0e56055a0faca7d1abd055e2e188be802700942b187930922004c2cb8d688027004c710851280271cb445c8491004a1e4c2b1872d0bca21ec009888f01ce22ec45880f9024a06dc5a985d881cf033445c40138026179401287930ac6144c3968735088a07d43ae8157092217642cd8535140e17340c38189079e039c7108af682af1e4c01285630a2607d43ae85e50e5a1cd4222801300ea225c24b87050b9a0f3c29a815902a6055c56184d30772045c44884ea8bcb))) (q (q (ReplayFast.packedGroup 6 0x86430b807d1c56112a166c12f0c82186409787950d9a13ea0ddc72d025e1e5432081bb050f293427d41bb8c821e5427b8495090e112c366869500fa06ec38682cd050e17ca27bc6410f2a284427b844a89f7112c24384f78d4612ba0d9cbef0366320a097c72d025d113618484c482bb11240ac877314260d3c0f88289174e061a097c175025e004c45b87951172113439588bf146e136c3378dbe825f22e445b844d0e560254009851f0f2a1b940ae84db0cde1a741ed86430bfe307c2fb801d0e2e1c7409784b70a8e2de460a883b0f8e031c418840b1cf90576009879500ea152c46288bf06120fec300821d02ba0f4a274ccef1601136e29a875c8993056450e44c583da0f4a226cbdb089912be3218a2e889b1cac226446b87361d72226c9011172112c45b88bf1a9211343ca875d0a7211ac1cd83fb099208742f982b286df19041b744a587ae25ba251c007117221343968878891301840c4446f8afa03b44ee446580c2166a231c20f05f9118606f88bd0995111e359857d06150db627381b383660db2200c6b305e50ffe0aa88128093012406e814087e315f418143ef85060ee21ecc0510926018405443c580da0aca1dcc30b0ca20c0a1dbc15106950ed65068cc0875b1a5c43a43ab8c8618620b2c23305f903a60b280e880df059403741838306223a0c4c189111d062e0c5888e830f061c44741f383e6223a1d4c573111d0e8e2b8888e8743159444741df83be223a0f0c1e1111d0186030888e82ff05fc44741818302223a033c067111d037606e888e81c7038c44741f183e2223a0f5c1eb111d07b60f6888e81af035c447406d80da223a1cfc575111d0e6e2bb888e82b30564447417d82fa223a0a9c153111d05460a8888e82ef05dc447415582aa223a1ccc75f0b610dde3af87a486eb1d7c1dc43718ebe1e8a1b6c75f0b590d4e3af86e286a31d7c37043398efa2322185c77511910c0e3bc88c885fb1ddc46442f38ef62322174c5a111910b863c788c885bb1b5c46442b787562322158c3ad11910a7e1d188c8850b0e8446442838b462322140c5a9119109c636d88c884db0e64464425b873e2322119c6d5119108c636788c884371b44464420f875223220f1c78d1191073e3c188c883871e2446441bd95b20b720ddcd2f002506762ef89d4832f0e24432418d888e21f2083c073020d05ee2a9823082db1d24136416b8c7229a20aec7950605056e31a85168273143c27d411589461b72080c019187103f61c5819681cb0c2c1da40d3861205aa058c50f0c0d02ae32189b080bf0bfc0dd404380be010a052c71f041d026e0398d7481331924119409589ee240203ec69517b901ee117882480f30ce445c406b81361182032c1e3111d018e3598b2d119101162cc88c8808304542cf84e4806b1cb400d401f8f02232200dc0b11172001c463801b1166007c2be8035118601e40204035800e21ec00088b106da0c3c192832706a6377401a82b717f6108463e4035833a001c1cd853b0a8e16cc39583c3117e0ba43e8896f0fce3b1c430401f806a02c4463801b116622e4003887b000222c41a9836d061e0c9419388a7008a230c6ee801f05c20e6c39588bf00c60f04003887b000222c41b6830f06a60c9c170839b0a76359c5e485bf18ea1bbc45b8ef907aa12bc53b886104e222ea031c36d061e0c942ef8239078216fc3778d1b0bee275411184b5095e1ffc5fa8722808b0d4c1b686a5008a1dfc2e7853904760e6a00fc00710f60004458836d07860c3c19383531792377400f8df300c60e6a00fcddd000e21ec00088b106da0f0c035830f064a0c9c21082370df21bcc39585b700ca22fc29184b9096e007c05685ed0bea1d2c391406b83860dc41e140658ce23b2a031c5b716f21be432e86fa806b0d4400dc035111e0d7445c8035111e152c1dd80b1118e25a42be800700c605b446480791186362c45b81cf117e18cc035807b0b8211c443d801b0eb21d5c034807d06d60ea43b883c307b20b6c3778065089614dc1a3884f044e0ac2032c06508de0294159407d80f21e441a583490efa003c427827f0c0a042422588bb00ca2bcc237406980f6215404a401b8162231c45c8035111e25a42be800700c605b4464807900d601ec03481cf0ef21dd41b583a9078622c416d807d10ba213400d86ab0eb6112c29b8347109e017c47c401b917200d4447854b0162231c4b4857d000e018c0b688c900f2230c6c588b700d21dd403e8647109a21ec035807b1c9e073c49088bf0c661704238875d012a003c63f8109086e22ec30b8af10035025602f822b056501f65a786df0af61d7203cc77f00f101ae05888c71172001c031816d119201ac3bf846480d702c446388b9000e018c0b688c913a61e440348081006a223c2a581cf0b8211c44b4857d1186362c45b834906961de413f815b02ba003c225806b0d560fbc3ac846e80d322e4003806302da017629288c8806b02c4463872b006a22e4003887b02da232403e805d075601a203ec7a10a9e003a02ec8b9000e05b44648095075222c41b580b1118e21ec03e807b00ba299c63c88bf006a0264200844b01ca03f434a80ab01a503f645c800702da23243368a290d661b3c48c8b07118503961a382850a4d034e32d805d006a22e405888c70cde1a546d88669118605541728a550c66) (ReplayFast.packedGroup 6 0x412788b5117e22e4480800710f6054c00f84f90b3a0dbc18182d70d8e176c23886b30026230c31986f10cde0ac405882b703610ac600f84f90b3a0dbc18182d70d8e176c2d5856f0ac62b5c0098343093a215c034c069001d054e1278153116a22e4003824f10f622fc45d85b1116e007c18580b1003e3b2402e82b0861722fc45a88b9000e21ec45d85b1116e15f41748c7310aa100c185805d1d910c2e029850f0d8e02042498cb308ce2ae20a9c013003e0ea43ae869b0d56112c022853702b2054c1858303077209c41d9424f91de093a2e7c60b1169093e45f824f116902ae24880ab18dd138e2e788b2849f182c45c8901118e0d8427188c3049e0d542cc88b2849f0bfc0f78061009a093a271c67d06aa22cc27188b70b9f07bc27b805d10aa020403084931571171e0bd868b16d230bc42383af0eaa0f8c10f873f128117160f781a68687004c00f859d09f216ac1b783030ade0b5c1a189430d210ade2ce836f056e0c0a0d8c59d06de0c0c16b8343076606c412c41cb819a072a2dac6330cfa257461844e387b618dc61784e30aa616922d8c3db147205c452442e3875a0b8c22545ad8d4e112a158c2b1060516ae00f859d06de175c44c830283e722cc02e84f7010201840f984890b36038c2d145a98186166a2d2c3db0c6e36fc2ff85f7183e00742f187af0fee088a2d1c8d50b430554007459980ba13dc04044dd89ee017426e859a8af7328c3aa83af07c21cfc3a0889c856f0b5c158c2b10101059615b816489730e4c25c87368ae719bc06941f585c215cc12d81f4815702ac2e945779ae205340f888768aeb0b84455857384b612521e2c26d069107ae0b482fc83bf07ac0ef83c48ae3083c38c456d86d61cda2b2c1f103c20f1602e8080834f22f428280df034d00be03081f107360a34017859a854f199c538427d82b209f40c4428d8d560f120c4c159091206244ca82a7069909f60f88a1284f309b42e6418180160a3447c417f8be609f415582b304f205fc0c0817d00c2019c04083cf15b6003a2a7c3a90eb9149e39d853d0b020fa2292c39f00da166a001c003000a03520cac1dd032a0492288c73b0f7e3a8c43181c6810b0d6c04244b99ae2357a0e2c62d0d7614420a6ca1302a20202042c73b0aae033458886730d0606e440484b9176621040e287f10256053404281728a3303e419444018afa10020f3c1e703c207c41788d9a8a2f07c404041fd83fa316227dc30702d113de15883b689bb018404044af86d60bf2083c8b70026231c4808631080a31a440e8d6101f222fc1b58107116100ae15782ab005601ba24fc8b110f603e426c4461920212bc59888c3118e127c45b8631080a2bbc6b0876d0d661b0436284dd117e177c0bc89f107aa0f6c45c850508c20d8410a88b489bb192c10a88b506be20a417f81ff1ced12be4e38013154105e62c7858b16061efc344817905d9127e2668413138e00a4550449587a22b04174830287d32b641f4448f88e216d4375446984b60bf221dc1c90b7910a62ce8302876b101c40e421b8436078c17e43ab80ce03742cd42c78016325c163893686eb127c73341e5974207941a2808086a722f427688ab061b2f4c2cd4287850e231a0d3c1a708c10bce1b58379155a22c208cc36b06f222c4000824b155a0d2c3108118850f1cb403c4285889e333a0ddc29317d1069e46f859a8347178c53683268323091461f40ab815619bc5a84139815619bc29c8b110237004c46340ab8026197c08d81a3046606442988561074204e40dd865f034608cc08d81910a6204e41d08561092222d4055856d117214e445d861310f506460d186670321068e32f81a70236124432f8191050a1c4c0d1830d140e05a417482f283471a5c08d80130922197c1da82e905e60ac40d142858caa046a055cd5f050a02aa0c8c4690895046e00988c702361a4c0ff8469050e112a08dc8bf0cbe24041a9819102350d4e45b835306ea0f6c45c43758cde14e461788b886df167418543538ac20d4c3ce411b8436046a1a9c8bd00260d4c1b1891c86a722f400984690d62196c33383630cbe240433780130dca23f408d84110bbe0b3448a8a63080a36ec59f820305821b24110886910061ecc11e84a91b210b362ce80e0850f0d8c1d0425584da0c0a055c79f0b8e02ac6af41bb86c222020dac2d706a6099c0268168834f14c41854169853e0a14040412f8caa12443cf89768237190c18582fd0b8a06d466e40ab84660bca03fc7950012086c17e829f140e0a14040836f061601fc141840f075501fe3ca800904360bf414f8a07050a020403f8bdb089501fe351848f0e2101f6224807f051205a2004c12f00fa19043ca800902361d742998a1306121c341e983cb0da6069c561837480130024097879506120f4c1e581a70c8209543898429015606ea12ac6d30c2e39220ddc4950e0a26740404009825e190430c86d30012399c3ca8da6801304bc32086190da6187c3ca8309001209544ce8cfe80131cb403a8013025e19043ca872b00fa111430c81bb0dfe086428c8b3706121b4c359851f082a1b9421b8d2908ce00245d484eb0afa16940408083015206dc3b485bf1c2a1d0c5c441bb80fa1e5400984db0eba12bc29c84710376170210cc43309ba10ea0ddc1c910f501f60dd812f0f2a190416682870c82)) (q (ReplayFast.packedGroup 6 0x75e0f68359116609b447f81bf8792064e183814c82d7048c4638035024f050c6ca41239202039401a801f117e01fc56581cf0e5a22e403f88c30d020f340b0887b1162049c10f822103260f6c16582a5024605aa0c9c6810afe22dc323825d021e35fc23b86b305821ae45388de5054222ea093c6810afe33f46ef85ff0bf221fc2f181271afe0b04161892e824f29b41cf8127064e064c25a819f0b7906a603988d082e7338c5608374828b0f2c1e981f102d103961348035003e22fc480862901ca21ec463868b1a6a0d8c1ac821d043e08844598143118615fc0b28145116105961368576828b230c45f86290bbe17dc00f8733006a0eec4968c57028a05b40c781c118062b040b28037082a106432c894b16dd05b61c78bd70f99059614281290a9a04020a2c6290bbe208416b41438612059209ec54b019a032426040e5806a22fc48081cf0c52039412d84690d6604f419940e5803e240413488bf006a039443d81c9039e22c40b6866f028a22cc136834b0e5a1d740a180e70a720a6c0b94145983a19140e4854b01d60bdc066897f028a04ac1f181d7077105b645f801f006a09a448080e5116221ec0e48b3f043e088439688b901ce152c07582f701922e6c09581b90f620ee2072c6290bbe21ec0b088b101ca230c3408d1b0afe067410f872d1172291c16b40e5861205b40b280e5116505b60e7872d11720c243378cef03522da432a88b7150e0f6c08a81be81cb073c39688b9061218a40b088b10bbe2cfc2fb8a47043e08841ea83e1116e19540d48d490a3e05b417e80e502d105b62ef86b30dfe20740b68403128210dc01b86ac8353073c23584db0e1a08c4225416583c609b40b283cf060606a428b400d801a2e9a134c2c5006a007c45f890104d20a0434088b7118e0f06281835906c60b6c45981ed07810a0646181e3118e0d8c2264269920222fc3148733058a00d400f81cf07ee1b943408659116e11ec59f821d0df60b6c1308269046a01345318169050222ea1fbc0350e9a04741dd83cd042f0d5c10b43c184da0f22162c8bf003e00d41e082c505530d8c4634281918600d445f85df05fa0c0c359828100b62b0411a82a8858b00d403988bf003e108446183f711620f040e7836711660c3c32286270d02177c2a58b3f043e08846178507058a03241f08d8f12810fde01a83f71189108601a805300e60c240f1865507660f2a1e0c05300e607b41e088c3079a240421688c7084222e2216c0df08f110863408e0b167e0d6439f88b3052609b42168d8107910fde0e189bc879b07b40e783cd09f613121e0c30903c619541d983d087731f0c42d803f0b2a022c2dd43b393c2099a01ac03511690976536825c873f255465742d7925a315c12ec127195a1f0c3e6803f1805049e4e7812680870974437803e806b0b5c00f803500850dbe2a485c685d3191c62a404391de010a16bc8b500860d7c42f41df80ce08ac383404380861cb40ef427f85062772107c3db022a30bc2a385a4831718cc1ed847b022a05ac20e803b08161f544188bad021d05f6611858713e501461f08c2e8087231c45a817d000e22e445f805112020d840c588b10fae23542cc820f05ae036c2b8834b0896168c1fb80428317001c45c88c305fe0c6c1aa88b311aa166406d805d00c20ba42ef862904a21e6c3c3827f03150ba6030864310921dbc0c5c5a303160e7c269844a80a322d400f88bf02fa001c0ea86e50cfa240439983610c661eac1aa88b311aa13dc2cc805d10aa0144231857105961b7c45b82b10496191c26140518e661b9400f88bf00a2347c128821d16a90146319867d059622dc158864700a2256a165c47b18ea111c378417d82fa231a0efc901116a006c00f417d916a007c45f817d05d2077c480887b06c218a44618355059622cc1cf84d305cb212422541df85d221ec1b081df0cde230c1aa88b305960e7c26982e50895077e43d836106aa037c0ef85390597037c16588b283bf328c1ea8c530b32077c03080430b46060a174c01b12010b96118868e82fb22d400f88bf120221ec00d82e506c2037c45b835500a622cc17488d5073e134c22584c707fe204c007817d0dcd0b961b080df06aa056c45983c105c90d7615982ab00c2019c4a68e08868719f447d86331946211c1d78021199e0a1423b81d303820c6618c86fa861711ec33e88fb0c66170465183af03a6070425242e981be0b2a172ca4f0a720b2a16bc20f0b990b2e0ef84dc856f05640c540e381c6003a142c8fb0b820ebc1428ca2856323ec42385ff0bf215342f081fd998e0e720edc1590895007e00f82e103fa05a417081db05f9093e2448ba30b3507ce17081fb092907a617d817483630b840ba8ac105d206c20b1c0610912058c2cd41db879a0f2c0f482ca83630b84181417591560f3a0a9c56b197503fe170826d1079007e00f872d118e22d400f84f106c222f41aa81f28163092c30d401f916a22e4003824f10f602c400f84f90b560d741d4401f849e22fc0a980b1116a22e4003887b072e004c461863305ca1a04003887b003e1bec23880ff0a1e22ec0ba81ef075217720bac633160e1acc17284af178503fe00988c3003e22ec45b8633160e1acc17286810df6001c1ed85b108fe17dc38f82fd01fe10841b581db0785054e0ba824e816322d445c800710f6) (ReplayFast.packedGroup 6 0x22d446380c5007e013e6bd88b0807f12b400c8287116a22dc46380c500ba24043728acb117e1a04027887b01b2191c096821f044204fc45d80f90c562acc547840919961fcc01f413f80ba006448086e5159622fc34084f5081a29c40a586b318e21bc42388218825b0364480805d003222fc45b86e515961a046068cfd0bf2178c09688bb14ca146407c838910662aca096c4f513550366480805d003222fc3728acb0d021aec2ef8b3f033a24b437986f10bee087c173844f0906315c1cf884507162f5a027c31b116a1e5c45b80530a1e07ec1b3813f11660584323804f1589031645b80c5035a017400c89010dca2b2c45f8681118e22c406c8073116621ec3a38bb7176a15fc3dd8803025a087c110823d1676261c5b888bb187a0da2096c019120201743728acb117e1a0459f85f90c8e261c38e812d1175031645b8019035a0a1c06281b39af222e2062c0191202005402e86e5159622fc34080510afe22ec26780af0366087c110803110f6068420d825c806329dc27e88a1006203120d9c901117e017434086e515960064057857f00a230345cf8bb1176601dc68e41ad80320a1c45a419b97be2a520b0c019070605820c2c5f704420b9c1c841778e7623cc3b5416180ba2dfc00c414b94e20a9c62a82d506a1043e0f6842c820303340e48c4481cb232c23789e680ff1ee44a087ef029602e202ec05d00fe230c00982a880ff01741b1890100320a1c45a88c3118e01fc072864480ff22fc463805d00fe21ec11086450392152c0668e4c80ff006408e8287042e017602e807f11860d64459835f030a22d205ac8bf0c522a6c04a405d80fe13c41ac88b3118602d41c9805c816b22fc03f868b12020064080887b06b222cc588854d0a7a1cec59588b9116200540d088bb021e058405a88b70336087c1108293052e0a440bb80930bc2199436181ad0f69024e0e9803b08fa024a0d6cde501e208fc26882a282ef006445f8e8d02ee25020cdc019117e17e40d685ff0bc63a346ac817785de03c42684161917e1a2c00c8b110a9a14f41ac873b1656177c69a819d0bee087c14881110f72212c66789410fde3794078814b047613445f041118d821992087c0191162005445d88bf0c5202d404a4033917e18a404a88a102c200cc53b4101920201fc2788019117e1a2c461873b165622e406f81ed00e622c41ac8015116622ec27981cd1b6d01fe00c8287116a230c4638795089a21ec45f8901002601fc314872d11720144072821d043e088408788b7020222c445281e10221043e110821f07b6291c337867919de195a028c5470d1a0142080c0191186231c009872d1172040422087450b0214ec1f441018032231c0098015117e0a1c45a807f0e5a22e42ef810104a61ec44a0882f0d820ed2080c72d117201fc38d87430e8e250445980b90ca62c7a072c309003222fc03f862900261e5459f8b7d035a19bc34688b719de195438a870d08e21acc2dc8c47103902d620684ef03661dcc460405d9ae209a46db404394322d1201ac84b17bd007e085883a8033006400f80b5120201740218035077622fc07288c30392154452781cb0685039601a81e3003e017405a801901c70d6c459826d07e2324a05ac8bf003e00d4021801900ba040448080e50c6619f41dd80b51166038c0bb847b021e0c2a071c8d504da14e42a488b90aca26ec4ec80e282ef19f4319857b068502d645889010c6619f43a0830f183a1d540cd81770a0611ec08786f1016a13444064177920218cc33e88b1183a1d043aa819b1c1622e4044830f11f622dc0bb81c302b60c9c092812906fe007446e41c38c66177c496819d0bee053c35a8cce8337074c2db831882ef19f431988fb05620a045cf81d3021e25ba072c0e5118505160bb834c81cb078c2f9814480bb039443d8043006a01741ad801881cb010c01a801f033603940f181c310f5073e1368736838707b445c873701be10b40b485250932018457c419b895a010c01a80190e9a03940e1873082e730542fc41618c8e343a02ec8b304da1cdc02e8e668203096c39b81e103e20cd404040199af2231c0808173120222e401a8161003e152c01a88bf003221ec07381c90c2603ac21d8125117611bc45b40198a96073c2ef8629019221ec45880e70392184c09580eb170606e44bf8b9b00321c841dc816d0f620bf411c8b2e82e7010c01a81cf0cfe1d940fb816882030404463416d86d636640b4416b85f613120a0cbe308d6112a091c18b046a1632080c0350086073c072c2fb02890316029864702e60502021c0430552010c48080e5006a007c45f81cf00fe230c5658681020221ec0e489210afe0b2c45b8647024622e406280ed02b622c412d8aac818b049409480cb018a00fc39c87c30bc61ec20adc0ed01f22fbc45d41238392152c06688a9171e30bc095847111ee066a080c1cf06ce0d5c4594043803e240409188c7117e00d40b588c315961a2c1dd81d710f60d6447d857f116609b40b288b1008611ec0ad86f1021e1acc18583390a9a0a4c2be81ad113631d2021c36f0d1615fc47d8359050a0a6410f822105261bec23b804300ee0b046f28bd480871bec23b8a6d02da300c080804285330dbc345857f11f630340d682b10502022442581c1021e1f32142c68b0de20a64140c8470b6e0ac2134c1e10a2d)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c06d40eb803222cc1b988b4812f22fc31480190bbe104439d85d10b96138406a810106d60e9c1d288bb1ac21db404086c50d82020c0bc4025803202ac03a87eb01b2230c0128dfd012e228c27681530896158421a409791860364055807500321fac012824b002622d404b840f17f21b4c6b1806481670e94075409789da0094125803f0c86006443d82ff0e76004c45a80d5094601061fa8027001e044c77282f317cd009600c887b007e0bfc39d84ad0822025c01288bf0c5200642ef873b002622ec45a88b71a6610146dd86b30d82358c2288b110cde1a243888471084600ec0bc80f6804b006401f84ed02a6010427384e10afa165c3b4844b0d661a5c1d68497004a14ba04bc019117e18a420885df007e0bfc39d801301660354080836b074e0e946b0876d01021acc2be8497012e21d417181390a6e0d1c3cd410181aa22ec45f85df007e22d445b8a631b7608d43598d6300ca03ae13b82d881ab1f5c45a40b3807e0064276804109c215f42e485970ed21acc38883ad0b5902ae461821511861e7c01f82ff0032036439d80b30a0204bc4af80aa81670364461887b1c4222c400c88b701aa02cc45d80f9080a041c26c8767177902ce00c803f0b5e22cc0608995016503563cf803f05fe006432180d51176103c5b6822511660dac3a88157142d0356321803f003213b42d780d51166224c17240d98236230a06ac79f0ad6122c62440b3868a1d42019c8b90047230c01f814b0be600242a4890100321cec45f873300f2008c019841507b60fec28e8b2b043a19bc33b868905660aac56c8a35096e0454524826b01660074176884b0fe21ffc40f887b1176088c0de80eb040215f40a4836500ce1394608800f022622c2019c01900f22404004814b0046230c01988b7007e17cc32a887b01aa2a6c45840d58a92006439d88bf165619bc33b868907d2311c40e86b30d8a1c3c5b5847113a100ce45b8549003222fc43d8b110202068433b8b69006622fc2a48019162219dc0bd80150e7600fc45d852701ca03541764033917e152400c817b0e7600fc2ef86290a4e0fa41768c470fe2202c40f881d0c1e05241b286c5047209cc6084023829600242a4890100321cec46188bf007e04740398023116e18dc1ed83fb165617bc33b868911622b645248a35096e0454129801d0e42148c176884b0ffa1f1c41781bd040639f41968b130815008e039803f0be6006445f865500a62d9401188b1026a26dc11a8015001e22ec08484fd0066177c145843881ab207c1b24009801222e205bcacd06da1382015c5f300550026480801900f2230c01f88ed001202dc45a88c7117e0f6c31b803f0d4a1cd43ca84e90a72087425f887b019a14d40bf8140816f00fc05b4009807e23b446180b7116a231c00c803f117e1a9439a8795001214e42ef862910f622dc22988730d6611c440e860d18ba170420381b703a6070441888a50f7608ec45840b7916a231c015c6a5005502b66c28e0e80bb35c44d98737034a145a028c2450df900ae39a8795160a06340b587650cfe07dc4d4802a809334f4484403f8092105409d83bb003200fc39d805d12021b9456588bf0d0202b42568359162203641b188b300a2387c458813f10f6058445580b7117613b41a980c3032a03b4272857d0b3e0cbc54a40b78032017445f86810dca2404565803f00922c440b080510e760d8c09d83bb01f206540c281910e3a12a405b85f901aa087c3d641918032240445f805d0dca2b2c34084d709aa1d9c37986f1082e06ea0c2c019007e1cec02e88bf0a5a1db453285210e3e0c44189826482c314f42a6857f08f60684718413f8092105409d803f0e9a00644808733117e017434086e503da069c1cc850305b6208a056c0490276006401f873b00ba24043728acb117e1a041ac8b1101b222e44598a431b7e2ffc02883db0a82387c10f82210526214c60f88b112821bec38f884b015a11fc4008bdf047e0cb2096c30705ea0532062c36b07920b6c0e24049809204ec09684ad116e04fc06283bb003200fc39d805d12021b9456588bf0a020d8c1ac887b115622f44598e1f1162056c02881950186132c0c383d507d60fcc0ac81551ba2112c007821d032104fe01f805d003224043728acb117e1a041ac887b11662c4414c82850a7a0a4c35f86bb16e6387c0d088b0825b22fc02e890100321b94565803f0e7601240b0813b07761a041b1835910f622e44598b110a82154c2da83e3096a04fc0288e1f116204b40ca821f052603d45cc807e82c31a040b04049827622dc024803f06c6043a024c8b9027622fc02e8681003200fc39d816103f62c442ab88b7027e143c02982590092191c01880ed08b62ad445d4161965622e20a5c2cf003104fe00c803f120222fc02e870b038904ee278803e80a3017400c89010dca2b2c02888be81b3017400c89010dca2b2c45f86810275014635f8d7e807f0064143803f116a231c02886450f2e105402e801912021b9456588bf0d020f6c61785391a021ef42fb80c311561c5c2cd818700d617642be81af0eda2b0457240518c8a017400c86e512022b2c23d88bf0d021bc435b857f1bda02bc02883db1b7e087c110883b128210943e280c7007900fe01f81b2818b006448088bf00ba1b9456586810d76177c59f86f3030a1bc201fc019050e) (ReplayFast.packedGroup 6 0x1b445f803b0cfa18cc00c8b110aa6150439d804f1156009403c803f10f622c402885a506ca22dc5b1825880db22fc01d867d00322c442a98541117e19f431980190e76013c0128079007e22c4028806d06c900ee06c803b1af6231a01dc03f007621ec051803f009e231c1d488ab118e0cc40c48be28147006445f8633009e00fc4598747176a231c3cb854f03d219bc1b58b310a5a1db40558c2f07c20f8c45887471b9a2f1410580a28157013c45f803f0a4215741f08aa91a0217dc0678ef28147232c036852b182101b65b68c1d13ce232c2d380f10b21014645f803f0032206440d87f90f7217845cf8c1f0d6e1994010855e809f013c01288b8809f01ac051804f00da230c2ab801900a215cc58840518aae03da027c0d9117e013c051887b019a006453780ab14a222ec27a8dd91355013e06c80ab014621ec463806b009e22fc31980cd003201ac29c83310cde34041f18797082a009403c803f03720144082883d06d6040432386a0820b06dc6af812b056a2372080c0cd003215542a1806b06d614b4425885b1782232c76c88eb116502ae05580a301ef117c43d40ab8a72028c43d80cd00d622fc45b8dbf0cde0cc446340a380d6028c05580b101ab085446140b18032346445f40ab80d600fc01d40a380d600fc2ab803b83f600ec463406d803222b445f406b803200941674051807e006445f85df0d7624b40a74041870a1b146b04027814622d2012c025004e01ac028806d008222fc33e80190e7600fc45a839716220d84777853901be07bc42680b280db006407b805183f60c7c029803f003222fc42180510dfa08d459d406b803201ac03680a1943622d2036c06b004e0094036873300321b943a68371117e19f43198501060a1acc35d8647016222d445880a306f205da036c01901ee01ae48083bb004a35e4050806d1af2009c0128019077621ec45988b113ce01ac0ad406d807e12e401288bf1af219f400c83bb004e2c4429c887b116201ac0ad884d04ea0352013c0270156040403688b48203006407bc2871c7902ae01385050b8a07ec01286e50e5235e405580f386b622ca055c03f05f61cdc4ca804d1742210c4268659136d00ee3cb867e804f0094256803f003222fc01d828710f619f4588836106aa14e44598027116e213406d80ab116202cc380806481d7019c00740ab917e0064143867d143618cc1b08b110e760de461b80591ac214b429086bf0ab611d41eb819910a61c7c0d1403b9af200ec48040a1917e006433e873b007e22d425c8b11116614e41ad88ab0e6e0dac5618b3100c2058c12580ab0b3613b406d85d501421bf2035c8bf003218cc33e873b007e177c35d8d2d0c9a2e9201dc025117e006433e8b110a7200fc43d88b5116e009c03584ed015622cc25c884d116200ec06ac8ab01b602ce2cd818700ce1682055c8bb10f600fc00c835b16da22ac458873714c22b0c06d846480d7009401388b7116a22fc33e8019162214e401f806b116612e442688b1007622ac06d830c807722fc33e863300322c4439d803f02de05c42ac8545024a04ac0dc80f1007600e42e1817319322ecc60a82050cc901ae45b88b5117e006433e8b110a7200fc1ad88ab00d617542be856d152901ae00c88bf06b62ed433e8633162214e4372803f08e201ac37d859b01860e1c406803b1811009e45b88bf00321cec52e82f91175009601280b311861414029843d07e600fc17f8655117e036403a801901561fac014840307aa009c45a80d505a6003c1f5835511662124082844b109e28646f3834a81ab177c3148999043a28ac13140b3804a036403680b2811f0e5c45d837908c101b61b085c4804f009418d80ab072e22d2012c0d9003201d405587eb007e230c17f8025082a124432a8027011e22d403680a390f622ec45883790d4101b6256806c811f19542488415007e0bfc2568c87116a01b600c88bf0c52177c39d88b1186e0de46b086b30d821c3c33787550bee06742908455199d009e46180250caa14042488019015601d43f5803f05fe0364009831b00da02cc45d80a304960d5445983f5109a009c0078d63011e05544d640b3815622d2051c0190e7622fc2ef8629082610cc1ea89990bee19bc33b86890e1e1acc6b0860d0ed2080c2c580a30c7d01b645f8c870c52177c32a8501092200fc17f8013116a0fd406a8d63011e0dac38c806d0806183c11a833b004e044c04bc8d5001d023e00c873b007e35843b686b30afa17540328247016501b62808cd10866165c3764025803202ac06c80750fd6230c0098025012e01b443d84ad011d025e04b864309da006439d88b5116230dc1bc857d1ac2139435980ed194a186a04bc019082213b439d88b511622c6461b406d8c86103c00c887b117622d445883790449010660788b2804b006405580750fd6036401f88c305fe004c012806d114600fc32182ff09da092c00c873b007e22d41aa88b3109a0102036c87b095a01b4047c8bb117e18a400c85df0e7622d445b8d33080a36ec3608d6308a22c4434480970ece162c0bc87b903a227e404789f10fba04ac07980031ab1025e00c88bf0bbe36ec36084050e7618a46998a951c0e03dc1df84a9094e00ec4f887b902560f7c701406d812e006420884ed09c215f42cb8a9501d60dac01f88b51ac61c64225806d0a4a)) (q (ReplayFast.packedGroup 6 0x6dc39b402b8032009405a803f004222cc0118041176e14f42a68002804722fc2ef80190e7619dc360811106823582001c8bf0bbe00640158025063600fc004896f0f72110c04181d30fba2014561873703c234fc076812509a2276c0018c47026d00861c9805c803f00fc0f382fb0032092c5298643049a351456183c701b6003c0308183017e0cda00ec9010086231c4588019004a22fc01583bb001200842ef801d002e2c4401186890706279c26f8b59003d007645f86290bbe006439d803f0cee1b040888b3f033a18342d3820b04460d943fd881a802f00942a6853d117e177c00c80150e7600243dc883b109620ac418805100921c8c18883130f66005c1ef8039003a266200bc8bf0c52006401280150012101c1ce83211332005c0944021877600ac0188019004a22fc39d803f007a14e429e854d0066008431b80050cde19dc74685b3005e030c092815b116d00be45988c3109200bc29281db030d012608587cf0249001645f80210c6e00c4012803d0a7a00cc2a68019002a1cec004803f06ca206440d8817103e20ac3fc87b90bc20014028839d009217f2028c0250032074c2d9819a800b22fc004803f07ca17f41118005040e1f4c39140218062009401e853d006615343a980208093005c00ec01d0255008600c80250342005401f83651032206c40b802110621ee42058a810fa22f7c3618d608067006401281a10e76002418785a713ce00cc331842b01e2304408587ec8043002445f8819103620ac3dc85e1183e17e401083e4807b22fc1d780230067006401285a71b9a232c160882c8063006401288bf0342005439d8009007e18cc33e80b1041a0224028836507062ed44658d2d0a5a3be42d9808703f900be0f081f105e226540408277028a0aba015c87b00e600240178661006222fc017803d0c52009400c8733007e0eec00481ed0e5a234400a8033167600ac39b8b7b099e08d446c8415132a19640308e1d15f100be43d8031005e006401289011162005406f81ed004a006445d810f09e6104405b830c805f002444189010e6600ba018c03100e621ea018c0310e5a010e00488b8807b1cb43a68009009100c643d890111621ccc0128019002a00bc06f81ed004a00fc00c88bb02d613cc0218398805f009401f8019006605ac37283988047006439d8025007e22fc58883af06ca1a2440d881700da1ee2004c025095a008c0048019095a01e445a803d063600c400c80a3117e009431984ad00f202bc017854b039203345c1897f17b229bc490872107c62b640558c990ed60e3415f82b9057a2e64379813d0bea084a017c019014622fc0128633007e00f4033802f176e1d1c057831b0062025c22c80a9015612040e988db0b7e04945d685ef0b0a1f9404e40ab8032028c45f80250c662edc5da80af095a01e401f880d173225ba054c8bf0032028c012863308b22edc5da8747015e00f418d8031173e2ec451d896f16c21f8c0e988db0b7e04942f68585013b0c5c08140978032028c45f8025007e00f4033802f176e1d1c01880cf018e025c3fe820310b22cec250818b1176261c45b40978062031c06780190e8e009405188bf0c6602bc05c4067807e00f437280a30e66009400c839903cd00f600c84ad00f222d40188019004a00f42a581c9019a2f64537892115b222c40128019014622fc31980af19321dac2568079007e2ecc1c4880d173100f601e8019014622fc0128bb7006222c400a85a71b9a22ec35986bb024500f601f80a90062006405188bf004a18cc2568079116222cc00a81a11176235401e80c308b2019c10e822b147a003c26788b7017a02ec4ec8a1313ba0dac041857d1db1019e45f801901460094319803f007a030c22c82fb006202bc14687e900b6112c337853502b214dc46d857d130900f617d803d00ce08ac0ef828d089614d415b403d91aa00f4007405b85660184035402f91660e4c380871906960edc3c884c9029a0554178800f005e112a01ec1551426018404e403190f600642568079116a01cc43d8019095a01e445a8019014600944588015006200940518019117e00f42a580af019200fc23d8a37012e0fec06885df0d7612f402d40a98046231a01ec019095a01e445a887b00e600642568079116a006401288b1007a1d1c5da8bb70b4e232c1c18b310d6e160443d80190146009400a803116c2025e05188bf004a18cc01f83db041e06ac20e403d90f600fc17d81ed11661cdc4ca804d00c202a42388019014622fc012863306d614b42f288b1012e11645cd884b0f8600c41ed84251476005c01e40318032028c0128015117e18cc2568079099e22ec01888b6812f07b400c80a3004a22c400a803f01561b94061809701b2061c1cd853508960ffc45940d982aa22ca04bc1ed007e009445988bb05f61cdc04b8395132a019c115886b026a2d141468431093102e65cf84b305920cfa055c6e501461ccc0118019095a01e4012803f11e20e640b5888a8147008c42f409d83e2060a036c5810379008e00c873b095a009445f8e0b004501ae1a2814c809f250403f80fd017100960128900807703044ca4025804a22e4035806d00763884461403b80da006401d88bf0cfa2c442a08553117e00ec33e8019009e22ac01f8737097222cc04e85a5116d01b602788ab007e01b428688c280db) (ReplayFast.packedGroup 6 0x22e42a4825716562b6414a867b0d0a0a6c43d88b11186190c04488b70126123418480bb80fe160405d8bd080ff212c4b7807f17be0c4411b83248113190c20682e914b2112c00e848719aa0262040c509005a02ac0408066810f22c445980870b02232a040c02d0c8e29c405982fb015e0aac00e866b0895019e00480b305f602f4057402d80121114224802d010219bc04486af018e147c04387730612019a044c0810cde00b4004802707320224063c50b166615a2044c51f0602021a040c02d0112142428f8087089202040634067812a02844368066818f112422280091172231c1b185491622056434288c30c860d2c3c2834f072a00ac73a8288811300b422280b10012025417d8088810313f43238a71081a0ba44cf82d5021a0d447278ed10101021e04388b2811302bc05083fc810f231c39d80091172152445884cd1b9a032407d80e5110e169c3128643116e0b0432e88c30112021a016c009019600b405f802d0a12031c29985310ee60344004851d09ca0c7408b40d180da04cc007405b81660bec02d40c78012031c065c66f019322e459988c6818f00b405f8009118e0d8c0ae8159095502fe6ca88c6805b00b4284405980b202f648882b2805b1124004809501660bec05782b3055624440168a7105d204cc1688a27001e02cc6c28e1a811f09240474025804a230a05dc48f0b710006163800081732c5400040998132000205bc7c1000102d607780008167164c00040b1845a0002057c851000102ae3cc800081532c9400040a390ce0002050c9370001027665b8000812f2b4c00040958c7a0002047c9650001022e59e800080f72a14000400380060f9a03cc839000101b603d800080bf017c000406990520002033ca1f00010176684800080b309bc00040518dd20002024c6d90001010e349800080831a64000403f8452000201ec22f000100e6324800080671a7c00040318d520002017c3f9000100ae3018000804f07fc00040258c960002011c72b000100761f680008033193c00040179166005613681b080131cbc00040038bd600064808003003200041b082868007010c45a800900e6000a004c8b50032009445880151af2000c45d8001004a154400c84f3007e0bec588866f06b622cc002884303c9001613d82270555000e00488b9116a1cb443d80030032009400081c9007e231c2a8835b162225844598d830cde22ec1c982431c1e2ca40344003801222e439688c7001222e400080250aa2006445f8003162219dc34488b110f622fc3148019004a00042a880b10e7607242e0894f0a7e23d417687ff107620ac0128001039222fc2ef8009007e00646238b89073a183c04585fb040604ac065822280070004012855100321cec45f887b0392000c2e08b1108e619dc64988f51161000e00080250aa200640e48c9312c20072000c0190006028400488b90e5a00140138001005e000c0158019004e21ec01281d500462c4429e854d117e18a40ce85df0bee00c420a8411192a1cec699801700661da42df86c108fa3272019c415082222fc00c80250afa16143b388bb103a13ac20c8e2e802f006443d802b0e76009401f89c71baa2a5445d857d0b1213ac00b8938806322fc00c80250012333c1ce86c1104e20742898815080d00be00280270002008c45f8003005600640128005004e21ec0ea8b110a9a14f429c8355001222e401f824b116600bc42680db016600c4019837d06f60bcc1de80ed034a2ac4268812910aa230c4b780370c86178459082628067009400c887b00562c442a6853d1baa2a546b082bb0b121acc01988c313fe3b6a019c025007e1b945fc893908062a02018c01910f622fc01281d5001200fc15888b7043a191c01882f301da06940948855193500c600c873b004a271c00e8a94805f2b2c00c802710f600940ea800300561cec00488b9012a187445d8513138e1acc08c4023804e001418d8397000600ac45f867d1186008c01386770cde006439d8733004a0ddc01f887b03aa34cc3a985bd0b8211c45ba8873116d008e013800506360e5c0128027003221ec45f8003005619f446186890cee19bc3998377007e20fc01186b31ac2047c64e82f3002f03b42684005801222e4396802f117e001431485df0032000c015873b004a002445c8027002e21ec04784f3162232144704017800a00bc01380030056006458888b106f2005c3608d60805f0064001802b117e1a2433b80050e76009401388b106f22a546998b6b0ea63142013c00311690016017800510f60064001802b0e76009445f8009117222d44588379002a22ec2798147012a2c4429e854d11c230dc1ea85b31ac23be415d83c2800b00bc001802b0e6600640128377023a2c4429e854d000a07544588379034237546b081970d66009c02c8eda804f047400488b9004a00fc00c88c305fe190c013861d093624e2002c003000a2332017c003005622fc337867d1186000c0158733003200941bb803f107e1acc45a88b106f23582015c019050e23c2011c019001222e4012803f107e1acc2898d51003b15f400e4003801222e439680031201007e5ce89b28007231c00480031171007645d8c83116d000e00e803f00321cec01288bf0e66079c1cc80b5003e00844598bb70082008c0158b110d12000c012803f003216045ac85bd06d6))) (q (q (ReplayFast.packedGroup 6 0x231c0048003000a22e4007887a802b006405980ac801f0724066835b003e22ca001c005099a002443d88b9000622c2002c0750009002e29c824e800b2404463800700160eec00280091172003c18d85750e7638844618685038a2e945988b1105ce0b7c0cf838d0a82154c283896e801f001c00580091172001420a88b1001e230c31686851b2a005439d8d2d0d7607145ff86f107120e2c1738a56801f034c02180330896012c05f4005800e006445583bb0052008402d82fb0166230c4588d2d0d7618b41b5838907060e2c459814f0cde01b4002815f001d002e480800b00e6001c005802b007200740f6801900a60a3c47180570326099a00ec0730a92007446186851622075a01cc0b1001500ae46380b100560c6c00481a8805707b400e88c31b2a001c31686850032014c02b826705b62b040c7806a803b07b4003803900a636dc18483b28017007400580be803b0074010c01905f602cc1308d85048e2b0c1348736803b002c05f800b010e231c17d80070a9202cc00c88b110f622cc1878b690e822cac33782ab005625341ea8049149236e421784271176033c27384e101da15f4194832708ae08e41c0400b9202002c006c39302ca35c413488a51b6e0e62005c021010e002c463803d007e006400781550f0a001c6d48db1029a0d3c1a5872506d609b42b3873b1541002e0258019095a018c4638019095a152400e800b04820034134859b00ce3614038401d800e15240258019116221ec02e801d0132019c01588c3036e09a4337862d0afe227c2e085bd056a2cac47d8d0316c21c6c067819f1bf10176096805c80cf0074015866f08da16a4681405d800e00642258da904a2337c0a6404b8ee6017400381590ee6112400c806700fa003c560804b04c609443b18dc880cf05642248019048205341838cdf0ec60d3a010c02100cd01ae4f1800680cf001c00c82fb01660d1403588d504a2337a003c075000e019c05b80530151019e00485cf000e019c12580950116026c2078d73013a017404f4067814e001a032c29f05c22b040fc40079202008c00340598a2a03a2016c02700b1001e03288c7000e00b41b088b4805b00b40478d5f06c603fc0794065800e231c1b1809500120d8445a88b90aae00b40278b110cde019a027c8b1016200a443d80851185011646a89bb0756035c007403187420e8c22540298f3e12442f980270e29001e0168029000e22d447788c701660d5445984f70b32215403082b3015601141d081590a6d001e016802905c2001c027816a800f00b401480070062013e4638359002d00c6016801505c2023c0328009107a019c14f816900620104030818108960e841274029800e00a44778009117201e431d88b4805300a404a88b101f622ca014c02d000e00a40274057872a23fa014c215118600a44558009117222c446388b70d0a18e458885390a82154c1d88057081e01dc06b80dd001e091403d4077830e05445ab8ac112b210fa02bc00911721cec04a84cd09f201fc0c7838b15821db46b080a10afa1acc56b8b4d001d013e016800700520cf44558095001222e445888c7116e21ec04188c30c721a145888539009e133459c86a10a3615f43b385d508e23842027c6390d0a0ec458885410e76095c45583bb009e015c03f807701ea065203fcc990a220e246b040578a72030c06784b50962025c2cd8723042217a405280570412212c07a8121053a20bc03f8091083d013e3908311012e12ec1ee804f1876022204bc0cf195a013c044c85b0d6e071a041c095090a0dac4ca86a1018222ea014c08300cd001e01680290112002445c88b511de231c003887b06aa138a044c02d0052023c03288c7002a365402dc2e105f607a41ec8168805300b402d80091172025445a88ef000e21ec31d80b3004e014c248802905fe384c131405b805a016c04488b080b7016c45840899166231c1dd8095011202fc05840898e76002445c841510f6022407288ba8113128407c8b390d422acc2c783890812077441780cf189e18aa02dc02d00b6021c463802d115602242878053017213fc12c40898e76025443d8089117603e43508ab306d6100c1a48619100e01ea044c4f51521016e02d808381560e8413e4063812e15e2016c9010106008c016404785ee000a016c8b1005a021c0448047011e0eec4638063117615241ac84151b2a0d8c528817d04da050c461868516561c6c057887b03da06fa057cc2b14ca03e4315838f046e0ca2047c271011d011e46388bb0a92292452883d5018602bc33780ab16561d04459826d109a09e41a583490dee213c3a7804710f5022604480bd00c7231c45b854906b222cc136821b11861a1431c847b0de2018c2dc40bd812a04cc5388725118e0f146ca4089918e152404488b700ce01e433780ab11862cac681847b0e8233b413c88b28113133404a80b114e20ba443d82dd046a000c044866f01562cac13f871b15b9022605982fb0556016c5134087801222e2016c023005a020e004801b116900b6284802d0cde002406440818a921cec08e83bb165604c43428d0b0106230a016c087005a0204463873b023a0eec00488b90a922cac1b18685118604c43218d0b01071fd439d8ad903da04741dd8db706120dac4ca8d6101061acc0ec8ec0805b021c040802d118e0cf4004873b06c6) (ReplayFast.packedGroup 5 0x1cec0e28b31174a2c4416f82e7033e14843df8dea8027008c463873b1156001c007c56d166100364618013118e00341b183090026231c3cf8359116600ec0ba400d800e230c009802500021044013806912f60f543598003001a01cc0048020801b231c39d887b0ed215f407088b901ce3802001c79f00be125c012816b03d22b0c00140059202008c0028001002a01cc007825b118e22dc43d847b08ba0034459835905f60f240db89b5010d00560118005001e231c00a8001116e11ec00c86850781006600c855106b6170445981b7039d006600382fb016607b439b8169009a018412f894d02cd00560038005000222dc23d88b10c5a003c43d845d0b0622ec00c8007001e001437280b305f6005401480ab00820fba014c00705660aac030860503d50066003887b000222dc23d862d0d0a1af46ca86f10afe23ec13686b30d6a0ce42be8c750b7207042a6896e802b001c0078005000222dc23d862d0822005433780ab0de20a0c359833909c213ac1e381690a3a258c2698488802b001c17d80b300020d72002c023000a01cc002800f1186001c0f18001004a0c2400a85290466399a00ac00703c60004012830907a214a411881b4800b003c0028029001e231c09388c2800b231c461887b03c6038a001c0030009003e0118901000e021c000800f003218b4015802d11fa01cc00a88d2805b1cec3428b2a8057006404380070d76047c31680010776231c45b873b17fe358444f847b10961be44da880f057202341754019801e00640434021800e00044618025061202cc034802704c224441564019918e1524588866f00420d641b188b3004a0202007c00f00561b941cc80188057003c463802906c60d6400688b280530084043400f810e003c00386bb023e231c458887b0e762ffc615889f03422eca010c4ad000b000446183090009003e04384ad0002231c46188b1116e21ec064873b0a92003c0d0848d0cde0094184800504ae0a3c14a867b0536024c05d4019800e000446388b710f611ec64a845d0d0a079a00ac0070d76047c23d8c950df21af4343867505ce00d463640058166230c012802c8007001c1848001004e01a405982b3005e0aac030894d00aa098a000c023118e00540048073000e000c0fd850f000a0064029831f0002016200fc0070aae1cec5988ba51622067c3398683019a1bdc195401580060054004800511720076170835b10f622cc37b826d085222ea00ac009000a00740048003000a00641b188b9002a013a00ec87b11761bdc45c4003918e000c00283630161000e46380050006002445c887b0aa2039c446400f917221ec02388b08007)) (q (ReplayFast.packedGroup 4 0x24040028003000201940f940018026001400181f5000e0034000800500060b8420888b710f622c4005801d11720b3445d840501f22ef424f80151b11002e00388b110f6000445b800500060b84455801706b20c3c0f4800902d205b445c80610022002c246400d800e230c002800305c2000445b887b0c6207d4458800d001e22ec20280f9177a127c634801586d61002007c2e10b3a09546ca400d800a003a001c005001a005400180d5000e01cc31686bb03f6000400c879706ce007c2028c9f1b1218bc44a83150c22179c1b583230c7e0f4440082db115e212a00fc007119e2dec46b4019800e1aec47e88d3080a362444a83230c21004e01188c680070014006801501aa000c0fd80070e760314230400383f6008c00180070026231a001c8c3000e17cc013879f004a017c0018073016604d405a849704c201bc1564015803200540064019801a230c0028e21000e000445b887b116210145de849f0ece041a00ac0070d76000445b887b1b1203e43e488b080271cdc1b58d2c801f1e7c034805f07aa11c4212803700a1003600288bb001a003c0028023002a231a007c007000a004c45d800d0046231c39d801903f6003a00cc007000a008c463873b0002104443d8ba5003e15f407088b8802722ec0068023118e004c00ac0070d0a) (ReplayFast.packedGroup 1 0x24040118009000200144638003003623bc6b180b3181e07bc459804511aa00c405183ff01d5001600180090c15000e45a800180ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h90 h92 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,(R Z1763 u97 97),Z2579⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3948,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1060,Z2031,Z2766⟩,⟨⟨(R Z515 u3 3),Z4132,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1222,Z2260,Z2890⟩,⟨Z696,Z1565,Z2385,Z3293⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R (R Z1842 u44 44) u164 164),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z367 71),Z3979,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,(R u57 Z2067 57),Z2792⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,Z1355,(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨(R Z728 u143 143),Z1588,Z2418,Z3311⟩⟩,⟨⟨⟨Z178,Z3670,Z178,Z178⟩,(R u84 Z944 84),(R u37 Z1885 37),Z2679⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4029 u26 26) u90 90),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1148 7),Z2154,Z2817⟩,⟨(R Z598 u92 92),(R u30 Z1449 30),Z2335,(R u57 Z3112 57)⟩,⟨Z765,(R u30 Z1620 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3351⟩⟩,⟨⟨⟨Z287,Z3756,Z287,Z287⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1935 101),(R u37 Z2714 37)⟩,⟨⟨Z481,Z4061,Z481,Z481⟩,Z1191,(R (R Z2217 u105 105) u123 123),(R Z2856 u103 103)⟩,⟨(R Z647 u69 69),(R u30 Z1516 30),Z2356,Z3225⟩,⟨Z787,Z1729,(R u57 Z2493 57),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2613⟩,⟨⟨(R u7 Z340 7),Z3956,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1072 u69 69),Z2050,Z2770⟩,⟨⟨Z523,Z4137,Z523,Z523⟩,(R u84 Z1226 84),Z2264,Z2905⟩,⟨(R Z702 u94 94),Z1571,Z2392,Z3297⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z894 84),Z1851,Z2649⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,(R Z1123 u94 94),(R u57 Z2080 57),Z2798⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u71 Z740 71),Z1592,Z2427,Z3315⟩⟩,⟨⟨⟨Z182,Z3696,Z182,Z182⟩,(R u84 Z950 84),(R u101 Z1901 101),Z2685⟩,⟨⟨Z447,(R (R Z4033 u26 26) u90 90),Z447,Z447⟩,(R u71 Z1163 71),Z2161,(R Z2830 u39 39)⟩,⟨(R Z621 u5 5),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2341,(R u57 Z3123 57)⟩,⟨Z771,(R (R Z1653 u92 92) u94 94),Z2470,Z3372⟩⟩,⟨⟨⟨Z291,Z3821,Z291,Z291⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨(R Z491 u90 90),Z4071,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1202,(R Z2221 u123 123),Z2863⟩,⟨(R u30 Z655 30),(R u30 (R Z1525 u26 26) 30),Z2365,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z794,(R Z1737 u33 33),(R u57 Z2506 57),Z3430⟩⟩⟩,⟨⟨⟨⟨Z35,Z3550,Z35,Z35⟩,(R u1 Z830 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z344 7),Z3963,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1081 30),Z2054,Z2777⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,(R u57 Z1250 57),Z2268,Z2909⟩,⟨(R u7 Z710 7),Z1579,(R Z2404 u39 39),Z3303⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,Z1861,Z2655⟩,⟨⟨(R u1 Z395 1),(R (R Z4017 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1127 u94 94),Z2124,Z2804⟩,⟨Z577,(R (R Z1388 u89 89) u92 92),(R u101 Z2304 101),(R u122 (R Z2998 u90 90) 122)⟩,⟨(R u71 Z748 71),Z1598,Z2435,Z3319⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3742,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z969 u67 67),(R u37 Z1907 37),Z2690⟩,⟨⟨Z458,Z4041,Z458,Z458⟩,(R u71 Z1171 71),Z2188,Z2837⟩,⟨Z628,(R u30 Z1502 30),Z2345,(R u30 Z3168 30)⟩,⟨Z775,(R Z1657 u92 92),Z2480,Z3386⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1044 u5 5),Z2011,Z2754⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,Z1210,Z2252,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u30 Z671 30),Z1556,Z2370,Z3246⟩,⟨Z798,Z1752,Z2551,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3601,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),Z1822,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z363 71),Z3974,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 Z1094 30),(R Z2058 u103 103),Z2786⟩,⟨⟨(R Z541 u67 67),Z4153,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1256 u26 26),Z2272,(R u57 Z2924 57)⟩,⟨(R u7 Z720 7),Z1583,Z2411,Z3307⟩⟩,⟨⟨⟨Z156,Z3663,Z156,Z156⟩,Z932,Z1868,Z2664⟩,⟨⟨(R Z410 u137 137),(R (R Z4025 u26 26) u90 90),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1137 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2810⟩,⟨Z594,(R (R Z1392 u92 92) u123 123),Z2329,(R (R Z3103 u92 92) u123 123)⟩,⟨Z759,Z1605,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3324⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3750,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1002 84),(R u37 Z1915 37),Z2694⟩,⟨⟨Z470,Z4056,Z470,Z470⟩,Z1177,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2847⟩,⟨Z635,(R u30 Z1509 30),Z2349,(R u122 Z3196 122)⟩,⟨Z779,Z1725,Z2485,Z3413⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3941,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1053,Z2026,Z2760⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1217,Z2256,(R (R Z2884 u64 64) u184 184)⟩,⟨Z682,Z1560,Z2376,(R (R Z3260 u123 123) u125 125)⟩,⟨Z802,Z1758,(R (R Z2563 u58 58) u178 178),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),Z1765,(R Z2590 u113 113)⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,Z1064,(R Z2033 u39 39),Z2767⟩,⟨⟨(R Z519 u3 3),Z4134,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1223,Z2261,Z2894⟩,⟨(R Z699 u94 94),Z1566,Z2386,Z3294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3612,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z885 u20 20) u26 26),(R (R Z1843 u44 44) u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z368 71),(R (R Z3999 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1108,(R u57 Z2070 57),Z2793⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,Z1358,(R u37 Z2281 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z733 71),Z1589,Z2420,Z3312⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3689,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u84 Z2680 84)⟩,⟨⟨Z440,(R (R Z4030 u26 26) u90 90),Z440,Z440⟩,(R u7 Z1149 7),(R u122 Z2155 122),Z2821⟩,⟨Z599,(R u30 Z1451 30),Z2336,(R u57 Z3116 57)⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2462,Z3352⟩⟩,⟨⟨⟨Z288,Z3757,Z288,Z288⟩,(R u84 Z1019 84),(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,Z1196,(R Z2218 u105 105),(R Z2858 u103 103)⟩,⟨(R Z651 u69 69),(R u30 Z1520 30),Z2358,Z3226⟩,⟨Z788,Z1732,(R u57 Z2497 57),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z341 7),Z3958,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1074 u69 69),Z2051,Z2771⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,(R u84 Z1227 84),Z2265,Z2906⟩,⟨(R Z703 u94 94),Z1572,Z2394,Z3298⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z902 84),Z1853,Z2650⟩,⟨⟨Z387,Z4013,Z387,Z387⟩,(R Z1124 u94 94),(R Z2086 u33 33),Z2799⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u71 Z742 71),Z1594,(R Z2430 u103 103),Z3316⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3701,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z952 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u84 Z2686 84)⟩,⟨⟨Z451,Z4034,Z451,Z451⟩,(R u71 Z1165 71),(R Z2165 u105 105),(R Z2832 u39 39)⟩,⟨(R Z623 u5 5),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2342,(R u57 Z3124 57)⟩,⟨Z772,(R (R Z1654 u92 92) u94 94),Z2471,Z3382⟩⟩,⟨⟨⟨Z292,Z3823,Z292,Z292⟩,Z1023,(R u101 Z1940 101),(R u101 Z2742 101)⟩,⟨⟨(R Z492 u90 90),Z4073,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1203 u20 20),(R (R Z2222 u105 105) u123 123),Z2866⟩,⟨(R u30 Z662 30),Z1553,Z2366,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z795,Z1749,Z2541,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z833 u145 145),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2626⟩,⟨⟨(R Z360 u136 136),Z3964,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u30 Z1087 30),Z2055,Z2780⟩,⟨⟨Z535,Z4143,Z535,Z535⟩,(R u57 Z1251 57),Z2269,Z2910⟩,⟨(R u7 Z713 7),Z1580,(R Z2406 u39 39),Z3304⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z915 u90 90),Z1865,Z2658⟩,⟨⟨(R u1 Z396 1),(R (R Z4018 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1128 u94 94),Z2126,Z2806⟩,⟨Z579,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2311 101),Z3052⟩,⟨(R u71 Z749 71),Z1600,Z2439,Z3321⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3743,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z997 84),(R u37 Z1908 37),(R u84 Z2691 84)⟩,⟨⟨(R Z461 u26 26),Z4048,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1172 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2839⟩,⟨Z629,(R u30 Z1503 30),Z2346,(R u30 Z3178 30)⟩,⟨Z776,(R (R Z1658 u92 92) u94 94),Z2482,Z3388⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1046 u5 5),Z2022,Z2755⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,Z1212,Z2253,(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z674 u142 142),Z1557,Z2371,Z3257⟩,⟨Z799,Z1753,Z2557,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z859 u89 89) u113 113),Z1831,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z364 71),Z3975,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 Z1096 30),(R Z2059 u103 103),Z2788⟩,⟨⟨(R Z545 u67 67),Z4154,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1341,Z2273,(R u57 Z2925 57)⟩,⟨(R u7 Z722 7),Z1584,Z2412,Z3308⟩⟩,⟨⟨⟨Z159,Z3665,Z159,Z159⟩,Z935,Z1869,Z2676⟩,⟨⟨(R u65 Z415 65),(R (R Z4026 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2811⟩,⟨(R Z595 u92 92),(R (R Z1393 u89 89) u123 123),Z2330,(R u57 Z3106 57)⟩,⟨Z761,Z1606,(R (R Z2457 u44 44) u176 176),Z3325⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3752,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1003 84),(R u101 Z1932 101),Z2700⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,Z1182,Z2203,Z2850⟩,⟨Z637,(R u30 Z1510 30),Z2351,(R u122 Z3201 122)⟩,⟨Z780,Z1726,Z2486,Z3415⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z3942 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,Z2028,Z2762⟩,⟨⟨Z505,Z4110,Z505,Z505⟩,(R u84 Z1219 84),Z2257,(R (R Z2885 u64 64) u184 184)⟩,⟨Z683,Z1562,Z2377,(R Z3262 u123 123)⟩,⟨Z803,(R Z1759 u97 97),(R (R Z2565 u58 58) u178 178),Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z817 1),Z1773,Z2594⟩,⟨⟨(R u7 Z335 7),Z3952,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1067,(R Z2034 u39 39),Z2768⟩,⟨⟨Z520,Z4135,Z520,Z520⟩,Z1224,Z2262,Z2901⟩,⟨Z700,Z1568,Z2388,Z3295⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z887 u20 20),(R (R Z1844 u44 44) u164 164),Z2647⟩,⟨⟨(R u71 Z369 71),Z4000,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u57 Z2074 57),Z2794⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4164,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u71 Z736 71),Z1590,Z2421,Z3313⟩⟩,⟨⟨⟨Z180,Z3690,Z180,Z180⟩,(R u84 Z947 84),(R u101 Z1891 101),(R u84 Z2682 84)⟩,⟨⟨Z441,(R (R Z4031 u26 26) u90 90),Z441,Z441⟩,(R u71 Z1158 71),(R u122 Z2159 122),Z2824⟩,⟨Z609,(R Z1473 u157 157),Z2339,(R u57 Z3117 57)⟩,⟨Z769,Z1641,Z2463,Z3353⟩⟩,⟨⟨⟨Z289,Z3816,Z289,Z289⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1937 101),(R Z2722 u181 181)⟩,⟨⟨(R Z489 u90 90),Z4067,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1197,(R (R Z2219 u105 105) u123 123),Z2859⟩,⟨Z652,(R u30 (R Z1521 u26 26) 30),Z2359,Z3227⟩,⟨Z790,(R Z1734 u33 33),(R u57 Z2499 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z825 1),Z1799,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),Z3961,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1075 u69 69),Z2052,Z2772⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,Z1228,Z2266,Z2907⟩,⟨(R Z704 u94 94),Z1574,Z2398,Z3299⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z903 84),Z1856,Z2652⟩,⟨⟨(R u1 Z389 1),Z4015,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,Z2117,Z2800⟩,⟨Z574,(R (R Z1367 u59 59) u155 155),(R u37 Z2294 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z745 71),Z1595,(R Z2432 u103 103),Z3317⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3703,(R u84 Z184 84),(R u84 Z184 84)⟩,Z958,Z1905,(R u84 Z2688 84)⟩,⟨⟨Z453,Z4035,Z453,Z453⟩,(R u71 Z1167 71),Z2170,Z2833⟩,⟨(R Z625 u5 5),(R (R Z1497 u94 94) u125 125),Z2343,Z3158⟩,⟨Z773,(R (R Z1655 u92 92) u94 94),Z2472,Z3384⟩⟩,⟨⟨⟨Z293,Z3824,Z293,Z293⟩,Z1032,(R u101 Z1941 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R Z1205 u20 20),Z2250,Z2869⟩,⟨(R u30 Z664 30),Z1554,Z2368,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z796,Z1750,Z2547,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),Z1818,Z2627⟩,⟨⟨(R u71 Z361 71),Z3968,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1091 30),Z2056,Z2781⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,(R u57 Z1253 57),Z2270,Z2911⟩,⟨(R u7 Z714 7),Z1581,(R Z2408 u39 39),Z3305⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,Z917,Z1866,Z2659⟩,⟨⟨(R u1 Z401 1),(R (R Z4019 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1129,Z2135,Z2807⟩,⟨Z581,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2317 101),(R u122 Z3090 122)⟩,⟨(R u71 Z751 71),Z1603,Z2444,Z3322⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3745,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z999 84),(R u37 Z1910 37),(R u84 Z2692 84)⟩,⟨⟨(R Z465 u26 26),Z4050,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u71 Z1174 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2841⟩,⟨Z631,(R u30 Z1504 30),Z2347,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1712,Z2483,Z3390⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,Z2023,Z2757⟩,⟨⟨Z499,Z4106,Z499,Z499⟩,(R u84 Z1213 84),Z2254,(R Z2882 u184 184)⟩,⟨Z679,Z1558,Z2373,(R (R Z3258 u123 123) u125 125)⟩,⟨Z800,Z1754,Z2560,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3603,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R (R Z1839 u44 44) u164 164),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z365 71),Z3976,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1099 u150 150),(R Z2060 u103 103),Z2790⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1352,Z2275,(R u57 Z2926 57)⟩,⟨(R u7 Z723 7),Z1585,Z2414,Z3309⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3666,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R Z938 u3 3) u20 20),Z1870,(R u84 Z2677 84)⟩,⟨⟨(R u65 Z418 65),(R (R Z4027 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1143 7),(R (R Z2142 u58 58) u170 170),Z2813⟩,⟨(R Z596 u92 92),Z1447,Z2332,(R u57 Z3110 57)⟩,⟨Z762,(R u30 Z1608 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3327⟩⟩,⟨⟨⟨Z284,Z3753,Z284,Z284⟩,(R u84 Z1009 84),(R u101 Z1933 101),(R u37 Z2703 37)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,Z1184,Z2205,(R Z2853 u103 103)⟩,⟨Z641,(R u30 Z1514 30),Z2353,(R (R Z3208 u94 94) u125 125)⟩,⟨Z782,Z1727,Z2487,Z3417⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3944,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,Z2029,Z2764⟩,⟨⟨Z509,Z4112,Z509,Z509⟩,(R u84 Z1220 84),Z2258,Z2887⟩,⟨Z687,Z1563,Z2382,(R (R Z3263 u123 123) u125 125)⟩,⟨Z804,(R Z1760 u97 97),(R (R Z2566 u58 58) u178 178),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3506,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z819 1),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2606⟩,⟨⟨(R u7 Z339 7),Z3954,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1070 u69 69),Z2049,Z2769⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,(R u84 Z1225 84),Z2263,Z2902⟩,⟨(R Z701 u94 94),Z1569,Z2389,Z3296⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z891 84),Z1848,Z2648⟩,⟨⟨(R u71 Z370 71),Z4001,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1112,(R u57 Z2076 57),Z2795⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4167,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u71 Z739 71),Z1591,Z2424,Z3314⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3691,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z948 84),(R u101 Z1892 101),(R u84 Z2683 84)⟩,⟨⟨Z444,(R (R Z4032 u26 26) u90 90),Z444,Z444⟩,(R u71 Z1161 71),(R u122 Z2160 122),(R Z2829 u39 39)⟩,⟨(R Z620 u5 5),Z1487,Z2340,(R u57 Z3118 57)⟩,⟨Z770,Z1642,Z2465,Z3359⟩⟩,⟨⟨⟨Z290,Z3820,Z290,Z290⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1938 101),(R u101 Z2729 101)⟩,⟨⟨(R Z490 u90 90),Z4070,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1198,(R (R Z2220 u105 105) u123 123),Z2862⟩,⟨Z653,(R u30 (R Z1523 u26 26) 30),Z2362,Z3231⟩,⟨Z791,(R Z1735 u33 33),(R u57 Z2503 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3546,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z827 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z343 7),(R (R Z3962 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1076,Z2053,Z2773⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,(R u57 Z1248 57),Z2267,Z2908⟩,⟨Z705,Z1577,Z2401,Z3300⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),Z1859,Z2653⟩,⟨⟨(R u1 Z392 1),Z4016,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1126 u94 94),Z2122,Z2803⟩,⟨Z576,Z1384,(R Z2299 u173 173),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u71 Z746 71),Z1597,(R Z2434 u103 103),Z3318⟩⟩,⟨⟨⟨Z185,Z3706,Z185,Z185⟩,Z961,(R u37 Z1906 37),(R u84 Z2689 84)⟩,⟨⟨Z455,Z4038,Z455,Z455⟩,(R u71 Z1169 71),Z2185,Z2834⟩,⟨Z626,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2344,(R u30 Z3167 30)⟩,⟨Z774,(R Z1656 u94 94),Z2479,Z3385⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3825,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1041,Z1957,Z2753⟩,⟨⟨Z494,Z4076,Z494,Z494⟩,(R u84 Z1209 84),Z2251,Z2875⟩,⟨(R u30 Z668 30),Z1555,Z2369,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1751,Z2548,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3599,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),Z1819,Z2639⟩,⟨⟨(R u71 Z362 71),Z3972,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1093 30),Z2057,Z2783⟩,⟨⟨(R Z540 u67 67),Z4146,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1254 57),Z2271,(R u57 Z2923 57)⟩,⟨(R u7 Z716 7),Z1582,Z2409,Z3306⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z928,Z1867,Z2661⟩,⟨⟨(R u1 Z402 1),(R (R Z4022 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1135 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2808⟩,⟨(R Z593 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2325 u105 105) u125 125),Z3095⟩,⟨Z758,Z1604,Z2450,Z3323⟩⟩,⟨⟨⟨Z247,Z3746,Z247,Z247⟩,(R u84 Z1000 84),(R u37 Z1913 37),(R u84 Z2693 84)⟩,⟨⟨Z467,Z4053,Z467,Z467⟩,(R u71 Z1175 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2843⟩,⟨Z632,(R u30 Z1508 30),Z2348,(R u122 Z3195 122)⟩,⟨Z778,Z1724,Z2484,Z3412⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3939,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1051,Z2025,Z2758⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,(R u84 Z1215 84),Z2255,(R (R Z2883 u64 64) u184 184)⟩,⟨Z680,Z1559,Z2375,(R (R Z3259 u123 123) u125 125)⟩,⟨Z801,Z1756,(R (R Z2562 u58 58) u178 178),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,Z871,(R (R Z1840 u44 44) u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z366 71),Z3978,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1103,(R Z2061 u103 103),Z2791⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,Z1353,Z2276,(R u57 Z2927 57)⟩,⟨(R u7 Z725 7),Z1586,Z2415,Z3310⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3668,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1875 37),Z2678⟩,⟨⟨(R u65 Z424 65),(R (R Z4028 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2815⟩,⟨(R Z597 u92 92),(R u30 Z1448 30),Z2333,(R u57 Z3111 57)⟩,⟨Z764,(R u30 Z1609 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3328⟩⟩,⟨⟨⟨Z285,Z3754,Z285,Z285⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1934 101),(R u37 Z2712 37)⟩,⟨⟨Z479,Z4060,Z479,Z479⟩,Z1186,Z2214,(R Z2855 u103 103)⟩,⟨Z644,(R u30 Z1515 30),Z2354,Z3211⟩,⟨Z785,Z1728,(R u57 Z2490 57),Z3420⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,Z2030,Z2765⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,(R u84 Z1221 84),Z2259,Z2888⟩,⟨Z693,Z1564,Z2383,Z3292⟩,⟨Z809,(R Z1761 u97 97),(R (R Z2567 u58 58) u178 178),Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
