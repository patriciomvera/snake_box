import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92369177608216) (lf 155653) (lf 155653)) (lf 1368103) (lf 8412670172896167502018) (lf 4353927054535982596134)) (node (node (lf 647185) (lf 13087703092) (lf 647185) (lf 647185)) (lf 59927477755949) (lf 15906611405) (lf 17114718439)) (node (node (lf 47832446984211) (lf 15302516836) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 53332287348821) (lf 141304358985967)) (node (lf 10625756950164884619280) (lf 4362592311) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 1122437) (lf 11275567144) (lf 1122437) (lf 1122437)) (lf 6715398561535624495238) (lf 3837319124235667931144) (lf 7047258185)) (node (node (lf 2214731785) (lf 116560447045686) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 12396576851988690042896) (lf 17248886961)) (node (node (lf 18143619768329) (lf 17047486560) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 53332287234073) (lf 17248821441)) (node (lf 123708011454609) (lf 1144019320927797406) (lf 436900847076180048) (lf 3244383))) (node (node (node (lf 1630343) (lf 94569274638376) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 647245) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 17047224384) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 5839151123) (lf 2023651)) (node (lf 120407194837147) (lf 9076653868811560468630) (lf 1794139) (lf 3260687)) (node (lf 55528088969251) (lf 1153027620231119024) (lf 1859683) (lf 1277959))) (node (node (node (lf 110512261177481) (lf 100067101294636) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 1053962173398220994) (lf 7315693613)) (node (node (lf 12147990681) (lf 2080963) (lf 12147990681) (lf 12147990681)) (lf 11879686289) (lf 14295916741) (lf 7986667575)) (node (lf 14966595743) (lf 34088887402538) (lf 6241820749) (lf 3309861)) (node (lf 125905424130211) (lf 55530505183301) (lf 59930162520133) (lf 1695751)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 56630687899719) (lf 9076870068535266394278)) (node (node (lf 9961593105864873607174) (lf 116560312827956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792728653582860428) (lf 1695823) (lf 140203773485231)) (node (node (lf 100615582834835) (lf 2080975) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 53332287348809) (lf 140204578693311)) (node (lf 106113677910169) (lf 35738356211743) (lf 123710025162911) (lf 3244363))) (node (node (node (lf 13221601413) (lf 12886179904) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 119311039013063) (lf 15638257893)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 15101206733) (lf 1071986469257216176)) (node (lf 48380659310600) (lf 531458844581576726) (lf 119311441764553) (lf 3219847)) (node (lf 2617548835) (lf 35738289143856) (lf 436899747296051232) (lf 3342691))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160359) (lf 876611) (lf 7449960491)) (node (node (lf 5570224147) (lf 1695939) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 14698586323) (lf 2056403)) (node (lf 14832345229) (lf 106115288719529) (lf 6107586587) (lf 3227927)) (node (lf 24741763391493) (lf 1153027619828400288) (lf 7181492323) (lf 11543085063))) (node (node (node (lf 1207006482650996740) (lf 109962706092076) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7181000739) (lf 7315529805) (lf 15906726061)) (node (node (lf 14295670937) (lf 117661166649416) (lf 14295670937) (lf 14295670937)) (lf 12953460881) (lf 52232641470535) (lf 16577781975)) (node (lf 14966579351) (lf 34088216248346) (lf 121510733455517) (lf 3260715)) (node (lf 99517413531813) (lf 55531042086981) (lf 486445941139456068) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 10201194520) (lf 1335431) (lf 1335431)) (lf 100616656707747) (lf 127008023060679) (lf 9076870067985174806694)) (node (node (lf 1695889) (lf 126455917625396) (lf 1695889) (lf 1695889)) (lf 1062946280693858444) (lf 909391) (lf 16040960177)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 4026966066) (lf 5973401625) (lf 9445881521099734106302)) (node (lf 106113677893785) (lf 106115691372719) (lf 140202699579551) (lf 3178833))) (node (node (node (lf 1105927) (lf 1278031) (lf 1105927) (lf 1105927)) (lf 57727112241161) (lf 128107668906181) (lf 15638257833)) (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 14027399313) (lf 974947)) (node (lf 88520954929289) (lf 105015642841239) (lf 123709622493385) (lf 3293443)) (node (lf 11476967587) (lf 106115691389105) (lf 123710025113761) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 13892911144) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160357) (lf 1679555) (lf 15906726115)) (node (node (lf 1728659) (lf 14362894422) (lf 1728659) (lf 1728659)) (lf 106114751783081) (lf 14698569875) (lf 1728691)) (node (lf 4228128799) (lf 106115288703129) (lf 14967070875) (lf 3195163)) (node (lf 55528088969221) (lf 680003) (lf 15504023779) (lf 12214255623))) (node (node (node (lf 112710479126669) (lf 117659287601196) (lf 112710479126669) (lf 112710479126669)) (lf 129204361715875) (lf 7315496973) (lf 15906480301)) (node (node (lf 14295670917) (lf 17047289928) (lf 14295670917) (lf 14295670917)) (lf 434227) (lf 4353854988144777674774) (lf 17114816731)) (node (lf 35736342749209) (lf 4094074925) (lf 1008927827197329612) (lf 3309873)) (node (lf 125906229469349) (lf 117111747322053) (lf 1062977070778040516) (lf 15033491552)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1646665) (lf 57731273498665)) (node (node (lf 1695903) (lf 13087719478) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 1958095) (lf 17248919785)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622757) (lf 5973385289) (lf 9408965512754617893054)) (node (lf 123708011454621) (lf 140200686117023) (lf 1843297) (lf 3178845))) (node (node (node (lf 581639) (lf 15033663584) (lf 581639) (lf 581639)) (lf 468396903785332744) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 14026940553) (lf 117660629778496) (lf 14026940553) (lf 14026940553)) (lf 26941189365801) (lf 5839167571) (lf 811059)) (node (lf 7969822190145161576584) (lf 9076653869361651925158) (lf 1008925627905638600) (lf 3178765)) (node (lf 15235113123) (lf 106115288670369) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 1925327) (lf 1941613)) (node (node (lf 12147990675) (lf 15302418532) (lf 12147990675) (lf 12147990675)) (lf 97318390276241) (lf 414379549934633028) (lf 974935)) (node (lf 6375596055) (lf 833265998702641304) (lf 6510321755) (lf 3211553)) (node (lf 88253503491431971867082756) (lf 1728707) (lf 15504007331) (lf 1597447))) (node (node (node (lf 918828891648401540) (lf 17047060524) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926672416811) (lf 14027432077) (lf 1648378493627121710)) (node (node (lf 30238247673875) (lf 14362992726) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 9076770979996205891734) (lf 884796)) (node (lf 53328528744465) (lf 4362575925) (lf 53332690034719) (lf 3178821)) (node (lf 125905692565637) (lf 117111478853765) (lf 1062977070777794724) (lf 15436144742))))) (node (node (node (node (node (lf 286739) (lf 94568200896536) (lf 286739) (lf 286739)) (lf 25841275035683) (lf 7822338331541218279556) (lf 4353900032388126785574)) (node (node (lf 385055) (lf 109963242962996) (lf 385055) (lf 385055)) (lf 59927477723173) (lf 14832738445) (lf 16040911023)) (node (node (lf 47832447049751) (lf 15435874383) (lf 47832447049751) (lf 47832447049751)) (lf 12148170915) (lf 48934106603593) (lf 141304358756543)) (node (lf 10625756967207516225552) (lf 4362592303) (lf 140202833862875) (lf 3342663))) (node (node (node (lf 11074084997) (lf 11544002604) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 3837319128084159971336) (lf 7047258153)) (node (node (lf 3288473609) (lf 117659958689846) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 12396644407632502292496) (lf 15638077617)) (node (node (lf 48380659310614) (lf 126459138850916) (lf 48380659310614) (lf 48380659310614)) (lf 34638307581975) (lf 6510288921) (lf 3162371)) (node (lf 7084274890716363292816) (lf 1581121) (lf 436900847076180000) (lf 3277151))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 876621) (lf 7315742819)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 6107586579) (lf 2023635)) (node (lf 119857371898002) (lf 106115288719541) (lf 6376104027) (lf 3293455)) (node (lf 29140078338083) (lf 1153027620231119008) (lf 6913040483) (lf 1278087))) (node (node (node (lf 110512261243017) (lf 105564659515436) (lf 110512261243017) (lf 110512261243017)) (lf 3154485291) (lf 1679437) (lf 7315497005)) (node (node (lf 14295474329) (lf 13422420040) (lf 14295474329) (lf 14295474329)) (lf 106114751733905) (lf 14832804037) (lf 17114783975)) (node (lf 12819095707) (lf 34088887402522) (lf 12839366271999406669900) (lf 3326245)) (node (lf 99517413499043) (lf 55531042054213) (lf 55531981545509) (lf 1105999)))) (node (node (node (node (lf 1335429) (lf 10201096216) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 8781695141208057757862)) (node (node (lf 1187975) (lf 117659824472116) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 663631) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 819754100241744018) (lf 6510288983) (lf 140204310257855)) (node (lf 123705863954585) (lf 4228309039) (lf 140202833862815) (lf 3260747))) (node (node (node (lf 1351813) (lf 1278019) (lf 1351813) (lf 1351813)) (lf 57727112241189) (lf 114912455614601) (lf 128108608659657)) (node (node (lf 5436219409) (lf 17047142454) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 14027432081) (lf 1153052362329948336)) (node (lf 10805780631) (lf 531454995955236886) (lf 123709622509769) (lf 3227907)) (node (lf 2886000675) (lf 35738289143840) (lf 123710025212113) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 876635) (lf 7181459499)) (node (node (lf 369322658980085779) (lf 14227767363) (lf 369322658980085779) (lf 369322658980085779)) (lf 97318524526761) (lf 14295916691) (lf 2056371)) (node (lf 990879889489084556) (lf 106115288719513) (lf 14967087323) (lf 3277079)) (node (lf 55528357437477) (lf 1597507) (lf 6913024035) (lf 11543830572))) (node (node (node (lf 95117487743109) (lf 11543371820) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 6241755205) (lf 130307900350637)) (node (node (lf 12147990661) (lf 123158724870216) (lf 12147990661) (lf 12147990661)) (lf 7084346957107568115856) (lf 4353854988144777773126) (lf 16577781943)) (node (lf 14966841503) (lf 4362575925) (lf 123709890928845) (lf 3309867)) (node (lf 95119098552453) (lf 55531042021381) (lf 486445941139456036) (lf 14362001415)))) (node (node (node (node (lf 1335443) (lf 13892780056) (lf 1335443) (lf 1335443)) (lf 127004935774371) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 1302663) (lf 17047126068) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 1712335) (lf 16040927441)) (node (node (lf 118208171532435) (lf 17047388244) (lf 118208171532435) (lf 118208171532435)) (lf 3557179428) (lf 53332287332425) (lf 9445881521099733975230)) (node (lf 123705863938201) (lf 106115691372703) (lf 8265145767599913156766) (lf 3211601))) (node (node (node (lf 73735) (lf 1695900) (lf 73735) (lf 73735)) (lf 26940786647049) (lf 128107668971721) (lf 128108608430249)) (node (node (lf 14026940557) (lf 12885549120) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 15101206673) (lf 974931)) (node (lf 119307817394327) (lf 105015642742935) (lf 123709622493337) (lf 3326211)) (node (lf 11476983971) (lf 106115691389089) (lf 141302345474257) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 1794253) (lf 15906726059)) (node (node (lf 10537345171) (lf 15033172035) (lf 10537345171) (lf 10537345171)) (lf 11879702697) (lf 8043744303020015894674) (lf 1126035161941164210)) (node (lf 6375612447) (lf 101716973658265) (lf 9224371956933029675162) (lf 3277083)) (node (lf 29140078338053) (lf 811075) (lf 15772459235) (lf 12214919222))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (lf 128654538801323) (lf 14027432133) (lf 130307497500845)) (node (node (lf 954848893111255172) (lf 14227767375) (lf 954848893111255172) (lf 954848893111255172)) (lf 3557187619) (lf 9076798002144061571270) (lf 139654822969562)) (node (lf 53328528793625) (lf 499765) (lf 995415378645057692) (lf 3162431)) (node (lf 125905424130181) (lf 125907840344261) (lf 1062977070778040484) (lf 15301640199)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 100617059360931) (lf 44535120453701) (lf 7047274569)) (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 1712209) (lf 15906709681)) (node (node (lf 7895918115861830975622) (lf 17047404630) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167217918116) (lf 48933972287513) (lf 17249067233)) (node (lf 106113677861009) (lf 140200551833775) (lf 53332690051153) (lf 3244381))) (node (node (node (lf 1122439) (lf 15302099044) (lf 1122439) (lf 1122439)) (lf 468400752277372936) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 6107603027) (lf 679987)) (node (lf 1269787) (lf 9076653869361651925142) (lf 1008925627905638552) (lf 3162383)) (node (lf 8338730055520019054755) (lf 141300197695649) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 1794243) (lf 7315742821)) (node (node (lf 14295474323) (lf 15435874371) (lf 14295474323) (lf 14295474323)) (lf 11879686313) (lf 50583441154130) (lf 974903)) (node (lf 6375858207) (lf 864792845495894168) (lf 6241869909) (lf 3326241)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 15772442787) (lf 1105987))) (node (node (node (lf 918828892453707908) (lf 100067638165556) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926403964965) (lf 14832738501) (lf 1648378493358686254)) (node (node (lf 47830433718291) (lf 15033172047) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 9076798002144061472918) (lf 753724)) (node (lf 53330676293657) (lf 4362575917) (lf 53332690001951) (lf 3260741)) (node (lf 125906229436549) (lf 125907571875973) (lf 1892455) (lf 2080775))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546787) (lf 8412670172895966150788) (lf 4353927054535982366758)) (node (node (lf 647199) (lf 12080242740) (lf 647199) (lf 647199)) (lf 2213825486369090469900) (lf 15906480269) (lf 17114718383)) (node (node (lf 84023517438318590189256710) (lf 15436734566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170899) (lf 5973401685) (lf 140204578824415)) (node (lf 106113677910173) (lf 4362592287) (lf 123710025195679) (lf 3162443))) (node (node (node (lf 13221568645) (lf 12080873524) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 3837319128084159954952) (lf 57731139051561)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 123709085556937) (lf 1153052362330144976)) (node (node (lf 48380189523976) (lf 17047519332) (lf 48380189523976) (lf 48380189523976)) (lf 279253416822489110) (lf 5973286937) (lf 3187075)) (node (lf 8264866511433774596240) (lf 35738356260913) (lf 436900847076114464) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 745551) (lf 7315742763)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 2023603)) (node (lf 10537361549) (lf 101717107974313) (lf 6241869907) (lf 3326223)) (node (lf 55528894275619) (lf 1153027620231053472) (lf 7181475939) (lf 11274616839))) (node (node (node (lf 6198790635083801870468) (lf 11543273516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3020251171) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 12147957893) (lf 13893173320) (lf 12147957893) (lf 12147957893)) (lf 12953460905) (lf 990910679573217476) (lf 17114783959)) (node (lf 14966579355) (lf 34088887336986) (lf 123709890978005) (lf 3162411)) (node (lf 125905692565667) (lf 46734143692805) (lf 59930430971973) (lf 1695879)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 98531217785703672605851654) (lf 9076843046387410583718)) (node (node (lf 1302673) (lf 123157382692916) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 647239) (lf 9372022478413690945710)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 5973401673) (lf 140203773386943)) (node (lf 123708011454623) (lf 4228309023) (lf 140202699612375) (lf 3293515))) (node (node (node (lf 1613957) (lf 1597596) (lf 1613957) (lf 1613957)) (lf 26940786663433) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 9731940489) (lf 12885450816) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 15101206729) (lf 1153052362061512880)) (node (lf 12416393367) (lf 531458844581478422) (lf 123709622509721) (lf 3252619)) (node (lf 3615787041520735256611) (lf 35738289045536) (lf 123710025212065) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 12175328519692063703106) (lf 495455339820105770)) (node (node (lf 1237139) (lf 14228676692) (lf 1237139) (lf 1237139)) (lf 106114751783085) (lf 14698602707) (lf 1859795)) (node (lf 2214846491) (lf 101717107875993) (lf 14967070931) (lf 3326231)) (node (lf 29139809902597) (lf 565315) (lf 7181459491) (lf 12080021511))) (node (node (node (lf 112709673787525) (lf 13892943916) (lf 112709673787525) (lf 112709673787525)) (lf 96218878664867) (lf 7315497029) (lf 15906676941)) (node (node (lf 14295474309) (lf 125357748158536) (lf 14295474309) (lf 14295474309)) (lf 1466419) (lf 4353854988144777773078) (lf 16577650871)) (node (lf 8191210140627843104918) (lf 4362575917) (lf 123709890928797) (lf 3326251)) (node (lf 125905692598437) (lf 97926090784102505085681668) (lf 468429893160960036) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 8486430125394151096454) (lf 7047274597)) (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 1695943) (lf 16040927409)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 4026966052) (lf 6510288981) (lf 9445881521099197104318)) (node (lf 106113677893777) (lf 140200686117047) (lf 9371954918371161129118) (lf 3227987))) (node (node (node (lf 188423) (lf 14228357204) (lf 188423) (lf 188423)) (lf 216195324652584968) (lf 128107668906121) (lf 15638241481)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 8265082710607389065360) (lf 974899)) (node (lf 10805780617) (lf 135802505322663) (lf 119311307448473) (lf 3350935)) (node (lf 15235080355) (lf 141300197744825) (lf 9445746397716005191888) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 1925325) (lf 16040943787)) (node (node (lf 12147957907) (lf 15033983072) (lf 12147957907) (lf 12147957907)) (lf 12953460911) (lf 1744981) (lf 2023543)) (node (lf 2080595991) (lf 106115288604825) (lf 1810525) (lf 3326235)) (node (lf 55528894341157) (lf 1614019) (lf 15369789603) (lf 12885426183))) (node (node (node (lf 112711552966797) (lf 125355869110316) (lf 112711552966797) (lf 112711552966797)) (lf 128654538793122) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 954862087250788484) (lf 14228774996) (lf 954862087250788484) (lf 954862087250788484)) (lf 3557187603) (lf 8191327264458147414166) (lf 7315628093)) (node (lf 53330676293663) (lf 499757) (lf 1826911) (lf 3309887)) (node (lf 99517413499013) (lf 112713432342661) (lf 1044961022799544484) (lf 15301927012)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 127005875298467) (lf 40136939708425) (lf 7047274537)) (node (node (lf 927837191354318982) (lf 12214460470) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 53331750395977) (lf 17248919729)) (node (node (lf 7896026202252887867526) (lf 125359358771296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 5973385241) (lf 17249067201)) (node (lf 123705863905425) (lf 140200551833759) (lf 53332690051105) (lf 3277149))) (node (node (node (lf 1237127) (lf 15436316774) (lf 1237127) (lf 1237127)) (lf 468400752277356552) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 14027071633) (lf 125357211287616) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 5704933395) (lf 64877763379250)) (node (lf 6107127827) (lf 9076626847213796245654) (lf 977398781112287384) (lf 3211535)) (node (lf 1351717) (lf 141300197630113) (lf 9445746397715736690848) (lf 10200743943))) (node (node (node (lf 92919001391241) (lf 17047027752) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 1925315) (lf 7315742765)) (node (node (lf 14295670931) (lf 15436636262) (lf 14295670931) (lf 14295670931)) (lf 106114751766673) (lf 48384216547396) (lf 7986798679)) (node (lf 10805829783) (lf 864792845361676440) (lf 6510321749) (lf 3178789)) (node (lf 95119098552483) (lf 1613893) (lf 8634112179769926238370) (lf 1597575))) (node (node (node (lf 253969) (lf 105565196386356) (lf 253969) (lf 253969)) (lf 33538393350181) (lf 15906480325) (lf 16040943847)) (node (node (lf 30238650343447) (lf 15034081376) (lf 30238650343447) (lf 30238650343447)) (lf 417827) (lf 9076798001593970114710) (lf 7248511036)) (node (lf 53330676293649) (lf 4094074925) (lf 12913153249393756454942) (lf 3342661)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 61029808365639) (lf 2080903))))) (node (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 1630279) (lf 9076870068535266394310)) (node (node (lf 647215) (lf 13893009460) (lf 647215) (lf 647215)) (lf 3984766962290204688420) (lf 8707854109071898083468) (lf 140203773485287)) (node (node (lf 84023517546408279781031942) (lf 2080847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388643) (lf 48934106603545) (lf 140204578824383)) (node (lf 123705863954589) (lf 35738356211759) (lf 140202833862871) (lf 3195211))) (node (node (node (lf 1155205) (lf 12215091254) (lf 1155205) (lf 1155205)) (lf 1384489) (lf 114912455614661) (lf 7047028777)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 14027432137) (lf 1153052362330144944)) (node (node (lf 396334361072549896) (lf 17047535718) (lf 396334361072549896) (lf 396334361072549896)) (lf 531458844581576742) (lf 123709622509781) (lf 3195139)) (node (lf 1335331) (lf 35738356162593) (lf 436900846807679008) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 105564391079976) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 876623) (lf 7449960547)) (node (node (lf 3422740499) (lf 1597519) (lf 3422740499) (lf 3422740499)) (lf 11215841098488869093392) (lf 14430150867) (lf 2056419)) (node (lf 10805813389) (lf 101717107974297) (lf 6241869851) (lf 3211543)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 6778806307) (lf 11275395112))) (node (node (node (lf 7379382255801213173892) (lf 13087637548) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3154468899) (lf 6241787981) (lf 15906726117)) (node (node (lf 14295441541) (lf 116561655005256) (lf 14295441541) (lf 14295441541)) (lf 11879653521) (lf 1761367) (lf 17114783927)) (node (lf 12819095703) (lf 32988704620570) (lf 123709890977949) (lf 3195179)) (node (lf 125906229436579) (lf 55530236715013) (lf 59930162274341) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 9076870068535266164902)) (node (node (lf 1433745) (lf 125356405981236) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 778319) (lf 16040960209)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 32988906012708) (lf 48934106505241) (lf 9445881521099734106334)) (node (lf 88521223381137) (lf 11732417495893667069982) (lf 140202699612319) (lf 3342667))) (node (node (node (lf 13221798021) (lf 13423050824) (lf 13221798021) (lf 13221798021)) (lf 57727649128487) (lf 128106595147913) (lf 15638257865)) (node (node (lf 10805715085) (lf 13087801408) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 123709085524113) (lf 1153051262549885104)) (node (lf 14563877015) (lf 105015642841255) (lf 119311441666201) (lf 3285391)) (node (lf 11208532131) (lf 35738154827808) (lf 123710025179297) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 11274936360) (lf 40134926016521) (lf 40134926016521)) (lf 101716168319113) (lf 1695949) (lf 16040960235)) (node (node (lf 1269907) (lf 14362001475) (lf 1269907) (lf 1269907)) (lf 11879702701) (lf 14430134419) (lf 1859763)) (node (lf 2214846487) (lf 106115288703145) (lf 16846151899) (lf 3162395)) (node (lf 55528894308389) (lf 581699) (lf 106993846205060452603936802) (lf 12080701492))) (node (node (node (lf 95118293082253) (lf 116559775957036) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 7315628109) (lf 15906676909)) (node (node (lf 14295670941) (lf 126457259802696) (lf 14295670941) (lf 14295670941)) (lf 3691421747) (lf 4353827965996922093590) (lf 17114816747)) (node (lf 1318945) (lf 532541) (lf 123709890863261) (lf 3178801)) (node (lf 99517145063557) (lf 97926681079912863791333380) (lf 486445941139210276) (lf 15033171975)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 127005338443943) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 1433759) (lf 12214362166) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 1827023) (lf 16040730801)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 12416622771) (lf 53332287332377) (lf 9445881518900173848766)) (node (lf 123705863938193) (lf 140200686117039) (lf 9371950412022486253726) (lf 3277139))) (node (node (node (lf 319495) (lf 14362574934) (lf 319495) (lf 319495)) (lf 468400752277372964) (lf 8560262142083443769540) (lf 15638241449)) (node (node (lf 11879456905) (lf 116561118134336) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 1728595) (lf 811091)) (node (lf 14564139161) (lf 7010591510958326464662) (lf 123709622395033) (lf 3211529)) (node (lf 12013887651) (lf 141300197744817) (lf 8302034753247350751392) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 14295441555) (lf 15301640259) (lf 14295441555) (lf 14295441555)) (lf 106114751766697) (lf 51132995625029) (lf 974951)) (node (lf 4228112407) (lf 864792845495992472) (lf 53332555817045) (lf 3178785)) (node (lf 55528894275589) (lf 1630403) (lf 15772475619) (lf 12886007872))) (node (node (node (lf 918820095555379332) (lf 126455380754476) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 15906513101) (lf 1957999)) (node (node (lf 1237015) (lf 14362001487) (lf 1237015) (lf 1237015)) (lf 450611) (lf 9076798002144061571222) (lf 884828)) (node (lf 35736342700049) (lf 35738221977645) (lf 53332690034775) (lf 3350935)) (node (lf 125906229502117) (lf 125908377215173) (lf 1062975421309026468) (lf 15435874311)))) (node (node (node (node (lf 4630814725) (lf 17046896664) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 3837319128084159971396) (lf 57731273269289)) (node (node (lf 1187857) (lf 13893025846) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 53331750363153) (lf 17248886993)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 6510288969) (lf 141304358772929)) (node (lf 123708011454617) (lf 864796144030826654) (lf 53332555735073) (lf 3211615))) (node (node (node (lf 1368199) (lf 2080924) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 14027202705) (lf 126456722931776) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 6107619411) (lf 2056439)) (node (lf 1270064574955216914) (lf 9076653869361651826838) (lf 1008925627771322520) (lf 3244303)) (node (lf 24741763391523) (lf 869299194036617376) (lf 9445746396616225063072) (lf 10201653272))) (node (node (node (lf 110511187435657) (lf 98967589650476) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 1925339) (lf 7315693645)) (node (node (lf 10537345157) (lf 2080835) (lf 10537345157) (lf 10537345157)) (lf 12953460909) (lf 50583441154116) (lf 7986798647)) (node (lf 12819112095) (lf 4228358171) (lf 6510321741) (lf 3227941)) (node (lf 99517145063587) (lf 46734412161093) (lf 1876069) (lf 13422878792))) (node (node (node (lf 385041) (lf 12080144436) (lf 385041) (lf 385041)) (lf 59926672416805) (lf 13758931085) (lf 17114718443)) (node (node (lf 47832447000599) (lf 15301640271) (lf 47832447000599) (lf 47832447000599)) (lf 417811) (lf 1777753) (lf 7248511036)) (node (lf 10625612834976808763408) (lf 1564735) (lf 12913148743045081579550) (lf 3211591)) (node (lf 8412526037914533249156) (lf 125908377182341) (lf 4353927054535982596166) (lf 10470227992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a494c3f709c9 0xca2495c50b0a46 0xc9a496c4ed0d76 0x24be10586010d72) (w 0x97222ec45d0031 0x62498c6310432 0x2132499c1df03de 0x185431188ef0432)) (q (w 0x65c0c3809c926b 0x1bbc3788460926f 0x24ee0f4831a9273 0xa440f481f70c79) (w 0x24fe071882e927b 0xb1c39d87b90edd 0xdbc37c49418112 0x25161aa83c89287))) (q (q (w 0x251e00287350e65 0x8924a4c2b70751 0x252e12e825f035e 0x1e224a6c6590df1) (w 0x14226872b0f6e 0x25461778310929f 0xc3a4a9c4cd09f9 0x1cb4395495585e2)) (q (w 0x1eec39e472b800a 0x1cb600280890e4e 0xb9c12f80b90d5d 0x72c2f549578c6e) (w 0xa424adc5c312b3 0x12cc2dd495d80de 0x25860f8895692bf 0x9d24b1c17b0755)))) (q (q (q (w 0x2596148828d0362 0xc3a4b3c2f10621 0x17412e4969839e 0x1b7c497496b85ce) (w 0x19bc0fb85f2925f 0x25be1ee84dc92db 0xb9404e805d1295 0xc9a4a5c3550732)) (q (w 0x68404e49718416 0xb7c1e24973831a 0x25de0ca809c92eb 0xc3a4bcc1b30449) (w 0x3024bdc37d03aa 0x71c187497d80de 0x22439a874492ff 0x1bda3a2c7830e6b))) (q (q (w 0x1ae419549818aaa 0xf1a4c1c6df0c02 0x17ca4c2c2e50312 0x1a543488237037a) (w 0xe544a54987856e 0x262630e88ee9297 0x23a24c5c4c709e5 0x2cc357498d8a22)) (q (w 0x263e33782e10522 0x13da4c8c20b0c01 0x17443044993898e 0x17443168608932b) (w 0x82c30e8236932f 0x266e26384f89333 0xce419e81670235 0x1cf43dd8786933b))))) (q (q (q (q (w 0x1ab24cfc089089a 0x7c412d49a185ca 0x211a4d1c63906a6 0x223a4d2c35106a6) (w 0x1ec43b449a78c6a 0x67c48e47698ea6 0x1f7c49949a9917a 0x12b42df4933918a)) (q (w 0x1fa447a809c9357 0x23364668018935b 0x1d9a4d7c1e910e9 0xb9443147678f76) (w 0xd3c12a49b185b6 0x1d424d9c2d703d2 0x1c8435747518f76 0x26d633782df095a))) (q (q (w 0x14144dbc4b909b9 0x26ee181831a9373 0x2724dec1df0635 0x85412e49bf85a2) (w 0xe4419b49c185a2 0xa9c0af809c9387 0x271e362833e938b 0x270e10a89c30722)) (q (w 0xa24145848500ed 0x27261778312890b 0x641ea83d70875 0xe5437387109397) (w 0x170c30a85ec939b 0x844183833c939f 0x274e1fb85f493a3 0x13e24eac6610df1)))) (q (q (q (w 0x2724ebc4110dd2 0x86412d49d98d0a 0x2074208881693b7 0xcea4eec6d70db2) (w 0xc6a4efc6e7073a 0x17442f849e183c6 0x131c37284f893c7 0x279e0f0825a93cb)) (q (w 0x27a616d81ed04bd 0x97a4f5c2150139 0x2724f6c25d035e 0x16fa4f7c3970732) (w 0x157426f49f1894a 0x27d636484f693e7 0x27de2c386e50e25 0xda24fcc2e5077d))) (q (q (w 0xdc4430464b8c96 0x27f6373833a93f7 0x11324ffc63b04b9 0x17542f947878f0e) (w 0x280e376833a9403 0x17e2502c2f10625 0x28260f68a078cde 0xfdc2f84a0b87ee)) (q (w 0x1a1416986ac941b 0xc4435d84dc941f 0x107a509c51b1423 0x13b250ac421014a) (w 0x191c2f44a178972 0x2841d64a198c82 0x18cc2094a1b8146 0x1eec3934a1d882e)))))) (q (q (q (q (q (w 0x28862e185ea943f 0x288e178836b061d 0x1c9639287850899 0xaa605d82a90139) (w 0x272512c4b10139 0x1c42513c2e905aa 0x1b1c3884a29872a 0x8643044a2b8c0e)) (q (w 0xfe421d4a2d8d02 0x174c2f8405980b2 0xb4c04e4a2f8cce 0x28ce1bd86f89463) (w 0x13ca51ac16f0755 0x1c5a51bc581099a 0x1ab451383990b16 0x104a51cc6810dc6))) (q (q (w 0x24e4303870f0b0e 0x17d249cc6810dc6 0x17d251dc1f307fe 0x28f62e883f70c56) (w 0x96a51fc3fd09c9 0xd541e34a4183e6 0xc3a521c19b05c6 0x187c11c4a4586fa)) (q (w 0xdc1954a478416 0xe644bb4a49806a 0x25c24bbc3c10792 0x18ac30649718dbe) (w 0x292e2e886e90822 0x100a526c1110679 0x17cc2fa847d004a 0x28ee51d81f304b6)))) (q (q (q (w 0xdc44bfc2f112fd 0x1442928124949f 0xaac0d9827494a3 0x81c1c5832694a7) (w 0x1ca439e808914ab 0x3f436d80050e4e 0xa42394c2f701f2 0x1cbc3c54a5780ea)) (q (w 0x1e2e3ce872f889a 0x8f252cc36d0751 0xff42fb4a5b8392 0x297e108833894bb) (w 0x952530c63b0d5d 0x9841b34a638262 0x288a532c28f0276 0x18b42f94a67837a))) (q (q (w 0x29ae36b892694d3 0x146c536c0510251 0x29c61ee84de94df 0x137a539c1110675) (w 0x144e2898a7587c6 0x29de2f686b709b9 0x48a53cc201046d 0x44427c4a7b8b3a)) (q (w 0x29fe25c84d894fb 0x22aa3c4c7890899 0x45419e4a818db6 0x2a16070883e9507) (w 0x2a1e17b838112e1 0xc6a544c6290be5 0x17c2545c1f1069e 0x136a546c3f30c6a))))) (q (q (q (q (w 0x12c3944a8f8972 0x9d2394c1290246 0x86419c4a918026 0x2a5625386ae9527) (w 0x288a54bc1650285 0x3bc41f4a99839e 0x2a7615f83ae9537 0x22254fc5c30bfd)) (q (w 0x19dc355473d8e7a 0xb74166809c9543 0x2a9620486029547 0x2a9e07f86e10651) (w 0x136a4cec2111339 0x259a554c3130d76 0x3e43964aab86e6 0xbbc5224aad81fa))) (q (q (w 0x2ac62ae84da955f 0x2ace2e485cb129d 0x1bea55ac6bf0671 0xdbc37d4ab786e6) (w 0x2aee24f84229573 0xc4255ec6c309c9 0x2b061788abf86d6 0x19a3c7c78f0899)) (q (w 0x2d605a8021026a 0x181a09ac3491385 0x4924e1c6e30d02 0x18c12e4ac381f2) (w 0x2b1e1bf8326958b 0x1c8e3dc87230009 0x2b2625f857709d5 0x2b2e173806104b9)))) (q (q (q (w 0x2b362e885d30d19 0x2b3e07b857509ed 0x2902568c5d11385 0xb8c1e44a4180b6) (w 0x1a04314899495a7 0x25c4100891f0dc6 0xdf437d4995864e 0x2b5e25c84ee95ab)) (q (w 0x1ab256cc555156d 0x17ca56dc4990926 0x18dc56ec6670ba6 0x1c5c35f871495bf) (w 0x1c5e02e80c08e2b 0x272570c1110271 0x26fa571c39b073a 0x1a0445f49bf85c6))) (q (q (w 0x2b96309861d0d4a 0x10da4c4c9891099 0x28e2573c3d507ae 0x1874407881d095a) (w 0x20043df88130c4e 0x216a574c6130e3e 0x26264c486270c36 0x24e2575c6c90e1d)) (q (w 0xf5c24a8a390952 0x174430489c3007e 0x1a04371871f0c52 0xfc020860e9273) (w 0x2bbe1bf897095db 0x227c42889050e2a 0x272578c499092e 0x10da579c3930722))))))) (q (q (q (q (q (q (w 0x13b257ac47b08ea 0x193c2304af781ee 0x193e35686af0902 0x17e257cc2150671) (w 0x4344f54afb8c6e 0x1bea4f5c33b0672 0x8045634afd8aaa 0x42e08584f6958f)) (q (w 0x17e257fc5e10d79 0x141426c4b0187ba 0x12b45724b038972 0x14ac4fa871295cb) (w 0x25a24fac6e50b0e 0x1a1438a496985de 0x16b40d0897313de 0x19fc33486aa8b5b))) (q (q (w 0x2c160b783c492e7 0x2c1e31786810d59 0x193a202c3d50809 0x19c4355464f95ce) (w 0x2c2639083c895cf 0x12c44be4b0b85be 0x1b6436d88a292fb 0x113c22b8570961b)) (q (w 0x2c461778970961f 0x2062580cb0109bd 0x1bda589c5150a3a 0x1a045154b158cb2) (w 0x1d063d887409457 0x2c5e374841109f5 0x13d627a86c309f5 0x1c4227dc3dd1605)))) (q (q (q (w 0x2341d046c38d0e 0x1ee43ab43a1811e 0x2240bf8b198e76 0x1fb42ba84f482ff) (w 0x2c6658c80889637 0x2c7638e86810d4d 0x1aaa58fc3590791 0x206a23ac4750902)) (q (w 0x13d2590c801039e 0x1b9c1a04b238222 0x2c9601e803f0ffa 0x1c4a593c51d1551) (w 0x45c19d4b298d96 0x147440b4b2b8dda 0xd2c1e14b2d8a0a 0x120c013807a965f))) (q (q (w 0x157455b407b8e2e 0x25f602f897c9663 0x1ea232ac65504e9 0x142e787330eee) (w 0x2cce09f83668e67 0x2cd617082cf0139 0x1c5259bc37312a1 0x2ce62c585bb0d2e)) (q (w 0x16d259dc55d0ded 0x2cf62c384ad0a56 0x1e143dc87ab0cc9 0x1ae42f54785889a) (w 0x2d062ea81ba967f 0x2712532ca650295 0x145455449c58176 0xf8c2f74aa98aba))))) (q (q (q (q (w 0x2d161b986f89687 0xf8c20f4b478cb2 0x2d2e137828a9693 0x8e20b6c58502d9) (w 0x196459d4b4d8416 0x2d4602a8254969f 0xf125a9c2750511 0x1c9c0024b558e42)) (q (w 0x2d5e36085f68e4f 0x2d4a5acc0ff0655 0x50c005802b08be 0x1bc0a580cf01ea) (w 0x3d61c8839315e6 0xbd417981cd0e55 0x1450f8746839b 0x1d063a08088943f))) (q (q (w 0x12e45a9c0ff09d9 0x1ba4208860696b7 0x2d7e2c385b896bb 0x170c3004b618e3e) (w 0xe5438e83c696c7 0x2d601d80b496cb 0x105208ec03d0239 0x1264346441587ae)) (q (w 0x104e1eb84128d1b 0x164a20bc3d7082d 0x125c2cb4593892e 0x17761ed85dc8b2f) (w 0x134a200c3d50801 0x125c2ca44d387b2 0x89601f82248b2b 0x88a110c03f0441)))) (q (q (q (w 0xaac4bc4223807e 0x46601e811892f3 0x12d208dc03d0235 0xec03344b58926) (w 0x19601d806480cf 0x2782201c3d50805 0x126415449e18606 0x2b3624c8acc8553)) (q (w 0x41a082c0350209 0x122c2514107806a 0x102e01c840a8947 0x103a206c0390819) (w 0xcc029440f8072 0xfb61e683ec80a7 0x15fa2bec48f0af9 0xf341f7457f891e))) (q (q (w 0x128624584a087df 0x173a33cc4910cf1 0xf4426245cf87a6 0x24d63108934898b) (w 0x268a33dc4910cf5 0x18d44da49a380c6 0x27061a489c0936b 0x28724f4c63713d1)) (q (w 0x18545104a1d87ae 0x16629a80589443 0x2612565c63b1595 0x141c5ad498586aa) (w 0x256e30c895a96b7 0x2aca5b3c505151d 0x1c842d64ab387a6 0x28e638f8a388b5b)))))) (q (q (q (q (q (w 0x2ab251dc00d1475 0x2b6c3274aad806a 0x27ae1a689ea8c9f 0x222002c7310009) (w 0x1cec04447318e7e 0x2263a180888e77 0x1312226c78d0899 0x1e54262473f8f2e)) (q (w 0x173e3d485ce898b 0x1d923a1c7b90e9d 0x1ee43b9474f8f72 0x1cee3dc873a8ecb) (w 0x1e1a393c7bb0e4d 0x1edc3c047738f76 0x1d263db87488f03 0x13123afc7b70ebd))) (q (q (w 0x1ec43bd44c58f6e 0x163d280048ef7 0x1132044c7a50111 0x1ddc3a6444d8f4a) (w 0x1d563bb87548e9b 0x1d8a3adc7770eb5 0x1ddc3b647638eee 0xf6e1ed80188edb)) (q (w 0x621eac3d50031 0xf6400c445188a2 0xf2e1e5801887b3 0x621ebc3d70031) (w 0x1f6400c445b88b6 0x1e1e46380188eef 0x623c6c8c90031 0x219c00c4795918a)))) (q (q (q (w 0x1e9642580188f2f 0x623d4c8e10031 0x20b400c47b191b2 0x1ee646e80188f6f) (w 0x623ddc8d10031 0x22bc00c47d99102 0x212e44c8018905b 0x62406c80d0031)) (q (w 0x54230401991aa 0x360068460802b 0x118200bc01708c1 0xf3c20544618fba) (w 0x10361e7840c8817 0x102a207c3cf081d 0x1234206440b891a 0x103e246840e881b))) (q (q (w 0x10523c6c7e50f19 0x12542094415892a 0x105e24a84168827 0xf2a3eec03f12f1) (w 0x1041eb43cb8fb6 0x1dde018877687af 0x11823c3c7e30f0d 0x125450e44618fca)) (q (w 0x1e563ef87948fcb 0x1e923cbc7cb0f2d 0x1ff43d447a58f8e 0x1ec63fa87b08f53) (w 0x1ee23dbc7c30f6d 0x1fb43dd47b98ff2 0x1f0e3f488cc8f77 0x20b23ecc7cf0fb1))))) (q (q (q (q (w 0x1f4c425482d8fae 0x20363df880c9097 0x2d6a00cc7f10031 0xe5c4a548678dc2) (w 0x5c00681fe9103 0xa3414486690cde 0x2266014807683ff 0x183a457c0150f85)) (q (w 0x20ea305c60b0d82 0x1af2462c821039e 0x15406048c78b8e 0xbcc17a872a80ab) (w 0x17c25880c09193 0x13dc3748414919b 0x147c40748d189ea 0x149440b48d58a46))) (q (q (w 0x263440748d98a1a 0x149447848d991b2 0x14443dd48dd903e 0xb7c5aa48e1901a) (w 0xf2c3c3872c9297 0x1a1c2eb865692f3 0x287639a87a6931b 0x2d56259871b0d5d)) (q (w 0x2d6e259871b0b7d 0x234c47d87ef0e59 0x2474311885696d3 0x1b8c343860696d7) (w 0xbdc13183608d0f 0x17cc23e840284c7 0x1d142074b6d8bea 0x6fc11c4b6f891a)))) (q (q (q (w 0xf9426f4b71840a 0x2dce1028aac87cb 0x2dca131c38b04c5 0x5c4574b73840e) (w 0x5c00a87b6915f 0x2dde15f8a5896eb 0x2de600a80170f2d 0x50e0a580d90285)) (q (w 0x1da609f876904d5 0x5c00a800d1059 0x5400687d896f7 0x12f426d4b7d802e) (w 0x2de60068b7896ff 0x8e25c0c0f90195 0x5e40944b83808a 0xf8c53b4b858096))) (q (q (w 0x180a5c4c625170f 0x82c30c8b8b8b86 0x1e042064b8d8dbe 0xf8c2f64b8f8e62) (w 0x2e4e180831a9723 0x212a5cac2b10445 0x227c00b800d002a 0x2e661f18424972f)) (q (w 0x59c5cdc0cd0235 0x2df25cec339067a 0x1c943c84b7d910e 0x18642f54b9f8942) (w 0xcc0924ba18b86 0x345ba4ba3806a 0x2e2628d8b8896eb 0x2a8a5bdc8b516f5)))))))) (q (q (q (q (q (q (q (w 0x2e961e483c30726 0x1822457c00d115d 0x17ac11b85c10402 0x2ea60d98340974f) (w 0x2eae1f9862b0be1 0x155e25d855709b5 0x1e925d6c393144d 0x21440068017002a)) (q (w 0x1af42f184dc975f 0xf441e986bc8bc7 0x2ece58c81829763 0x136c26e846b07dd) (w 0x1cf43bc8727097a 0x287c0834bb58e76 0xea250fc4b9097a 0x4925dbc2bd0706))) (q (q (w 0xfbc0008045020e 0x1cec3a087790e96 0xe141d54bb99746 0x13725dec1711777) (w 0x4fa5dfc3d1079a 0x31408387470ea2 0x136c23584dc9783 0x7c11e4bc38ee6)) (q (w 0x11b426f4bc5808a 0x2f2617e872a978f 0x2f2e245848f0b4d 0x1de417e88c707dd) (w 0x2f363c78725128e 0x1b4a325c64b0d79 0x169a5e7c3d907b6 0x1e443d184a10afe)))) (q (q (q (w 0x4a25e8c73b0e82 0xcc0934bd3808a 0x172c3014bd5806a 0x2ec417b889697af) (w 0x2f6602882389763 0x2f6e43981f71239 0x2f7606c80eb1019 0x2f7e11b801d0475)) (q (w 0x2f860f18a57002d 0x2f8e02581770251 0xc6a5f2c1570245 0x17aa5f3c3010686) (w 0x23243c44be98382 0x2fb636d887a97d7 0xcea5f7c17b075d 0x12b42dd4bf181ee))) (q (q (w 0x285e36c8a1697e7 0x16ea5b0c52b16c1 0xb0411e4bf58952 0x2fe61ee85f697ef) (w 0x13fc5898b5f1659 0x22be47a88ae96bf 0x148c47389ab1219 0xd0c1ca83389357)) (q (w 0xca25fdc6e70602 0x1b5c2ff4bfd871a 0x300603a848697ff 0x300e11e81a90475) (w 0x301602281d10479 0x161c4af8ae30e29 0x2740378142980f 0x2e62604c58b0b06))))) (q (q (q (q (w 0x11c40344b9980a2 0x6fc1328287050a 0xa162ea85f680d3 0x161c2dd42878806) (w 0x302e0bb873088e3 0x30361ca83430785 0x303e1938b730651 0x30460df8205046d)) (q (w 0x2ce61e28b39144d 0x1cac52dc04514b5 0x2eb41e14c139822 0x2a725d6c3430792) (w 0x13343694c1586da 0x306629585b8982f 0x23fc46b87f3133d 0x25be4b785f69837))) (q (q (w 0x21ac3e48865133d 0x2e8c5df899e983b 0x174431585f2983f 0x1bd453885f69843) (w 0x171c5f44a718cb2 0x292652487d097d3 0x2a044528b611135 0x13625b0c6db161a)) (q (w 0x212a611c3d1079a 0x123c2d04c25860a 0x3644114c278916 0x7ec0fb81e70f2e) (w 0xc04615c31b1853 0x1442114c2d8686 0x3640758018985f 0xe2c4cf4c319072)))) (q (q (q (w 0x12c0228c0f071a 0x30d60aa83629867 0x12f4619810702ae 0x13744dc86bb0d66) (w 0x1c943a6877907de 0x11428e8bbf0f1e 0x1de619183628e9b 0x280a4fec39513f9)) (q (w 0x3ec1b4890b06fe 0xc0413582ff018a 0x22843b387270686 0x11402587290e7a) (w 0x1f9c091812901ee 0x158a07dc8f31196 0x149447347298f16 0x1e2e02884208ecf))) (q (q (w 0x30ce0b980fd024d 0x30de48e871b1249 0x1e4402884a30845 0xe1439d8bb916de) (w 0x1b6c36b836109ba 0x2e8c35a86b30db2 0x100a5dcc51d17c6 0x17cc350863514ae)) (q (w 0x3ac5f1c5d50bee 0x20e44398bdb1862 0x3ac5f187a89873 0x21e441f81f701b2) (w 0x196c61b8c390e36 0x241a5f1c6590cba 0xeba61cc8fb0e36 0x30f61628c3b82ee)))))) (q (q (q (q (q (w 0x30fe3f788d3133d 0x31063fd88df133d 0x2ef461c8c3d183d 0x1574237855b17c6) (w 0xdbc5db86f90df6 0x1c6c4604be38a3a 0x31162ae8c439176 0x17544164c478dee)) (q (w 0x7dc06c80eb14e2 0x16840b9857e9893 0x1e4c3cf84a10b52 0x2d9c5c285130ee6) (w 0x13623c9c51d0aae 0x22cc3c94c4b8976 0x29c0944c4d915a 0x197c6268c42989f))) (q (q (w 0x1bd462488bd0cb6 0xdd44318829188e 0x311437d4c438a3a 0x2482621cbe31886) (w 0xc9a622c7210e3a 0x15746224c47840a 0x249a628c6f7189b 0x281c45586291322)) (q (w 0x249443c8c2d03ee 0x137c35983dd0e3a 0x190c32d851d09b6 0x314437a83750c82) (w 0x1eb43c9866498a7 0x11b46228c27089a 0x308c26d84df0976 0x1dc41644c558a3a)))) (q (q (q (w 0x315262cc08918af 0x31441ba86f518a6 0x314462686fa98a3 0x3dc5d44c439886) (w 0xc0437381230f86 0xa2c45080d901d6 0xeac15b837f0702 0x148c0bd8835075e)) (q (w 0x7dc489871b121a 0x197432d886f121e 0x22dc1b786f90cb2 0x243438d89129753) (w 0x2ea43c78559189b 0x1be437d873508de 0xdbc5db8bbd187a 0x23cc46587e7116e))) (q (q (w 0x314617b89709753 0x310c5d4871d1225 0xdbc1b9887c9753 0x1dc41648c029887) (w 0x314e39e80890e4e 0xdcc621871d1125 0x223438d889298ab 0x31544b386fb0aba)) (q (w 0x316e555888898ab 0x207a5d4cba918aa 0x1bec2ae88190e36 0x3176404836f18ab) (w 0x2f7262fc5d517b9 0x1e3c1f58947034e 0x136c23684bd0f0a 0x20443de880b09be))))) (q (q (q (q (w 0x318638e881e97bb 0x318e1f581d114ed 0x201262ecc6118b9 0x317440a4c619556) (w 0x53c50f4ba99752 0xf8c5288a6f09ba 0x8743044c5d8a3a 0x2fba632c6eb0bb2)) (q (w 0xc8c11d4c67857e 0x31ae2ae86fa98d3 0x50a60cc5871831 0x160c2c58b7b00ea) (w 0x3dc20384fc98db 0x1445288423099a 0x14f44588b7b0dca 0x16e424d84ad0952))) (q (q (w 0x3022636cc6d0b76 0x31be2dd8973059e 0x22f40fb85d30bed 0x14421283dd07c6) (w 0x31bc24d84ad1162 0x22d428e8c6d0cd2 0x22ec4608c6d8fae 0xdd42ae88631052)) (q (w 0x2ea437c86f706de 0x1aec25e8b3298e3 0x1754639c96f1667 0x196c48e8bdb1862) (w 0x1d0461f87530c8a 0x1bd432c87ef11f6 0x31d62b0855b0aba 0xd9463bc3a70251)))) (q (q (q (w 0x1cac09f8045178a 0x137435e82fd05fe 0x1cc43a087531666 0x196c28e8ba31772) (w 0x11245dcc6430c8a 0x156c2ae86f5088e 0xb3c5f04c798ac2 0x16ec63785831812)) (q (w 0xc7462e88e3095a 0x69c181831b06b6 0x2e8c06c80eb0f0e 0x1f8c244851d177e) (w 0x12b423888f698df 0xf8c35e88e30db2 0x301a238c4dd0bc2 0x240c47b8c7b8d02))) (q (q (w 0xbdc2ff84eb113a 0x137423885e10d6a 0x123c2448491091a 0x6f463744718fc6) (w 0x318c23884d714ee 0x31ca238c6590a3a 0x1e1c0d385d504d6 0x1d0c3a780d901d6)) (q (w 0x306c33281f70f56 0x147460f883108e2 0x20ac4cf44718cb2 0x31e423845e18f82) (w 0x2ef463a85610ab6 0x147437a8c3d176e 0x21945dc8c1c88e3 0x156c2ae86f510d6))))))) (q (q (q (q (q (q (w 0x2edc5de84710ac2 0x1caa238c6f5187a 0x218a3a7c7890b8e 0x11c441488bb18da) (w 0x11c62ae8c711752 0x30f42b0855b183d 0x31e428e8bbd176e 0x1bd461e8bb7177a)) (q (w 0x31c423888c1120e 0x18d420f88e288e3 0x1eae2fb85f307ba 0x123424581e70baa) (w 0x364075878698df 0x307c4188c6f98de 0x17445ff890298e7 0x2ffe248848d0b82))) (q (q (w 0x1eae246848b0f55 0x2edc5de8c731835 0x1d32639c51d187a 0x1474094812314de) (w 0x1e3c3ad81830e9b 0x99417f89468eb7 0x4941b28363008a 0x1d340a78151029a)) (q (w 0x492132c78f0a3a 0x251c17f8367018a 0x300c11e827b0392 0x9943ad804b0582) (w 0x22b43ea82658f1e 0x198432e8c731166 0x15742ad856108e2 0x31c432c851d0dea)))) (q (q (q (w 0x80c13381ac88e3 0x12f42f3872b035b 0x137c63186bb0d6e 0x6b2101cc2309b6) (w 0x6b617e81c10b8e 0x23043c98c6d1175 0x218c459851d1846 0x179c053823c84cf)) (q (w 0x1d3602584df0252 0x1d6e33f86ef0e1d 0x99a611c4bb09b5 0x312445e865b0cbe) (w 0xdbc1ba882910c6 0x2ea463884710df6 0x1b6c1c742678a3a 0x173413486bd06d2))) (q (q (w 0x1c9c3ba813f05fa 0x112439e80890ea2 0x1dd61c68c0e88e3 0x21e2624c6b70c05) (w 0xd0c60683c905be 0xe5c6048bf298db 0x1f4c44f889b1296 0x209c43088ab114a)) (q (w 0x1af417b8c7198da 0xf8c639cc6d16c2 0x31d62e285e909ae 0x102c301867b0c99) (w 0x26e410285cd04d2 0xfbc6388b61176a 0x1e0c3be87b5008a 0x2ecc39a812914de))))) (q (q (q (q (w 0x2e8c22484470746 0x24e2134cc6d0a3a 0x229c45288a90832 0x1b6c36b8b611502) (w 0x111c17b87748b9b 0x53c537464d8892 0x3f45fe467b94a2 0x19ec638877585ee)) (q (w 0x1ed61c58c0e8cf7 0x2ed6224844705ee 0x30244a5895f13dd 0x218445287d3113e) (w 0x2ff663688ab104e 0x2ff463cc2f714a9 0x173433d82690526 0x31b42e6426998da))) (q (q (w 0x3141c7864a8b9b 0x1c8c17f84bd01f2 0x11240ed875d0eca 0x245c4f789f4871f) (w 0x247448087f511da 0x26d449c88ee8893 0x23c2224c449132a 0x11244928921136a)) (q (w 0x21e44f78b388893 0x11243e5886d10e6 0x1aec63883230416 0x2f1426e89b9084a) (w 0xe8c28e830d071e 0x8ec11e8c0301ee 0x4a405480a70b9a 0x27c02580a9824a)))) (q (q (q (w 0x9a403f807d071f 0x9a628e8ba318ea 0x11261498bb517f9 0x1acc36d8c5d18e5) (w 0x14745df8ba30d62 0x2e8c62e8c708e47 0x2c1a3b2c51d177e 0x238c48182df095a)) (q (w 0x307c60e88fb120e 0xbdc04387b4932b 0x27bc604895e8f6b 0x241c604c94b072e) (w 0x12243f188fb1062 0x1d943da8c1f183a 0x1c8c28e8bbf0cf6 0x8f23dac51d18c6))) (q (q (w 0x29c17f84bd0bc6 0x12c3c481290e56 0x318c39187b50102 0x14745df8ba317d2) (w 0x2ff4149899e8bc7 0x1eaa391cc6d113a 0x30745ff81f70cde 0x295428e8c1f1836)) (q (w 0x2e8c33d872305ee 0x1c8e2e6851d177e 0x1aec083832306d1 0x2f1409f84dd1372) (w 0x8ec13581db0002 0x1d4c0538c03047a 0x4a43a3876b0ec2 0x1dcc226872f024a)))))) (q (q (q (q (q (w 0x20403f807d0096 0xc345df85e30e46 0x156c2b082690a3a 0x1be437b83750aba) (w 0x178e0a6836284d3 0x2ffc3d5c1f70bed 0x2f3252ac86b11fe 0x29dc5c484d716c2)) (q (w 0x14745df80030382 0x1cac0258ac296c3 0x31b45b087b50eca 0x318c5df8ba30f12) (w 0x1b6c62347658a3a 0x252c44e82fd06fe 0x23ec4358bad0f6a 0x1d9424480810fc6))) (q (q (w 0x197c32d855d0ab6 0x19ea3b2c2690cc2 0x1e241018c1f0f26 0x1acc3a68bbf1746) (w 0x80e28e84db0976 0x21c61385ff1329 0x80c2468491010a 0x1acc35b84bb07c6)) (q (w 0x1d9426d84df0e9a 0x197c32d86610a3a 0xa6c11b420384d2 0x12f435e474d853e) (w 0x1d44599476585fe 0xe8c22484710e7a 0x4fc17b83668893 0x1d64149875117fa)))) (q (q (q (w 0x11409481831766 0x14745d183a30892 0x112403f838e8893 0x1e1432186450eca) (w 0x173433d8bbf1746 0x111c391438f8a3a 0x9921c7c38f0102 0x99628e8bbf1746)) (q (w 0x9944188c6f11fd 0x156c2b0838f0cba 0x19641d186f50aba 0xe3e101851d04d2) (w 0x36453885d51095 0x218441381f701d6 0x1df41f74449914e 0x2ed4629873500a2))) (q (q (w 0xa5c62c43ef8c9a 0x7c092823901fa 0x2e8c1f78045178a 0x12c5c280a887df) (w 0xfbc03f807d013e 0x29543c28c6d0892 0x12ec25e83dd08da 0x136c26f83750d66)) (q (w 0x2e8c5df838f0df6 0x147413486590746 0x1f65d482670406 0x242c4508c7b1221) (w 0x1b6436d86d71226 0x301203fc7e911ea 0xbfc395804518ee 0x2a6135836506ce))))) (q (q (q (q (w 0x2a4101c2fd118d 0x15142a3890d00fe 0x196c330899f0ab2 0x1cc4237836f1196) (w 0x1f9c47980890ed6 0x1b6430089108153 0x1444738bd11842 0x5ec1d78129045a)) (q (w 0x1e742b188f30fce 0x30f45de8bb70e82 0x190432187e711e6 0x21bc33281f70896) (w 0x2243d6865908de 0x1f9c4798c3d176e 0x99e48788b7177a 0x9a607580d90f85))) (q (q (w 0xd9c090827b0479 0x1c9a17fc2ff0196 0x151c52d82ff00d2 0xafc4cf83af0a8a) (w 0x232c05482670cba 0x1be437d846f0e7a 0x30f45db873b0e72 0xdbc5de87e711e6)) (q (w 0x14944d54069916e 0x2ea403480a989fe 0xd0c5d2406980fa 0xbfe09f864a84cf) (w 0x1cc43a084c50ea6 0xfbe0228124871f 0x242c489837f13e9 0x3dc07f8c0f11ce)))) (q (q (q (w 0x4a4091804500a2 0x112617b88f31196 0x2e142af838f133d 0x1d0c17f438f8ab2) (w 0x158c3cd8799098a 0x244a17fc44b0886 0x3ec5d9809f13de 0x1f9c1c782ff01f7)) (q (w 0x23cc3f488f51196 0x814103837f0746 0x2a9c194832701f2 0xbdc3ba83c506fe) (w 0x21bc45082df0db6 0x1be437b8375175a 0x25d217fc7e911ea 0xd84437838f86fe))) (q (q (w 0x267c221c6450cba 0x1f9c37a846f0ab2 0xa42236c8f31196 0x27bc03784718632) (w 0x244c16f83c50792 0x1bec1ba886f106a 0xbdc3ba8c7908da 0x23d45d688a10db6)) (q (w 0x2e1417f86590fd2 0x1f9c5d9844888db 0x31e43ba890d11e6 0x151c3bc823a8893) (w 0x4940948729014e 0x11bc22184490096 0xe8c47988cb0dea 0x26d449c444385ee))))))))) (q (q (q (q (q (q (q (q (w 0x3ec32d890f1226 0xc9c4b882051222 0xdd4437894b06fe 0x1dd463c84430df6) (w 0x1f9c5d688a105ee 0xe8c47987e911ea 0x11b4486807f121a 0x1f403480a905fe)) (q (w 0x1d453240699752 0x25bc31a86bb0806 0x317c2f985f701d6 0x197440d880303ee) (w 0x20241b788150cb6 0x178c1d5407d8cb2 0x45c4ec407f870a 0x3dc50b8817180e))) (q (q (w 0x1efc18086e70682 0xe0440340a99026 0x207c2be82010152 0xea4050837f0476) (w 0x267c04f82c5075e 0x1e7c40c8bb70f7a 0x2a6408880b0ee6 0xbf4135814d06c9)) (q (w 0xe1403f8b770756 0x202c3c7876d0152 0x1be403e8bb71022 0x15842ad855d0ffe) (w 0x2054404836f0df6 0x2a65af881e80fb 0x207a03ec81500fa 0x2cec07dc8191812)))) (q (q (q (w 0x27ba0a6c8130f7e 0x207c0fb8629131e 0x204c3df865b1036 0x5642d142ff9006) (w 0x155c5ee4443829e 0x53437a82ff01f6 0xf141bf8971103a 0x99c40382f705be)) (q (w 0x1efc1ba88030ffe 0x252a07dc813102a 0x19741b0880306fe 0x2ce440f414d8c8a) (w 0x99e40987bf06fe 0xca40628155027d 0x1e3c3aa826706c6 0x201c36d82f7029a))) (q (q (w 0x156c2b08819175a 0x3ec37d86f90aba 0x204440588150f7e 0x205403e80a91026) (w 0x267a034cba900d2 0x30f45db8bbd1772 0x21f42ae855b0ac2 0x1be43e6887f110a)) (q (w 0x316c62189670df6 0xf2407a835880fb 0x221c41282df078a 0xdd41b9885f0f9e) (w 0x2a65d4806900fa 0xf241ac83951125 0x99207ac2df1296 0x157437c86610cba))))) (q (q (q (q (w 0x3ee37d85610ab6 0x223407d80f510bd 0x259c37d88850aba 0x1a403e83a30152) (w 0x31840348c5b1752 0x12f426e406980d2 0x2a616e895c80fb 0x308207ac49b1731)) (q (w 0x22fc431866f03ee 0xdbc1ba88bd1162 0x5362e8896c81f7 0x9965f188bd117e) (w 0x2dac25686810d49 0x99e30988ed1246 0xbfe41e80d90f71 0x281c2e885d5005a))) (q (q (w 0x2492224c1f712da 0x1964132844904ce 0x184c37d86f90aba 0x188c313861d01f6) (w 0x11262088ad084cb 0x11b648a88eb123e 0x3ec37c45638e36 0x173631186270c3a)) (q (w 0xf522f1cbe31179 0x7ec0f3864b81b2 0x20a42e88c210be2 0x2f8c3eb88b1117e) (w 0x17342f186590c26 0x1a431186270c3a 0x193660c89188bc7 0x246c256852b0b7d)))) (q (q (q (w 0x30fa332c92111e2 0xa94175467b91f6 0x182435286a70966 0x22ea359c5d10d02) (w 0x1c8e31388b115ca 0x19ee439865d0cf5 0x267a359c6e30d65 0x240c3fb88db0cba)) (q (w 0x2ef433d86b310ee 0x99c3918c3d176e 0x187431386230c26 0x197462042678cb2) (w 0x2edc5de890710f2 0x99e13388c1187a 0x1732326c64d1311 0x15742ad856104ce))) (q (q (w 0x188c313861d01f6 0x3ec13285e30df6 0x1a431186270c3a 0x99e1bf871484cb) (w 0x12e42758b770aea 0x101c4ee8411102e 0x207c5af86811386 0x17444b6880318aa)) (q (w 0x206c407881d1012 0x188c30980fb04ca 0x3ee034861d0c4e 0xbfa132c71d1249) (w 0xa442e885d50052 0x7dc4b6866f140e 0x99630982df04ca 0x21d42e6c3750df5)))))) (q (q (q (q (q (w 0x19ee1ba88788bc7 0x30c2391c55d0df6 0x1be432c8c2103ce 0x2dac475891f06ea) (w 0x1c84132872310e6 0x188c313861d0e3a 0x1a9c340892484cb 0x1ce64918b3b0cb2)) (q (w 0x17542e982ad04e9 0x7dc4b6866f0516 0x12b451c89248edb 0x23b4491873916d6) (w 0xf1456d876d0fea 0x226a39cc61305be 0x1b6c58688a90892 0x270c21386a48893))) (q (q (w 0x21dc2e886810be2 0x196437d837510d2 0x157439185e31676 0x14ac43389168bc7) (w 0x2fcc45385bf0aea 0x23b45b58bad095a 0x28e2391c9010fea 0x21a443b8873095a)) (q (w 0x8823b6c7cb10da 0x182435381e705aa 0x174434086e30be6 0x2ce438686a48ef3) (w 0x1fe448284ad17e6 0x19643bc8989123e 0x30343b683750df2 0x3643d4476d8c26)))) (q (q (q (w 0x79c0fd883f0ef3 0xb5434647938be6 0x247c25686af0d4a 0x1e4c2e885d31312) (w 0x1db433d86f90cb2 0x99439c85e30e46 0x187431386230c26 0x2064574881e84cb)) (q (w 0x25b4401837518d6 0x99440d881d0ba2 0x1874311861301f6 0x79c13440fb80d2) (w 0x20d437c86591842 0x17444b6886f06ea 0x3ec487891111ce 0x187431386230c26))) (q (q (w 0x341eb40fb80d2 0x23a45f98583002a 0x19b43338495180e 0x1acc4e18aed18ca) (w 0x11b432685d10d02 0x184c36a86d90892 0xf541f9801484cb 0x28dc21b867d004a)) (q (w 0x104410e8607087a 0x1744256852b1496 0x1ff448488f11236 0x1b5436c8a6b1502) (w 0x19ee6218c6a8bc7 0x23a2359c967111d 0x1a9424a84ad180e 0x174434089c315da))))) (q (q (q (q (w 0x1124132866f0c9a 0x1b54309856308da 0x178c49042658db2 0x222a132c61304ca) (w 0x224c27585631832 0x1d44599840d0afa 0x1cf432287830f4e 0x2edc5de899f0e6a)) (q (w 0x2234237855b187a 0x21fc442888310fa 0x259c37c86fb0f9a 0x310c33d86b304ca) (w 0x187431386230c26 0x2c7444942658a3a 0xdd442f82df0cde 0x22446358b31111e))) (q (q (w 0xdcc35944499662 0x26d4446446d911e 0xdd41b9885f1106 0x12b451c88928ac7) (w 0x221c4418891111a 0x11b42b189670f9e 0x188c30982650892 0x996630861d0c4e)) (q (w 0x316a224ca4f10dd 0x1a603480fb04ca 0x3ee1c6838b0e61 0x1af2132c4b91561) (w 0x141c54745638c8e 0x191e28389b68bc7 0x193641780eb0f29 0x19ee41380eb1095)))) (q (q (q (w 0xbfe41e80eb05fd 0x1e3a359c55b0df5 0xd8c322813f0eaa 0xd8c06286d586c2) (w 0x1ce62ea896c8e47 0x8823aac1f7140d 0x19844ac476d8566 0x1e6616f83c88f27)) (q (w 0x8ec0e482c11559 0x82c5238b710656 0x1e6e028861f0dbe 0x1c423cec20b0475) (w 0x12ac57346898d12 0x3fc19644ab85c2 0xbe417d87268f4f 0xc041a3833c8f5b))) (q (q (w 0x1f2e0ae81188f6b 0x168a3a2c7450815 0x1d123f4c123159e 0x1d1630085ff0412) (w 0x102a435c2e71461 0x1c42463c7270efe 0xeaa49cc2b10566 0x18324a5c38902ea)) (q (w 0xd144ce49598ba2 0x654569495d8606 0x25be20485fe92db 0x2e824cac02f0805) (w 0x1adc2ff499d839e 0x26d607b84f49357 0x23224dbc4c709c9 0x12e427549d987ce))))))) (q (q (q (q (q (q (w 0x26564ca85f093bb 0x462518c5750b4d 0x13e42798169019a 0x28e655183c0946f) (w 0xc1c375821d0681 0x2996594833a94ab 0x9d2535c2010c09 0x96a329c2890ca6)) (q (w 0xc42547c0210056 0x28e20e6c315039a 0x28e60ca818515e6 0x5860ae816114c9) (w 0x1c54365816913bd 0xe5451386951452 0x299659f830e9453 0x2b3e162817d075d))) (q (q (w 0x252c1c3817d133d 0x1e22572c3a9075e 0x1be42378ae78ab2 0x156437d4ae98df6) (w 0x2ca6634812695db 0x3fc599c40915ad 0x7044a74b5f8dbe 0x1aec2774b618cb6)) (q (w 0x2e663d6873c9713 0x145e28b855d0b45 0x133c08c81670e25 0x161c27984f50d92) (w 0x13bc35d832a9743 0x1b7c07f850f0812 0x8a611481249747 0x1cb610382050e59)))) (q (q (q (w 0x15fa5d4c79f0af9 0x1be25dac72f0f46 0x1e3c1638bb98cba 0x1dbc37d85590abe) (w 0xe1c1c487350e76 0x1dbe16d86a6858f 0x284a5dfc16f0251 0x10242754a1387c6)) (q (w 0x12cc2c5809c978b 0x154a5e6c6ab0e2a 0x82c3024bd18282 0x2f8e62484ea97bb) (w 0x2ff629b853100d1 0x2ffe05280a10b4d 0x1b8c387816b0e21 0x1c6c3874c038d02))) (q (q (w 0x18a45684c058b0e 0x301e0b7812295a3 0xf0c1e081610551 0x2892604c3950dce) (w 0x17ca512cb071806 0x30362e8866f03da 0x1744525876d16b9 0x30760c2809c8edb)) (q (w 0x182260fc2db14ad 0x95a610c67d0bae 0x2d7261fc2e5069e 0x3072623c67d0bae) (w 0x18a40a64c1d832a 0x314e0e2872a829b 0x315618786b90bd9 0xa6e14d82970c01))))) (q (q (q (q (w 0x168c055815b0e61 0x276a62cc2990b52 0xe5c38849db869a 0x19fc4e64c5d8d16) (w 0x31763718c5c98bf 0x2bcc04e810d067d 0xb8e1aa82e305a2 0x17a219fc5c50e9d)) (q (w 0x1be23a7c4dd0d6e 0xe541e04c698cb6 0x8a41954c6d8e3a 0x31be3348b4a8453) (w 0x34230830b179d 0x254a185c017002a 0x1eec1eb803d0dca 0x79c4dd4c7188b6))) (q (q (w 0x1b9457584fc98e7 0x2bae24a84970932 0x305e37886e5182d 0x157437b8a7118d5) (w 0x144290812894e3 0x18cc208860e98eb 0x271c19b460f8dd2 0x20ce4198b74866f)) (q (w 0x7cc0f083d70c19 0xc2454149c78ba2 0x95c05b825a9507 0x31de18383d696eb) (w 0x4e2012c0250809 0x1bc43894c7b8042 0x5ec63a4c7d8b06 0x1d4c09f836298ff)))) (q (q (q (w 0x18412f47538e82 0x320e031825e9903 0x321624c84970e1d 0x321e1cb86850e21) (w 0x322627280dd07a9 0x2752645c4110875 0x3ac4164c8d86f6 0x26f618189bc991f)) (q (w 0x32460ef81ef0f51 0x97a649c47d0d5d 0x325e02d8c9583e6 0x32661b9837510bd) (w 0x326e02d83fb0871 0x297a624cc4909dd 0x8c12e4a5f860e 0xe6c19c4c9d84ae))) (q (q (w 0xfc19e4c9f842a 0x7bc1ec4ca1807a 0x159c2a94ca383be 0xf041cb8c1c994b) (w 0x59c19c4ca78792 0xf9c4a74ca9867a 0x31a457443e187c2 0x185c2e18aa49957)) (q (w 0x133c08a84fc954b 0x2e2e30b8b8a995b 0x32be2ec82130c11 0x96a658c6d109e5) (w 0x272659cb7500ce 0x270265acaf31656 0x104a65bc08f00ce 0x8c12b44138082)))))) (q (q (q (q (q (w 0x270410a82d1196e 0x27061ee841e8047 0x1f624acc62d12b1 0x1f6265bc0ed01b6) (w 0x290265cc3070612 0x10b427b4a418c72 0x7ac5a8442d89fa 0x32ee1f184dc96a3)) (q (w 0x32f610c86eb12b1 0x13ba65fc6c10be5 0x185c2f549ab9356 0xde437d4cc18b86) (w 0x543d44cc38aba 0x2e8a662c909002e 0x10244784ba38416 0x332605c8064998f))) (q (q (w 0x2e42665c6c116d9 0x2e625c8c5c30c2e 0x33125ccc04b008a 0x2d2a662c909001a) (w 0x10420a4b4b83ca 0x105e0208416882b 0x22623f2c0410fc9 0x21b45bc489988fe)) (q (w 0x175e2eb868696f3 0x9a2343c6ef1319 0x18bc623426981de 0x311e3768cac931b) (w 0x2dba541c6ed1505 0x141450b4b6f8072 0x2a363368a8c942f 0x2a225d5c5d11755)))) (q (q (q (w 0x1bb453e4a898ba2 0x30163728c0494fb 0x321a64fc6e7193d 0x18e464b4c878e3a) (w 0x326e31c8c9a992f 0x2d2a5a8c2d916a1 0x18ac3b64b4b8cd6 0x28ae3718a2a8edb)) (q (w 0x58260fc671183d 0x140c5af4161873a 0x8e1a4802296bf 0x28ea4e3c62d138d) (w 0x20c42f04a3b9482 0x29064838c408bc3 0x257250fc035143d 0x18a4606495d8026))) (q (q (w 0x26ae36e89aa981b 0x1e9a4bcc77712f1 0xdc39647a78dc2 0x24b6370892c8e5b) (w 0x2e621e6c3cd07c1 0x1c8459c43e18066 0x2e6638d8bcc9673 0x3162350c6a11451)) (q (w 0xe941634a299796 0x125424c860a858f 0x5863738160979b 0x25721e8c3d1143d) (w 0x1b9c350495d8022 0x287e49c83408d43 0xcea58ccb190301 0x31741104c418696))))) (q (q (q (q (w 0x181c36385d9139a 0x1bca62cc6e30c16 0x1bce5e7845d08b6 0x1bfa656c051024d) (w 0x1e4a666c65f0abe 0x1d2c0834ccf8c32 0x133c085474b8e82 0xdcc33d887a8217)) (q (w 0x21ea668c00b0012 0x2c9a669c0eb15b2 0x21ec40381bd0aaa 0x34c06c80db1142) (w 0xa3414881b11096 0x2c9e66982df0292 0x212a669c6591301 0x2c9a66ac0d903c6))) (q (q (w 0x15542e64b2799a6 0x2bf22e6cb2710c2 0x18ec25a4b2786fa 0x25ea66bc6ab0d4e) (w 0x1b1c3894cd985e2 0xf0c17489ee99b7 0x2243d94cdd8792 0x5e4025812699bf)) (q (w 0x30961818c2499c3 0x289a039c0730521 0x1c746538cdd030a 0x33961ba8c6a99c7) (w 0x1c52673c3750df9 0x21ea674c71d0cfe 0x22840778ceb92ce 0x22941ba8ced98d6)))) (q (q (q (w 0x2292678c72119df 0x16ec6774ced99da 0x52c013807908f2 0x33c41e1816302d6) (w 0x1f4c43085cd144e 0x33c41e44cef913e 0x33be4308cef19e7 0x33d606980d906b1)) (q (w 0x212c33d80df06b1 0x2aac43d484b99ea 0x211267bc0ef19eb 0x21ec070834f00d2) (w 0x33de2e68cf71556 0x14643a74cef99de 0x33ee3108cf987c6 0xba44308cf719e5))) (q (q (w 0x198459d4cef99de 0xc3c13d86f899e7 0x33de178837d06ce 0xd442e680ef00d1) (w 0x228267ec34f108a 0x1c8445280ef18d6 0x33fe6778cfd0f32 0x309466a8cfd0635)) (q (w 0x33bc2e6814b004e 0x335415682888b9b 0xe840b1809d028a 0x334467e8ce3077e) (w 0x1f4c44f85cd19fe 0xe8667a8cef05be 0x1be20a2c14508e1 0x105427e447186fa)))))))) (q (q (q (q (q (q (q (w 0x1ab423b86a68b9b 0x338e1b9831088ef 0x33b61d0819919d9 0x218466a81470511) (w 0x21ec676837519a2 0x227c0c28a271556 0x33b2668c3a10fa6 0x7d466a4ced86ea)) (q (w 0x9b4678886099ab 0x21ec66880d90cf6 0x289c60e83c11556 0xe8444f87d3030a) (w 0x33c63658c8699df 0x212c67ac26d0511 0xd3c6768861028e 0x30740c28a2719de))) (q (q (w 0x212e1d087d3113e 0x253414582af19ad 0x30741b98359183e 0x1f4c0c28a27032a) (w 0xeec0cc8191113e 0x212c43d83a119de 0xeec4fd8cea8777 0x33aa1ddc84b10f6)) (q (w 0xc6443d484b8632 0x33bc1dd884b06e6 0x212e03a828c8777 0x30741dd82ad19a1) (w 0xe863e9889f0742 0x100a1ddc4b709b5 0x13c55d49fb8c72 0x334633980169577)))) (q (q (q (w 0x7fe146867103fd 0x334266bc2ef154d 0x19cc52e4cd18cd6 0x1ac41934a5d83ca) (w 0x188c4874ceb8d72 0x1ad41924ced90a6 0x157437f4325865a 0x33be32c8942865b)) (q (w 0x18ec34c80b50f31 0x2d661f834f1366 0x2bac1bf87a711f1 0x82c24b84990e2a) (w 0x242438e8851113e 0xd441a188130232 0x221c05a80990636 0x1b8c48440999556))) (q (q (w 0x22d404c89050c22 0x6c40d981b919de 0x9d41398013036e 0x125404d84590932) (w 0xbec07c832a8133 0x6de078878c8363 0x155441981990b75 0x124c24b844f0dee)) (q (w 0xea23d3c45708b2 0x18c45e648f986fe 0x33f6510890495d7 0x1cf267fc1bd1441) (w 0x34063b982bb0586 0x340e31b81f1187d 0x2b6a682c37b1299 0x11c2122c249048a))))) (q (q (q (q (w 0xdd437c44718cb2 0x21b4683c65915b7 0x342e161899e9a13 0x23d2686c2f7064d) (w 0x1c8447e80ef0aba 0x1be41b78833116a 0x115c22c844f0dee 0x2d1e5a388870cb2)) (q (w 0x26c5c989bd0449 0x1ab43188243048a 0x90e16d84990926 0x221a122c3950e29) (w 0x19645a38243168a 0x221a121cd0910a2 0xdbc45a80b506e6 0x241432c8a21037a))) (q (q (w 0x90c337890115d6 0x2d64a688511a12 0x2bc2121cadb10d9 0x90a575c89f05ee) (w 0x2bc632c82438cde 0x22d253cca791799 0x29e25a3c6591286 0x72c67e89010c46)) (q (w 0x1ab415b82df10da 0x2f36510890094f3 0x1964249849914f1 0x3bc2424a799202) (w 0x221c5f382210016 0x26c04881bd039e 0x1c744844091844e 0x2bc45a38a790137)))) (q (q (q (w 0x3b43c64485816a 0x15641e688330186 0x17ac2f786f70b8a 0x2cec47a809117d2) (w 0x115c22c844f11fa 0x1e9c47287e10912 0x125c24c82448123 0x24610e8090848b)) (q (w 0x6f40e78be7110d 0x24430885c10bd6 0x125424c862f0dd6 0x6f45f340918c26) (w 0x24144ce8a21110e 0x2bac48440918122 0x8043084489844e 0xbdc3d3c3270d8e))) (q (q (w 0x1c54371837f190a 0x125c24c84891212 0x24444f86db092a 0x240422c844f0cea) (w 0x2d4242869b0d32 0x2e82048c6590132 0x9dc33a40998dca 0x90c0488b46816b)) (q (w 0x91448440918cb2 0x7d43c6409b8136 0x26c45a424383c6 0x91655588868137) (w 0x1b8c642837f0f4d 0x242438e871515d6 0x125424b849905ee 0x121644f86db044e)))))) (q (q (q (q (q (w 0x22d2244c0e11065 0x144a04dc09b090a 0x26f40db44858aba 0xa420dbc34f01ba) (w 0x1ca24ac1eb004e 0x6dc122407383d6 0x214445a848511ea 0x2394355872111fa)) (q (w 0x18dc31d82e51202 0x126445a809b10a2 0x23d204dc0910926 0xdbc635883301de) (w 0x6de22b8459089e 0x26a122c20b0649 0xdbc1d441b7836e 0x5f60be8734890b))) (q (q (w 0x1aac38a82b711f1 0x124c24b84990e36 0x125e47e89090122 0x125a34cc71b1211) (w 0x6de0db809b06de 0x258a24bc1cf0629 0x2b04443469b86fe 0x29ca04dc09b036e)) (q (w 0x82411d41b78dda 0x24043308bcc8f4f 0x21b46328c73120a 0x3940de82430f1a) (w 0xc041a3831b01aa 0x90e55588870932 0x12123c6c1090679 0xe0416f88b5056e)))) (q (q (q (w 0x90c44f82df116a 0x24424984990d52 0x122444342438136 0x1164227855d15aa) (w 0x38c419448588ae 0x1164227848511ea 0x23f4121886d08ae 0x24404d86a50d32)) (q (w 0x13f2121c4990926 0x1a6435244858d92 0x24424984990136 0x5ec1bd83ae8913) (w 0x1a234cc86d056e 0x221c41980ef161e 0xb941de8851149e 0x113c4368699116a))) (q (q (w 0x23f4409845708b2 0x22d41b78bee877b 0x23f440982b705be 0x1a943548489077a) (w 0x126424980910136 0x3dc27840918486 0x90e0d982208137 0x9521dec1010e4d)) (q (w 0x1d840ec444f80ce 0x251c3c14005800a 0x11663c0840a88af 0x169a244c3810751) (w 0x24a2249c5a308ce 0x153c36944998a52 0x2e405f825c8a9f 0x271c51d8cb28d33))))) (q (q (q (q (w 0xb427247618ba2 0x1d8631687608fc3 0x218a409c3791051 0x322a428c37906fa) (w 0x283202dc05b07ea 0x24da1fac5d10cde 0x24404e486d8122 0x22060488880813b)) (q (w 0x289a443c09112ed 0x24459a489f8122 0x239604889ea916b 0x27ba2d6c0910b59) (w 0x24457148f58122 0x23f604889c491f3 0x5a480c09115e5 0x24455140178122))) (q (q (w 0x560488014920b 0x2e92006c0910019 0x2445d649098122 0x25de0488b38926f) (w 0x21aa4cec09117c1 0x24460e486b8122 0x27ae0488b98938b 0x2892350c0910d41)) (q (w 0x24451c49ef8122 0x289e0488cb4944b 0xb8a185c0910615 0x24466e42e38122) (w 0x28ee0488ca69473 0x33420ffc09103fd 0x2444df4a738122 0x126626384988123)))) (q (q (q (w 0x15fe2d485430afd 0x242a4dfc6810c11 0x6bc1104a798dba 0x2a8e0ab81268443) (w 0x2732571c86d0b71 0x1a1404e49cd9812 0x1c4c388859115d7 0x5c3ca4af191f2)) (q (w 0x242c2088ad095e7 0x2cd605d82ea961f 0x2ce6340862f0d49 0x3012587cb0f1221) (w 0x18bc62c4b478d02 0x2e6638e84110d02 0x1ee25d0c5d50da5 0x2e9600a8017001a))) (q (q (w 0x2eb600a801707a9 0x2f361ff83fd08c2 0x23b20fec00d03f9 0x24525f0c6270c46) (w 0x625f4c91f1732 0x302600a800d002e 0x3400a80170f75 0x321629585bc983b)) (q (w 0x17d263bc30918ed 0x11ac20f4c8b979a 0x183464e8c7688d7 0x209a64ec6cf0432) (w 0x1b6448c4ca78742 0x5545e04cb38dae 0x310e1868c429783 0x32d631886810c15))))))) (q (q (q (q (q (q (w 0x1f9630887e50c11 0xc423b3c51d0ecd 0x8645474cd19886 0x17c04e4a8f869a) (w 0x33762ba871480bf 0x279a67ec37f0cee 0x23e447249e78422 0x23e45954d099942)) (q (w 0x2fc3534d0f813a 0x63c4be4d118d4a 0x1a2c3f2418f85c2 0x1a2e435893085c3) (w 0x3400a80170f61 0x1f9600a880c8f63 0x25f6378858d0e1d 0x10923b7c6310edd))) (q (q (w 0x62404e4d138936 0x7e42fb4d158336 0x163438c4d1787fe 0x164404e4d198de2) (w 0x1b0e37786c29a37 0x277a68ec21905c5 0x31dc19e4d1f821a 0xd3410c8a8f12b2)) (q (w 0x1bbc378801692b3 0x3400b87e4951f 0x31de01685f48fcb 0x224a68dcd1b0e25) (w 0x30d43914d219556 0x34c06f87c28e47 0xdac1b6885e986b 0x34961bc88429a47)))) (q (q (q (w 0x13f2693c36f18d5 0x38c61a4d298b2a 0xe456b87ea986b 0x12345c74d2b806a) (w 0x34b606f87d8971f 0xa42697c2bf0751 0x2b044124d31916a 0x17e01d805e9a67)) (q (w 0x20ba69acac11115 0x28458c4d378812 0x17f62fe86bc9a73 0x20d2698c66f1a61) (w 0x38441c4d3b81d2 0x2e565ca87b49a7b 0x34fe41680df1051 0x350606f80d31059))) (q (q (w 0x9526a1c0e1106d 0x2b044464d4590d6 0x77c0f780189a8f 0x35261b5882483df) (w 0x95416582d90139 0x2b044604d4b83ba 0x353e3d786789a9b 0x169a6a8ca8d16f5)) (q (w 0x38c4124d538156 0x38c4144d559112 0xddc4bf4d57916e 0xfdc31a843692ff) (w 0x333e2e18cce9ab3 0x334643e82f119a1 0x222269ecd3d1119 0x9840dd4d5b9582))))) (q (q (q (q (w 0x18b44e389da8377 0x26e24e3c2190dd6 0x7c418d49db87c6 0x2eee0ba8bba9abb) (w 0x2c0a6afc2b7075d 0x10bc20a4d618aba 0x7ec0f387a4885f 0x21d41f188689ac7)) (q (w 0x359e1f585ec9acb 0x5f26a9c0a71aa5 0x1b14658417d82ea 0x79c0fd87b89963) (w 0x359e0e88d669ad3 0x26d26b5c20b16c5 0x18743028983080e 0x12f408249b58416))) (q (q (w 0x10245f14d6d8972 0x32fa284c5090c3e 0xd4c6ae4be383da 0x354072882c9abb) (w 0x185454f4d6f937a 0x35c61bd8c6a953f 0x35ba6b9c37912a1 0x53c58c4d6f86a6)) (q (w 0x13e027872c9aeb 0x26f406a80e50f51 0xaf45204d7786a6 0x2ee46858ae49af3) (w 0x34045724d7b9296 0x34061628d7895cb 0x2052572c94b15c9 0x2faa6bcc5231626)))) (q (q (q (w 0x2fae37d83110ab6 0x35f6100804304b1 0x49a5f5cbb917d5 0x2ee46854bff97fe) (w 0x35fe14e86009a17 0x24ea346c2af0d19 0x3606180893b868a 0x2fc26c1c26106d1)) (q (w 0x32a46a24bf1868a 0xd144de8c309a8b 0x361e15789649b0b 0x1bda6c4c65f0ded) (w 0x189c11e4d8b8cb6 0x45427b4d8d80a2 0x7e46984d8f899e 0x36460a382909a63))) (q (q (w 0x100a3a5c0350e95 0x79c50044038052 0xaec0b88d0a9403 0x15842ad8a590756) (w 0x1bac5494d938df6 0x358e0f88d629527 0x140e25c85031789 0x36561e783d30bfd)) (q (w 0x209a696c0d31a59 0x320404e4d9781c2 0x95a640c63b10d6 0x18ec4358c81042a) (w 0x366e028823a9b33 0x2c62605c1711815 0x3ac3dd4b1982a6 0x540068af28f77)))))) (q (q (q (q (q (w 0x4fc3a1875695e7 0x1d5e32c86a48e87 0x3622526c6ed1499 0xcc69c4d898ac2) (w 0x34e63d683288067 0x367601e81170139 0x9526cfc2f50621 0xc046124da180ba)) (q (w 0x90e1558242984b 0x25f2155c6e30d85 0x1b9468c46c38dca 0x34662cc8d7892fb) (w 0x34b26bcc6ed1b1d 0x175452e4d8f81c2 0xfd631483f494bb 0x2e3a552c6dd1549))) (q (q (w 0x1b742814b8f8072 0x28e638e8a388a07 0x327202dc63300b5 0x1bac68e46338d8a) (w 0x34261a68d08993b 0x35aa68ec0111a95 0x1c69846198c32 0x352e1a38b929a63)) (q (w 0x2562034c22700d1 0x1b9c57849598c5a 0xcfe1e9833e95e3 0x14225fec22717f9) (w 0x32846a245098dba 0x29c628a8a709a8b 0x342a6b5c37b1af5 0x1b9c6844d0b86f6)))) (q (q (q (w 0x186636f86189a13 0x2d0a4acc6eb12b1 0x1b7c4da4b438c42 0x2fae1be8bea936b) (w 0x2c62685c2bb1a15 0x2c661d583a9014e 0x2f3a63bcc7716d9 0x280a6bdc00d002e)) (q (w 0x4ec6c14a03868a 0x360e32f85e88277 0xde01c80370c05 0x1b526d1c0e11079) (w 0x3744064da588de 0x1240274da781e2 0x36a601783d4809f 0x30026d5c3e70841))) (q (q (w 0x13aa6d6c4a90ce2 0x1eda25fc543097e 0x1f846444daf81e2 0x3fc5c48aa68fc3) (w 0x19042e485fe9713 0x7361bc81cc9913 0x19b42f84c0b9816 0x1cec3c884a29b63)) (q (w 0x198c32e878e8947 0x17e26dac5591b67 0xbdc5534db78cda 0x1b342ec87e09b73) (w 0x2e401080649b77 0x36f61fb843b086e 0x2ab26dfc5610f09 0xc9c194820f041a))))) (q (q (q (q (w 0xc041a381b69b83 0x3c003880c836f 0x371631d86ac9b87 0x21ea625c55b1895) (w 0x10444454d979b2e 0xfcc6db4dc79122 0x23240e18a449b6f 0x74c18a48c98e56)) (q (w 0x17ca6e4c8c9148b 0x11fc2014995932a 0x33e437a84de8807 0x17a267cc62107c6) (w 0x312c19f85ed16c2 0x36661a28d9896c3 0x27da6e5c0610181 0x15d44334dcd8e36))) (q (q (w 0x158432f86fe9b9f 0x37463598c69133e 0x158437fc6630dfd 0x233c3f5899e9ba7) (w 0x2f3e0758bce8fd7 0x372a6eac6d913b9 0x19c44b24dcb90d6 0x22d404e8b9700de)) (q (w 0x375e3e986850cfe 0x267a6e6c37f1b99 0x30ee5dc8d0b1876 0x1c4463e858b1bad) (w 0x2726ebc71b0e26 0x51c037801702da 0x19ec08e826f04da 0x3641458291028a)))) (q (q (q (w 0x7a416d8c1f0636 0xc6a08ec8270fa6 0x1b1408e835b19aa 0x158461d88611bae) (w 0x2ec444e88270cb2 0xe0435986f90df6 0x34ac1b78383070a 0xe8c08f8dcd161a)) (q (w 0x22920a2c51d06fe 0x5140b6c3811a4e 0x1c442c58aea828b 0x287a33dc71b0e26) (w 0x162c50b809d01ee 0x287e37387130aea 0x14f4685863b1091 0x27c0348b5b1282))) (q (q (w 0x20ec1f9882e95d7 0x20cc6e88503090e 0x2bc4158837107a 0x27c26a8aeb032e) (w 0x1c6c15b86af0d66 0x277447b4aeb8966 0x1c46e54c1f891a 0x33560468c1d10aa)) (q (w 0xf744208dad175d 0xcec3238c3b068a 0x285c6ea80f7079e 0xc04592851d19aa) (w 0x33560b786b30966 0x20dc4108bf1142d 0x1a45ad853d19aa 0x307c57583af02de)))))))))) (q (q (q (q (q (w 0x1be42aa85610cb2 0x19fc6598d2b0df6 0x1c4463e85750d02 0x1c6c33d89f70e26) (w 0x2c9428e84d5023e 0x2bae1b786e70602 0x30c25adc1f71b21 0x36425f8c34514be)) (q (w 0xb140348dd117b6 0x135415b8bf110ae 0x20e43f788d311f6 0x2fc442b4cb390e6) (w 0x32cc1d7816f00d2 0x23ec46987ef1876 0x15542ae85610cb2 0x47c35986fb0df2))) (q (q (w 0x2fc61b786e709aa 0x5141c1838515d6 0x4543d4414586fe 0xd1452f8a0300e6) (w 0x2492501c6ed0602 0xb140348dd116b6 0x135415b8a0310ba 0x155446f89070ff6)) (q (w 0xdbc37c86590df6 0xb6c5014aeb907e 0xebc0b7806910ba 0x155441f84d515d6) (w 0xdbc37c86590df6 0x2bae05181289407 0x2f225adc2271282 0x1cc432186bd0eca)))) (q (q (q (w 0x21741628bd31a02 0x241c3fd83af16b6 0x24ec42e4b5b91be 0x1b645ad816f00d2) (w 0x21e4501891b0972 0x1be42aa85611876 0x135408f86b30df6 0x237c48387fb0a3a)) (q (w 0xe04455830106de 0x51449dc383070a 0x27d42e6414586fe 0x17362c386bf0d92) (w 0x27d6436856f12bd 0x1c542dd868510d9 0x1aac336863c9407 0x21b4152821f08ee))) (q (q (w 0x15bc254853d0b7e 0x19c445a884a96b7 0x12a42b78a029097 0x1a0401e85cc9793) (w 0x1c6c2c387151792 0x1bc45cb882719ab 0x22d43554d018dde 0x162c38288611b23)) (q (w 0x1be45e48c3b0cb2 0x118c25488270d66 0x22743e988970fa2 0xe0c1c28381172e) (w 0x1bc41bf871b06de 0x1526e6c1450dde 0x3dc228806d180e 0x161c38a86810b9a))))) (q (q (q (w 0x280a02ac4b30e36 0x154036c83315fa 0x1afc1a28a5f10d6 0x45408b86ef0de2) (w 0x1a042e68d9d0966 0x1c6c2c387150d0a 0x1d140b78cac80ab 0x17842aa86430b76)) (q (w 0x187437c86b30df6 0x20c4410883d0dae 0x139c2318cd50f82 0x1a042e680f70cee) (w 0x147438d85870e2a 0x27c259805500da 0x1a1434085cd1b3a 0x1bbc37885870e2a))) (w 0x1c6c3658b250a3a 0xdb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,70125077104573321095487640),(18,1026937276964839561),(25,29017097570010325697363977),(27,531481937547378695),(39,1582208708279871308746537518120969),(41,9740205143287027277828),(42,2843686693697941642751195305603660256186433561),(44,8560248627436069265541),(45,69823436044571310682349701),(47,905319193217540233),(50,756688309946753156),(51,900803498022609028),(52,990908476992716841),(54,2843686693697941642751195305225317202738266137),(57,8707655931444424056965),(61,4482927558662444386088048768786577),(62,48384216432659),(63,35738154844191),(68,14942214005766452543494),(72,869292046204256390),(76,633902377437122862257838407832),(77,5571448186699267104838),(78,95668115996806),(84,8707732492637753811089),(90,1067481769849749549),(122,517490372219237601657057779737),(125,14610172621787207172102),(130,10256777031044749778962),(131,10256777044239291965458),(133,9076798002144061104275),(140,819742003801809042),(141,963857191877664914),(142,321263943251653487677540279774496095928374),(154,869295345141883030),(157,94018646556722),(161,66498963674460246062112908),(162,9224187235120936640537),(166,127008962420909),(176,9445881484811621900447),(182,1008906377793904703),(190,123616244075262640916799494),(191,193137990638882247014325813254),(199,905318643394617489),(214,55528491655203),(216,531454995149824019),(219,968378385771700377),(221,8338730053320861573163),(230,14647012067838475444230),(247,8264956589474239889504),(254,579421832369809290518511001762),(255,65893098789592479042961548),(257,64877964705827),(272,819750800968704165),(273,1035923583082487970),(274,1035927981531652258),(276,292180447668748317349927657494),(289,100067035119783),(290,463904850170945558),(305,32989040205869),(306,53332220239957),(307,1153061708313116735),(308,99516675235924),(322,1062975419295498403),(323,584376917368210758811641995396),(333,4353900032388126613551),(340,1076457628526428294),(341,1153061708111863998),(355,16118471640268922344028140709901107206),(368,631423777496863933121885970598),(369,609124836751509062139663032454),(383,126455985225830),(389,75566940577960761782354100),(402,34088551759894),(406,59380138156092),(411,855785096552431766),(415,250093812170447533423001124868),(455,1153027619090071615),(464,106115087179830),(477,116004651466837),(478,973047167450103448657668915204),(485,89070240825411),(486,2150185509078721673959301611405318),(488,25692736069540179337207812),(490,887298196832829572),(491,109412279795844),(492,950348591616016516),(493,1022406185653944452),(496,1582191373794627758048966672064521),(498,414379549934559237),(502,11953868503918762827780),(503,396339308874874885),(506,1040457422299799725),(512,1026937276964864197),(513,116561655931021),(514,1026937276964839556),(517,179226167279687),(518,179227241021511),(519,179227241136199),(521,14362935495),(522,15436677319),(523,15436792007),(534,74357535088955371766227094),(535,128108541304969),(545,436899747295649815),(548,954857684640112681),(550,14942340130748496445506),(551,4056937535863762914958918949142660),(552,923326993851793540),(555,12064467880474358890500),(556,218258830065735),(557,986377388634980484),(558,1058434982672908420),(560,128657491853447),(565,31435502800738821360656454),(566,15302295652),(568,15905234989),(570,1153052361323290800),(571,1153052362061488304),(578,9261373532570748764310),(580,35738154885168),(585,436900846807654432),(586,1062946280693899397),(587,55529364168745),(588,1031445275377049801),(592,1513254010118275088),(593,237708971168674583382570696710),(597,1153052360249286801),(602,1008921229187940496),(607,4353850486194484994118),(610,14647120165776485146642),(617,981902380739747986),(634,999917878962077846),(637,108308070064213),(641,463922444504834121),(644,31133418946813199529615398),(649,454916894853079113),(651,436900846605959193),(679,9076816020391130185906),(683,53332421574741),(689,531485786106380338),(702,1576312652513886238),(703,866587347456169585243265957918),(713,1008928926708973726),(714,1144037465621479582),(715,1144036915530088606),(726,9408852909017017884806),(742,633902378396416609984217333910),(743,15053020601789300105250),(747,1148547113166889158),(750,1053968771944571042),(752,47152018080079915230937104),(753,50583374045209),(766,4353931557584444645426),(773,1071984270166769830),(775,8781690628810659405990),(780,495452590638030889),(793,70126220762173494709846185),(803,47834460618777),(805,7268832405645096435844),(806,900819442149245000),(807,633895425966095133300089233584),(809,71635348849802178288959628),(810,131403317862562),(818,77380624392205597028302920),(828,201218077835310),(829,77078245480478680806457478),(835,1148547663124029610),(836,77380661420849021597499567),(837,69822255308815611099938950),(838,1144045712696983723),(844,8560230603689764896913),(845,860240859504279577),(848,77077618052466853973205126),(857,6107603004),(865,1153061708313092311),(874,18112557052575425572994001182780538898),(889,76775866145343021606027396),(895,50582702751789),(906,1153061708313116862),(907,62870636635070971071570060),(913,2211005499581961129515869285007383),(914,14352044320389790793794),(915,14499438098204019703812),(916,262472305979671137239970709570),(917,14647012050793696116740),(918,1582191373794258791636246970105860),(919,14794766178158820032578),(920,14610172612439680614406),(921,2150187987981889525463080228667396),(922,15089787958356128956422),(924,1044961019779457187),(925,14351918195407746891782),(926,14462598659850004201478),(927,14757800630218742456338),(928,14794640053176776130566),(929,1301589772346810386),(932,3252503),(933,212949262803023434589264822288),(934,499956736397221924),(935,3984965149813753159748),(936,3219739),(937,14955397134052089004023860286562893830),(938,1044961020786155693),(939,1153052362061512813),(941,1153061708850094302),(943,3252517),(944,4990044760014843469300282594361490),(945,3350821),(946,64877763403795),(947,116561655046169),(948,2150158261098418866108090116431890),(950,69823915659915026832359586),(951,9445804952208480247977),(953,14499618272979467206722),(954,64874877280281),(955,89070240825351),(956,1144013822027341956),(957,3285317),(960,3252551),(962,269902968788186869195566759980),(963,89070240825423),(964,14610298737421724516418),(965,31435318265738591692202009),(966,74355727132375418844422291),(967,15053020595190753755202),(969,468429893160771625),(970,900808995714924616),(971,774708206148550700),(972,1153027619828375712),(973,17115392654439071734985798684571410457),(974,3837386668332997222408),(978,756693807639068712),(979,3837386664484639416328),(980,139648849559684),(981,8707894651363544965293),(982,14499438109751106387972),(984,1053967671761666148),(986,9076622342513851834518),(987,89070912028804),(988,1035916984536039526),(989,7896021704151221289046),(993,954852191243370580),(997,819743653069250706),(1004,810737003167514676),(1006,126456052408487),(1008,66498890031626628634001542),(1010,1053962173263577112),(1012,4990007617582793082266803685818393),(1013,4340698125673790103975380327317520),(1030,729666712316706840),(1033,105563585749045),(1046,864780198695960640),(1049,128657491853468),(1061,7563944286425544106118),(1064,105564659490869),(1075,423386199433338905),(1077,97318121750662),(1078,1013405584475791494),(1088,631419546219453162339865665670),(1091,633902376256387104910263689350),(1100,108312365498509),(1103,106114751643782),(1111,1053962173800874068),(1114,97318390186118),(1122,1026913084486623269),(1123,212947450041573385342862540804),(1124,119988322805685195720671236),(1126,7416383839136856023180),(1128,67103352950441143751065734),(1130,109961364119641),(1132,117661167190105),(1134,139651399745625),(1136,7895936130260004798553),(1138,609123930057148854766536884358),(1146,1148524020670529670),(1148,1148522920622030982),(1150,105015240040582),(1152,869299743725060230),(1154,869292046472691846),(1156,77378373727311667429376134),(1172,8449599696438547857609),(1173,117657945514073),(1174,3468384250457521315862),(1175,4058752127206357917737),(1176,8523224525002375504008),(1177,7379512873936181411912),(1178,900820541996081253),(1179,9445602261084834889862),(1180,9445881521099733590183),(1181,76773800123475228384288793),(1182,584378126958095135251296002188),(1183,117111411384392),(1184,193133457167108237248782532614),(1185,884801),(1186,9445602257235738886297),(1187,15089733908562725355524),(1188,97311141642300),(1189,436884902009823263),(1190,1941564),(1191,2150158270771006118228631549427716),(1192,4026982453),(1193,9076798003793328914582),(1194,4026966052),(1195,77379960349964539169898641),(1196,8523427186985137283222),(1197,486445391383207977),(1198,74356833937021490886369432),(1199,9445746397716004733073),(1200,77379960349964539975245969),(1201,436884902144081945),(1202,8707917141872414662796),(1203,491573),(1204,454896551404675113),(1205,8560118005452541993105),(1206,9445602261633785372817),(1207,35667370430758769427931209),(1208,463904850171019305),(1209,9445881512850846253229),(1210,1153027620231028896),(1211,77077323026163812831330438),(1212,3286111874179291240596150509764612),(1213,55528894382125),(1214,1148548761561784510),(1215,35737685041193),(1216,1810540),(1217,4058752127205888016406),(1218,9445602264932320272537),(1219,72241767348670681707782182),(1220,126457260343401),(1221,9076798002144061595846),(1222,129208120172745),(1223,9445777926758532939921),(1224,35667370430758769427669033),(1225,9076798002144061595798),(1226,71335183677961896250147016),(1227,9076870067985375895718),(1228,463901001410486308),(1229,9076770979996407218326),(1230,584378428746742609997659922589),(1231,2150158270771006118235229424582662),(1232,9445804950007913652393),(1233,8449514108801221181593),(1234,833265447134036008),(1235,1049449226176331828),(1236,8412440461270913384512),(1237,33249297426088779860983830),(1238,954858789118541908),(1239,8412530542063915925548),(1240,97318120980524),(1241,7121258459103539544200),(1242,67103352950386161659338793),(1243,990910679707459780),(1244,5839167556),(1245,101167217803427),(1246,101167217844387),(1247,9408947490659057287334),(1248,7268485587786690797638),(1249,1148545463832297670),(1250,869290396399935622),(1251,69823915515782244624121992),(1252,3691421732),(1253,574469467638996418572978274436),(1254,77380661420819881116754054),(1255,56631627382820),(1256,9076626847213192241302),(1257,8560320698775009566884),(1258,6778486829),(1259,8523368657784919367830),(1260,982954919263072627079889969158),(1261,55531176370249),(1262,4353854988144777797702),(1263,9408668240540568117398),(1264,101167217877155),(1265,1062977070912282820),(1266,9408812373323179147414),(1267,70126146975197199200444552),(1268,1031425481348817032),(1269,631421359829687627806932320390),(1270,8560118009301034098824),(1271,633902378359527612239668691078),(1272,77379554481080115515695264),(1273,53332220223556),(1274,633893310382745725958129590406),(1275,9445881521098324631742),(1276,869299194036560032),(1277,70428378556213192811683972),(1278,9408708773487305965718),(1279,7416419876731041923208),(1280,1062977070777671843),(1281,5192928275965131871068592983482502),(1282,434212),(1283,1044961020786090148),(1284,1044961020786090153),(1285,8560320691627378450601),(1286,8707908163813708046537),(1287,9445881511201578803369),(1288,396363501016678453),(1289,3726625148993857298457),(1290,3837319124235667931153),(1291,51682885672982),(1292,499958389490360388),(1293,35738288791561),(1294,12949965645805820968966),(1295,348491517940566162141269175716465508802645),(1296,59380540940324),(1297,4362510372),(1298,633883637574137179581516587142),(1299,532372554352735999789439778950),(1300,980477830959744093445263982598),(1301,9445881511203122495678),(1302,77078097843478997297979561),(1303,129208187396292),(1304,1004356049123803168),(1305,7248289837),(1306,88515048620092),(1307,74356907868128918665347224),(1308,1148524020200898694),(1309,77380661164109754017226886),(1310,1040457422299799716),(1311,8449599696438547857613),(1312,76770700660638330011238416),(1313,9445602264932320223377),(1314,32988905971717),(1315,3800358072196287201288),(1316,100063477383175),(1317,1040457422434017446),(1318,7932928714643804045465),(1319,3557138473),(1320,40134926082070),(1321,15704875175),(1322,1040435979809480854),(1323,8707786537483153735837),(1324,35738289045549),(1325,3837138964855463813125),(1326,1031441426414936227),(1327,9076653869361651851427),(1328,9445795929614049476777),(1329,455615133428830169469295992983),(1330,3984965149811873849380),(1331,11073495093),(1332,8707903660214080315556),(1333,6161744005855139651654),(1334,396356902134743065),(1335,382846103252631577),(1336,1031448570488430677),(1337,1067479020399337635),(1338,454914145805574217),(1339,3837377679278167588900),(1340,963886876476629076),(1341,3579096243397449687062),(1342,7969961829224420925593),(1343,414379550068875332),(1344,17047142519),(1345,968375087236694163),(1346,17047134361),(1347,56629211357225),(1348,129757876101284),(1349,1031430429688086697),(1350,125909249663177),(1351,140204578537635),(1352,128654538793107),(1353,8523251547150365376681),(1354,9445795942808457650352),(1355,122610177499282),(1356,55529699713065),(1357,17047396533),(1358,292766964148150304),(1359,531485236082286662),(1360,1153051260939010159),(1361,3246910701343672049672),(1362,463926292795432998),(1363,391847256133091353),(1364,53332018634788),(1365,53),(1366,1582191373794443236556237485244420),(1367,30240126902308),(1368,53332220223570),(1369,255045572327589054522597621764),(1370,9261121310098747441318),(1371,753717),(1372,753729),(1373,31435650374687562276347921),(1374,1112510068736827588),(1375,4362510386),(1376,532533),(1377,396347005456244744),(1378,70125113957525223174881433),(1379,860279345967980594),(1380,4353868500592994476102),(1381,905324691513983121),(1382,1144045712361414830),(1383,436884902009708561),(1384,140203236565190),(1385,9445602261633785397393),(1386,6174449709),(1387,4353827965997123420182),(1388,1810485),(1389,884781),(1390,129208187396260),(1391,129207985578148),(1392,65289927187904618030112904),(1393,633893310382813303043425280134),(1394,144295842289536806560234485352461299458054),(1395,119687567288492211101597762),(1396,14610298741270015131708),(1397,396343707391172625),(1398,6510305340),(1399,860244157367992361),(1400,77380661420831975677231238),(1401,1053962173263970376),(1402,8560284664479895593158),(1403,5571448186699267104850),(1404,74355948497810652570968233),(1405,1062975419295539364),(1406,1810492),(1407,4353922549285678260274),(1408,71335183677927803335671893),(1409,50583374045252),(1410,1153027620231053345),(1411,9445881510651823202480),(1412,1013416031379914912),(1413,1013416031379890336),(1414,14362787959),(1415,77077470564091997629104212),(1416,463904850171043881),(1417,123155503587413),(1418,1941596),(1419,8523395679932774949014),(1420,1947346554134476421422183438548998),(1421,7969885235041178214486),(1422,9408902454662783312048),(1423,633883637500336694137533497496),(1424,8412471985915394564120),(1425,8191327264457341984921),(1426,104465887019143),(1427,14831493165),(1428,2109588495269298967992738181750792),(1429,7932955736791659724959),(1430,117657945448533),(1431,9445602264933259804825),(1432,6510256181),(1433,35667112104275346490728470),(1434,7084346957107568115873),(1435,450613),(1436,9445881513402145833161),(1437,7248552021),(1438,9445881507354093740233),(1439,486445941139071012),(1440,8449410519962276364451),(1441,486444290798067748),(1442,884789),(1443,1148555359436939479),(1444,31435797948646749693878342),(1445,1058471818326024355),(1446,3837386668332527419400),(1447,15905595477),(1448,6789181034780523896965),(1449,35666780062882019517325337),(1450,9408902454662380519569),(1451,1112518865702125732),(1452,4353823444802960932889),(1453,23386680292262763213523115533876678545487523152006),(1454,8781695141208057897161),(1455,3800421139085892444185),(1456,1159776239023060614091099775593485391796158468),(1457,4353927054535982620710),(1458,9408708773487305949344),(1459,6174728277),(1460,554626153516774707917492453380),(1461,1026943871617933408),(1462,70126147164364328548991108),(1463,3763523139640452431888),(1464,3837170490052855488520),(1465,1582191373794258791633498526580740),(1466,8560118005452542083217),(1467,35738289020969),(1468,1053962173263740972),(1469,1053962173263904832),(1470,1053962173263806516),(1471,50583441154067),(1472,3025513753557407571987),(1473,3837107435809445978117),(1474,436897545118228497),(1475,3837377679278167629860),(1476,35666558697440188184322073),(1477,4353895527687310065702),(1478,463926291654434857),(1479,3763460089245669244944),(1480,463926292661215268),(1481,101167352160420),(1482,4990042272649342409390900605296790),(1483,1053962173263822902),(1484,9408879927316784357544),(1485,117658348617879),(1486,74356833941526190629372056),(1487,262470492148165809933201719312),(1488,9224480048271284650147),(1489,3800421132487614603289),(1490,1053968771273293926),(1491,40878588658345829868817308748528033828),(1492,1765463836863447070),(1493,1062976521022054601),(1494,8634058123378244501636),(1495,1053962173263708200),(1496,12214779971),(1497,237708063957665923211175526406),(1498,262472003637517751443241058334),(1499,35738154819625),(1500,7181140013),(1501,53330676514847),(1502,35738154688537),(1503,88516591820808),(1504,405371249087438871),(1505,973052910733338980513516994626),(1506,35667112131297494145056841),(1507,490942942824538189),(1508,633902377437149878357507416198),(1509,53332220174368),(1510,1053968221517553861),(1511,619044375259119521631315312774),(1512,75566055071195379098968221),(1513,396339309344661509),(1514,48380659310599),(1515,4353900032386247475235),(1516,3837251552646923583513),(1517,8264956587270854148140),(1518,35667370430758767548620841),(1519,468400752277372933),(1520,125357748199465),(1521,9113754549483296104617),(1522,396351403972616217),(1523,106115154485412),(1524,631417127297902764157481779286),(1525,210473383536199497921094270980),(1526,100067638698036),(1527,436884902009765913),(1528,42373686095867941385779884365533397017),(1529,9445746397716005068960),(1530,9445746397716005101728),(1531,3837125451857222836232),(1532,1062975421308764229),(1533,1148524020133961894),(1534,8302025744397821542441),(1535,29319919509874975954878481),(1536,71334740861516989100040349),(1537,1153061709118496927),(1538,1148555359906701527),(1540,1053965472738410592),(1541,1582191376817016094061834648363014),(1542,127008962355369),(1543,19607695129203419520865495694713159684),(1544,3837170491702391414819),(1545,65965048824849939653355528919397318662),(1546,35737148137504),(1547,1148542164492017842),(1548,77380661308244735919988896),(1549,564532698138107373520033136656),(1550,1053962173935091798),(1551,7895737939986670592079),(1552,1108014716520554662),(1553,50583642505301),(1554,99517815881782),(1555,53332488683599),(1556,125906229436460),(1557,1031425481885761580),(1558,1031430429822328876),(1559,31435318297265438485454873),(1560,123157450342496),(1561,3579064697305511960584),(1562,89070979194964),(1563,141302545809504),(1564,17247764559),(1565,122514613606123307386546678427445190926342),(1566,292766963879583761),(1567,8560158544446459527332),(1568,74356059205296692592320662),(1569,12885401653),(1570,17248559200),(1571,999917328065290387),(1572,292185285143085369019565654038),(1573,50033685340228),(1574,141301472034900),(1575,396343706921345032),(1576,56629010030633),(1577,982954919004746136508650536964),(1578,3837377668281373466660),(1579,14905257468874591666192),(1580,633902377916810274564417790120),(1581,14228553812),(1582,9445881521098727104687),(1583,9445881521098995540151),(1584,12080840728),(1585,3837377679278167367685),(1586,1071984270166646947),(1587,3578961117263801163801),(1588,7181475900),(1589,6510256188),(1590,1148524020201087152),(1591,1058442681066487971),(1592,77077212341178725563400278),(1593,125906430894243),(1594,436889298781077529),(1595,8560320698774942449828),(1596,64874877411369),(1597,7969822190145161576581),(1598,9445881518899301408958),(1599,436889300391763993),(1600,60755311621173496046141574),(1601,70125113957525223174865049),(1602,77379554490086765215948960),(1603,1148555360443310255),(1604,4353922552585689817158),(1605,70730720768154582065520804),(1606,6778527789),(1607,7084364964908001017920),(1608,1144013822497169554),(1609,9445777915215808602288),(1610,70126146975193350909526149),(1611,8449514110450958409861),(1612,12081004605),(1613,8449545644995675234437),(1614,69822587350213336656715910),(1615,9408668240540568248489),(1616,1107986675685277831),(1617,7785341243557791547526),(1618,75566165760667020611002522),(1619,12953501750),(1620,9076626847213796245663),(1621,14610276223271878279228),(1623,9076870068535265927331),(1624,999917878962077875),(1625,12354783058668362690850928292397718164578406728361691840872478),(1626,1148544911861424294),(1627,959365687549337652),(1628,824257699868868660),(1629,454911946580967497),(1630,1040457421293019305),(1631,1112518865903722660),(1632,486445391383437348),(1633,53332018733109),(1634,139653681987788),(1635,1144024263427809351),(1636,941344691298836612),(1637,74659729681894429093560452),(1638,55531847393340),(1639,56631627194409),(1640,12886376512),(1641,1941725),(1642,77078282279385739499651229),(1643,391847256133115929),(1644,6778429485),(1645,9445881518899435651262),(1646,1153061708312854623),(1647,13540261456164526620678),(1648,3579064689608527888401),(1649,434226),(1650,6510256173),(1651,7248511021),(1652,1148547112495489214),(1653,54429986775078),(1654,1026937274548166740),(1655,1941569),(1656,1148553157863170223),(1657,55531847458861),(1658,6494042138999314997388),(1659,3557138458),(1660,454911946580893757),(1661,59380406591561),(1662,1153061699789250623),(1663,90716957892709),(1664,77078282279385738492952630),(1665,1031430429688012966),(1666,15905333293),(1667,1941549),(1668,9408663734191557648528),(1669,1825610005946804693134737693458438),(1670,64875347238950),(1671,631414406587574302241830600838),(1672,1153052362330144913),(1673,7711207445555250233352),(1674,869290396399902854),(1675,8707894651364685750405),(1676,116558433886297),(1677,5192928283521803664847668568522886),(1678,55616971036922052972101768),(1679,9408668240540568117401),(1680,2080948),(1681,98967589756989),(1682,810740296265998376),(1683,6510256193),(1684,5152341173534742342002605238239382),(1685,963835197349601287),(1686,810737003905884212),(1687,292768064666443817),(1688,1031419433027993733),(1689,12080873537),(1690,117659824472129),(1691,900805694293991495),(1692,973056536625236998775969464324),(1693,99516272549972),(1694,123155570753588),(1695,864780199165837376),(1696,864780199434330176),(1697,117659892129878),(1698,609122116668419432823647404168),(1699,123157382692929),(1700,98966516015165),(1701,100617461989529),(1702,17047224373),(1703,215511728996398),(1704,70730610074174941738565696),(1705,436900846807425041),(1706,98966314844212),(1707,105563384610880),(1708,8449581680390435315910),(1709,116560312827969),(1710,1031423832416919705),(1711,97311141625888),(1712,53332153114692),(1713,1031423831544315944),(1714,8412616112100734443564),(1715,3837377684775725506565),(1716,8486533697737938059366),(1717,16118715058898051763651798642194751494),(1718,10256772556582583205911),(1719,864790645600100416),(1720,53332018733101),(1721,4362526773),(1722,237708063293524584814203764742),(1723,139650124816537),(1724,999917878961954963),(1725,619044377214654560520776073350),(1726,8560081976655387877385),(1727,35667370430758769427734575),(1728,100617462063273),(1729,468429893161033796),(1730,1008906933993021536),(1731,72242025639115965536231564),(1732,6778691661),(1733,7181475932),(1734,328789163828871193),(1735,89070979194932),(1736,77380034168479225807618182),(1737,1724197954906194884985529512960006),(1738,531485236149411907),(1739,100065826226228),(1740,60755274759210546018631814),(1741,3837251556495415623705),(1742,968374536876777616),(1743,4026966035),(1744,55617081717386495296479377),(1745,126455985152102),(1746,18112617929515401933764206936700731410),(1747,959366237305110552),(1748,887299847174111366),(1749,31435797948640151952490501),(1750,8302025737800416338077),(1751,959366237305143442),(1752,1044961022799618244),(1753,15053034105989635784749),(1754,123314455427800540882944045),(1755,1044961021390299300),(1756,47832917008409),(1757,69823841895464978548695174),(1758,574473397201542202150809305240),(1759,2211045120312937566962669291323436),(1760,19608202219155280939571775580621897732),(1761,89070643503128),(1762,9445804936813304217769),(1763,7416487432919978786868),(1764,119988322837214792970813446),(1765,515043811100873989199422914694),(1766,631417428828327304186068197401),(1767,1004350551364132889),(1768,2048733843351985950409672221655046),(1769,46734412054573),(1770,423386749323616326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c382886b13d5 0x14f431d8b54822f 0x16d40b081a30552 0x1c6c38a8a030b76) (w 0x20cc29e8ae282c3 0x45c0b084a9095a 0x1bec37c85550cb2 0xe8c08f8345193e)) (q (w 0x2c9437786f109aa 0x216208bc71b0d96 0x1aaa0b0c84113aa 0x1a443682a5129a) (w 0x2d6c4258a8d02c2 0x5862b784a914a6 0x1be432c8d5f0d55 0x285c42a806902de))) (q (q (w 0x1c140b0834101ee 0x15bc5e485750b16 0x1afc36384d5023e 0x1c6c3658b250dde) (w 0x586254836f022e 0x1c6c2c587051b21 0x2a3429e85b48347 0x31a4411883b0346)) (q (w 0x20c461d85550cb2 0x1be42f0882b0f82 0x208461e86b30df6 0x47c23184a902c2) (w 0x1b2c59286c709aa 0xdbc03681170e36 0x1ec43d58b788347 0x1cd46e886591b66)))) (q (q (q (w 0xf2c61e86b30df2 0x541ea87770f0e 0x68c0068baf151e 0xe0c1c2806d022e) (w 0x1bbc37886c706de 0x514365837f164a 0xe145f8406d9b9a 0x1b41bf816d0706)) (q (w 0x223a036c37f1276 0x22143e6887f1ba2 0x5b647b87ea828b 0x68e43d8cc31149) (w 0x1c6c6d68c7d172d 0x229c430863f16ae 0x179c32c8beb129e 0x1be40de801f07ba))) (q (q (w 0x158441383151422 0xbcc17a85550ab6 0x225c3e883110df6 0xdfc1c0887b113a) (w 0x2232179c51d00da 0x68e0d1895118d6 0xbce1b7806d05e6 0x217c337863516a9)) (q (w 0xadc14c8d0b028a 0x27c43f87cd110a 0x2ff442142f58d66 0x15bc03889f11b96) (w 0xbd41d7816f104a 0x55c20484631106 0x375450b889116fa 0x222c2ba86810cfe))))) (q (q (q (q (w 0x1c4c388808d0966 0x1c6c33d8c7d13ee 0x1f3c17986e706fe 0x11da17ac51d00da) (w 0xcec1ae824910d6 0x1c1450b80f70682 0x2f2444585750b16 0x1f3c373871b19aa)) (q (w 0x1bc43778b7d0d96 0xe8c08f82f5104a 0xdbc03682f306fe 0xbce0a88be48493) (w 0x92217ac48f183d 0x349c44642499582 0x926560806d0492 0x1b41248d4d1125))) (q (q (w 0x546bd406d8746 0x1b4c2a684d28493 0x24e41118013036a 0x9262308248836b) (w 0x1b9c38981b50681 0xf2e2818882836b 0xc6a35fc9671125 0xc041a280d91922)) (q (w 0x374c3598d0a8e8b 0x1eae38d88a48eef 0x9243f5c56f17e9 0x24f2425c70f0cfe) (w 0x16ec2de84830a56 0x258a241c4a90d5e 0x11bc391493980da 0xca435986f90df6)))) (q (q (q (w 0x228c58682f71277 0x1b44fb88f7119e 0x27ae03683aa927b 0x6ac32282790ed1) (w 0x1acc37c80f9052e 0xc9c1b183610752 0x1b436d87750652 0x133465241ab85ee)) (q (w 0x10544a98b968c8b 0x30645a3867f0fd6 0x21b40b386fb0aaa 0x161c38782b5073e) (w 0x228c3e988270dca 0x59e1d1893d0356 0x209c5cb85871791 0x1bc40d588a30fa6))) (q (q (w 0x1aaa3b4c1670dde 0x19643f584a911fa 0x209c49ecb970df2 0x1c1c38481ab0fa6) (w 0x59c37886ef0ed2 0xbdc36d893a82cf 0x59c45288d311f6 0x1eaa0b3c06d12c6)) (q (w 0x59c03689630356 0x15f414b8a1c82cf 0x2e244338325091a 0x139c2838d2b01fe) (w 0x2fcc29e85b88afb 0x47404e816b0ed3 0xa4c1488c2500de 0x21144a081e900e6)))))) (q (q (q (q (q (w 0x1bec32c855500d2 0x1ddc430871b0df2 0x22743e98827114a 0x5ec15b857d112e) (w 0x1acc0b7817102ee 0x1b6469583ab0752 0x139c03684d5023e 0x2f02039c1670a0e)) (q (w 0x47603683630d66 0x50a0b3c5d517f1 0x134a038c56f00e2 0xcea0a1c6d301b2) (w 0x134e18083451736 0x1eae37781611839 0x19fc0cb80711839 0x162c3d587110cf6))) (q (q (w 0x31f41808b250b0e 0x2bf4034467b8dce 0x21b402a8baf0f57 0x1c4c33f8685183a) (w 0x31f433d87151792 0x1b9c26a811f164a 0x1eea02ac51d0602 0x215233dc95d01b2)) (q (w 0x1fb4436867b0f56 0x19ee1cd86e70b0e 0x23e44368afd12bd 0xd143e347bb8736) (w 0x1b9c3dd893b9942 0x28d4425495d8602 0x10463884fd0d92 0x3c01e80070022)))) (q (q (q (w 0x30723ddc6e70f76 0x257c2b3884b0dde 0x1fb447c886d13ea 0x1541cd867b0f76) (w 0x1b9c03684d5023e 0x114c03840558602 0x1eee180893a8cf7 0x2a4202ac71b00a9)) (q (w 0x2cc079808f12e6 0xa2c148802700ee 0x19bc0a681f70906 0x208415e8dd11076) (w 0x1ddc411871b1b02 0x5bc0b88177056e 0x20c42c383ab0752 0x15441b882b0f82))) (q (q (w 0x15603684d5023e 0x2bc2079cd8510ad 0x295c618806f151e 0x24745ed866f0522) (w 0xadc15e88731ba2 0xea461e8b7702e2 0x23ec469806d0756 0x120e3f888390fde)) (q (w 0x1bc0a488f91965 0x30dc5ed866f0522 0xadc15e88731ba2 0xea461e8b7702e2) (w 0x1fc407984830756 0x234c47d87ef1072 0x1b408f8055122a 0x2eba02ac9390dce))))) (q (q (q (q (w 0x234038867f09a6 0x31f41808a1f0e22 0x1c627386e70f76 0x1bbc0b08117175d) (w 0x139c08f8c7d00e2 0x1b9c03683ab02de 0x1aac328814280e3 0x1c2438684b30492)) (q (w 0x257447c867b0b06 0xc0426a8071073a 0xadc1d5816f09ce 0x1b9c3dd806d0752) (w 0x45e6c0882280e3 0x20ac41888210eee 0x50c38d80708287 0x5c41d484e71a56))) (q (q (w 0x1b428e86d90756 0x50e26a87aa80e3 0xeac0b7811f00e2 0x50c079407180da) (w 0x1541d5816f00e2 0x1cc036811f1272 0x27dc0d58d0080ab 0x1fac3228b9680e3)) (q (w 0x1f4c1cf886d02c6 0x30140d5867f0d0a 0x1ce03885870746 0x1c1c0d587d31279) (w 0x1c403986f10dde 0x1a92038c71b0b0e 0x2502039c66d0c6a 0xea40b881770eee)))) (q (q (q (w 0x16ea079c06d0756 0x15d424d85e30aaa 0x5bc20485030846 0x222c4a888a28287) (w 0x224466b88a882c3 0x16e42aa84da82c7 0x12e42048dd50aea 0x335c44d42498a0e)) (q (w 0x5bc0b182491106 0x47c29e816113d6 0x209a0b1c06d09aa 0x1c4124c82512a2) (w 0x226c50988a680e3 0x5c40bb857d10f6 0x2c341d583a90d66 0x104c0b0816315a2))) (q (q (w 0x1664036871b00e2 0x25cc2c18b9680e3 0xf744308bf31b5a 0x1bec50887770aaa) (w 0x21ec44b87d1113a 0x5bc0b882b70356 0x1c6c28e83ab0752 0x1c4124806d095a)) (q (w 0x472038c0550346 0x294418e8107018e 0x221407987310e92 0x5dc0b8887f0f9a) (w 0x1be2063c06d0756 0x170c2e486fb1b7e 0x50c06341078d66 0x41c14d80f300a2))))))) (q (q (q (q (q (q (w 0xeac1d481710eee 0x224428e86d70c36 0x22143e6887f1106 0x31e4b3871b00da) (w 0x3212079c5750a05 0x47638d84ad0b0e 0x184c31a829b0289 0x41c37c86590d5e)) (q (w 0x5c40bb82b70eee 0x224436b83ab0752 0x1b444287cd10fe 0x51638d8b3c8287) (w 0x12b438d89670285 0x1bbc5be40c7818e 0x161c5a386c30fd6 0x223a0a1c6810e36))) (q (q (w 0x104c4458ad113b6 0xeac441816f0286 0x2524583414380da 0x1b44128143095a) (w 0x31e06389670e36 0x108421183df0945 0x1c402a80c68287 0x31e49c8d4680e3)) (q (w 0x31a0b0c58f0e25 0x10e202ac05500e2 0x1b845c4407180c2 0x13f42168414818f) (w 0x68e2588a6082c7 0x5dc6e882bd0751 0x22aa0bbc9eb02e2 0x364a0d5c0550356)))) (q (q (q (w 0x237c48387fb00da 0x1d140d5424980aa 0x15435f8055107e 0x295c14387a88357) (w 0x249433781f701b2 0xaf443c8dd101d6 0x30f45bb8171056e 0x1fec26a83ab0752)) (q (w 0x217441f88df120e 0x5c602a806d0356 0x3ac3aa87390c95 0x1ff431a824910f2) (w 0x5c60b88055107e 0x241c3fd806d02ed 0x302a0bbc05511be 0x224c1d489eb057a))) (q (q (w 0x21740bb892502e2 0x241c3fd806d0356 0x118202ac05511be 0x17da036c56f0ace) (w 0xdbc02a417194e6 0x5de1298a0080ab 0x6ae41183771049 0x2f4208bc1171041)) (q (w 0x1bc04e42498b1e 0x3ac3bc428792ca 0x75e0eb8c5286ef 0xf7e33081d51981) (w 0x95a216c661121d 0x86465a446183c2 0x134e5e68db08907 0x15f607b857509e1))))) (q (q (q (q (w 0x1c62322c63b1415 0xb1c4b1464b8d96 0xdec0bd83af0586 0x19461348834858f) (w 0x9a233dc66d0d5d 0x196421686371402 0x1541bd86f9106a 0x1544378aab1112)) (q (w 0xe1c15d8a58885b 0x124466f86788577 0x1c1e0a88aa28d7f 0x1c6618083430671) (w 0x1b64204861b0c05 0x7c431b825e8e8b 0xa5413c89408eef 0x1be41b0807f0752))) (q (q (w 0xa56378855284f3 0x22f42a9c37513a9 0x79c0fd83d68ef3 0x15a414a47bb947a) (w 0xdd443142958992 0x85c170456986de 0x1b9c3188a2c842f 0x1b2c04d834085c3)) (q (w 0x347204dc6e70e22 0x1b8c4df47d18422 0x23e2436c6310fd7 0x225e37383391596) (w 0xc9c1b082010375 0x162c67441bb85ee 0x228e0e38aae86c3 0x1bec2378c890f09)))) (q (q (q (w 0x188453249398df2 0x1b4c18187e09277 0x242a3f0c6e9098e 0x12c4356493d9746) (w 0x364639882c9293 0x26ac67e84f092bb 0x366a063c0ff018e 0x2dc21c495f8c3e)) (q (w 0x2e3c0258124816f 0x2a9c105820702b6 0x12e427788670656 0x310c4aa44ef81fe) (w 0x1bbc3788d5092ab 0x5e409349bf8d8e 0x3ac4ae49db809a 0x22fc4ad88bc92bb))) (q (q (w 0x1b6444549eb908e 0xdcc41249f19556 0x1a26377868893eb 0xfc61fc83f11759) (w 0x4ae09580cd0f95 0xcac19381570209 0x1c9c024842287f3 0x2aec4cf873d093a)) (q (w 0x18c43198a928093 0xa423f8404893b 0x10162a88a968053 0x11fe0df81c9129d) (w 0x4b609b812d09f1 0x2ee46e986b30f11 0x18ce2e88a688aa3 0x37523e5c1cf12a9)))))) (q (q (q (q (q (w 0x4040244a038a0a 0x1724675832b0542 0x18142bd86b90b96 0x102428487451592) (w 0x12631386d90416 0x1d2a284c6610ded 0x28323a5cb6f0416 0x3bc43e4a0b8c6a)) (q (w 0xf8c5b04a0d9556 0x2ac11e4a1d9b12 0x287e0bc804b0b52 0x16842ab8b671769) (w 0x14542d481730a2a 0x28b42ab8b9e945b 0x2dfc5b085e7143e 0x28b62ae85150c46))) (q (q (w 0x18d406c8a01191d 0x22b44048a2d117a 0x283445b87d51166 0x22c4555887d0cb2) (w 0x28b6555887d01c2 0x32fc5008317179d 0x7dc31a89bf01b2 0xc5e3eb88bd12ba)) (q (w 0x283445b851518c5 0x197c51649bf8c46 0x21f418b865b137e 0x22c446086591556) (w 0x110c0d383d0862f 0xc740928ab1105a 0xd6c02883e501d6 0x3842ae82271012)))) (q (q (q (w 0x22dc28a895d01b2 0xf46555887d141a 0x22f46318b7f1439 0x22b418b862707a2) (w 0x157428a87d51166 0x363218bca0d116e 0x22da1e8c2810506 0xc5c2b48a0d18d6)) (q (w 0x283459d88b6862f 0x10240634317862e 0x288a063c6d70c36 0xa74019444383ae) (w 0xea411b823d02a2 0x1bec6da86f88067 0x132c0b883d8847b 0x29cc14241718d9a))) (q (q (w 0x199c336800c92bb 0x1bc43778ba4937f 0x28764f082fe941b 0x28b60fa81e30f71) (w 0x27403786530151 0xc0c17f4653920a 0x151c6d242ff8636 0x1fc37c86fb018a)) (q (w 0xbdc36d832906c6 0x3422529c36f0702 0xd3418382111b42 0x4245ca833a94b3) (w 0x29a61a383010026 0x21dc4ea8d691245 0x3bc41e4a91945a 0x15454bc9111527))))) (q (q (q (q (w 0x22fe45f8da3103a 0x5c626484e102e1 0x253a3dcc0f10f71 0x36441e4aa39b16) (w 0x3645164a919522 0x2a441ba8877107a 0x242516c8bf17ce 0x2a461e483c30726)) (q (w 0x2aee16f8cf310ed 0x244455d8721123d 0x35a255dc3c3077e 0x248c41e82ff01b2) (w 0x248e5498abb05ff 0x244255dc6e50e21 0x20f2549ca9319e6 0x248c549891f0332))) (q (q (w 0x248c50e88769247 0x368c40e492385fe 0x2cec2f284de943b 0x1fdc1028aa28bcb) (w 0x1aec193890311b6 0x972549c6db06fe 0x25b4030870302c6 0xe6437288f50122)) (q (w 0x804549885b124e 0xca419388ef01ee 0x12ec1f483e307d6 0x137c48c84b70d76) (w 0xdfc3fc8b6709b6 0x248c28e86db16fe 0x28b44548a1d107a 0x253c1f584dc82c7)))) (q (q (q (w 0xca42e385c501f2 0x236c3fb82f70d7a 0x147436d837f1206 0x21da1f4c55b0ac2) (w 0x135c3a786611616 0x157448f819907d2 0x28b4454892302c6 0x58e41e8a1d0a3a)) (q (w 0x17921f4c1991611 0xb941f4891f0aba 0x20f40b1862310b6 0x1ee20b1ca1d0a3a) (w 0x21da1f4c0dd13c2 0x58c48883e90aa6 0xa5e14b8b6e82c7 0xfa618d86cf18ed))) (q (q (w 0x5120b1c16305fd 0x26208ec11d0b5a 0x1b0466d40998a4e 0xbcc0a9892c828b) (w 0x13b20a9c0fd0246 0x1734389415b82b6 0xbce372871f0b0e 0xd4440e851d152d)) (q (w 0x1d2c0a142ff82c6 0x3e417988f5013e 0x31e4194832701ee 0x26402889110eea) (w 0x47420a88ef1312 0x240c3fc87f7124e 0xd3c42d8351103a 0x1c840b185990db6)))))))) (q (q (q (q (q (q (q (w 0x22a417b84e705fe 0x335441e4099945a 0xdfc49389f7141a 0x36e204cc7210132) (w 0xd845d2411d86fe 0x25dc44f85670ade 0x1c843fc8199078a 0x207404c8919023a)) (q (w 0x28b4454816306a2 0x2a5a04cc927107a 0x26448f8b150aba 0xa3415689648287) (w 0x50c03a82df12ea 0x2442179c83d08aa 0x2c142d342ff81de 0xbfa1b0c49b0d46))) (q (q (w 0x26448f837518d6 0x15d41b044bb907a 0x1c5423b86ab06c3 0x259414683b3055e) (w 0x21dc03a82df05e6 0x115441e89270976 0x207404c891f0a46 0xbce0a1816306a2)) (q (w 0x15d448c886705fd 0xd4440e8ce91576 0x283451688a902c6 0xbfe1798ba50cfe) (w 0x2ab447780450845 0x184c24d84b116de 0x1a9c355809f040a 0x23d45538329064e)))) (q (q (q (w 0x19fc17f837f0762 0x240c46d87f9174a 0x1dd417b82f30286 0x26448f852318f2) (w 0xd3c42d8351103a 0x58c51688a90db6 0x21dc1ba823c85e7 0xe5c04f82870e6a)) (q (w 0x1fdc1d888f50732 0xbfe48188db0ff2 0x1a9c35583610e29 0xd861e289c50d0a) (w 0xdd414a8c6b1221 0x227c43b81410b1e 0x117c17f836105be 0x1dd40a187f905e6))) (q (q (w 0x26448f852318f2 0xd3c42d8351103a 0x58c51688a90db6 0x1bda04cc83d124e) (w 0x1c7449341418ab2 0x2d0a04cc8bf0132 0xbbc4bd41438cc2 0x1c7416f836082c7)) (q (w 0x2645558890852b 0xbce10884608133 0x342217fc0571929 0x1b9c5218d1519e2) (w 0xd24172871d16ca 0x1b9447a8d1a8847 0x12ee2978ae088c3 0xc5226bc1d70f11))))) (q (q (q (q (w 0x4d22c7ca11003e 0x3452099cd150266 0x18c08884bb026a 0x147467c8a128977) (w 0xce01983ae8b5b 0x101227dc4fb086d 0x5c13a40cf819e 0x26b407787b68b9b)) (q (w 0x370c1a1882d00aa 0x3c61287b51942 0xfc0088007007a 0x1f4c04a80930116) (w 0x1a8e55587ce8bcb 0x30d43db45e58bca 0x179437387fc8d83 0x161c3fe45e58fa6))) (q (q (w 0x1fb43f8870389ea 0x3c3e185050a2a 0x1040088007007a 0x3c360474b89fe) (w 0x1b0626a8011000e 0x1b943fe47b58e96 0x23843e9c99b0f73 0x1c01e800f0f6a)) (q (w 0x1d2c27f80410022 0x2d9c58d85a28e97 0x1ed63a58041007a 0x1b043e1855d0031) (w 0x1ed4008800f000e 0x1b043e1801902de 0x1ed6008800f000e 0x1fb425b87b90259)))) (q (q (q (w 0x1f0c0208b6709b6 0x1ed409c874b0022 0x1b04007803b007a 0x1b043e1855d000e) (w 0x44003800f0032 0x219c07f8a7a825b 0x740d489788d83 0xa7413487cf1392)) (q (w 0x24b435d84c10656 0x1edc050859d09da 0x54c36081250246 0x44003800f01fe) (w 0x1f4a3dac5e50db6 0x1f0a3e9c041007a 0x3c00c87d30aba 0x1fb23e9c011000e))) (q (q (w 0x3c00c87d30f6a 0x440968dc3000e 0x18a43fa47b58e96 0x1fc61dd87c28fa7) (w 0xf4007899b09f2 0x1b940208011000e 0xd7c26080ca8fef 0x6a4050801d12f2)) (q (w 0xcac0928123053a 0x1fb407f815319ae 0x25444e487fd0fee 0x1c00787cf05de) (w 0x1d2c008812d1b86 0x32e3da85e50db6 0x178c0a9c2690f6d 0x6a60088007001e)))))) (q (q (q (q (q (w 0x3c4cd87f1146d 0x1040088007007a 0x1fb43dc85e5063a 0x4b46e180cb0352) (w 0x32e3da874b0022 0x4b6510801f0bd1 0xcaa0d4c17917fd 0x2cdc3e7429d85ee)) (q (w 0x13543db826906bf 0x1c00784e70a76 0x14ee2f280110196 0x26cc3e383ef0e59) (w 0x2adc1ba87cf0f2e 0x3c2ae8b7f18d6 0xec3ed8011000e 0x1f5c2f2874b007e))) (q (q (w 0x5e43f1817302f6 0x1fb406585290f86 0x3c00c8dc30a76 0x54a1f7c011000e) (w 0x1354003800f0022 0xfbc29f835f0f6b 0x179436d80cb0656 0xfbe59b85e486bf)) (q (w 0x1ee63fa8a4b0ff1 0xec1a782e513fd 0x292c3fa47f1807e 0x82c5b987f918c6) (w 0xfc3ed87e30472 0x18743dc47f78bca 0x2f0a3dcc03f0c46 0x102c30186b70b92)))) (q (q (q (w 0xa6439a873d0f06 0xc44b8820b0476 0xc62f287db0fc6 0x303c55682990475) (w 0x1fd463181c10e5a 0x1fdc01887f91496 0x155c3f887c70f72 0x1f8c20c85290f86)) (q (w 0x1d2c065803f0fb6 0x5e429d87ed0db6 0x640bd87d702e6 0x179407c8007001e) (w 0x446e1835f0242 0x14fa018c3ef0f9e 0xfbc3e7803101de 0x32c003800f0f6e))) (q (q (w 0xa5c11c40318022 0x32e0288d8d148e 0x1a8a14bc0511699 0xeec27e435f8f6a) (w 0x145c2ba87a90dca 0x1fb4020803d0aba 0xd7c3e180310a76 0x3c00c8dc30e96)) (q (w 0x179417b8011000e 0x294a1afc0e90063 0x1f3a1ddc7db0fc6 0xdcc2f2835f12a2) (w 0x8e21afc35f0f9e 0x363a051c2370146 0x157455b83ef8022 0x1f0c01880190f6e))))) (q (q (q (q (w 0x44007800706be 0x1fe433e860a8063 0xec256843886bf 0x2d7c1af403b8082) (w 0x10401f803b0fbe 0x1f4c3fc403b8bca 0xfe2f28b5f07c6 0xd7e2f282f709dd)) (q (w 0x1f7c1af863b0f8d 0x2c0c1ee803b007e 0xfbc6e1855500da 0x44003800f0f6e) (w 0x1b6c3a58031061a 0x1da4018403b8bca 0x219c2ba84e709aa 0x1c842f280111b86))) (q (q (w 0xc341f7803b0332 0x1c00780110f6e 0xeec2f2403b8062 0x1c007803b105a) (w 0x1b24425403b8022 0x1c7c63884fd0da2 0x3c3d485870dca 0x1040088007007a)) (q (w 0x3c3db81990fda 0xec3eb8011000e 0x14b438140078062 0x1fb400380550f7e) (w 0xc4020803d0076 0x1c3da89ac800f 0x1a8c04580950126 0x3e2ad8c22800f)))) (q (q (q (w 0xf141e182d706b1 0xb9431b86ae8023 0xee33386a48063 0x26201ec37f18a1) (w 0x24c404c403f8c52 0x1b62fd84148083 0x262045c5fb082d 0x17ec2ee40938ba2)) (q (w 0xd7e3408098812b 0x2621ddc6070131 0x182404c43ef8c1a 0x105e3058098882b) (w 0x89221cc6110131 0x17ec11142258bf6 0x14ee2fd87dc8447 0x2622abc62f0131))) (q (q (w 0x1bac04c45d18c56 0x17962fd863c8bbb 0x262303c62d0131 0x17ec44046098c62) (w 0x183637480988c17 0x262308c6e30131 0x176404c42198432 0x18a633e80988bb3)) (q (w 0x262315c6830131 0x87404c44118822 0x84e1098098843b 0x26210fc21f0131) (w 0x292c04c462d93ae 0x18c651e80988c5f 0x26231ec9c30131 0x17ec4c4467d960e))))))) (q (q (q (q (q (q (w 0x175e2eb80988d03 0x262341c6870131 0x319404c4687974e 0x1b8e58e80988d47) (w 0x262374cbab0131 0x300c04c46eb95a2 0x1c8654480988e07 0x2623a5cc210131)) (q (w 0x1db404c4769931a 0x1ed652a80988edb 0x2623dcc9e30131 0x2d7404c47bf9456) (w 0x1f3e4f780988f8f 0x2623e9cc0d0131 0x317404c414d829a 0x183e30780988faf))) (q (q (w 0x2623edcc590131 0xfd404c47618ec2 0x1f7658b809887eb 0x26202dc05b0131) (w 0x2e6404c47df92b2 0x1fb659c80988fc7 0x262155c2ab0131 0x1dbc04c468b8d16)) (q (w 0x1fc64cb80988edf 0x2623facc9d0131 0x17ec21747f7938e 0x1fe665e8098885f) (w 0x2623feccaf0131 0x120c04c481d9b76 0x6d62fd81b48907 0x2623f5c7eb0131)))) (q (q (q (w 0xb8404c483d90da 0x1eee3dd809885c3 0x27aa24ec49d0131 0x1f8404c484b8bf6) (w 0x18ce31980988fc3 0x29a204cc2170131 0x17ec34642178bf6 0x1a141cb87148bf7)) (q (w 0x216e1a783c88d1b 0x1c204dccdd0135 0x34a2038c63b0962 0x1bb453e81110a5a) (w 0x1f6402a815290db 0x14a427941539582 0x2206653889490ef 0xbc4448c3710621))) (q (q (w 0x33dc2a38db285e3 0xdc61b886f9156e 0x2ab4454c40b17ad 0x1cc419584ef0f02) (w 0x8dc11c82b907c2 0x22fe36f861d0416 0x27246dc1cb1685 0x1c305409d800e)) (q (w 0x221e00388868c17 0xaa244fc007113d 0x1c45a42a9800e 0x238600388e4916b) (w 0x23e2472c00711e9 0x1c47e48ef800e 0x23e6003890091eb 0x1142468c00711a1))))) (q (q (q (q (w 0x1c1ec4451800e 0x1176003845c87b3 0x116a47ec0071395 0x1c1ed445b800e) (w 0xf5600383d487b7 0x2422480c0071209 0x1c49b4903800e 0x21ae003886a920b)) (q (w 0x1a82484c0071389 0x1c3e746a1800e 0x24460038a248f9f 0x328a48cc007144d) (w 0x1c171491f800e 0x248e0038a3885c7 0x28ea379c0070de5 0x1c0484927800e))) (q (q (w 0x24b600389cc8123 0x3452345c0070d15 0x1c6874931800e 0x1fd600387f4926f) (w 0x20724acc0071901 0x1c6cc481d800e 0x25de0038dca92db 0x36a2143c007050d)) (q (w 0x1c44b4979800e 0xfc600383f0912f 0x194a3f0c0070fc1 0x1c0b84653800e) (w 0xd86003836082e3 0x108a14ac0070529 0x1c2304423800e 0x4ce003813288c3)))) (q (q (q (w 0x2a4225dc0070975 0x18343694007800e 0x9f411d497b898e 0x2ec04e427d8472) (w 0x2ee1e182a502ba 0xcda0aec10d0139 0xedc0488989821a 0xba447c43b786aa)) (q (w 0x26361a583c30792 0x23e2211c3950845 0x24c224ec49d00ba 0x265e4c683c10722) (w 0x26b630986150dc5 0x5ac15388ef073d 0x1c4438786a71a22 0xe7e4988138854f))) (q (q (w 0x2724d9c05d0271 0x20e20b0c8e502c2 0x182420b49c381de 0x271e1af870e938b) (w 0x223210bc6e7042d 0x62444f49c39386 0x1eea4cbc9970313 0xc1400c47bb81ba)) (q (w 0x98c3cd40198606 0xdfc0db430585ee 0x1b8c23b86748f37 0x18441af87108ceb) (w 0xfc04987ea9397 0x275e1aa8ac4939b 0x1a2434284771811 0x6f432c872093c7)))))) (q (q (q (q (q (w 0x27be150867893d7 0x104a4fbc2e518d9 0xd34241868b00c6 0x9ee13d83668907) (w 0x1a2e43989d51239 0x8824ffc37510e5 0x1b8c2f98a0d854a 0x1f3a508c9cd0126)) (q (w 0x1c0e6438703113e 0x18445468c090de2 0x1b0c20947cf8126 0x199c3e7866d1812) (w 0x24c1af863d1422 0x66c472463d807e 0x1be20cdc9230782 0x34f23e7c66113fe))) (q (q (w 0xd3c4dd49ff9556 0x1764109883c9377 0x84c3048c3e8bb3 0x18d44e9483d83be) (w 0x270e55589c29423 0x236c47584ef17d1 0x2dac33081cb167e 0x21cc38e863d123a)) (q (w 0x215c4e1890d0a3a 0x229436d89ff1032 0x2062509c9210c7b 0x287636d89ff0eea) (w 0x304c11d804b0e61 0x6fc18288be944b 0xf140b78bd316d2 0x3e451282b70582)))) (q (q (q (w 0xdd417b8c790656 0x234c3f7871d007a 0x1874105887311f6 0x20644e1890d0a3a) (w 0x248450e86db13fe 0x30c40f38be7114a 0x22344398ccf123a 0x21ca182c8571556)) (q (w 0x623e7c91d0f9e 0xb943bb8a8b0042 0x2aac4468305069e 0x20f461840198f9e) (w 0x223410e8c308043 0x18f2182c0191556 0x2484010863d8032 0x64555888d060a))) (q (q (w 0x18243a586748043 0x18444e6863d05ca 0x64490871d06be 0x7bc61f43058042) (w 0xc0419e80cd0c12 0x642ee8aab111a 0x23aa0f7c021060a 0x215c528868b0c5e)) (q (w 0xcf45ce80f703de 0x8418283010bba 0x2aac446887306ea 0x8600c89ff1032) (w 0x841a1834f1425 0x66555888d0032 0x8602a89c31219 0x27fc40c80191176))))) (q (q (q (q (w 0x7be0498a0a8033 0x1e32182caab1119 0x18ec641433d8612 0x844ff88188c7b) (w 0x24240a38cf48043 0xd3c4f08c308ceb 0x8445d8aab111a 0xabc35340218032)) (q (w 0x7b433786370516 0x5863788160855f 0x4d2020c49d0081 0x1276498821514c6) (w 0xb2e16c82cb0139 0xd440cdc71d0335 0x1adc26d42d985be 0x19c423a8c008d17))) (q (q (w 0x302429f84330862 0x25f427c868913c6 0x245425b80f70dca 0xbdc43386bd0656) (w 0x101c33b868d0aea 0x25d430186011212 0xb7c41c803d0416 0x215c30e86d70032)) (q (w 0x15445d871d0042 0xc12218c90d1032 0xc1602a88bb0686 0x156c5e980f91565) (w 0x1a2c0b7832b0ac2 0x82c21889750d72 0x249c18288a5007a 0x20e447d87ef0e3a)))) (q (q (q (w 0x6402a88bb05be 0x8442b86d71626 0xc16490890d1032 0x24745b58c63181d) (w 0x27c36d82f7029a 0xe5447288a506b2 0x1c7449383c506fe 0x215c47d88d31242)) (q (w 0x22ec16f88390042 0xc1400c881900aa 0x2472218c90d1626 0xfc35588eb01ea) (w 0x278c33886130aae 0x1f5c34486f11812 0x215c38e8611072e 0x15445d82df0042))) (q (q (w 0x2424490862b0032 0x22ec41c8b130862 0xc14486881900aa 0xeac15e8d748033) (w 0x27fc00c40218752 0x3d61b784888033 0x2812182c40707dd 0x270c00c43ef839e)) (q (w 0x10c626b87848033 0x2f2c514855f15cd 0x123424885fe8867 0x135e2ae8c268913) (w 0x2f1229fc8f30a2a 0x149461746898a1a 0x1dde17289d68e97 0x168628a855d0b41))))))))) (q (q (q (q (q (q (q (q (w 0x123424586171691 0x1f3e07f84f08f1b 0x2d223a5c6270e95 0x7b431947ef8c42) (w 0x5400687869033 0x14c400c4839802e 0x6660cc80188a63 0x6238fc71f0031)) (q (w 0x65c00c45338a66 0x64e0c98018832f 0x622b6c56d0031 0x129400c471b8e36) (w 0x15be2b78018894b 0x622b5c56b0031 0x161c00c44a98952 0x160e2c180188b0f))) (q (q (w 0x622c2c5850031 0x162400c458b8b16 0x16ae2d580188b13 0x62256c4ad0031) (w 0x16c400c44af895e 0x12ce25980188b63 0x622d9c5b30031 0x14ac00c45378a6e)) (q (w 0x14b629680188a57 0x62293c5270031 0x67c00c45af8b5e 0x15962b28018833f) (w 0x622b3c5670031 0x63400c45818b02 0x62e0c58018831b 0x620c3c1870031)))) (q (q (q (w 0x67400c41a18342 0x16fe2df8018833b 0x622dac5b50031 0x16ec00c45b98b72) (w 0x16de2db80188b77 0x164a00cc5bd0031 0x16642ca45938b32 0x12d62cc84b48b2b)) (q (w 0x6922b8c5990ae1 0x166429c41a58b32 0x166631b8a088a73 0x1ca2dec71d0d19) (w 0xd240034073894e 0x12ee1a584ba800f 0x25da346c63b0eed 0xdec6334777811a))) (q (q (w 0x148629089da907b 0x265a42bc6dd1789 0xd5402048738696 0x12761aa849c8083) (w 0xa5a269c45309a5 0x1b7434442978c3e 0x31e28780c68d13 0x9e236fc6df1b81)) (q (w 0x67c2df427986de 0x375447b488d8a6e 0x1ab245dc52b114b 0x18ae04e889f0c56) (w 0x22fe247848d1405 0x1fba469c243082d 0x1464475c48d0916 0x22cc02a881091f7))))) (q (q (q (q (w 0xc0418d8be7068e 0x24361a1892c8637 0x23ca48ac4ad0d5d 0x141427548bf917e) (w 0x161c3ad491d8972 0x2f42da49218dca 0x3a466440bd8b72 0x10ec21b81f103f6)) (q (w 0x14c43dd83f70c62 0x12cc472443b8ba2 0x170c36b84888f77 0x79c3c3492d8c2a) (w 0x1234245874a8f0f 0x25f644f864e92ef 0x241a244c5c30911 0xfc421b49978b0e))) (q (q (w 0x14c42c084110ed2 0x2aac44243f1895a 0x275e20986ea9387 0x20c64e180ef1061) (w 0x23ca4e1c6150911 0x30e44edc83109ae 0x14fe418853e93c7 0x23cc4f185151871)) (q (w 0x168425749e39062 0x43c04e805f087a 0x23cc247848b0fba 0x168629784111062) (w 0x27402f84af0879 0x168429f852f0b12 0x18bc04987c70566 0x227a159c5d10822)))) (q (q (q (w 0x280c47b452f8b16 0x23cc247848d0566 0x20c445f42b39062 0x1543f188b28b43) (w 0x5b4113883111e6 0x111415988110b42 0x20404380850882 0x20e2159c907088e)) (q (w 0x133426783d900b6 0x241c2eb858709e6 0x18bc109853f0a56 0x16840b6860d0822) (w 0x110404380850102 0x213c2e88447088a 0x7c463b405b8566 0x221441880930c0e))) (q (q (w 0x1e1a109c05b1556 0xfc2fa42b383f6 0xf7408582b30b43 0xbd420f852d0b0e) (w 0x14fc48388110c22 0x123424586db12ee 0x20c447985190126 0x213c3138aab110a)) (q (w 0x42e02d88e30426 0x270217ac83118ed 0x23cc28c848d0916 0x84c42786271062) (w 0x241a109c05b11c6 0x20e426886d30de2 0x84c51785f10cda 0xc0401f82f50566)))))) (q (q (q (q (q (w 0x2214085889d0bba 0x16e049805b1556 0x42e41888fb11e5 0x104429584ad086d) (w 0x104429584368427 0x107e2c5871485eb 0x23cc24782f5183d 0x276c25685571062)) (q (w 0x1454109816c89a3 0x21c04280810a0a 0x23cc22384450882 0x11da109c5571062) (w 0x20e447784a7016e 0x10443b486c30f7e 0x241c0b6889d06be 0x21404086d90db6))) (q (q (w 0x111c2228441010e 0x241a05bc55713c6 0x278c23e86a506be 0x10f420888a48ba3) (w 0x20c4479848f091a 0x174420080251176 0x20c4479848f091a 0x42c471440180b6)) (q (w 0x23fc4ed84010aae 0x2d24471410b80b6 0x123424586130aae 0x16c47f883111e6) (w 0xf8c3ab85e88803 0x241c471835f0c42 0x20c447986b1016e 0x42c02d88ff13c6)))) (q (q (q (w 0x23ac47940b78802 0x100602d88ff1062 0x2dc20084d111c5 0x135c25640b78216) (w 0x2de05b883111e6 0x122c05b87ef11c5 0x23fc41888f3091a 0x162415440b780b6)) (q (w 0x16d42df86a50d5e 0x10f4012847b08fa 0x10442ab84ad0426 0x145428c816d11c6) (w 0x20405b84ff0a0a 0x11142208087010a 0x278c41888f3088e 0xc6c479405b80b6))) (q (q (w 0x2de55588851062 0x4ac085c4ad0031 0x2dc29584f513c6 0x23fc3118488816f) (w 0x133c48f82b3109e 0x1b5c48386e509e6 0x5b602d8aab110a 0x84e15989c311fd)) (q (w 0x2de295816d016d 0x2aac44286d70425 0x24b402d416d80b6 0x23cc0b6831a8427) (w 0x35e455588851062 0x68400c416d8a56 0x63400c42a9895e 0x13dc41c8119094a))))) (q (q (q (q (w 0x1c4c36486ef0de2 0x5b429589e3120e 0xf1c08780908233 0x14ac031819f0272) (w 0xace342809c821f 0x46436484f70226 0x241c37287130e2a 0x2aac442834f021e)) (q (w 0x43e4f1852b0552 0x123408cc61d17b9 0xc6e02d86d70922 0x213c08788e5120d) (w 0x14ac4f182a90636 0x16d2087c16d113a 0x17d41f984270ae6 0x38418185d5182e))) (q (q (w 0x268c12f82a5044a 0x14ac4f181f10c72 0xd4c031816d016e 0x23cc02a8811109e) (w 0x16c55588851062 0x46408788b3120e 0x5b444e82131836 0x2140408491091a)) (q (w 0x111c2228441010e 0x213a05bc05b0dae 0x32c444e89b51aba 0x154408852d1646) (w 0x1e3460d806d0922 0x23cc05b88e30a32 0x110422280851062 0x22142238081010e)))) (q (q (q (w 0x340a087c05b1556 0x2214248848d14d6 0x1e3460d861b1556 0x23cc02d86d70a32) (w 0x110422280851062 0x2062238081010e 0x204444e852d1645 0x20442789770636)) (q (w 0x238c036810f1166 0x2064cb805b016e 0x23da042c18d0139 0x123c2468081123a) (w 0x16c36b883111e6 0xd3c4fb405b8a7e 0x21e0f889ae8103 0xd3c5ba89bd0449))) (q (q (w 0x7c44728397072a 0x200c02a8862816f 0x201c1c081ba821f 0x78c02a8d81161a) (w 0x200208cc36f0606 0x924266811900d2 0x5242e68a8f050e 0x9b413781b9028e)) (q (w 0x207c145829114ae 0x36440681e309aa 0x466070805501d6 0xdbc1d7816f0f55) (w 0x13544008119056e 0x46416d805501c2 0x466070810f19de 0x184c30a87391179))))))) (q (q (q (q (q (q (w 0x6ee31b873882db 0x1d3c3b2801f0009 0x5b42e186d71442 0x22b43ea830d0bb2) (w 0x22f428e8227034e 0x2672002c8c10376 0x7e6398a7302ee 0x7c50082531695)) (q (w 0x20b200fcc7314e6 0x43c06c80eb000a 0x1607081191012 0x2804142845313f5) (w 0x137200fc1e3003e 0x1b6425c851d15fe 0x7c45e816d85ee 0x20b426a8345112a))) (q (q (w 0x202408780d901d6 0x1432c80e10232 0x3ac41688b9137a 0x230200fc11901b2) (w 0x267414581b9182e 0xc0c0f189b118de 0x7c06c80eb105a 0x38408780050cb2)) (q (w 0xc5c2b740058232 0x5de0c38068803f 0x1a20dcc54d0a9d 0xc5c42380e10ace) (w 0x211a0ddc84709aa 0x22d41444213862e 0x61c0cb809d04da 0x6ec0a382130493)))) (q (q (q (w 0x364075882d03c6 0x20b40f182488377 0xc5c0a380d901d6 0x7c0bb4213908e) (w 0x25c147826f0b9a 0x78c637899c803f 0x7c0a4806882ef 0x78c0708177116a)) (q (w 0x7e06c80eb105a 0x7c338866916f5 0x6ec1098847062e 0x43c08c800509aa) (w 0x2444481400581c2 0x24241668674803f 0x5de348841e8233 0x6ee35c83210c05))) (q (q (w 0x7f2109c8731319 0x32dc41241fd802e 0x79c06e84508493 0x9be0d088f884a7) (w 0x104a143c2190fe1 0xa3e3fc82191506 0x1cc218dc05b1559 0x16c3c4432180b6)) (q (w 0x107e02d873a8803 0x1cf2044c05b0111 0x16c3a0442780b6 0x111602d87348883) (w 0x1dca223c05b0f1d 0x16c397445380b6 0x122e02d87248913 0x1ca2226c05b0899))))) (q (q (q (q (w 0x16c3c2448d80b6 0x124602d899e891f 0x2eca252c05b181d 0x16c07d44cd80b6) (w 0x134602d86d481f7 0x1cb226bc05b0e45 0x16c57444f580b6 0x153602d87528a7f)) (q (w 0x32aa1e6c05b0799 0x16c1f0454f80b6 0x5fe02d817e87c3 0xcfa0bec05b02f9) (w 0x16c6b5433f80b6 0x173602d8ae48ae7 0x2c622e8c05b1281 0x16c02745d780b6))) (q (q (w 0x17d602d86de809f 0x3742251c05b0945 0x16c4a7467580b6 0x1b7e02d8b608dab) (w 0x41a163c05b058d 0x16c23f410780b6 0x9e602d827888ff 0x24e2391c05b173d)) (q (w 0x16c2a8472580b6 0x12602d80488aa3 0xdc2019c05b0065 0x16c529437180b6) (w 0x8f602d823c8e53 0x82396c05b1449 0x16c218402180b6 0x10c640e87e080b7)))) (q (q (q (w 0x22d41d4858b04cd 0x271a133c71b056e 0xba41e2472f8c22 0x18a401d47318342) (w 0xc042ee86d28077 0x1cd601f87b88c53 0x104443b855707e1 0x20fa1f8c4c70c1a)) (q (w 0x1594662473b8ada 0x1264517873d8ad6 0x1594494474187ee 0x28bc0fe85658992) (w 0x10ec31883f5151a 0x322a0fec09307ee 0x634315463195ba 0x3312315cc450342))) (q (q (w 0x642df854b151a 0x1d3e4608c45095a 0x923a9c21f0e31 0xbd42df843d15ea) (w 0x155c29584110c56 0x6644824025895a 0x24c01d874e85eb 0x195a3a7c4ad0aae)) (q (w 0x1cec489427184e2 0x67c622874e8caf 0x8f239dc5371182 0x6f4390423d888a) (w 0x1dce1b788b68e9f 0x75a143c5dd050d 0x19b445747859b3e 0xc2447047878cce)))))) (q (q (q (q (q (w 0x15c02e87c311de 0x1b9c52c834d04be 0x1b942c387128f13 0x1e3e31d89148f1b) (w 0x9e2156c2ad0139 0x9e607a83ab014e 0x25cc3558671115d 0x1a142de85830b62)) (q (w 0xb7c622818d013a 0x19c433488ae8fbb 0x23943ee89748fc3 0x6641e247ef988a) (w 0x204604784b48fe3 0x25d440ec1911069 0x20c41ac83c09063 0xc3418e822705be))) (q (q (w 0x11262248b1106fe 0x72415c82c10635 0x14414b895f16e2 0x20741e348318416) (w 0x1214230483986a2 0x227c17482d50b22 0x25c4372837f1072 0x20d2230c2f71226)) (q (w 0x2bc3f78485852a 0x244c4b8837f078a 0x21bc337829105ee 0x257c41881bd056e) (w 0x118440a8525052e 0x239c105861d1196 0x112444480f700da 0x112610586d7053a)))) (q (q (q (w 0x244a230c4b30031 0xb7c35387e10d86 0x18643c9867710de 0x170c11385e50c3a) (w 0x10f2224c449121e 0x242441a4591895a 0x6340d0809c8fdf 0x21ce45a86aa909f)) (q (w 0x20d243bc52b0b69 0xd3c493488581c2 0xb6c37c88350ee6 0x2d6448547739226) (w 0x321c3eb86e50416 0x1bdc2aa80691212 0x1bc416c8815106a 0x22dc36d82f70fc2))) (q (q (w 0x214c48988cb0e52 0xd0c00f47738ee6 0x1f5e4a188b6803f 0x1f8448986f1121a) (w 0x9a23b9c7731142 0xb6c54a41198232 0x177c3108ced11ce 0x186c1f988e68fc3)) (q (w 0x243c0fb87210eaa 0xb7c3eb47558fc2 0x22766c3828c8fc3 0x1f8435386af08f2) (w 0x2052452c4550ee6 0x1d441a48b39a12 0x22ee22a8773113a 0x17bc0a083e7067d))))) (q (q (q (q (w 0x243c3e180c30bd6 0x6f40fa81f703c6 0x11e425488e70522 0x1f8445d86ab094e) (w 0x1dcc3f388a50c26 0x57c15640c388c6 0x7d61a8806883c7 0x51c03b41f78792)) (q (w 0xa443cc8027015e 0x1de16f81e9069e 0xa4414580af03c5 0x244c1cb8294815f) (w 0x24240cc81911a32 0x7da0f1c773106a 0x214c16f81e31302 0x30e3b980c300ee))) (q (q (w 0x25c4259835f0d55 0x1f720f1c37f11ca 0x7de16f83c50e62 0x1dba061c0c30fad) (w 0x161c27942ad86be 0x11e647283c0867f 0x5343aa807719d9 0x1de06186590c26)) (q (w 0x1e62279c6e31225 0x1d9c40a8351103a 0x196416f84f30aae 0xf9c22b47318186) (w 0x2a9c3a58425081e 0xb6435588150936 0x314027891306be 0x534487832902aa)))) (q (q (q (w 0x214c102855711ce 0x196416f84f30c12 0x22dc03b8731064e 0x232c3f380c30e52) (w 0x244a027c2f70db6 0x11342a088af0d06 0x9ac146876b00ea 0x814027836904c2)) (q (w 0x196c304885318f2 0xb7c48784f30cbe 0xc9c32c8277029a 0x232c0618729116e) (w 0x13e41a82f70db6 0x5bc03bc49b1461 0xf1435587151a32 0xb7c16c835f03ee))) (q (q (w 0x22dc027837f1226 0x30c32c88cb0e52 0x7dc68c8484809f 0x244c16c8aef018b) (w 0x7a44298729116e 0xbdc06186591196 0x25c44294155809e 0x19640578799069e)) (q (w 0x55402782f70186 0x314489404f85be 0xb7c06186591072 0x2bc1bf804e815f) (w 0x13c39488b6809f 0x2982027c8a11196 0x6cc32a40af85b6 0xa2c3538257012e)))))))) (q (q (q (q (q (q (q (w 0xd1416d863b12da 0x13c061865903d2 0x18d439c8268818b 0x1244634890f02ab) (w 0x2b3c2ac88351776 0x2edc3f388cb095a 0x1aaa0d9c36f0df6 0x65c0c389130566)) (q (w 0x12441d78559056e 0x1a45de8c3d02de 0x2edc3f388cb102a 0x196c070855506de) (w 0x6cc32c8155121e 0x30c1b786fb08de 0x31641a80c510a6 0x1d9c0aac051177d))) (q (q (w 0x239c070881500d2 0xdbc37d8555106a 0x84422741b3818a 0xd140f4826900de) (w 0x12540628885106a 0x7a402782db0522 0x30c32c81b310a6 0x182416d82568187)) (q (w 0x3160f483450432 0x20d2061c0c3116d 0x7e02780c3003e 0xf041e1818d0121) (w 0x684003404f869e 0x6841e440c391f2 0xe6447280910367 0x98604f85f483ef)))) (q (q (q (w 0x28dc09585af09f9 0xb94327412b8792 0x18ec50743698c76 0x113e1808d1e881f) (w 0xaa42de80850031 0x62042c4ad0b0e 0x21ba154c18d0b12 0x21bc1ba890f13aa)) (q (w 0x28043284457803e 0x115c01f86f90cb2 0x121600f886f06ea 0x21ba279c5830e5d) (w 0x28022fac01f1a0a 0x1a8411181610f0e 0x115c17282d505d2 0x1b9c38c8343090a))) (q (q (w 0xd0c6368913072a 0x65441a46559226 0x1fba23cc91308f2 0xf1a23cc47905aa) (w 0x2de31b82e5016e 0x11e648984791245 0x51638a8145130d 0x112647384491279)) (q (w 0x1eaa042c52b0109 0xd4400f886f06ea 0x1a0e23c834f10a6 0x1be441a865906c1) (w 0x21bc0428d1906ea 0x20542248913003e 0x22841a7885306a2 0xee41d984850caa))))) (q (q (q (q (w 0xf821b0c4790d06 0x49c35d82a102b6 0x3fc19583251306 0x5bc1b0890b0a22) (w 0x205430e820b0d06 0x11e41a7835110a6 0x232c36b86551142 0xef44c1415b890a)) (q (w 0xe2405086bf084e 0x8ec5ef8c111772 0x82c1d78b770576 0xd861bd82bf0c3a) (w 0x22dc1dcc8cb0e51 0x2bf42dd43bd82b6 0x2ddc1bf87150d26 0xafc1bd83af02de))) (q (q (w 0x22dc00f886f0893 0x18dc429891302b6 0x1e6c40a447988ae 0xef4450883d16ee) (w 0x22dc22b863710a6 0x195600f886f02b6 0x244c32a858708f1 0xdfc0db87aa88f3)) (q (w 0xafc1d7816f16ee 0x10b440a465586f6 0x327c49b82e70f12 0x195442981f1068a) (w 0x244c22b801f10de 0x11e4180815b116e 0x258223cc3bd1142 0x11cc3524655868a)))) (q (q (q (w 0x1adc3a246838be2 0x143404d86890402 0x22842ba87090e0a 0x239c2048a79077a) (w 0x1bbc37888af151a 0x121422b86c71226 0x214a04dc4791216 0x1a0c1bf863716ee)) (q (w 0x22dc00f886f0e2a 0x1bc4457878702b6 0x115c36389130dde 0xe0c24846938136) (w 0x19745648acf02ea 0xafc22483af16ee 0x18dc429850d0df2 0x22dc43787e71196))) (q (q (w 0x7c0ad856914f2 0x2a34473840908c6 0x244c37786f1115e 0x242c24284570d8e) (w 0x1a204dc09b08f2 0x214c10b86af166a 0x7c44bc847308f6 0x26c50085f30be2)) (q (w 0x1e1c45786930d0a 0x7c36386f10dde 0x56c489848508ae 0x22ba04dc3bd1142) (w 0x160c41a80690ade 0xce41a3881502f6 0x5bc5bb837f0e26 0x89c15f8223075e)))))) (q (q (q (q (q (w 0xef445086e70602 0xdec04d84851226 0x56c45b801f10de 0x10b432a88b282eb) (w 0xc0400f817510a6 0xa9c342867f1402 0x2284489809b0dce 0x115c0ad88b7077a)) (q (w 0x1c4c2be81b482eb 0x14343738b7706fe 0x18d442988e70812 0x7c43781750c6e) (w 0x56c45b891308ae 0x242c1de88a10602 0x26c242847914f2 0x7e0ad88b70bea))) (q (q (w 0x1f0a04dcc7304d1 0x5d663980d501ca 0x5d204dc3430135 0x65c04e417586a2) (w 0xa9e4728714836b 0x25ba1dec01f1ab5 0x4243fb44498c36 0xe241f044578fbe)) (q (w 0xea21f0c3250656 0x2b3c19082bd070e 0x367c6e444639296 0x11ee2298d4e88f3) (w 0x1afa242c29f0d7d 0x28540ac829f1432 0x140c56b8aa50bfe 0x56620485c307c6)))) (q (q (q (w 0x15a61a789bd06ed 0x20fa2becc450f31 0x2b722b4c8c10ad2 0x2be448c45f583e2) (w 0x244a32ac6ed11f2 0x15a402a86939536 0x11222b4cd77103e 0x23c2224c6430c82)) (q (w 0x14dc2df46a180c6 0x2e0a398c4ad0326 0xdf4635473983a2 0x3e410287268eab) (w 0x1dce3d68d39064e 0x22a21bbcc7306ed 0x3f4190831b0f02 0x276429f478781fe))) (q (q (w 0x1be432d830f18aa 0x1e6606e8dae8f13 0xf02061cc450185 0xd2417280c3188a) (w 0x1e6e162879c8187 0xf1a3cec9e10f31 0xb223ebcc45033e 0x13b23eec23b04fa)) (q (w 0x1c9a18fc6bb063e 0x8cc16481c916e2 0xb2604985f28467 0x2694404834f1001) (w 0xb4616889308fbf 0x27e218bc3171051 0x40427647e186aa 0x12b435244c18982))))) (q (q (q (q (w 0x1fde17c86d48fdf 0x16ea40ec6351b79 0xdcc40248398952 0x221625685be907b) (w 0x12b429e48a58a62 0x272454c5bb0b72 0x11e42a848b3895e 0xf6626583d888f3)) (q (w 0x132e0ce818b0139 0x149c26386e5067d 0x1e243c2853e867f 0x154631086f90cb6) (w 0xefa020c7f50081 0x17447c834d093a 0x1e1412382e28f0b 0xcbc1df42478d8a))) (q (q (w 0x91c1728255093a 0x35c3d44247869a 0xd34172863c85c7 0x117c04a81b88d8b) (w 0x1bcc0688c4710da 0x9c171806d0a72 0xcd431b869f0e2e 0x17412a825f0422)) (q (w 0x1f840cd88f90726 0x4cc123834d05ca 0x25662286c50082 0x34602e88f9077d) (w 0xd341db849d04aa 0x6e636b8c488267 0xede28684090c36 0x244c66581591249)))) (q (q (q (w 0x1ea447c88e101ae 0x4e463d805d0496 0xedc01a80f713fa 0xd3420c861b0a1a) (w 0x24c41088201048e 0x1b5c04a8133042a 0x1a8409c424b8082 0xefa1dbc34d13fa)) (q (w 0xedc08683330122 0x24c4123834d0496 0x92e04a8133042a 0xd3408889b30ca9) (w 0x92c38e891a876f 0x4cc10a8931076e 0x127204ac247012a 0x1e04a800705a2))) (q (q (w 0xcda04ac637111d 0xd34120805d11f2 0x4d41cf4133800e 0x91e49f88e68483) (w 0x92e62484851355 0x16fa168c02b000d 0x118447c407b80f6 0xe7e0cf87d7188a)) (q (w 0x21e449283df1125 0x7740f081df0846 0x1ea21dbc041000e 0xb441db83df8846) (w 0x244a123c24701ae 0x902123c2470846 0x18ec1234241869a 0xb8e21182e2848f))))))) (q (q (q (q (w 0x2441dbc3931311 0x1c1a681af13da 0x1c01582e2835f 0x34c41a42e3835e) (w 0x6bc17182d10f86 0x8fc1df41af848e 0xd3410a8931000e 0x30c4fa8c6a848f)) (q (w 0xb4406a86f285a3 0x1c01582111b1e 0xb4619a832f072a 0x91c1688b310185) (w 0x14e40614247835e 0x91c0d784d50d1a 0x23e425985be85a3 0x1f5c62285970a96))) (q (q (w 0x2440cf8423073e 0xb44123834d076e 0x245c5c388e885c7 0xcbc6638ad6865f) (w 0x10436b81bd0846 0xedc048825d0c26 0x90407b8247069a 0x6bc171851505a2)) (q (w 0x97431d800703c2 0x91c1a683b70122 0x6bc01583de835f 0x1c16882410212) (w 0xe5422d8594835f 0x1b4427e802b0a5a 0x1b4120833713a2 0x4443768a4d1506)))) (q (q (w 0x91c1db81af0976 0xae0038041069a 0xd34099813101a1 0x1e003802b049a) (w 0xa8c16d8add04e5 0x8440f08b4105e6 0x272015c34d060e 0x34244784041842a)) (q (w 0xac3ca830901a3 0x97a098c05d00ae 0x23c44ef886b14ce 0x35418481091106) (w 0x184c09880071162 0x186c30a88ed069a 0x263 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,864790644794236972),(3,106115154387097),(6,128657491853445),(7,6107627605),(8,633883637795493608715499864216),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(15,140751716917332),(16,1947272272896231458111050769104902),(17,70125077104573321095487640),(18,633894216818887559941291032672),(20,125358554259597),(21,8560320675132556468377),(24,9445795941159391469737),(25,257520544789376820230125551640),(27,531481937547378695),(29,9445791439210440949862),(30,105010273116201),(31,15638241382),(32,824251651749822608),(36,2089328376143321511229624991162374),(39,9445602264933125660768),(41,9740205143287027277828),(42,5704785945),(44,8560248627436069265541),(45,18112881600839644942529369742768226310),(47,905319193217540233),(50,756688309946753156),(51,900803498022609028),(52,990908476992716841),(54,13423403111),(56,905332389907341457),(57,1153052361860161737),(59,1004417622379003936),(61,348485037102104183758485866426231872954464),(62,48384216432659),(63,35738154844191),(64,1148524020133961897),(66,9445881501855260352608),(67,815244452360388652),(68,1823983139865886726),(69,14362927207),(72,106114751733918),(73,15369789542),(74,1049437680566042676),(76,77078097816448050262253670),(77,8449478081104519077972),(78,11678236816),(81,468396903785332753),(84,8707732492637753811089),(87,9445795929614049452201),(90,1067481769849749549),(91,5192928277172987617382515602620519),(93,77378373754333815217905815),(94,9445732885817342435424),(97,106115154387040),(98,824258249222332518),(99,77380660758732454326886425),(101,17281708413190526589696146536373886992),(103,1826971),(104,60453043290796089104531528),(121,1004359347591618633),(122,4362526768),(125,1783460090746109958),(130,10256777031044749778962),(131,3800475182280951169068),(133,9445732883617312669792),(135,864785696656367660),(139,824258248080457768),(140,58337349296973446831644756),(141,963857191877664914),(142,105009199374361),(149,348490021849149432200145733840345769377888),(150,3984965150914137309189),(152,60453043250254895962202215),(154,869295345141883030),(157,94018646556722),(160,7248552027),(161,454910296507916324),(162,5192928277174057555558185134530598),(166,125906229502054),(169,729663412841750553),(170,725127923417554969),(172,2393581855892634962867146916962310),(173,1153038065792884820),(174,824254399589310608),(176,77380661402819776862339216),(177,55529028624429),(179,1062975417148006469),(182,4021845119465507184665),(184,8449568168489692463236),(186,8449563654994997223508),(187,77380661362271436223537248),(190,15089873537195483340806),(191,19344510362924130062434310),(195,88521357631584),(196,106114751668377),(197,88521357598816),(198,106113677910112),(199,905318643394617489),(201,88521223381088),(203,88521223315552),(204,106113677893728),(205,1148524020201029785),(206,88520954880096),(207,106113677860960),(208,106113677795424),(209,9445795925764081000593),(210,5940563246247708852321),(212,3579091737044815364113),(213,810742501396193341),(214,55528491655203),(216,531454995149824019),(217,9445602261634255036512),(218,783714856452989024),(219,968378385771700377),(220,31435871735624143372337174),(221,35667149065308140458106903),(230,14647012067838475444230),(235,119989614136321549866778630),(241,42540468463932275369824750559830622249),(247,1062975420436652134),(250,66498742367588302514815017),(251,77380661164113602844893280),(254,574473397201542202148795498592),(255,65893098789592479042961548),(257,64877964705827),(265,140750441865369),(267,77075773324007489383063655),(268,100616656707686),(270,100616522457190),(271,100617059360870),(272,819750800968704165),(273,783718705347706983),(274,819750800901554279),(276,292180447668748317349927657494),(281,35901523821778911651381551338553311685889191182342),(286,240180317111203893880843010054),(289,100067035119783),(290,463904850170945558),(292,117110069280820),(293,160630891567252745917473382837622036103174),(297,8449568165191694459012),(304,359033743667864827568477904900),(305,32989040205869),(306,53332220239957),(307,77077802447843943877451836),(308,99516675235924),(311,869299743725199456),(312,75566645439072129009442979),(316,19647332235249081641140230),(317,4021660451537135378458),(318,3837197511650619736072),(322,1062975419295498403),(323,1071982617677865062),(327,69218382699329952165290086),(330,631420753780200194819241025624),(331,3800358072196287201305),(333,4353900032388126613551),(334,64874877337622),(339,9445881514501053358224),(340,77379222417164391754752096),(341,1153061708111528038),(342,9445881513398253199462),(343,9445764386822726983849),(345,140203772854416),(349,35737819275309),(355,240180317295711867015256023046),(356,1062977070777532518),(357,97318390276254),(364,1148524019999678617),(368,1148542162075721830),(376,434221),(378,9445602261084834865248),(383,70126146975193350909665413),(386,9076843043634604195911),(389,75566940577960761782354100),(395,105559626350633),(397,163424709612943488351884935172),(399,35666780062882018242256947),(400,1783450743219552262),(402,34088551759894),(406,59380138156092),(411,855785096552431766),(414,9076626847212990832787),(415,1148536116775272544),(431,17114718310),(432,255041944664627936758799343622),(436,633892101309401717029830402217),(440,224304801685549),(443,1144040211783000221),(455,1153027619090071615),(464,106115087179830),(475,7121271975399778410649),(476,116553870221367),(477,9076870068534930620518),(478,140751716122689),(485,60452932272520438678724660),(486,262473817026188621641226010630),(488,4021719004379605180441),(490,108312768168068),(491,109412279795844),(492,117112149655684),(493,124805442584708),(496,19607451737810179669983394804158087177),(498,414379549934559237),(500,70126147101307335622434980),(502,11953868503918762827780),(503,6778429481),(504,968391031362732128),(506,1031441426146500710),(508,688330328327437770552456183826),(512,1783483732595408962),(513,116561655931021),(514,14966546578),(517,179226167279687),(518,179227241021511),(519,9445881498006969508009),(520,118210990497894),(521,14362935495),(522,9076870068534930358374),(523,1071984267951915110),(527,1751925545827958790),(531,1765436344710070278),(534,954857690344464409),(535,128106460422247),(536,75565981266202486929530982),(537,8032096675654088038385333802631174),(540,9076870065234516426854),(541,8449568162992670687328),(544,1805968741356404742),(545,119989614136328148010287110),(546,1841997538375368710),(547,1837526928123854914),(548,4353922552585622577225),(550,1824016129241743426),(551,9408668240540769443993),(552,112710814679172),(553,1769972933713297474),(555,8449433037409784758374),(556,218258830065735),(557,120407396073604),(558,129203489095812),(561,119687235102965552768163846),(565,31435502800738821360656454),(566,15302295652),(568,15905234989),(570,1153052361323290800),(571,1153052362061488304),(572,3136243763094936199174),(573,4095654615407145795630),(575,2150158270166174178968100162125830),(577,77076917031147808721412198),(580,1806001730732261442),(581,1751958535203815490),(582,32040076413534074370097218),(583,32947139744651717296799788),(584,262470491963644309505084358662),(585,436900846807654432),(586,1062946280693899397),(587,55529364168745),(588,1031445275377049801),(592,1513254010118275088),(593,29017208385589903601303558),(594,2393487760056462351299445629517828),(596,14027432032),(597,1153052360249286801),(598,14027399264),(599,114912455172192),(601,14026940512),(602,941364485729419361),(607,4353850486194484994118),(608,4353854988144777551891),(610,14647120165776485146642),(613,95668317397088),(614,29016581061176261829853190),(616,2211005498977129266811581814259730),(617,8634121187518869840077),(619,269898132199356599952585670679),(631,2393542236975084184354286167466009),(633,9445881521097921052768),(634,163424709428498568361369796612),(637,574469467897426504574728593493),(641,463922444504834121),(644,6778748973),(649,454916894853079113),(651,436900846605959193),(656,436889297707253777),(659,119311441764448),(661,119311441666144),(662,119311441272928),(663,1148540513479434336),(664,119311307448416),(665,119311307055200),(667,119310501748832),(669,100067035111527),(671,1783483733065089084),(678,1825570387029253901118225424449542),(679,1783480984286019644),(680,30528955942418747023073286),(681,827437),(683,15638012006),(689,531485786106380338),(690,8449595192838920413280),(691,121510732996704),(692,17047134377),(693,121510330736736),(694,121510330343520),(695,121509793472608),(696,995415378645057633),(697,1967616583733309235232264633556998),(702,869295894763405408),(703,866587347456169585243265957918),(704,122610245099616),(705,140202699612256),(706,122610244640864),(707,140202699579488),(708,122609976205408),(709,140202699120736),(711,396363500479750149),(712,8560262138234951237728),(713,1004422578033639521),(714,1144036915529629793),(715,1144036915530088606),(716,125907236135081),(720,1031448572636463206),(725,122610379268192),(726,454910296507981849),(727,122610110439520),(728,122609573568608),(729,141302076940384),(730,9445732885817342951520),(731,8191345279406278180960),(732,9445732885817342558304),(733,9445732885816805687392),(734,140202632290479),(735,9445723876418527690848),(742,17614238560733868625210678562731171846),(743,15053020601789300105250),(744,14811038588914364519153670),(747,237713201929364845971105841158),(748,140199075274854),(750,16577388646),(752,47152018080079915230937104),(753,50583374045209),(754,1049464070926041191),(762,1058473471150301353),(765,1144045712696500327),(766,4353931557584444645426),(771,128108473950310),(772,15637749862),(773,77077581158982553905078375),(774,16577650790),(775,8781618563517892575334),(776,17114783846),(780,495452590638030889),(788,9224389965831564861542),(789,8560226105037402456160),(790,7969961829224621981798),(791,1031442525658071142),(792,8560320698775345209508),(793,1062975417483559014),(798,7416419876731041906841),(802,1031441426146500777),(803,47834460618777),(805,9408947493956987895987),(806,900819442149245000),(807,633895425966095133300089233584),(808,116560380575828),(809,58337091042556414965039261),(811,139652808573012),(818,77380624392205597028302920),(826,250089580044554085397669478406),(828,201218077835310),(829,9445777926760882086064),(830,9445881498006969516134),(832,109962437927015),(833,77380034168492423705805005),(835,40878588658308655252281199112474664996),(836,463922444504809545),(837,54432000311381),(841,17047134292),(844,8560230603689764896913),(845,860240859504279577),(849,1071984266945257574),(857,6107603004),(863,4095654591214802567174),(864,29319882616417069132341273),(865,1153061708313092311),(874,262470491963644302907209203716),(879,141574247927619703263784386341938000871428),(881,9408902454660233035878),(884,1062975419899781222),(885,140203102093414),(895,50582702751789),(897,77380661420849019315822694),(899,396351403905458184),(906,1153061708313116862),(908,9076667383459068944550),(909,17249067104),(911,141304358510688),(912,129757741351014),(913,32039854998554296940249104),(914,2393581855892598078376851628589100),(915,14499438098204019703812),(916,4429717559),(917,14647012050793696116740),(918,1159728594007875671700569129997916985918373894),(919,1153061709118423142),(920,9445723868168767873120),(921,2150187987981889525463080228667396),(922,129757741613158),(924,3837377653436489867269),(925,76775239059622356155367488),(926,1144042963045359712),(927,14757800630218742456338),(928,76775349866221680289456224),(929,1301589772346810386),(930,463924643527991334),(932,3252503),(933,360328107062009881),(934,499956736397221924),(935,129757740843045),(936,3219739),(937,74356059205296692793827430),(938,53332018634797),(939,1153052362061512813),(941,1153061708850094302),(943,3252517),(944,4990039799489383772207118158020710),(945,3350821),(946,64877763403795),(947,116561655046169),(948,129207046316134),(950,69218936178212807294337126),(951,9445804952204587901030),(953,7971279148033941493983188487290884),(954,64874877280281),(955,7674750851107746095244),(956,125357210992685),(957,3285317),(960,3252551),(963,10779734354274032176319467837779868041422905065476),(965,31435318265738591692202009),(966,9445881521097653338208),(967,9445795925764081000544),(969,468429893160771625),(970,900808995714924616),(971,774708206148550700),(972,117110136389788),(973,31435871632023757810442248),(974,959367887847792796),(978,756693807639068712),(979,3837386664484639416328),(980,139648849559684),(981,954851092133806121),(982,14499438109751106387972),(984,1053967671761666148),(986,855784545454309478),(987,89070912028804),(988,1062977070777794662),(989,1148532816898154592),(991,9445881511200907837542),(993,954852191243370580),(995,8781695138458540515430),(997,105559894695977),(999,35666780062882018712018969),(1000,55617339989819574940057736),(1001,125905692598374),(1003,7121298997547969486944),(1004,810737003167514676),(1005,633902377916810256422140182630),(1006,6166110030383342991776328167063560),(1007,833265441161150488),(1009,9408807862025627959398),(1010,1053962173263577112),(1012,4990007617582793082266803685818393),(1013,1148545463496261734),(1014,9445881513400602271846),(1015,9445804952208547586144),(1016,9445602264932790018144),(1019,2150158270166174224009592718802948),(1020,1031433178601300070),(1022,9076870068531105128550),(1030,729666712316706840),(1032,941364485729673313),(1033,105563585749045),(1036,1062975417752035430),(1038,69218973125754597615665304),(1046,864780198695960640),(1048,2109625636493197938334576721207319),(1049,128657491853468),(1052,9445732885816604360800),(1054,98966247546904),(1061,68915856024422285364953133),(1063,106114550341728),(1064,105564659490869),(1067,3800452665933491224649),(1069,9445602259984987791520),(1075,423386199433338905),(1077,11879653534),(1081,9445804952206936744094),(1083,77379443800615123703898208),(1088,12214337590),(1090,9445723876418057928800),(1091,77380661164109754017366173),(1094,77379369959587935748825184),(1096,3557179437),(1099,77076437420313189824143526),(1100,108312365498509),(1102,8818606645399898136716),(1103,12953460894),(1105,30240126902313),(1106,9445723874768790487136),(1108,633892403614634591978979000416),(1111,1053962173800874068),(1113,941362834717261920),(1114,11879686302),(1122,1026913084486623269),(1123,212947450041573385342862540804),(1124,119988322805685195720671236),(1126,7416383839136856023180),(1128,8191327264458147430550),(1129,71939646448133430381445222),(1130,109961364119641),(1132,117661167190105),(1133,3984951630217771065385),(1134,139651399745625),(1138,140200686117008),(1143,140200551833744),(1146,12819243169),(1148,106115691372688),(1150,70125667436400930001584260),(1152,106114751766686),(1154,1153027619761332384),(1168,1153061708111732832),(1169,140200686059680),(1171,9445881489759491457181),(1172,8449599696438547857609),(1173,117657945514073),(1175,4058752127206357917737),(1176,106114550341785),(1177,7379512873936181411912),(1178,900820541996081253),(1181,3984951623619828949028),(1185,884801),(1186,9445602257235738886297),(1187,15089733908562725355524),(1188,9445804950007443751057),(1190,1941564),(1192,4026982453),(1193,9076798003793328914582),(1194,12885336100),(1195,77379960349964539169898641),(1196,7416419875631530279070),(1197,486445391383207977),(1198,8449590678241492107427),(1199,3800358068347996520473),(1201,436884902144081945),(1202,8707917141872414662796),(1203,491573),(1204,454896551404675113),(1205,8560118005452541993105),(1206,7416415375880193605790),(1207,35667370430758769427931209),(1208,463904850171019305),(1210,1153027620231028896),(1213,9224389968582357172326),(1214,5192871329514251331994331001659550),(1215,35737685041193),(1217,4058752127205888016406),(1218,9445602264932320272537),(1221,9076798002144061595846),(1222,1153027619761160345),(1223,9445777926758532939921),(1224,35667370430758769427669033),(1225,9076798002144061595798),(1226,71335183677961896250147016),(1228,463901001410486308),(1229,9076770979996407218326),(1232,9445804950007913652393),(1234,833265447134036008),(1235,1049449226176331828),(1236,8412440461270913384512),(1237,33249297426088779860983830),(1238,9408902433218614861925),(1240,97318120980524),(1241,65288783422205408773849233),(1242,67103352950386161659338793),(1243,990910679707459780),(1244,5839167556),(1245,869294245227561123),(1246,101167217844387),(1247,130307497607301),(1248,7268485587786690797638),(1250,1071965574308085862),(1252,3691421732),(1253,1153061709118160998),(1254,140203101831270),(1255,56631627382820),(1256,9076626847213192241302),(1257,8560320698775009566884),(1258,6778486829),(1259,1148543813423792230),(1262,4353854988144777797702),(1264,101167217877155),(1266,9408812373323179147414),(1267,70126146975197199200444552),(1268,1031425481348817032),(1269,125901397082149),(1270,8560118009301034098824),(1271,201218077835327),(1272,14362771575),(1273,53332220223556),(1274,12080873533),(1278,9408708773487305965718),(1280,1062977070777671843),(1282,434212),(1283,1044961020786090148),(1285,1062975421309165769),(1286,819752450236145829),(1288,1031448573777617060),(1291,51682885672982),(1293,35738288791561),(1295,257520848017082000808675057681),(1296,59380540940324),(1297,4362510372),(1303,129208187396292),(1305,7248289837),(1306,88515048620092),(1311,8449599696438547857613),(1312,76770700660638330011238416),(1313,9445602264932320223377),(1314,32988905971717),(1315,3800358072196287201288),(1316,100063477383175),(1318,7932928714643804045465),(1319,3557138473),(1320,40134926082070),(1324,77075773301490041740353689),(1325,3837138964855463813125),(1326,1031441426414936227),(1327,9076653869361651851427),(1330,3984965149811873849380),(1334,396356902134743065),(1335,382846103252631577),(1336,1031448570488430677),(1338,454914145805574217),(1339,3837377679278167588900),(1343,414379550068875332),(1344,17047142519),(1346,17047134361),(1347,56629211357225),(1350,125909249663177),(1351,140204578537635),(1356,55529699713065),(1357,17047396533),(1358,292766964148150304),(1359,531485236082286662),(1360,1153051260939010159),(1362,463926292795432998),(1363,391847256133091353),(1364,53332018634788),(1365,53),(1367,30240126902308),(1368,53332220223570),(1370,9261121310098747441318),(1371,753717),(1372,753729),(1374,1112510068736827588),(1375,4362510386),(1376,532533),(1377,396347005456244744),(1379,860279345967980594),(1382,1144045712361414830),(1383,436884902009708561),(1385,9445602261633785397393),(1386,6174449709),(1387,4353827965997123420182),(1388,1810485),(1389,884781),(1391,129207985578148),(1397,396343707391172625),(1398,6510305340),(1401,1053962173263970376),(1403,5571448186699267104850),(1405,1062975419295539364),(1406,1810492),(1408,71335183677927803335671893),(1409,50583374045252),(1415,77077470564091997629104212),(1416,463904850171043881),(1418,1941596),(1423,633883637500336694137533497496),(1424,8412471985915394564120),(1425,8191327264457341984921),(1427,14831493165),(1428,2109588495269298967992738181750792),(1429,7932955736791659724959),(1430,117657945448533),(1431,9445602264933259804825),(1432,6510256181),(1433,35667112104275346490728470),(1437,7248552021),(1439,486445941139071012),(1440,8449410519962276364451),(1441,486444290798067748),(1442,884789),(1447,15905595477),(1448,6789181034780523896965),(1449,35666780062882019517325337),(1452,4353823444802960932889),(1455,3800421139085892444185),(1457,4353927054535982620710),(1459,6174728277),(1462,70126147164364328548991108),(1464,3837170490052855488520),(1466,8560118005452542083217),(1467,35738289020969),(1468,1053962173263740972),(1469,1053962173263904832),(1470,1053962173263806516),(1471,50583441154067),(1472,3025513753557407571987),(1474,436897545118228497),(1477,4353895527687310065702),(1478,463926291654434857),(1480,463926292661215268),(1481,101167352160420),(1486,74356833941526190629372056),(1488,9224480048271284650147),(1489,3800421132487614603289),(1492,1765463836863447070),(1495,1053962173263708200),(1496,12214779971),(1499,35738154819625),(1500,7181140013),(1501,53330676514847),(1502,35738154688537),(1507,490942942824538189),(1510,1053968221517553861),(1513,396339309344661509),(1514,48380659310599),(1516,3837251552646923583513),(1519,468400752277372933),(1520,125357748199465),(1521,9113754549483296104617),(1523,106115154485412),(1526,100067638698036),(1527,436884902009765913),(1531,3837125451857222836232),(1533,1148524020133961894),(1544,3837170491702391414819),(1545,65965048824849939653355528919397318662),(1546,35737148137504),(1556,125906229436460),(1557,1031425481885761580),(1558,1031430429822328876),(1561,3579064697305511960584),(1566,292766963879583761),(1568,74356059205296692592320662),(1569,12885401653),(1570,17248559200),(1573,50033685340228),(1574,141301472034900),(1575,396343706921345032),(1578,3837377668281373466660),(1579,14905257468874591666192),(1581,14228553812),(1583,9445881521098995540151),(1584,12080840728),(1585,3837377679278167367685),(1588,7181475900),(1589,6510256188),(1593,125906430894243),(1594,436889298781077529),(1596,64874877411369),(1599,436889300391763993),(1603,1148555360443310255),(1606,6778527789),(1609,9445777915215808602288),(1611,8449514110450958409861),(1612,12081004605),(1613,8449545644995675234437),(1615,9408668240540568248489),(1619,12953501750),(1620,9076626847213796245663),(1628,824257699868868660),(1629,454911946580967497),(1634,139653681987788),(1638,55531847393340),(1639,56631627194409),(1640,12886376512),(1641,1941725),(1644,6778429485),(1648,3579064689608527888401),(1649,434226),(1650,6510256173),(1651,7248511021),(1653,54429986775078),(1655,1941569),(1656,1148553157863170223),(1659,3557138458),(1661,59380406591561),(1663,90716957892709),(1665,1031430429688012966),(1667,1941549),(1668,9408663734191557648528),(1670,64875347238950),(1672,1153052362330144913),(1673,7711207445555250233352),(1675,8707894651364685750405),(1676,116558433886297),(1680,2080948),(1681,98967589756989),(1682,810740296265998376),(1683,6510256193),(1685,963835197349601287),(1686,810737003905884212),(1687,292768064666443817),(1688,1031419433027993733),(1689,12080873537),(1690,117659824472129),(1691,900805694293991495),(1693,99516272549972),(1695,864780199165837376),(1696,864780199434330176),(1697,117659892129878),(1698,609122116668419432823647404168),(1700,98966516015165),(1701,100617461989529),(1705,436900846807425041),(1706,98966314844212),(1707,105563384610880),(1708,8449581680390435315910),(1709,116560312827969),(1712,53332153114692),(1713,1031423831544315944),(1714,8412616112100734443564),(1715,3837377684775725506565),(1718,10256772556582583205911),(1719,864790645600100416),(1720,53332018733101),(1721,4362526773),(1726,8560081976655387877385),(1727,35667370430758769427734575),(1728,100617462063273),(1729,468429893161033796),(1732,6778691661),(1733,7181475932),(1734,328789163828871193),(1735,89070979194932),(1738,531485236149411907),(1739,100065826226228),(1742,968374536876777616),(1743,4026966035),(1747,959366237305110552),(1749,31435797948640151952490501),(1755,1044961021390299300),(1756,47832917008409),(1762,9445804936813304217769),(1763,7416487432919978786868),(1767,1004350551364132889),(1769,46734412054573),(1770,423386749323616326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c43ca80df105d 0x186c30a88ed0056 0x77c12d41318c26 0x17406841338422) (w 0x1b9c6a240d18602 0x3943ca85690422 0x24cc0688301069a 0x1c56088b081a3)) (q (w 0x34606881af9106 0x6be06880d5035d 0x1c45c8d431a69 0x325c05f8c9a83bf) (w 0x90625980c0817f 0x45a123cd8f1049 0x352208bc22701c2 0xdac1b681171a5a))) (q (q (w 0xd34376811113a2 0x1c6a08812822f 0xd34376811113a2 0x45c003887d022e) (w 0x45e00381171ade 0x34fc00380d31051 0x1bb408889d1000e 0x4e2126c1df069a)) (q (w 0xa8e02e8273833a 0x37c126cd330499 0x2b0444940df81ca 0x1edc4b38d8e85a3) (w 0x45c1a689d101be 0x37e0ef81110dda 0x37c06a80d30499 0x2e005824681bf)))) (q (q (q (w 0x2744088c6e71125 0x44419e4117869a 0x2c1a681170fb2 0x45e10882468017) (w 0x170c35e400b8016 0x327c36782ed0132 0xd3444788930dce 0x1b6444484b909ce)) (q (w 0x2ccc3fc41df81be 0x1b6427384131106 0x2fc020825a848f 0x279c04587d903e6) (w 0x91c031863908ae 0x3dc06f84e7069a 0x272020c10d0212 0x1404020810d03be))) (q (q (w 0x2fe005888901be 0x120c068861702b1 0x139c1a68331112e 0x1b6408681090f9a) (w 0x37c2808041111e 0x2562068c8930016 0x5644418071005e 0xd34241808b0c2a)) (q (w 0x1b6408687cd09ce 0x14040208893111e 0x23c005888901be 0xd3452f87d9017e) (w 0xbe00581110212 0x2c017833301a1 0x192c684402f9112 0x33fa020c6e711de))))) (q (q (q (q (w 0x17412582550c82 0x15d42bd8041013e 0x8044d584f10cee 0x120c4358aa50812) (w 0x1f34273834d1106 0x223c005810d01ee 0x37c28586d90c26 0x84434c40418c76)) (q (w 0x14d402c843d0fb2 0x97202cc05d069a 0x220c552820105ce 0x139c1a6808b00b2) (w 0x37c017800b0212 0x139c241805d111e 0x10406f800b021a 0x16607387d88083))) (q (q (w 0x1b9c02088ef14be 0xbc0058109069a 0xbfc3ec402f9126 0xd34435802b8056) (w 0xae1a6802a8083 0xc1c0f08b751a11 0x18dc02040bf869a 0x2c084810d005e)) (q (w 0x1f6404a80be8017 0x224c37385df067a 0x1642017c117069a 0x5da05fc0630a6e) (w 0x224c2fc871b073a 0x2540158041005a 0x7cc00485df0016 0x114c5d44009805e)))) (q (q (q (w 0xbe0d589d48057 0x224a020c7d110be 0x1f64183805d1a12 0x10204ac0e701ae) (w 0x223c1a681390316 0x38c00585330012 0x25407380d70fb2 0x217c071802e8083)) (q (w 0x1f64020810d0fa2 0x2541a680e701ae 0x1c6a017c009111e 0xaca020c8930016) (w 0x1b2c38887130b16 0x1b9c0058d0911de 0x16fa04ac0411126 0x174060807b0292))) (q (q (w 0x80419e407b833a 0x9c55289d10fb2 0x9e06f834d025e 0xa4038888300f6) (w 0x21ac259808b0182 0x37c44784e70906 0x2401788930dce 0x67402e808d0082)) (q (w 0x902014c00b012a 0x67408487d900d6 0xd3404687d10596 0x9c060402f80ba) (w 0x14dc44184830966 0x1b9c06f888f09ce 0x67402e80091126 0x23401482cb0016)))))) (q (q (q (q (q (w 0xbc1514009812a 0x2c04a80290012 0x2640ae4009869a 0x342447786cf066e) (w 0x177406f84e7069a 0x113c542400b8432 0x17c1394027868e 0xa619982b1013a)) (q (w 0xd7c2ab84130871 0xb6c31e402f8fd6 0x1ae31d80be8083 0x6203dc5270861) (w 0x197c02d40958aea 0x149c4cd405b8cb6 0x1dda05fc1150133 0x213c1e340d18962))) (q (q (w 0x422088cc450213 0x18e412f41098e3e 0x32407f84c4822b 0x45e04a85028193) (w 0x18b44c581690b29 0x1c6c4e5412f8822 0x52607088228273 0x14dc014415d821e)) (q (w 0x5760ae885e8053 0x14c421d808b1ab1 0x3bc4114169895a 0x574437817790be) (w 0x574560886282bb 0x62e29389b682bb 0x6761008b630431 0x317a0d5cc9912cd)))) (q (q (q (w 0xf120efc71d0dde 0x227c35541e1913e 0x7ce38e87050b16 0x1c742de884f0b75) (w 0x6642b688a48483 0x14a40974247988a 0x31143c7412f898e 0x5de55581768497)) (q (w 0x2f9c0ae424d90de 0x6ae0d5885e84b7 0xf0212fc18d113d 0x96c0d540bb8176) (w 0x9ce44f83c884b7 0x31141e1825f0781 0x9ca151c15d04bf 0xe441c9884f188a))) (q (q (w 0x1c7405d42738546 0xac63138bd88547 0x96c0de8aa90499 0x1c6415189fc849b) (w 0x1b9c126885f0602 0x9cc0ae8879072a 0xd0c0d5424d82ba 0x2f1a0aec24d02ba)) (q (w 0x264442041ab8ac2 0x17e43098637007e 0x218436d89c9037a 0x1904321865902ba) (w 0x2de2126c65b10ea 0x12cc254816182c2 0x1b942c382410b7a 0x21c30e884084b7))))) (q (q (q (q (w 0x21d430985f90f72 0xb8e0438afa84e7 0xb8c42089910e69 0x1b6c126885f04e6) (w 0x190c0ae88610cb2 0x93632d88750c82 0x102c25686c116cd 0x9ce0ae886110d2)) (q (w 0x2e44212801d03b1 0x83413983e30b5a 0x19dc24d86010bfe 0x1d7c3c086a70d5e) (w 0x47c087884105ca 0x170c0ae88610db6 0xd3c372812a803b 0x27cc42f8871096e))) (q (q (w 0x1b42d680c71976 0x7431d88691aca 0xb944d685df0e3a 0x218408f810f1082) (w 0x1824371401d82ba 0x1964172848f003a 0x2194200811f021e 0x18ca00ec8410356)) (q (w 0x6f458040c7810e 0xbbc18889c90dea 0x196430380c710be 0x31e0ae886110ea) (w 0xa9a00ec01d10f1 0x27c5c2858706be 0x19e424888710c32 0x1f243ba8c7902da)))) (q (q (q (w 0x21e438e844d0f66 0x2194247811f021e 0x218436d801d0356 0x155412d401d82ba) (w 0x1c7432384df10e2 0x21e44f9811f021e 0x4ae31f824d07ba 0x76095800f0039)) (q (w 0x21435e84b910e1 0x1fb42e1872910c6 0x1c6c36d8865095a 0x4ae0ae886105ee) (w 0x29dc42f84bd03ad 0x35940a48cbb0c42 0x21943e4812b10d2 0x177c00e88030cb2))) (q (q (w 0x67c1a889228257 0x1004095848e8293 0x219443c800f0356 0x21041af860e8257) (w 0x21841008205041a 0x21a439583f902ba 0x1aec25e88710e92 0x100424783e307d6)) (q (w 0x6ac4f98ab116ce 0x1b6c43287c9001e 0x21e400e815d10c2 0x17c2095c12b0aba) (w 0x18744c8416d87ba 0x58417541ab8db6 0x344435282a50952 0x273401f86110d4e))))))) (q (q (q (q (q (q (w 0x196443c871b06be 0x6ac32d88750c7e 0x4ac32186411082 0x27ca0b0c15d10c2) (w 0x24c01f816102da 0x57443088410356 0x21d432086430cb2 0x31c0b0c12b0cb6)) (q (w 0x1a9a063c12b0cb6 0xb9452189850566 0x1e5a0b6c71d0c16 0x18dc50080e501aa) (w 0x218c0b68878849b 0x93442f82ef157e 0x21840b08637018e 0x74401865902ba))) (q (q (w 0x76095865b10ea 0x1354087819900d1 0x1bdc411855d0aaa 0x208c070801d1082) (w 0x31e00e86f91932 0x217a095c2b70475 0x32620b0c82301c2 0xfa20b6c923069e)) (q (w 0x254442f834f010e 0x218467d88750c6e 0x31c00e84d502ba 0x16f4427816d10d2) (w 0x1c6c2c380c7010a 0x16e40c98822810f 0x43c29686f70aaa 0x1c6c00e8587010e)))) (q (q (q (w 0xdbc4a88160810f 0x5744308863021e 0xb9438d8944821f 0x22a2063c0c7021e) (w 0x200c5b385551b9e 0x13540ae8861018e 0x31e04388710e36 0x16f4401857516a5)) (q (w 0x43c063884f033e 0x1b6c04388710972 0x2cec43c815d10c2 0x2194394401d803a) (w 0x1b7a043c15d10c2 0xadc34340c79b06 0x1adc25e80c6821f 0x58604985a082bb))) (q (q (w 0x104a04cc6e50131 0x182438a87bf0b0e 0x720b6c71b06be 0x15d4344424d8a32) (w 0x1c440b5859284b7 0x1dd463c84cc84e7 0x197c22342a5824e 0x1542153cd8b0dee)) (q (w 0x18c08a42b386e6 0x23d400c406386a6 0xb8e2988564822b 0x2482176c5150039) (w 0x183409742f38e36 0x16fc2c588b2825f 0x1e1a17fc84f0b72 0xa840e0832b0146))))) (q (q (q (q (w 0x1dfc3b987270f5a 0x18645c681b10816 0xc4631186db0416 0xb8c24c86350c9d) (w 0xc7c195432f895a 0x21e438f8084863f 0xbb4434850510e2 0x21c431824d003a)) (q (w 0x210a00ec17710de 0x61c0da408792b6 0x19fc139875a82ef 0x1ebc2bc8452836b) (w 0x17fc14f86790d7e 0xde2e180371716 0x169a126c2a11afd 0x114a139c5a90a86))) (q (q (w 0x149c4c5429f8ac6 0xcc621a806685db 0xc82199ca1f0e45 0x22d40ff433588b2) (w 0xcde16f801c83ff 0x13621c8c0551009 0x146c1f18c6302ba 0x8643b0415d8c4a)) (q (w 0x326437d428f851e 0x281c00e43938aba 0x65c25785b6873f 0x23bc38d8714877f) (w 0x19dc1df872910f6 0x223c30a85c30bfe 0x101c43f856d0932 0x1b5c37285871316)))) (q (q (q (w 0x161c4c58dc7104a 0x220c29184ff0dca 0x2224288888b0a4a 0x20921dfc8930a3a) (w 0x14944418523048e 0xefc43e851d1112 0x15cc2af86fe877f 0xf7e1bd8aed0576)) (q (w 0x198c32e8aed0b99 0x220a196c37b065a 0x621f4c88f0c42 0x21fc39444238996) (w 0x9c221ac87d0863 0x2742ed8a8f0cfe 0x162c2c187d916fa 0x16fc2dc80d70952))) (q (q (w 0x1baa073c53301ce 0x209420387310796 0x27c07388891baa 0x1984331888f0922) (w 0x1bec37c85550cb2 0x39e5dc887f0f9a 0x9c60cf871f078d 0x116c2b843cb86aa)) (q (w 0x27b4112444d88a2 0x1a6404780b9089f 0x2e63568477096a 0x242a0f6c1ed0039) (w 0x23c2228c81700aa 0x115e48d89250c5e 0x245c208835f082d 0x189c30989cd11da)))))) (q (q (q (q (q (w 0x116602a881a882f 0x5c006801507ad 0x7960f2801c88b7 0x22320fec53103f9) (w 0x141c0924461895a 0x105c22b448381fe 0x82c31382010c46 0x3d611780f4882f)) (q (w 0x184c3f5862711e1 0x8be10580930402 0x12b44898b311125 0xb7c1fa866f0d5e) (w 0xf746b042df829a 0x341c0f787b902b6 0x56e00e8aaf1126 0x1cec4898483103d))) (q (q (w 0x8043f584170462 0x184c11781fd0126 0xb7c0ad82270416 0x184c3f584170456) (w 0x8bc10580930402 0x2b6c00e415b8746 0x24c50583f50cb2 0x7f4132891283fb)) (q (w 0x105c0ad8c450a16 0x24c10086130fd6 0x23020adc22f0416 0x1fac0fec8df0e52) (w 0x82c04982010c26 0x1c74381415b82b6 0x3d445e422b8c22 0x8043f586c70456)))) (q (q (q (w 0x2f8431186130416 0x188c0ad892502b6 0x56e070883a81eb 0x21ea117c63717c5) (w 0x12b421142318012 0xb7e36b8a9e84cb 0x72211c98f0039 0x278400e44578cde)) (q (w 0x127607787fe890b 0x12c655584af900a 0x1cba25dc5570f8d 0x1c52262c71b0b0e) (w 0x72265c71b0b0e 0x2ec19d44ab8956 0x133633686828177 0xcfc40a44d9807e))) (q (q (w 0x141e20482de8a03 0x10fe21f852b0115 0xbdc1c0836f04f1 0x1e34295811484f3) (w 0x155c31541158b0e 0x7dc0274535895a 0x16c40f9404f8e3e 0x7de4278c870b7a)) (q (w 0x203c03685190a01 0x2052280cc45010a 0x14e659688d902d2 0x206c29c8501103d) (w 0x2c5414245018c32 0xfdc2aa8da703ce 0x346440784c71252 0x13fc280851f1256))))) (q (q (q (q (w 0x2052280c6191036 0x6ac35b849d1562 0x31141e2449d8a02 0x40436a8bdf056e) (w 0x1ffc3bf81990816 0x1a2c2ad856108a6 0xcac3de880b0832 0x1242080c6db0d72)) (q (w 0x8ec0ed82990582 0x426e841d148e 0x122c3a3875d07f2 0x55c2ad856108a6) (w 0x18744b8820b0656 0x76e26d84090db6 0x202c0ed8101101d 0x172c35b830d0f7a))) (q (q (w 0x25c4105837f0b92 0x2072080c61d0d72 0xcfc40f41db8a62 0x76c4078409102e) (w 0x101c24e8101102a 0x206c28081ab0c0a 0x187411386db0c32 0x202c39441018416)) (q (w 0x72080c1011012 0x254440241db9146 0x231a080c101107a 0x24921fcc95f17be) (w 0x123c4878559067e 0x107623785c9020e 0x107441882c10669 0x1be448b83f90532)))) (q (q (q (w 0x3fc07e84070df6 0x260c30285cb0fe6 0x36540d58619125e 0x82c30e86db0362) (w 0xf140cc883a866b 0xfe415b837f188a 0x1fcc4c180ff0c0a 0x6c446b81ab0b96)) (q (w 0x1b6c30e892f0416 0x29b4205441d917a 0x10ce29184330f02 0x48404487710fb9) (w 0xa6420e843302f2 0x3fc07e83f9074a 0x260c30285cb0b92 0x1fcc0d881ab125e))) (q (q (w 0x187436d861911ae 0xcd608083350416 0x29b21d2c08918ad 0xe9c536441d814e) (w 0x1874418841d074a 0xe9e14c80fd006a 0x1c9c2228045189d 0xe9c205877f0f06)) (q (w 0xd41fc829901fa 0x10f21d3c61d0416 0x13fc3b384ad0c6a 0x236404c88dc883b) (w 0x27c032841d103a 0x1e0c39384450036 0x13fc292840b0efe 0x101c1fc8299074e)))))))) (q (q (q (q (q (q (q (w 0xd407b80fd0b96 0x36540d58605125e 0x89c36d81b11306 0x40419a820b0c3a) (w 0x187407f898280cb 0xe9c49740998416 0x18140d881ab0b96 0x365404c80650a46)) (q (w 0x18744c181010db6 0x11bc24840658416 0x1be457686fb159e 0x4060ad888e8133) (w 0x56e30c806506e6 0x1940ad89510201 0x3a40ba41018c32 0x31ac18b8d5502b7))) (q (q (w 0xcd61ea85f682eb 0x2544080817500c9 0xcd21d3c37302eb 0xd4406a80e513c2) (w 0x743378825066b 0x1940d585c10202 0xfe414a889287f3 0x6ac2e08065066a)) (q (w 0x19bc30e892f06fe 0xe9c18b8101003a 0x28c14c83a48203 0x6f40804335846e) (w 0x260c0ab8035066a 0xd630e892f0416 0xd2080c0430255 0x169a01ac17506ea)))) (q (q (q (w 0xe0401a412b8afe 0x114a01ac61d125e 0x1dfc1e785590abe 0x284447441758816) (w 0x15d44da89171216 0x17042e481750b4a 0x145427f81ab0c32 0x82c30e8237037a)) (q (w 0x5f401a851f0a16 0x18743cd80a5058a 0xe2401c8387088a 0x147c285840b0f06) (w 0x187436d8605006a 0xe630e892f0416 0x28420bac61d125d 0x3a444589c9037a))) (q (q (w 0x145448b890b11d2 0x19428f85c10c32 0x5f601a850b0356 0x224a19ac95d0039) (w 0xe1e4cd86e519c6 0x14541c38ce31111 0x1ae430280f7080e 0x5f4105861d1306)) (q (w 0x6ac36d803509fe 0x22dc4f288c0870f 0x1940ad83868713 0x260c07b817d0712) (w 0x18741058605080e 0x13fc28a80390db6 0x27944924039806a 0x3dc0be8039121e))))) (q (q (q (q (w 0x18643028983080e 0x13fc105861d0db6 0x222201cc0350a2a 0x1024302415b803e) (w 0xe1e445888302fb 0x2b6441487311161 0xde41b081068713 0x67c4ba436187a6)) (q (w 0xe403283610712 0xdfc0d5820b02fa 0x7436d861d1622 0x40435743a79146) (w 0x14dc2568635087a 0x7433783a711ce 0x5f401c80651146 0x40636d861d0416))) (q (q (w 0x6ac46083611225 0xd8601c8c450e36 0xd8408083a7121d 0xc740d585c31492) (w 0x25d2080c2ef0db6 0xe403288bd1352 0xdfc6b988bd188a 0x12b46ac8b110c32)) (q (w 0x6ae01c80650a6e 0x2c421b0c71b11e1 0x22c40cf8361071e 0x1874105817d1ae6) (w 0x6ac03280390db6 0x1aba080c1db0202 0x25d20d5c4ad0c6a 0x22e40cf81db988a)))) (q (q (q (w 0x2c441bf895106f2 0x228c00e803900ca 0x97a080c08b0202 0xe4497837f06a2) (w 0x22e21b0c61d00ca 0xe3e46783610e52 0x222a1d3c57d0039 0x97a1c7c101071e)) (q (w 0x64491859702d6 0x642a58c45095a 0x23b429b84ad08c2 0xe3c0be83510c32) (w 0x67c36d861d0416 0x5ae01c8c4500ca 0x4040b58619111d 0xf74581888882d7))) (q (q (w 0x118421b8d590aaa 0xe1c4d38537095a 0x5ac2ef8c4506c2 0x194105861d0db6) (w 0xe3c080808b0072 0x5ac080843482d7 0x26e4626801e8203 0x18d40b4843707ba)) (q (w 0xe3c0458039095a 0x1ca445841018202 0x1874105817d1186 0x14dc080417d8db6) (w 0xe3c01c806502fa 0x1ca445e410182d6 0x5ac080861911ae 0x67c62281e08203)))))) (q (q (q (q (q (w 0x161c2c48a871182 0x14b40ba837f136a 0x19603280390202 0x34820b5c3811181) (w 0xf120bac83f01c2 0x1414073417d9202 0x326452786b31116 0x161c2c5817d003a)) (q (w 0x67c38f87150aea 0x17f44ee40e799a2 0x22e42ba84b90a0a 0x19dc38d84cb0e2a) (w 0x25c41bf817502fb 0x1b6c03282f7150e 0x1c54297827086c3 0x39c1b0871f06a2))) (q (q (w 0x2a1c032867702ea 0x25c41c6837f18f2 0x11ea073c6db05ee 0xdd46e98bb90d66) (w 0x1ffc07f883684e3 0x162c48087f106c3 0xe1e38f87150b0e 0x5f633b86db02fa)) (q (w 0x5ac41f819903b5 0xbdc138801d02fa 0x2a1c03280e706fe 0x25c4105832b18f2) (w 0x1b6c18e8bb105ee 0x1b942c384f681cf 0x22e40bec4c70a4e 0x1fc43ff41db916e)))) (q (q (q (w 0x1c7c38a858b113e 0xb0435f42719012 0x741ba8bb90e5a 0x6c407f81db070e) (w 0x31e4543867704e2 0x25c41c6837f1492 0x82c17b832b01ee 0x720edc31d1762)) (q (w 0x311433289751062 0x18742b6819901fe 0x207c0b58913107e 0xcac032861d03b6) (w 0xbdc4b8837f0416 0x39c36d831d1762 0x76e074882482d7 0x355c38f815b01c6))) (q (q (w 0x5ac0ba82719556 0x2ca2073ca8701ce 0x180a0b5c04b1aa6 0xc5a1c7c3cf07a6) (w 0xf3e0738a870e3a 0x4fc02887dd06cd 0x1d4422586490942 0x109c35f87710f22)) (q (w 0x124c0b58089083e 0x82c1c682f70b4e 0x8e43b88232827f 0x48404484270476) (w 0x15d409f812182f2 0x6c429183cf0e2a 0x31e454380650cee 0xdfc18e8a490656))))) (q (q (q (q (w 0x39c17b8971071a 0x1b6c30e820b071e 0x284053823a82d7 0x145408c40a182fe) (w 0x1c541ac85751aa6 0x7438e8975124e 0x29e15b82270582 0x46655580ef1009)) (q (w 0x1afa0bfc16b0961 0x5fc40a8d6d0ac6 0x6f405380fb0e92 0x19433b823b0472) (w 0x2024073837f0656 0x25c41c6816b0ffe 0x31e417b831d1492 0x18741058a870db6))) (q (q (w 0x1ffc08c8d18814f 0x190405286be81f7 0x20542ae8b3b0b52 0xc745248c790962) (w 0x29c07d82f70db6 0x2a1c032816b0142 0xe3418e8a4918f2 0x82c07382f712e2)) (q (w 0x482050c6db0c3a 0xa7a052c20b0c3a 0x1e7c2af855d0192 0x4ac2d482730f42) (w 0x2ac59440a781fe 0x1bdc32086bf0096 0x29409f80a70b36 0x28440f81b10a46)))) (q (q (q (w 0xcac63c8a8700ca 0x25c41c6831d1492 0x82c1c780e705ee 0x5d4050c6db0c3a) (w 0x39c5438316814b 0x3840718c5a814f 0x20d455581da8157 0x3ee28a80ab8156)) (q (w 0x28208ccaab1105 0xb6400e40ab8156 0xdcc41283750243 0x196414a413f98d6) (w 0x4fc0708b3b0726 0x29405380fb0156 0x25c41bf80e70142 0xefc40240a185ee))) (q (q (w 0x29e144801c814b 0x1ee2055c37d12a1 0xdf423c40e788e6 0x4fe1f586d481f7) (w 0x1dfc24180450e4d 0x2b5c17c82fb081a 0x1be20b5c0ff09de 0xac411d827d04fe)) (q (w 0x1c1c190417580a2 0x91416082b90e56 0x20c44af8b710392 0x5fe1058051052e) (w 0x3f418d82c10e59 0x72415082f70656 0x76e0df820b0362 0xc9430180ff0815))))))) (q (q (q (q (q (q (w 0x1c9c3bf81db19d6 0x82c0d881c9037e 0x1143c3829c837f 0x6fc11c80a30e9a) (w 0x6c4032851d02fe 0x5fe36d820b0c3a 0x720dfc04b17ed 0x7a400e41c985ba)) (q (w 0x7a616d801c83b7 0x720fcc1f90039 0x7ac00e41dd83ba 0x8ce338801c83d7) (w 0x72139c6690039 0xa2c00e427d8522 0xa26339801c84ff 0x7203ac0750039))) (q (q (w 0x259400e428b851a 0xa4613b82ea851b 0x7203cc27700f1 0x19ac00e429d85ae) (w 0xa86166801c853f 0x72166c2cf0039 0x1bc00e426d84da 0xb3e4f4801c80df)) (q (w 0x7216bc8b50039 0x2a400e42d99202 0xb6e4ba801c8153 0x7216eca5d0039) (w 0x125400e42eb96a2 0xc863e9801c8637 0x21420c7c18f0039 0x9dc691436784ee)))) (q (q (q (w 0xe4e6c0801c871b 0x721e7cd310039 0x166400e43f98c8a 0x10763e8801c881b) (w 0x7214ac2950039 0x4400e441f8ca6 0x10ce3b7801c8023 0x721fac3f50039)) (q (w 0x5c400e414d829a 0x10de40c801c82e3 0x72157c2af0039 0x9dc21642cb8596) (w 0xab6156801c885b 0x72133c2670039 0x345c00e40c5818a 0x112e44e801c887b))) (q (q (w 0x72057c0af0039 0x21cc00e447b8f3a 0x9de13b8c988907 0x72020c0410039) (w 0x8bc00e41ff83fe 0x761c3801c845f 0xe1e23e848109c9 0x22f2002c0051051)) (q (w 0x112c469445988b2 0x54c406428b8516 0x11f600a800d0897 0x2162240c3370781) (w 0x243a245cc2903b6 0x154403445988b2 0x312249c8951142 0x5c23e44958c2a))))) (q (q (q (q (w 0x117c37781b488fb 0x976227825c836b 0x113e407805511cd 0x1aa222fc61f12dd) (w 0xbbc440449d959a 0x110c2a744a18746 0x19b437444439b3e 0x1d045178cc50116)) (q (w 0x18d41fb8d5905c6 0x19ea258c531095a 0x232429f44f78952 0x17ec35445019772) (w 0x2b7c054827f096a 0x7b422b832107fa 0x14be31b82e5081a 0x1fec0bf803d05b5))) (q (q (w 0xf602a88c111be 0x15bc2b387691989 0x23c40b586651236 0xf428e88df0ff6) (w 0x1544608c450332 0x2a044558a6d0a73 0x2304622883f05ea 0x217448980550a3a)) (q (w 0x3bc55588930ad2 0x14fe41f8aab1126 0x1a4a2a8c27304f9 0x2aac449853f1676) (w 0x1fdc19545638cc2 0x30cc022822d0362 0x237c3fd8a4101fa 0x2bb414081408acb)))) (q (q (q (w 0x15c632e8ada8503 0x15922b9c66315b5 0x148c16082b90502 0x1fec3ba84448acb) (w 0x237c22388ab1502 0x3fc17c832a888f 0x1c8c022812b0daa 0x6c423f8d8d046a)) (q (w 0x1fec2238083040e 0x2a04291856910ba 0x237c24487a31156 0x304c20b82348107) (w 0x338407f80f908fe 0x1fec20080830096 0x15c42b2852311be 0xddc1a18a811156))) (q (q (w 0x15a442e8c151182 0x28044cc876c8097 0x23c42bb86351236 0xf442d186590506) (w 0x12c57685590282 0x22ac2b885730aca 0x20fc1bb83431502 0x158c4928c151182)) (q (w 0x2aac449856910ba 0x532025c53f0a46 0x15a442e80838142 0x8d60258aab1126) (w 0x188c188820b0e71 0xcdc03a828a8507 0x331402a88c1107e 0x4bc20887691226)))))) (q (q (q (q (q (w 0x1fec47882830aae 0x224c2b4885d11be 0xc74025853f1556 0x8d44928a6d1236) (w 0x5042d186590aee 0x224c2b4885d0ab2 0x150429f85231556 0x1fa429488f0825f)) (q (w 0x217429184c718ea 0x244a11ac6ed0ad2 0x246c11a8283801e 0x22ac2ac85a30aee) (w 0x148c5558893025e 0x1a4c449412f8a7e 0x70419942359556 0x1574291862302ba))) (q (q (w 0x70424786f68383 0x15742d48b7f0daa 0x1fec097823517a6 0x12c2b4885d11be) (w 0x2aac449853f0a46 0xd45f388aa825f 0x24943208c29029a 0x23042ae8d8b0dee)) (q (w 0x12c2b4885d00aa 0x2aac449853f0a46 0xd655588930d26 0x157c2d484690ded) (w 0xd4097853f0a46 0x12e02a8656806b 0x7ec0f380dd0f51 0x4bc27185f6825f)))) (q (q (q (w 0x224c39e85d30cce 0x14e4455412f95b2 0x217462282f51502 0x224c41f81c18ad2) (w 0x244c02588c115b2 0xfc4ca4235825e 0x22ac33385d3007a 0x15bc2b382f5198a)) (q (w 0x244c11a8419107e 0x224c2b4885d025e 0x12c4608c4515b2 0x582025c03502de) (w 0x24c18c8b6d005a 0xddc455803d007e 0x5bc2b482f510ba 0x230462284d5006a))) (q (q (w 0x160429e402d80aa 0x348201ec5bf0b76 0xb641f8419005a 0x20fc01681c11a41) (w 0x3482016c0551182 0xf74689412f8ad2 0x586293818b0b7e 0x58448d80ff0249)) (q (w 0x4bc42e80510c4e 0x12c01a816f188a 0x244c25888dd11e2 0x12e0fe811f005a) (w 0xcd2092c0ef05a1 0x49441f416183ca 0x62e01681259226 0x12c455809b1a41))))) (q (q (q (q (w 0x20fc016818b1182 0x12e02a8124805b 0x1d9c6318ac30dbd 0xf8c0ae80510ac2) (w 0x3bc48985390832 0x1fec17a8a811156 0x3114492862311be 0x4bc42e804b1182)) (q (w 0x224a025c83f005a 0x4bc42e804b07de 0x2902016c02d124a 0x362c1538947035a) (w 0x15746318b7f1b12 0x237c3fd80ef1226 0x2aac44986230a46 0x12c54d82828097))) (q (q (w 0x20fc55588930a46 0xb401a817302f2 0x153c0eb8a048097 0x4961b9809b9b3e) (w 0x12c42e85691126 0x12e01688df0ff6 0x244c17883f90a5d 0x15a4449837318d6)) (q (w 0xb441f817b1182 0x4be0258925006a 0x1fec1ba82630479 0x22ac0bc817311be) (w 0x12c49283770686 0x23045558893107e 0x20c01a802d02f6 0x224c1bb83431156)))) (q (q (q (w 0x2494097885d1556 0x5ec460883f0096 0x118a016c035005a 0x5ec5ea8379039a) (w 0x15444488cb0a46 0x115c0508720806b 0x1143c383e08097 0xa5c3a682390146)) (q (w 0xe430e820b071e 0x204435440398db6 0x7bc506822107fa 0xd7c4e6803f0f72) (w 0xd402581bd0072 0x89c18b817b17aa 0x20c22b8523063a 0xfc3714035805a))) (q (q (w 0x115c01a83370142 0x5447e4035805a 0x2a3c214842b001a 0x1f6c23b81b50de2) (w 0x155c3f1822b0cfa 0xe6308835f0e3a 0xdfc594816f05b5 0x12e1198af2808b)) (q (w 0x239436182ab052a 0x1294553809f11d2 0xbdc46185230db6 0x1c7411383370072) (w 0x1bc402540a386be 0xdfc4e582ab052a 0x23b40e8882f0146 0xcdc01c871d0a46))))))))) (q (q (q (q (q (q (q (q (w 0x2f541d2404b844e 0xb6c6a9829902de 0xdfc61983a3008a 0x1c741bf87150aea) (w 0x55416d404586be 0x28e291804b0e3a 0x5c034854b0e5d 0x9cc1ac80ef151e)) (q (w 0x6540548887083e 0x1c742558337044e 0xbdc25240a986be 0x2a441d81d11056) (w 0xe644728397013e 0x12c02880450146 0x1b6c18e811f037a 0xcdc01c8be10a46))) (q (q (w 0x31e41d24045844e 0x20bc3e08d8d0eea 0xe92025c6db013e 0x36343ba8c791aa6) (w 0x1c542ba882f0f82 0x148c36d804b11ca 0xe41af871d0746 0x9a2025c227066e)) (q (w 0x5bc1198517151e 0x1c5416d82950aea 0x28e1af871d1396 0x23941cb83190151) (w 0x249c1ac80a30732 0xcdc05080450096 0x89c016811f0e3a 0xd601a8523063a)))) (q (q (q (w 0x11618689f512cd 0x12e02281491049 0x19b4051c5831065 0xf1c08881f70b7a) (w 0x162c0a240a98e3e 0x333c41d80a9113e 0x80404088210c3a 0x77c373839517f6)) (q (w 0x1c7c02288250686 0x20841a7804e8103 0x1ffc040882702fe 0x209441587c10096) (w 0xd3c410404b808a 0x209c17b83a712e2 0xdfc47283950342 0x7450b8836809f))) (q (q (w 0x16f434285750b0e 0xf141a1884f104e 0x48419b804f04be 0x1c7c02288250096) (w 0x13e0b984908097 0x1ffc040c17f0069 0xd0c1a88821104e 0x209441587c1069e)) (q (w 0x2a641f804b008a 0x12c41587c10101 0xcc427c4081907e 0x95c066842f015a) (w 0xc6c29d87b704aa 0x1964372827f04fa 0x136c37b8837096e 0xa740ed89bb0bc6))))) (q (q (q (q (w 0x14542ae8045104a 0x12c18e811f0152 0x2b60408821107e 0x69450080970449) (w 0x7c431b8d0312ae 0x198441d871d016e 0x20840568adb0cb2 0x114412831d0102)) (q (w 0x47c054883f0096 0x2fec1ca82a28097 0x2a4413830113fa 0x20fc02288250096) (w 0x248c0c4819a808b 0x1143ff80a9107e 0x12e6228460808b 0xe0441b81b7104d))) (q (q (w 0x1af426884b906fe 0x1ffc36b882b00fe 0x206022882900aa 0x137406a81670f6d) (w 0x196c41d8c2901ca 0x196441587c10daa 0x20943ff855b0ac2 0x35414283da8153)) (q (w 0xfac41d8c290bee 0x2a426e801b07ba 0x1d9404086bb05fa 0x158432c80550ffe) (w 0x1b5c56088250ab6 0x20ac08380451052 0x79c10b87b68037 0x2060728d4b03e2)))) (q (q (q (w 0x18dc0728a010f6d 0x19e4032882101aa 0x209404088270576 0x20ec22987af08f2) (w 0x156c00d86610cba 0x1ffc41587c10ac2 0x20a441f865900aa 0x20a41b786fb008a)) (q (w 0xa4526401b808a 0xc041a38027036e 0x209c0508278804f 0x20bc5558825004e) (w 0x14542828519106e 0x1543ff87c10036 0x20a44a180451052 0xaf43d3401b808a))) (q (q (w 0xa60f4878e804f 0x14c08285150091 0xeb450d814f0302 0x1cdc17d824500aa) (w 0x25c43d687590e8e 0x82c30e8bdf0476 0x126308883e808b 0x89c029c8c51409)) (q (w 0x71c22b85f28103 0x24c01f8a05037a 0xaa040c01b0102 0x1b6427586fb0aba) (w 0x12ec41b85050972 0xd7c359882b105e 0x209a054c01b107e 0x104c0db84cb065a)))))) (q (q (q (q (q (w 0x1bac20380a90832 0xdfc0a8883f06be 0x2ee45bb8c151ba6 0x1f04049814d06f6) (w 0x1543ff801b1056 0xdfc51a85b88153 0x1c6c265852d0b0e 0x8cc2548482815b)) (q (w 0x1c5437888330b16 0x1c6c1af89cb0556 0x2b423a8832816f 0x285c41b86c305e6) (w 0xaf416285d70042 0x99c05b837f0752 0x1ffc3e08c6b0e36 0x6c41f835f00aa))) (q (q (w 0x2094054883b191a 0x86414836f0102 0xe43ff815d105d 0x6c41587c10242) (w 0xe619b855d044e 0x20fa054c3e313e5 0x20441280210072 0x1aaa01cc55d0a12)) (q (w 0x31141af80b70f76 0x1bdc32c883f066e 0x6c01080390a12 0x5bc53787fe815b) (w 0x311412f83c506a2 0x4160e58142819b 0x33441785350789 0xcda066cc450036)))) (q (q (q (w 0x33606681078aa6 0xd4401283610651 0x24141e4882f104e 0x198435c86b11686) (w 0x6c26a87930396 0x4be62286230bbe 0x135409781f5074d 0x20ba083c10706fe)) (q (w 0x67c29a87ff14de 0x1554066810702de 0x209400d8039015a 0x20ca01cc0210102) (w 0x2064e582ab0de2 0x80441386db1a19 0x20fc1bf89cd072a 0x136404040ad8036))) (q (q (w 0x2b441f835f0e3a 0x8401c883b0126 0x2cec25940218036 0x1ab432c808111ca) (w 0xd7c38e86e308ee 0x208430482e5107e 0x2a01cc01b0042 0x206304821912d6)) (q (w 0x20fc0408729104d 0x84410882b06a6 0x20a402a87ff0036 0x33bc15640818072) (w 0x31ac23c883f0e36 0x20a4040882506e6 0x1f0401088210072 0x369a00dc01b1056))))) (q (q (q (q (w 0x3a406e80f102a6 0xe6051872e8043 0x2065768acf0921 0x1f041bf8385016e) (w 0x1bec4a1846f176e 0x1782051c82b107e 0x250c2378bbb15da 0x12cc24140ad8df6)) (q (w 0x2dc38d839d11de 0x28c1d482c5015a 0x5341af883b18d2 0x209c4a18659176e) (w 0x28e415883f0e52 0x20a2056c82b0e51 0x2de00d88350042 0x20a2051c36f0145))) (q (q (w 0x176441f40ad815a 0x3340518820819b 0x20ea051c0b71052 0x20fc330821d139a) (w 0x34bc1c08943104e 0x28c05b882906da 0x28c06688208147 0x28e4148d33016e)) (q (w 0x209205bc4570e41 0x7ec12940cd9556 0x2f3441986590bee 0x1b1c37886ef0df2) (w 0x11aa083c01b106a 0x4be25f848d08ce 0x186c28681438df6 0x20dc0b4882f1a6e)))) (q (q (q (w 0x1b5c00d88351056 0x45419741459772 0xcfc293806d095a 0x20fc083871b028a) (w 0x28c08ac01b106a 0x20a41bd8aab104a 0x31fc508882e828b 0x20a401081e70baa)) (q (w 0x6c41a80e90ffe 0x5260a28aab104a 0x20841a286370265 0x148c09480430292) (w 0x3a401087ff02f6 0x20940a2801b106a 0x1ffa099c8291556 0x1f040748149058e))) (q (q (w 0x51400d88351056 0x209c4148aab104a 0x2a3c36941338266 0x84180817105ba) (w 0x10f469986e71852 0x34ca0a2c01b106a 0x20d40a285d50042 0x51609988290036)) (q (w 0x20fa0a4cac11051 0x1b943694145828a 0xc0c2ea82dd151e 0x3c4010836102e2) (w 0x34cc00d883501d2 0xe04410832903da 0x28c36b80a105ee 0x20a40a288270266))))))) (q (q (q (q (q (q (w 0x4ce0998457107e 0x17420a2c1491049 0x9340ab809915d6 0x5ec4b18bef0246) (w 0x185436b87c10a46 0x20a463480a30b86 0x26641581331076 0x5260a2801b1a75)) (q (w 0x20d404c80e90ffd 0x20a41b781450036 0x53e4a188288133 0x20dc1a0851115ed) (w 0x8041b2833f06fe 0x1804101826b080e 0x15142a3876b05be 0x123404486bf0a86))) (q (q (w 0x30f437d8bbd176e 0xe4c373882106de 0x1f0405688270602 0x170c30a86d71056) (w 0x51400d88350146 0x197c32d88290132 0x20fc099883b029e 0x20ea044c1490ffe)) (q (w 0x28cc04481330cc2 0x20d2044c0891052 0x31cc04cc01b0f32 0x1402051c0890686) (w 0x28c4128d9f148a 0x2e82051c82b0f82 0x4ce04c80ad8606 0x14463a859f0849)))) (q (q (q (w 0x184c31b83dd1042 0x17540f38a010bee 0x209407487ff0132 0x20d441786fb1556) (w 0x51656d86590036 0x175405580991049 0x5140518a0b104e 0x6c41a8adb0cb2)) (q (w 0x2c9c41240a386ea 0x1ffc41b80e90932 0x147c291850b105e 0x28e00d88350146) (w 0x2aac412834f08f5 0x22400d88351042 0x20c41340ab8146 0x2ac5558825185a))) (q (q (w 0x1272041c0a30112 0x108c2f980b30e3a 0x9f420686371132 0x27ac5a240a3853a) (w 0x275a059ca050157 0x1bec083855500f6 0x20d405988250876 0x2b203dc0830036)) (q (w 0x3c42fb87b709c2 0x37461480930092 0x4ca056c01b106a 0xa2414f88330992) (w 0x20d403d8375015a 0x12405988250036 0x2f340b08098815b 0xdd405686f10dde))))) (q (q (q (q (w 0x20d4059882500f6 0x45203dc83f0036 0x2661ba807b0106 0x70c246813d128d) (w 0x2adc1b88cf703a6 0x197404c8825140a 0x6c41587c10cc6 0x33204ccadb0106)) (q (w 0x20840508827185a 0x1ee03d80990112 0x1ec0f682af0145 0x264622833708ae) (w 0x1b203dc0890106 0xd7a041c33f010a 0x20842c58715199e 0x20ec19b82e5113e))) (q (q (w 0x2241ca871d00f6 0xd0c0298824810b 0x1ec2de81090692 0x14e0428089072a) (w 0x1c7404cc84f0789 0x28e0448085072a 0x8cc4ad821f005d 0x321c36381f30cb2)) (q (w 0x1b9c03d883b0146 0x160c41984a90b0e 0x14e04481df00a6 0xd240888cf1193d) (w 0x2082051c6e7072a 0x22404280a300a6 0x1314563802e80a7 0x333c2e080490272)))) (q (q (q (w 0x14c41386db0f26 0xbe03d883b0c46 0x25c411982730071 0x22438e837f03c6) (w 0xe60178053104e 0x19dc138801d0655 0x1e3409c81010416 0x6c17b802f0072)) (q (w 0x1b6c044871d0746 0xf1200ec053104e 0x7cc38483870b5e 0x20cc254856b0482) (w 0x7436486f10dde 0x22438e801b106a 0x162c1af8714803b 0xba444f8ccf11ca))) (q (q (w 0x1ec41d801d066e 0x42a00ec0890e3a 0x20c41b8d370a62 0x213c33b835f05be) (w 0x6c41a85bd0e2a 0x22438e807b1076 0x103c1b482fe805f 0xe638e8531095a)) (q (w 0x13c401c8d3702d9 0x161c41b83610a22 0x1ffc01785750b06 0x1b6c00d88350796) (w 0x20841728053104e 0x26ca017c089003a 0xd8201cc53306aa 0xca407b803902fa)))))) (q (q (q (q (q (w 0xe5c472884f05ee 0x74410802f06fe 0x20d402988270db6 0x208200ec0890036) (w 0x11ec3ff834f006a 0x6c41a88250242 0x20ec00e85530112 0xd0c413402f80f6)) (q (w 0x1f04092403988f6 0x7403d883b1056 0xbc2a98038803b 0x20ec044801b106a) (w 0x20fc00e882500f6 0xd544d288428037 0x38400d401d8746 0x2a14016881e805f))) (q (q (w 0xe60cc801a805b 0x3482024c0ef0035 0x38c00d402d805a 0x86c1368b4080a7) (w 0x20e0c9801a80f7 0x226a042c56d0035 0xb2044c84d12d2 0xb8c0b040a389e6)) (q (w 0x12442940ad87ee 0x339442940b380aa 0x1e92066c01b01de 0x4fa06eca710baa) (w 0x137c0d38b7f1b16 0x1e942ae8d89001e 0x3bc07580d910a6 0x6c29187c51092)))) (q (q (q (w 0x374429400f9002 0x122c06c80ef01d6 0x33400d800f10b2 0x2ce0598846801f) (w 0x2fb2066c317108d 0x10d443d40dd9556 0x1f9c46583de81c7 0x2b6443e40ef9142)) (q (w 0x40622888b881e3 0x22c2083c3bd116d 0x5dc00d4109889e 0x1aa088c5bb0217) (w 0x5423e8baf07ae 0x1f5a035c017001a 0x67c4a24115803a 0x185430e88588243))) (q (q (w 0x4e60c3801a8267 0x22a209fc1970035 0x21c44741458216 0x5262c08876810f) (w 0x4e009811b0f69 0x28fa0a7c2470035 0x12405241558ad6 0x3b6076801a82af)) (q (w 0x47c3b38aab02ad 0x5760c8801a82af 0x6c17a816b0741 0x6a0b0c505188a) (w 0x5a62dd81678ace 0x97a0b5c0d90035 0xd0c622890504de 0x96622802482db))))) (q (q (q (q (w 0xb20b8c6cb1569 0x1b340aa41738b0e 0x3564517845b09a6 0x14c41fb84ad0c6a) (w 0x1c6c016415585c6 0x2db434e806282ef 0x56c3e185d51402 0x39444481f101aa)) (q (w 0x2bac24840639112 0x31a457680d5999a 0x1f9c1c2838317de 0x1c6c291817b1196) (w 0x243c555815b005a 0x1c6c1b7896306de 0x5f6555815b005a 0x174175841d0f85))) (q (q (w 0x864005833d011a 0x2222005c611069a 0xee4450408d805e 0x2054016800b0303) (w 0x35cc046400b82fa 0x6c0c788e6811b 0xcf46848201154a 0xd3437380df0612)) (q (w 0x61e016808d1142 0x84452c8ca90595 0x1b9c1a681dd060e 0x8043a288e68313) (w 0x15c0f582550082 0xd3406f81890f86 0x2282020c1e90b86 0xb40c38041011a)))) (q (q (q (w 0x243c0be88150016 0x2edc5dd80808017 0x250c1b7865f0cb6 0x2a640ad871b0083) (w 0x243c01688cb0fce 0x243c646800b10a6 0x15e38d81068017 0x8fc4298627046d)) (q (w 0x6f423986a9056e 0x80416487b911ce 0x273401f8a8d0cda 0x1bc408388af0e02) (w 0x24c01683a30dde 0x19b439040818016 0x2360058237037a 0x115c01f80e70d51))) (q (q (w 0x39e00582b7057e 0x2c01682011399 0x23631380e7011a 0x2652073c35f0059) (w 0x39c046803f19de 0x236473800b0126 0x10b440a8aab00c5 0x23442986070642)) (q (w 0x2ac51140638016 0x167454e408d8016 0x18a442984b709d6 0x1b6437d80ef05c2) (w 0x2c3c203836d0a16 0xb4375814d0e36 0x18c040800b0126 0x18e046815b1112)))))))) (q (q (q (q (q (q (w 0x15e01683a300ad 0x356c040c0eb0035 0x356c1a28c72811b 0x3646ad40ab8016) (w 0x23405587c30036 0x2ae4bf8888811b 0x85c3e181e71a95 0x2fbc40a80ab01ca)) (q (w 0x2c01682bf06da 0x18c046885300ae 0x2fbc15b827c80c7 0x3840348815028e) (w 0x1bec44485551852 0xdbc22b801b1582 0x23442980570016 0x349c005c18100c6))) (q (q (w 0x18e24d848280af 0x324a046c45509a5 0x2ec38c40ab8952 0xb205dc3430602) (w 0x36c00d40d98b06 0x1fe4273841281b7 0x2c45b40e181be 0x3ae1a583b681cb)) (q (w 0x36da077c457045d 0x1c01141078c6a 0x51e17381a28047 0x17d20bec51b07c9) (w 0xfc01d41818c6e 0x61e37084c08077 0x1a020c4c2e50495 0x79403d41318262)))) (q (q (q (w 0x62e2928a6c80f7 0x9920c7c6b50375 0x1b7422f41918a6e 0x961f880248327) (w 0xa3a0cbc6d90891 0xf4c39940e181c2 0x66e370831e8333 0x562096c5c30259)) (q (w 0x1b8427741598dba 0x32e31380ca8347 0x264a01bc617006d 0x1b9c01641a58a52) (w 0x6b6372802c834f 0xb20dac6ef0059 0x184401641b78de2 0x70638e802c8377))) (q (q (w 0xb20e1c70d0059 0x1a1401641cd8cfe 0x74e384802c83a3 0xb20eec70b0059) (w 0x163401641df872a 0x79e1ce802c83c7 0xb20f5c39b0059 0xe6401641f3872e)) (q (w 0x7de2c5802c83eb 0xb20fec7150059 0x1c4c01642038e22 0xb6387802c8423) (w 0x6a03ac0750035 0x65400d40d381a6 0x1be037801a832b 0x6a0c2c1850035))))) (q (q (q (q (w 0x52c00d42178ade 0x52e0e8809c8037 0x39a10dca2101cd 0x120a10ec6770a0e) (w 0x21ac6e2422584e6 0x5cc07988b88457 0x18ec055807081e7 0x2ac21f407190d6)) (q (w 0x274435807100c2 0x22e2030c63b095a 0x6417b852b154e 0xdfc0f3815f112a) (w 0x2ae09f816880e3 0x2720afc21716f5 0x16e405e81698272 0x2040b5882c817b))) (q (q (w 0x1d603a827c845f 0x6c211ac06f0181 0x19dc0fe42378402 0x102428784208477) (w 0x8fe07683d8847b 0x14142dc81731171 0x1d3c4aa424189fe 0x91424b88bc848b)) (q (w 0x155c3f74245929a 0x92e037801a848f 0x6b40b981a511a1 0x27120d2c4c70a4e) (w 0x155c4a4424d81ce 0x9560ca809c84a7 0x6c45d88c790e59 0x98e22d83ba84af)))) (q (q (q (w 0x6ec36381b7036a 0x99e042853c84cb 0x9a60d381df0421 0x1ec2135c1a70059) (w 0x2dea136c1b7036a 0x5dc135426f88fa 0x28c0dd826284d7 0x2682051c17704ca)) (q (w 0x98e31d84ad188a 0x9c60fa81f30139 0x9c2141c0390791 0x17615a825d00ba) (w 0xa0a12ec16704dd 0xa26622834f05ca 0xa2e3b38519101d 0x5c00a83db0871))) (q (q (w 0x6ca006c00d08b6 0x560fa8271113e 0xbb200bc1f703c1 0xb20d9c173035a) (w 0x80a0f0c173035a 0x227a147c1a703d6 0x2a14ac1fd03ee 0x16cc354400b80aa)) (q (w 0x1aaa14bccd30d4e 0xa7e66980190386 0xa8e0ef8c45078d 0xa9e07381c10405) (w 0xaae17481c1078d 0xab61dd81e10825 0x392157cd351171 0xad61d1805501da)))))) (q (q (q (q (q (w 0xad42188cb910f5 0x8407242b59582 0xad41d1830300aa 0x8460b982108043) (w 0x13d215ac1f70121 0x3fc11c80cb1b56 0x32e02880f901fa 0x39c1388265054d)) (q (w 0x69c10140fd8376 0x2a9c402423983be 0xbdc0b985331116 0x12cc43d85bb0b7e) (w 0xaee1bf827103be 0x201215ec2650405 0x2702163c87b0f9e 0x14cc2df8abd0936))) (q (q (w 0x6ec20482c7033e 0x27c42ba82030472 0x7f40b9888b0a1a 0x17941a482c68593) (w 0xb1e28684190812 0xb1c009860906b1 0xf0406d80ed0fb2 0x1aac1c3866d0a66)) (q (w 0x1b240da8b7d0952 0x222c06c85750592 0x7dc44f817313e2 0x8cc5be401383fa) (w 0x1aac32c808704e6 0x55431d84ad0aae 0x227c06c80131106 0xb22009c1fd03ee)))) (q (q (q (w 0x12b45be8883036a 0x227c00986ad08ee 0x4e0fe80d903ee 0xe8c017804908b1) (w 0xb1e0f58338810f 0x197433182c30921 0x2bb41d78299070a 0xa660bd896315b6)) (q (w 0x5ac2dd84050035 0x68456942c38072 0x21c00a88bc8593 0x5604388bd04be) (w 0xf041e182a1109d 0x77c0d380ba84bf 0x21c24088bc8177 0x7240ca83c88543))) (q (q (w 0x21c45e82a104e2 0xca433184d68393 0xdd417b8adb15da 0xa8636d88d706fe) (w 0xf041e18185113d 0x22f405d88a70542 0x560e48015010e 0x13c44d585750475)) (q (w 0x12cc07e41c986fe 0x8ee07386ad08ee 0x2a82165c6db16b1 0x941548065113e) (w 0x22f2154c4ad0a56 0x5600a80870382 0xb4633b806501cd 0xf1216ec5b10d55))))) (q (w 0xaa448b42e18072 0x1242154c1570a22 0x3382140c2c10502 0x304424886d501f2) (w 0xa06291828114b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,864790639962226732),(3,106115154387097),(4,6752319071829623316532),(5,14227611673),(6,74357719610440953254690918),(7,815243901732134952),(8,633883637795493608714627383340),(9,42540123623360976737243520678058786868),(10,125356675080292),(11,9445737374571818123360),(12,9445732883617782431840),(13,120957017735308),(14,869296443176157224),(15,140751716917332),(16,12013019161),(17,8560190076241860485289),(18,8412683682045311631456),(19,3837386673830488252424),(20,9445795925763610640428),(21,32040076422541273087885342),(22,1153058960071049438),(23,1482905),(24,9445795941159391469737),(25,257520544789376820230125551640),(26,7120880091855264751641),(27,160630891546965387274042839975910670090256),(28,12953329760),(29,1153050712592744550),(30,5192841618348624176098336503431264),(31,15638241382),(32,3726679188341430493190),(34,2089298658932474947937680046235654),(36,1745077),(37,990902431893364832),(39,17614238560733868625125095324390653958),(41,1745049),(42,5704785945),(43,14227873857),(44,7859123712403906379828),(45,2211032737889233873287638094594054),(46,39715392371004997051804547367990141031),(47,905319193217540233),(48,633887264978744787379294101600),(49,9445804952203580547116),(50,60480052191273),(51,900803498022609028),(52,990908476992716841),(53,70730204146716775429972008),(54,13423403111),(55,9731940396),(56,42539799075093130553319770943734153241),(57,1153052361860161737),(58,1062962223813787692),(59,1004417622379003936),(60,918813498284212269),(61,8449433042359063699500),(62,48384216432659),(63,35738154844191),(64,1482885),(65,10805780576),(66,14832803936),(67,125356473090113),(68,60453006352234556579872821),(69,14362927207),(70,1044961022799683789),(72,106114751733918),(73,15369789542),(74,9445705857618749947999),(76,9445602264932790157408),(77,3726679188341095047174),(78,11678236816),(80,6912663593),(81,71939720388256304020111456),(82,98966247776308),(83,792727003912568876),(84,454916894584643657),(85,9445732885267049750624),(86,8449568162991462678572),(87,9445795929614049419308),(89,864790645532065817),(90,1067481769849749549),(91,125905088069676),(92,42540123653067608339101475412367958113),(93,140750441865397),(94,9445732885817342672992),(95,74356870965626973914816608),(97,106115154387040),(98,824258248953348140),(99,141574248130451229660619896995975551565828),(100,119989208389033215431745559),(101,141574247927589989680047260240112043352080),(102,105564391350336),(103,1826971),(104,905316444572622988),(105,1253523),(106,9683574666994271594860235040105609085913837805574),(108,14967070816),(109,1745043),(110,12215287927),(111,100616656592982),(112,74357387415906546045231206),(113,105565331554356),(114,14228652116),(115,1957990),(117,869295344537821337),(118,1745029),(119,135805055344684),(120,121508921245760),(121,67404698457163424839835712),(122,57728051781671),(125,382842255767347206),(126,1044947276689178726),(128,963886881375977558),(130,454910296507916329),(131,125907840344228),(132,954873085051469896),(133,11678261344),(135,40878588658329509370252511807982084132),(136,9445732885816805802080),(138,58337681351871520808796200),(139,5192831711501844954797100908585033),(140,13423247432),(141,963857191877664914),(142,105009199374361),(144,9445602257235738828896),(146,454916893107986438),(149,105784588280994404017373214),(150,486445941273698309),(151,160630891567235416268117632111091238092866),(152,900820541056557159),(153,125355600715879),(154,869295345141883030),(156,10805829728),(157,94018646556722),(159,10805715040),(160,7248552027),(161,160630891567235414756923450587810953183292),(162,633892403614634591979918524512),(163,1153051260469190801),(164,77379370009135229238321248),(165,16040312976),(166,125906228920364),(167,117111478820960),(169,729663412841750553),(170,125908377215072),(171,13422501913),(172,257522661737852841371265212422),(173,140751716122676),(174,12953329817),(175,8634071641873372151872),(176,2152268295700037873923610707881163199890006022),(177,55529028624429),(179,14832853088),(180,95668317323360),(181,1482899),(182,106115154485344),(184,1130507972424163494),(185,14967038048),(186,3837251554846148182041),(187,2105440),(190,414377899861417989),(191,255041340201673087950111580166),(192,129207985676457),(194,12953329823),(195,423386749323370515),(196,1062960025931423840),(197,40134926139417),(198,106113677910112),(199,3837386676579804274711),(200,9445732875369163464800),(201,4058747620859629346857),(202,12953329809),(203,490951190168395849),(204,262474119626695481120495026180),(205,28413003779748564375486486),(206,55314591999032214910992485),(207,106113677860960),(208,106113677795424),(209,217903744187074328510515716121),(210,118211795402848),(211,2023607),(212,3579091737044815364113),(213,9445795941158921568352),(214,2023639),(215,900820542130692168),(216,531454995149824019),(217,118211795796064),(218,2056427),(219,2056411),(220,31435871735624143372337174),(221,2023526),(223,3837125451857222901777),(224,2105537),(225,16040845503),(228,5192589043819970713899515895078934),(230,1958123),(232,1958063),(233,16846151871),(235,119989614136321549866778630),(237,99517145063468),(238,16577716415),(239,12953575607),(240,1153058959533989984),(241,14967070935),(242,125905155678252),(243,12819292319),(244,11879653420),(245,12819292335),(246,125905424130092),(247,1062975420436652134),(249,12953575599),(250,12953575583),(251,14966579296),(252,125905155432492),(254,140753462083774),(255,65893098762568131694133292),(257,1153058960071049406),(264,9445859000900493230176),(265,140750441865369),(267,14832738400),(268,100616656707686),(269,131398888103972),(270,131398418227273),(271,100617059360870),(272,819750800968704165),(273,783718705347706983),(274,9445804951657180807212),(276,292180447668748317349927657494),(277,9445804936813304160414),(279,105565264298048),(280,6641589058989466239028),(281,15906480172),(282,7674638256168252801068),(283,752166012648103955),(284,1153058959533809847),(285,9445777906967524458592),(286,31435871731112847029248008),(287,14295916706),(288,633891798118463858380339060800),(289,100067035119783),(290,7084009126654858666025),(291,9445804952206466400352),(292,117110069280820),(293,990879889287684140),(294,108862993907814),(297,9445804932963335544934),(298,106114550341790),(299,247745171340887815603327388295880843141126),(301,1004359347591594057),(302,8634071634176791216224),(303,9445602264933326389292),(304,359033743667864827568477904900),(305,1071967225186164832),(306,1130534363924627558),(307,8154438279359928402016),(308,1153058958460068023),(309,1126030763625996384),(310,138004011778148),(311,1053962173263904920),(312,12953575568),(313,15906725932),(315,12080095277),(316,35737819217926),(317,4021660451537135378458),(318,1062946280089681964),(319,1062946280492531756),(320,9683608118112069147406030588595013489708530606086),(321,1153027619828400224),(322,1062975419295498403),(323,1071982617677865062),(324,106115020169312),(325,954873082366599253),(326,8707917141872414392364),(327,1153058959533727919),(328,7084346957107299483693),(330,9445804928566228820064),(331,1071984269495500896),(332,29318886388639451295457286),(333,4353900032388126613551),(334,106114751733804),(335,633892101235578702590446403680),(336,8412575540122474700845),(337,7121271975400449507424),(338,160629229707642891815805951692344882429958),(339,1126035159726407782),(340,42540083078342762001852897930051395609),(341,869299194036486289),(342,5192915902912189920106097668833376),(343,117660630548566),(344,328785315336847385),(345,3726679192189788397574),(346,1004408831655354464),(349,5192841616534534393829402996375604),(350,77380329325404800635355238),(353,77379369959583536896901216),(355,9076626847213796319398),(356,9445602261633785274464),(357,391843407506751513),(358,11879702572),(359,1031425481080111148),(360,16039469097),(363,11879563308),(364,106114751643692),(365,1153027620230922284),(366,77380034168487472346177632),(367,60480052568134),(368,1153027620231053408),(376,434221),(386,9076843043634604195911),(389,75566940577960761782354100),(402,34088551759894),(411,12953460780),(435,105557210341421),(452,77378336694164096027197493),(454,98960409075757),(456,810731501515186228),(457,100617462030380),(463,1044961020786016300),(477,9076870068534930620518),(479,98962019614745),(486,262473817026188621641226010630),(487,1031411185482768428),(488,4021719004379605180441),(490,108312768168068),(493,124805442584708),(500,1026930678283706420),(502,11953868503918762827780),(506,1031441426145919020),(512,1783483732595408962),(513,116561655931021),(514,14966546578),(517,179226167279687),(518,125907236102188),(521,14362935495),(522,9076870068534930358374),(531,1765436344710070278),(537,9445804952204318916652),(539,1062975417483051052),(540,9076870065234516426854),(544,1805968741356404742),(545,30528955910892999875665926),(546,1841997538375368710),(549,729666712316706881),(550,8154415732770865184865),(551,954873082366459969),(552,963886878691082305),(553,1769972933713297474),(555,15906676780),(558,129203489095812),(566,15302295652),(568,15905234989),(571,1153052362061488304),(574,1053962173263577153),(577,9445804952206936621100),(578,101167217795116),(582,32040076413534074370097218),(584,262470491963644309505084358662),(585,954868686333870134),(586,6752323575426029756460),(592,106115086327859),(593,29017208385589903601303558),(596,14027432032),(597,1153052360249057324),(598,14027399264),(599,117108189331480),(601,14026940512),(602,941364485729419361),(607,4353850486194484994118),(614,9445804950009323208909),(634,163424709428498568361369796612),(635,9445777926760680521824),(637,574469467897426504574728593493),(641,463922444504834121),(644,6778748973),(649,454916894853079113),(656,436889297707253777),(661,119311441666144),(662,119311441272928),(664,119311307448416),(665,119311307055200),(666,905329638778912864),(667,119310501748832),(669,100067035111527),(678,1825570387029253901118225424449542),(679,1783480984286019644),(680,1058442680462311468),(681,827437),(683,15638012006),(706,122610244640864),(711,396363500479750149),(725,122610379268192),(726,454910296507981849),(727,122610110439520),(730,9445732885817342951520),(732,9445732885817342558304),(733,9445732885816805687392),(735,9445723876418527690848),(743,15053020601789300105250),(750,16577388646),(754,1049464070926041191),(772,15637749862),(791,1031442525658071142),(792,8560320698775345209508),(806,900819442149245000),(807,633895425966095133300089233584),(808,116560380575828),(826,250089580044554085397669478406),(845,860240859504279577),(849,1071984266945257574),(857,6107603004),(874,262470491963644302907209203716),(914,2393581855892598078376851628589100),(916,4429717559),(927,14757800630218742456338),(929,1301589772346810386),(930,463924643527991334),(933,360328107062009881),(937,74356059205296692793827430),(938,53332018634797),(939,1153052362061512813),(945,3350821),(954,64874877280281),(956,125357210992685),(957,3285317),(960,3252551),(965,31435318265738591692202009),(967,9445795925764081000544),(969,468429893160771625),(970,900808995714924616),(981,954851092133806121),(988,1062977070777794662),(997,105559894695977),(1007,833265441161150488),(1010,1053962173263577112),(1022,9076870068531105128550),(1030,729666712316706840),(1052,9445732885816604360800),(1061,68915856024422285364953133),(1063,106114550341728),(1067,3800452665933491224649),(1069,9445602259984987791520),(1075,423386199433338905),(1077,11879653534),(1088,12214337590),(1090,9445723876418057928800),(1096,3557179437),(1103,12953460894),(1106,9445723874768790487136),(1108,633892403614634591978979000416),(1126,7416383839136856023180),(1130,109961364119641),(1132,117661167190105),(1133,3984951630217771065385),(1148,106115691372688),(1176,106114550341785),(1178,900820541996081253),(1181,3984951623619828949028),(1185,884801),(1193,9076798003793328914582),(1196,7416419875631530279070),(1197,486445391383207977),(1199,3800358068347996520473),(1203,491573),(1206,7416415375880193605790),(1213,9224389968582357172326),(1214,5192871329514251331994331001659550),(1222,1153027619761160345),(1226,71335183677961896250147016),(1235,1049449226176331828),(1237,33249297426088779860983830),(1240,97318120980524),(1246,101167217844387),(1247,130307497607301),(1250,1071965574308085862),(1255,56631627382820),(1257,8560320698775009566884),(1271,201218077835327),(1273,53332220223556),(1280,1062977070777671843),(1282,434212),(1285,1062975421309165769),(1296,59380540940324),(1297,4362510372),(1319,3557138473),(1320,40134926082070),(1325,3837138964855463813125),(1330,3984965149811873849380),(1335,382846103252631577),(1338,454914145805574217),(1343,414379550068875332),(1356,55529699713065),(1363,391847256133091353),(1365,53),(1367,30240126902308),(1371,753717),(1372,753729),(1376,532533),(1386,6174449709),(1388,1810485),(1389,884781),(1398,6510305340),(1406,1810492),(1423,633883637500336694137533497496),(1424,8412471985915394564120),(1425,8191327264457341984921),(1429,7932955736791659724959),(1430,117657945448533),(1431,9445602264933259804825),(1437,7248552021),(1439,486445941139071012),(1441,486444290798067748),(1447,15905595477),(1455,3800421139085892444185),(1467,35738289020969),(1469,1053962173263904832),(1470,1053962173263806516),(1472,3025513753557407571987),(1474,436897545118228497),(1480,463926292661215268),(1481,101167352160420),(1486,74356833941526190629372056),(1489,3800421132487614603289),(1495,1053962173263708200),(1499,35738154819625),(1500,7181140013),(1502,35738154688537),(1514,48380659310599),(1520,125357748199465),(1523,106115154485412),(1527,436884902009765913),(1544,3837170491702391414819),(1545,65965048824849939653355528919397318662),(1546,35737148137504),(1556,125906229436460),(1557,1031425481885761580),(1566,292766963879583761),(1568,74356059205296692592320662),(1569,12885401653),(1570,17248559200),(1573,50033685340228),(1578,3837377668281373466660),(1581,14228553812),(1584,12080840728),(1588,7181475900),(1589,6510256188),(1593,125906430894243),(1596,64874877411369),(1606,6778527789),(1619,12953501750),(1620,9076626847213796245663),(1629,454911946580967497),(1638,55531847393340),(1640,12886376512),(1641,1941725),(1644,6778429485),(1650,6510256173),(1651,7248511021),(1653,54429986775078),(1661,59380406591561),(1667,1941549),(1672,1153052362330144913),(1682,810740296265998376),(1683,6510256193),(1685,963835197349601287),(1706,98966314844212),(1713,1031423831544315944),(1715,3837377684775725506565),(1720,53332018733101),(1726,8560081976655387877385),(1732,6778691661),(1734,328789163828871193),(1739,100065826226228),(1742,968374536876777616),(1743,4026966035),(1756,47832917008409),(1767,1004350551364132889),(1769,46734412054573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xae410381b11825 0x1dd436d84010502 0x2bb456d855f0cba 0x1b6c46b87f30df6) (w 0x3e411441b186ea 0x10040df82c11826 0x31e43ba82f70922 0x4f42618b80840f)) (q (w 0x541a188a705ee 0x1bf209ec087117a 0x1af42a2854904f6 0x4f427a8199037e) (w 0x296c60882570416 0xdd417b88d70fe6 0x1b6c3ba834f10b2 0x22f400a8343114e))) (q (q (w 0x15241b1413d810e 0x173c15286bd0646 0xbdc102820b045a 0x66663c8775088a) (w 0xb4448b817303f9 0x6620dfc2f70596 0x1fcc103813d0582 0x21640d8837511ae)) (q (w 0xd0c45386db069e 0x6fc00a8087117a 0xd3c42c81b1188a 0x22f400a8343114e) (w 0x2b6c32e8663010e 0x311456d86590552 0x21641a188a70362 0x21c45e8015069e)))) (q (q (q (w 0x66662282e0827b 0x21c45e813d066e 0xd3c42c813d006a 0x22f400a8343114e) (w 0xa8401a413d810e 0xd0c453834f10b2 0x4f404388bd002a 0x16ec66986aa8363)) (q (w 0x5cc16884b3037f 0x9c417b8aa7122e 0xd3c42c8343114e 0xecc1d883b506fe) (w 0x5404388bd027a 0x2540cd413d8362 0x58448783250a62 0x14d448b851101fe))) (q (q (w 0x1fcc62284ad004a 0x189c5f086db11ae 0xd0c453885901ea 0x541a7813d0266) (w 0x2b6a012c087117a 0xa9c13684a70eae 0xb440e08be10c26 0x4f401a81330376)) (q (w 0x229c012834f10b2 0x21c45e80150686 0x216401280350542 0x541a1834f114e) (w 0x16ea00ac087117a 0x7d444f40258386 0xd440ae83c30792 0xbc40d40878382))))) (q (q (q (q (w 0xa7c2df4015802a 0x3d60fb82d8812b 0x179200ac01508d9 0x7d416c4133919a) (w 0x311411d413d8786 0x10244f789aa82c3 0x2c8a0cdc0ff154e 0x7dc0c841b182e6)) (q (w 0x81e16682d7040b 0x16ea114ccd30b69 0x5cc08d422d83ee 0xce40b8830904d2) (w 0x6344278215026a 0x31141a48007034e 0x11dc07e411b83be 0x7042ab8253026b))) (q (q (w 0x2e44621824482e3 0x14c072418d839e 0x211c458818d0477 0x10641c4418d802a) (w 0x31a0c6c177031a 0x31e35b84bd1ace 0x634122c02f10f9 0xb1403f8674831b)) (q (w 0x17b40198bb70d72 0x1f3444183e306de 0xce3118a2310fe 0x220c28c80c71975) (w 0x73c2f3887f0f9a 0x188c08f89430066 0x272019c02f002a 0x120c0e8805f046a)))) (q (q (q (w 0x6466981f705ae 0xcc29b84ad0b7e 0xce0c6808302ee 0x210c62a807d03ad) (w 0xbc3e288491a4a 0x312c67d865b0802 0x18841f185191b12 0x21240c68015109a)) (q (w 0x734241405f8066 0x36410b8cd300d6 0x12b400c85bf03ee 0x17c035c53702ee) (w 0x8ec0c680830066 0x17e64680148067 0x540c68c8d0065 0x22c4621893a8067))) (q (q (w 0x31e3e5801480ff 0x120c0fb807103f9 0x29fc1f188b1095a 0x6d40e681e11172) (w 0x59c10b8cd304de 0x202428e81770aaa 0x6360f581fc80e3 0x75e03884d500d1)) (q (w 0x20240eb816f14dd 0x124c17b81a283af 0x6dc0f0828f1172 0x120c112823304de) (w 0x4e409f809d03a2 0x75c45884ad00d2 0x202426a851d00e2 0x124072407182ee)))))) (q (q (q (q (q (w 0x54063887d00e2 0x20422540718066 0x124c1bf8044818f 0x7dc15b826b03fa) (w 0x12b412382250d56 0x2cb453f83e3089e 0x6d40e681e108a2 0x59c10b8cd308fa)) (q (w 0x13543de880b0aaa 0x19d2022c05502ee 0xeac1d78385058a 0x4fc04e829306de) (w 0x114034816f0272 0x135402a880b0f7a 0x21ec0d38b9c808b 0x294407b80cb034a))) (q (q (w 0x80443f83bf0c46 0x363416288050562 0x220c00a88050042 0x32e0428177114a) (w 0x197c2f384a30849 0x30f44a18bb7177a 0x220c02880cb06de 0x5dc0728085114a)) (q (w 0x2a6440283bf0f9a 0x32e00a8623008a 0xdfc32c82dd03f9 0x7441b783ab1286) (w 0x4e409f82d7013a 0xd740bb80cb02de 0x1c402280e50092 0x1ab2022c033002a)))) (q (q (q (w 0x12b4038c557021e 0x6ec07381051162 0x188c0e580e512b6 0x21f2065c1770cc2) (w 0x72c03f81058092 0x1c2087c0cb0cc2 0x2740e8884b0376 0x12b44528139027e)) (q (w 0x5dc0658085021e 0x188c02281cb0cc2 0x540228c8d002a 0x2b040598842808b) (w 0x211c019880100e3 0x14dc4424033808a 0x25e04b8204808b 0x2ce0da81cd03c1))) (q (q (w 0x644065c1d10319 0x6365db8490821f 0x312c62a805b19f5 0x90431083e300fa) (w 0x1f5404183891886 0x5a42dd405b915a 0x7445bd80d90156 0xa435682730466)) (q (w 0x16b4458863b095a 0x21f4078805b1012 0x39202dc9b101ca 0xcc00a805b000a) (w 0x1f6073843280b7 0x29d202dc17700b5 0x85416340f18a32 0x3344024805a82d3))))) (q (q (q (q (w 0x2d0c0ea824480b7 0x21f20c8c0150cc2 0x16c0c8802f0712 0x8644e2419181ca) (w 0x104c3108159043a 0x139c00a87d51162 0x5dc0c841a38a0a 0x198467d419180a6)) (q (w 0x59c435864e834b 0x12b400c85b50272 0x75e0b9852b0c76 0x2dec0f5c1cd0d49) (w 0x8160b3821719a6 0x4e409f814b0455 0x12b46e782051152 0x22c40eb88b90c76))) (q (q (w 0x202444a80e5034a 0x54019805b0322 0x4e4115413f82ee 0x52e07388a5095a) (w 0x16c00a81630209 0x22a209fc13f112a 0x2d209cc13903ee 0x7340e880e700c2)) (q (w 0x4e4435822b0f1e 0x68c31d84ad040a 0x64402d80331172 0x392030c0e5027e) (w 0x8142da40b5834a 0x22c431d84ad0a56 0x540308173016a 0x5a2030c05b0066)))) (q (q (q (w 0x79c59540b5834e 0x1860bb80608273 0x75403f8a210295 0xcc0828661010a) (w 0x5dc00a805b00c2 0x21fc394887a80b7 0x1aa030c02f1556 0x5640d7406b8106)) (q (w 0x141437c865900fa 0x24d4126407f81be 0x1ac209807f0c2a 0xbc004836b1a56) (w 0x37c28286d9044e 0x9e2030c0e500c2 0x1ef4403806b844e 0x1b5203fc0e500aa))) (q (q (w 0x163c6348315038a 0x1bec2ad85611b3e 0x1ef4405880506d6 0x19dc0ce40df80aa) (w 0x18ec2568ca90d5a 0x3140ac844f12da 0x76c1808345092a 0x1b6428281e901be)) (q (w 0x1ef4228807f034e 0x5dc072805500c2 0x12b4114878e80c3 0x20c57e85b8818b) (w 0x5dc0b9852d06de 0x54019805b00c2 0x13fc062828a8107 0x3c42aa8110818b))))))) (q (q (q (q (q (q (w 0x256404e844f0966 0xc041a28139016a 0x5dc06280df03b6 0x5cc041807f03d2) (w 0x394019801500c2 0x323402d406180b6 0x14c030c061002a 0x16c035803280ff)) (q (w 0x2012041c07f0f7a 0x16c02f8aab0726 0x1fc04188070066 0x10240978ab880bf) (w 0x1b5c03681b31116 0xa403e888307d2 0x250c32c865b02ee 0xcc024887f014a))) (q (q (w 0x47c00a806109aa 0x323402d805f1582 0x2c7a014c05b002a 0x101405e4033866e) (w 0x16e12580d3026e 0x12cc12182250019 0x59c10b81ff05a2 0x1bc1e4835900b6)) (q (w 0x7d413881f305b2 0x6ec01c831d188a 0x3601c8c4505b6 0x7cc16c805b0791) (w 0xe462281f504e2 0x200456c82db00b7 0x3114006805f9086 0x4cc14b400d8072)))) (q (q (q (w 0x1bc1e4835900b6 0x31140fa827105b2 0x7f202dc0290072 0x19dc02d83c501ea) (w 0xc7401c8c4500ca 0x3114006805f0052 0x1f92006c0290072 0x12ac11281bf01b2)) (q (w 0xa0c1a882d10966 0xe40fa827105b2 0x311401c82db188a 0x1f7c09e828280b7) (w 0xe8c01c800d00b6 0x2df2006c029188a 0x8940df805b81b2 0x17e16884b30956))) (q (q (w 0x311413884b30129 0x72c5574061833e 0x56c46d888280ff 0x227c03085330a6e) (w 0x7d43308c45005e 0x1fe00a802900fe 0x61c08185470a99 0x1bf463c832906c6)) (q (w 0x5cc40b809509fe 0x12cc44f81bf0aea 0x1ef417b837505a2 0x7d4138809f00fe) (w 0x198436d8c4506fe 0x1fe0148039002a 0x31141e282d10529 0x34014807f0072))))) (q (q (q (q (w 0x7d444f806080ff 0xbc0b1884280c3 0x3400a807f1002 0xe8c0ef8880801b) (w 0x97c1a5888080ff 0xa462283a300fe 0x2d619b82e08107 0x3114041880703be)) (q (w 0x3102041c00d0052 0x4340758223060e 0x77c532887a817b 0x340148375005e) (w 0x20c0e586230cc2 0x336400a40c5802a 0x37c5978d9681bf 0xa40cf800d188a))) (q (q (w 0x2112062c0c50106 0x31140cf80c5131a 0x2012062c00d0052 0x3144038cd90176) (w 0x340148c45002a 0xc3458f400d8106 0x7d416c811f188a 0xb0a041c2710342)) (q (w 0xb44259848319a6 0xe8c037888100be 0xa40d082d9188a 0xa40fa82710106) (w 0x17e0148c45016a 0x17c041c1df05c1 0xa419b8029188a 0x8945d7405f801a)))) (q (q (q (w 0x9c40e184b30956 0xb8406c81f7188a 0x3160148337188a 0x1794553852b10a9) (w 0x6fc66980e70d5e 0x12cc17b85bb0032 0x77c13888450342 0x660148c4506fe)) (q (w 0x17c19b80c505c2 0x17e0068029188a 0x8041588ceb1135 0x17040b884130872) (w 0x188c330895b0f26 0x70c0ee837f0396 0x7d444f81df02e6 0x39c44f81be818b))) (q (q (w 0x684062895b0966 0x198462281f504e2 0xac416588e8818b 0x104c36384390402) (w 0x2cfc0dd81710406 0x198462282d112b6 0x37e06281cb0c46 0x1b1c21c82010561)) (q (w 0x5c410184131136 0x37c4ad81bb01ce 0x31140fb8173113e 0xa406281cb0cc2) (w 0x256c07340df802a 0x311406f80eb83fa 0x5401480c50cc2 0x10e410f809881bf)))))) (q (q (q (q (q (w 0xa9c2ab86c70826 0x227c4ad816101ce 0x198462281f702e6 0x69c00a8029018a) (w 0x3ac006805f01be 0x340148c45018a 0x26600a805f0cc2 0x3160b9811d10a9)) (q (w 0x37e309861502c1 0xf741e285af09c9 0x12dc35b85550bd2 0x219c27686fd10a6) (w 0x227c06280df06ea 0x5cc42a851101fe 0x1984622857503ee 0x227c00c40eb8db6))) (q (q (w 0x339a00cc02903ea 0xf1434b85bb0aaa 0x640fe81d1109e 0x19840148c4501d6) (w 0x37c5324019802a 0x7f206fc1f7113e 0x7541be80df0436 0x21140ef80bb1086)) (q (w 0x17c33080990032 0x340148c45002a 0x66067824a801b 0x30412785510615) (w 0x1bc00c85ab042e 0x14f466982ba8033 0x98c3558163012a 0xe8c00c88810966)))) (q (q (q (w 0x6840fa8091188a 0x70c0ee80d904e2 0xd3c0ef817303a6 0x54014800d06aa) (w 0x9c4622800d0592 0x99c2dd40198052 0x68425980d1012a 0x17e048812100de)) (q (w 0x2cc2dd8cd30519 0x3114037805f0966 0x340fa809103e6 0x6401482710342) (w 0x16ec2aa850880bf 0x311400a805f0966 0x6401482710342 0xa417281988033))) (q (q (w 0x842006c00d0032 0xad41514019835a 0x332014cc4504d2 0x246006805f80ae) (w 0x39204ac0cd0019 0x1f3402040999a4e 0x3400a8a9910fe 0x3a404840c1812a)) (q (w 0x1ef402040c18182 0x3400a80c11016 0x21242214041812a 0x5469288430f8a) (w 0x3a404a800d0082 0x10604880411002 0x24606d80ed02a5 0x31a46668bbd0319))))) (q (q (q (q (w 0x21fc1b78c3d15da 0x148c0bd8bd51582 0x39400680150092 0x256020809500aa) (w 0x10404a8071108d 0x1c60b580c68083 0x22b43ea8c430135 0x1443e409590fa)) (q (w 0x252002c0e51556 0x3400a80050092 0x21fc3948230812b 0x26a060c02f1556) (w 0x12bc3de880b06d6 0x3400a80990182 0x1aa04dc0950082 0x15407280490f9a))) (q (q (w 0x1ff4048406b9582 0x154072860901ce 0xa6c06a40c1834e 0x2fbc6348aed177a) (w 0x170c30a86d706de 0x21fc035887b0182 0x5429180490f9a 0x340bd8ac10082)) (q (w 0x25404d805501ca 0x2600480e28083 0x10464687790081 0x154c00a4041802a) (w 0xaac05e809c80ab 0xd2c0ef81a71262 0x25616a83c680d7 0x9c204dc1c10425)))) (q (q (q (w 0x216c1e080bd832a 0xf22060c34f05ca 0xc3a05ec3c1017a 0x227c09a40c78942) (w 0x39c0e08185032a 0x3460c28254819f 0x3561d180bb1101 0x36e073833702e1)) (q (w 0x9c206fc1850139 0x4f2074c37f04c2 0x2002075c0bd02ba 0x70407580bd053a) (w 0xacc466808881d7 0xf14138806f06e6 0x21240ae81c1066e 0xd5400e834b0f8a))) (q (q (w 0x3402a8041002a 0x202c3de8124803b 0x3400a801d100a 0x7602a804101d6) (w 0xd2c0e784a10625 0x22600a801d0082 0x5400685131aa9 0x9c403788cd1106)) (q (w 0x15419b81c1078a 0x3ae044804102ba 0x34075855d1aa9 0x35c02c40898112) (w 0x20145908a0480b3 0x7600e82270112 0x704044c3370179 0x154020801d017b)))))))) (q (q (q (q (q (q (q (w 0x33e30480ce803b 0x1a9c25a825100e9 0x13a420540758d56 0x109c16f81a90a42) (w 0xcac194820f13de 0x1ebc2e186bd0192 0x19643c0845300fa 0x1be42a78c69199a)) (q (w 0x1cfa064cc6b15da 0x764001820d0596 0xfb43be877b0ec6 0x288409685e90d7a) (w 0x220c06d85c30c2a 0xf3411b84148007 0x39c2e085c50b8e 0x17ac2f781bb0c12))) (q (q (w 0x29a06bc6211442 0x9c4037824b0276 0xcdc0e0801106fe 0x3e4220873e8023) (w 0x4a4091804d01fe 0x2742e182930d7a 0x5bc0c28195019e 0xc06b81bd0022)) (q (w 0x50437b85550abe 0x1dd417b87cd1676 0xd2406e887b014a 0xe08f80bd1086) (w 0x126c1e2816f0b51 0x7040a380af04e2 0x106c01b4011866e 0x5bc2d485a3093e)))) (q (q (q (w 0xde1f380e9078a 0x1d41e281d101bd 0x6f413e806f04e2 0x444418037139e) (w 0x1bd432d865f00fa 0x1dd406480030cb2 0xd2406e887b05ee 0x29443f87cd1086)) (q (w 0x2f419b81c1023e 0x169c11980628007 0x6dc0da857516fa 0x2740e8823903fa) (w 0xf140b78185032a 0x89c01a835900fe 0x70419b80bd0006 0x154020811f014a))) (q (q (w 0x34555801d002a 0xe8c3ef80bc8007 0x4602a80030082 0x70400ec049003d) (w 0x2a400e40378a2a 0x28401b80db101e 0x1040e0808701aa 0xc00a8011001a)) (q (w 0x304007401180aa 0x4408f800f8382 0x5600680410006 0x5402080550069) (w 0x352006c011001a 0x104001800d0382 0x3655580e28007 0x272008c0490491))))) (q (q (q (q (w 0x6140ca88f90ea6 0x177c00140158bba 0x10dc0a68842803b 0x344201ac00308ae) (w 0x39c0e080fd1a0e 0xd4049803f011a 0x78c31840378006 0xba412982210826)) (q (w 0x10541dd802d011e 0x39c0e080fd04ca 0x24c01f808d0376 0xa016c2270006) (w 0xb401b4041829a 0xb402480e2805b 0x6dc0da8b7c805b 0x10841008304806f))) (q (q (w 0x14431383dd0562 0x2dc44187b9037a 0x201404983f508ae 0x136001803f014a) (w 0x1560018d0703dd 0x39c0e081df0579 0x1774049803f011a 0xd2031c02d0006)) (q (w 0x104a01ac5dd009a 0xdc1dd897b00aa 0x24c01f808d01ce 0x8401a80030bba) (w 0x16201ac87d100a 0xc01f80e70d46 0xb60168063006a 0xa01ac6390005)))) (q (q (q (w 0xfcc001404d87ee 0x1660f8800280ab 0xa031c6370005 0x1754001407588ae) (w 0x1fe2fc800280fb 0xa046c5f70005 0xffc001408f8be6 0x29e3368002813b)) (q (w 0xa054c3fb0005 0x7ec00140af8c6a 0x3263338002816f 0xa067c01d134d) (w 0xe7c00140d5859e 0x36e639800281af 0xa06ec9d30005 0x358c00140df9402))) (q (q (w 0x3ae1e7800281c7 0xa076c9950005 0xa1400140f1881a 0x1ce039800281eb) (w 0xa00ec01d0e49 0xfc00140f9937e 0x40e3178002807f 0xa049c0930005)) (q (w 0x60400141059416 0xee01d8002821b 0xa088c2870005 0x384001411d899a) (w 0x47e615800281c3 0xa090c1e50005 0x3bc00141238356 0x496614800281df)))))) (q (q (q (q (q (w 0xa096c1ed0005 0x1ec001412f83f2 0x2b6056800280f7 0xa099c4f70005) (w 0x55400140318062 0xe0838002826b 0x382016c0490059 0x31a070c5dd068a)) (q (w 0x2aac01640c786fa 0x41e313878a805b 0x9f2088c0e70221 0x1a9a06bc0d70806) (w 0xfc0e08075066e 0x2224672813781ce 0x224409b4139805a 0x3f209dc13905de))) (q (q (w 0x7040b8807305d2 0x4da07ec55701ce 0x228443d855d15aa 0x23a09dc02d0276) (w 0x341c076413d969e 0x39c01f81c1023a 0x3f4020802d0126 0x4b409e40ed8276)) (q (w 0x24c06688910c12 0x225443e82ef01ca 0x3f6076802d00ae 0xb407280930279) (w 0x3f4076860900b2 0x35c402080fc8277 0xb407680e5019a 0xe4443e40418276)))) (q (q (q (w 0x39c0bb82ac81db 0x99207ec1bb0126 0x24c0738177023a 0x1d435740fd81fa) (w 0x47662284ad066e 0x224209dc21716f9 0x59c09d413f8942 0xce62280328277)) (q (w 0x28a06bc07501ad 0x3f425680730076 0x24c073803f02ee 0xd6c06d822e8077) (w 0xfe1ad848500e2 0xea049c071045d 0x59c2dc40418082 0x4bc03f40a381b2))) (q (q (w 0x4e401d40a98152 0x4dc3aa8c5a81cf 0x39e01d80e7005a 0x10402b81110199) (w 0x39e01d802d01ce 0x3841a281031739 0x38618085dd0432 0x3114071844d00d1)) (q (w 0x2ec06d80b702d6 0xb41a1801517ce 0x54016805e802b 0xec02080e701c2) (w 0x60a00ac0e7005e 0x284421402d8e86 0x4201dc01510f6 0x33c06e40119556))))) (q (q (q (q (w 0x412020c07d0242 0x1f40208adb0cb2 0x4602480111556 0x70400f404198b6) (w 0x27ca008c0110082 0x2cec32c807f07ba 0x10628a812d006a 0x1042ae8ab70075)) (q (w 0x1060088ce50022 0x1a9c1e281d101a1 0x33c19b81df0382 0x157455b8b3b0cb2) (w 0x31aa020c0410022 0x106008804104ee 0x37c03f80a907a9 0x17e0928075015e))) (q (q (w 0x5ac03e808107b5 0x17e0b5805e80ff 0x17a03fc07f0279 0x46008804119ca) (w 0x1c03581c10129 0x1e00a81df0696 0x16ea01ac0350239 0x334c06480a700b6)) (q (w 0xe40c484ad188a 0xca020c0111086 0x8fc2724033806a 0x1342988085015a) (w 0xce01c8032806b 0x214a026c4710311 0xca026c04d029e 0x2bc08e4033827e)))) (q (q (q (w 0x3ea026c04d00b7 0x13406187c51092 0x44020803300b6 0x22c27d888a8067) (w 0x9dc3d54041802a 0xcc02d8039026a 0x71c06340338022 0x15602a8486809b)) (q (w 0x5e62280c5002d 0x334c0b381eb175d 0x200400b85bb042e 0xa242568c45015e) (w 0x38a00bcca70072 0x5c02fcbe702d6 0x6c07c8078802f 0xba42dd81650b0a))) (q (q (w 0x1a943568cd3113e 0x2204032867700e6 0xe8c2568c45015e 0x5c02d80150072) (w 0x5e008803302da 0x12b4057809712f9 0x28c62285370096 0x5c29b8039188a)) (q (w 0xd2401440118022 0x19c12c40178236 0x27413f806f0a76 0x1d4078812d04fa) (w 0x6e00a82e50022 0xa74096806301ad 0x48404740298022 0x1adc0c9403380fa))))))) (q (q (q (q (q (q (w 0xa2025c01510ae 0x2f41ac80630036 0x1aac03b81fc8037 0xf140b780d103a2) (w 0x23540e08075066e 0xa600d81df0022 0x12441c5820f064d 0x126c0cd812b02f2)) (q (w 0x114c018879f0f5e 0x2bb45dc86590cc6 0xdd456d82f70eea 0x186c40287cd10fe) (w 0x1b5c0e080111106 0x235443d803b002a 0xa202dc0290022 0x34202dc05b027e))) (q (q (w 0x18c17283c70046 0x13a011c0110692 0x5d4104818b170a 0xdd432e866315da) (w 0x704011884315b6 0x1f3444188050c36 0xa400888d510fe 0x2aac00a805b03be)) (q (w 0xf1c02e80b88047 0x441aa806305ca 0x57401d80150382 0x484069845c8053) (w 0x1bc13e828d01d6 0xf140fa827103e6 0x5740e08075066e 0x26c0118029027e)))) (q (q (q (w 0xa2c40a40238046 0x12fc246402982ae 0x2df425980aa809f 0x5cc00c80b304e2) (w 0x4a02dc037188a 0x26ac1bf80850cee 0x102407f8db91112 0x311402d888b16be)) (q (w 0x21ec00888830c36 0x544218037002e 0x201403182e50266 0x8c6228843014a) (w 0xcdc041801a802f 0x9200dc023188a 0x12cc01886ad19a6 0x961728c4504e2))) (q (q (w 0x1b446c81b30051 0xbc400b4029802a 0x29c35540178036 0x78415b80370952) (w 0x2e8c168895f1116 0x220c402887b0416 0x3114044401b802a 0x31141ac801b009a)) (q (w 0x440118017044e 0x16c09d88388037 0xe462281730166 0x19dc2ba804a8063) (w 0x311404280130b76 0x222c01c80111106 0x14f408b40138062 0x1d2c24d80131112))))) (q (q (q (q (w 0xe4018888b0812 0x8c014861d188a 0x5440280111106 0x4e00d81df002e) (w 0x77c6228a4f0169 0x4c00d8023002e 0xb9401281148027 0x5e0cf822700c6)) (q (w 0xdfc35b825b03f9 0x6e40c783270e8a 0x186c36b84090a1a 0x1840fe401b802a) (w 0x6c44581730a5a 0x5c421820b05a2 0x21ec0088883188a 0x8c0098aab002a))) (q (q (w 0x8c009819f000e 0x26f40b5864c800f 0x4e0038011069e 0x2132007c00f000d) (w 0x1a009c0110026 0x6200bc1c10182 0x23413a86c703e6 0x6cc059840301ea)) (q (w 0x540e0801100da 0x36e407f81c88037 0x5430d86d70812 0x9fc00d827c8047) (w 0x4a200dc075066e 0x11c0be8547005a 0x3a41b1809f0002 0xe41e2837f04e2)))) (q (q (q (w 0x600a82f70746 0x1b1c34a8691011d 0x7d40b9801903fa 0x6c1ba8001113e) (w 0x1b40d9801f0eea 0x540e080070022 0x13f4089889e8033 0x38c1ba84cf0002)) (q (w 0x6b400f8019024a 0x8c42a81b302e6 0x5c42488010eea 0x70400780290026) (w 0x1b5c003801100da 0x329c00a80a1002a 0x3e04380068003 0xf4459d40018002))) (q (q (w 0x1944406879518d6 0x5ac5f380db016e 0x47c008804900be 0x1c00083010686) (w 0x5b4000400f801e 0x34000c00f000e 0x360198090800f 0x3541ee80430479)) (q (w 0x3b2007c01501e2 0x3342008c0e51556 0x35f43a240138002 0x170405f82af047a) (w 0xf7404e808f07aa 0x3bc09681e90066 0x186c036807501e2 0x5403181350232)))))) (q (q (q (q (q (w 0x12466840178002 0x400280198002 0x21ac085822c800b 0x16403f401b85a6) (w 0x406680630026 0x7e000801901ca 0x51200dc1770035 0x9bc0e880d90292)) (q (w 0x1abc09986ad0192 0x40bb84ad0036 0x21f41b389668037 0xc12e40238002) (w 0x24a001c0010036 0xf200dc00101be 0x5dc0e8868f0216 0x2d7c080402599a6))) (q (q (w 0x9413581e1112a 0x6c053826f036e 0x164001810901e6 0x20240318023021a) (w 0x5dc00c80e5000a 0xe0008015003e 0x15200dc0d90155 0x2c400d8b7b042e)) (q (w 0x1a940e681d10522 0x12b405781770246 0x744085401b8002 0x6dc06c826b0b76) (w 0x334c05380c904de 0x40bb84ad0036 0x7340da826a8037 0x40b3815e8047)))) (q (q (q (w 0x36744a9826e804b 0x16ec45484b30952 0x32c0858023004a 0x6c084806d01e6) (w 0x211c0bf8895034e 0x143ea88ad0006 0x5dc00c80e51012 0xe00a8001003e)) (q (w 0x32002c0591725 0x6603a800300c6 0x1d400180af0019 0xcec1b7869a801b) (w 0x49c07b803b034e 0xd74006811900a2 0x148c0bd80191086 0x40018ac10042))) (q (q (w 0xd5c007400d98c2 0x54000861b002e 0x30f45de84a2801f 0x41c013846506de) (w 0x3c42180510e96 0xc56087cd0052 0x6cc15784090c36 0x3401a811900da)) (q (w 0x13a007c001002a 0x250c55b819708de 0x205c00a84090dae 0x3c4058805101e) (w 0xd403680290366 0x5426a8003001a 0x21fc3e68298801b 0x34001837b1582))))) (q (q (q (q (w 0x10240a1400f98c2 0x220c0d9861b1116 0x29409a8bb900da 0x3c26a86d710fe) (w 0x54001800d06f6 0x400880031582 0x264007c049001b 0x124a008c0010006)) (q (w 0x202c1c980178e52 0x4001800b001a 0xc0403d810a8033 0xfc038855500d2) (w 0x3400c86fb1002 0xc007800b06de 0x12008c0010022 0x2c4058017068a))) (q (q (w 0x40068003001e 0xc1b787aa800b 0x20040088c1502de 0x3c001800b000a) (w 0x21f400488428007 0xa002c0010006 0x4072400980a6 0x14b40d840018012)) (q (w 0x1acc00e400b8006 0x5443f86d706de 0x220c44584090002 0x54036800b0262) (w 0x81c091400d8006 0x3e001817700ea 0x1140b985550081 0x12b429b80af021e)))) (q (q (w 0x46001800102ee 0x220c00585031115 0x544015801100da 0x2ddc6e98bb90d66) (w 0x1415f83af02de 0x541c6805710fe 0x656080090002 0x15c0078aab0019)) (w 0x400480070026 0xa000c013000e 0x1005e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h29 h56 h58 h60 h62 h63 h64 h74 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3940,(R u1 Z5 1),(R u1 Z5 1)⟩,Z917,Z1759,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z306 7),Z4021,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1091,(R u101 Z1939 101),(R u120 Z2837 120)⟩,⟨⟨Z509,Z4121,Z509,Z509⟩,(R u121 Z1265 121),Z2224,Z3239⟩,⟨(R Z780 u14 14),(R u29 Z1554 29),Z2409,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3960 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z964,(R Z1842 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z339 7),Z4041,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),(R Z2034 u56 56),(R u120 Z2903 120)⟩,⟨⟨Z551,(R Z4152 u63 63),Z551,Z551⟩,Z1355,Z2241,(R u120 Z3310 120)⟩,⟨Z804,(R Z1605 u93 93),(R (R Z2456 u64 64) u176 176),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,(R u37 Z1873 37),(R u37 Z2703 37)⟩,⟨⟨Z386,(R Z4078 u63 63),Z386,Z386⟩,Z1194,(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨Z629,Z1393,Z2276,Z3386⟩,⟨Z868,(R Z1654 u94 94),Z2488,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,Z1023,(R u101 (R Z1904 u69 69) 101),(R u62 Z2771 62)⟩,⟨⟨(R u74 Z478 74),(R Z4102 u63 63),(R u74 Z478 74),(R u74 Z478 74)⟩,(R u120 Z1224 120),(R u74 Z2152 74),(R u57 Z3015 57)⟩,⟨(R u71 Z740 71),(R (R (R u29 Z1469 29) u61 61) u157 157),(R u62 Z2346 62),Z3495⟩,⟨Z894,Z1724,Z2547,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1773,Z2642⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4025,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1123 u94 94),Z1958,Z2847⟩,⟨⟨Z522,(R Z4131 u63 63),Z522,Z522⟩,(R u121 Z1277 121),Z2228,Z3253⟩,⟨Z790,Z1559,Z2415,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3965 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,Z1849,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z343 7),Z4045,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z1364 u28 28) u155 155),Z2251,Z3320⟩,⟨(R u1 Z814 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2461 u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨Z157,Z3985,Z157,Z157⟩,Z1005,(R u37 Z1883 37),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z402 1),Z4084,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1206 u56 56),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨(R u74 Z696 74),Z1425,(R u37 Z2294 37),Z3425⟩,⟨Z876,(R Z1658 u94 94),(R u57 Z2499 57),Z3901⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4005,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u29 Z1041 29),(R u37 Z1908 37),(R u120 Z2783 120)⟩,⟨⟨(R u74 Z482 74),Z4106,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u120 Z1228 120),Z2181,(R u121 Z3039 121)⟩,⟨(R u71 Z749 71),(R (R (R u29 Z1473 29) u61 61) u157 157),Z2362,Z3522⟩,⟨Z901,Z1729,(R (R Z2562 u58 58) u178 178),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,Z1799,Z2646⟩,⟨⟨(R u71 Z322 71),Z4029,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1128 u94 94),(R u37 (R u7 Z1974 7) 37),(R u120 Z2889 120)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u60 Z2233 60),Z3259⟩,⟨Z796,Z1584,Z2427,Z3689⟩⟩,⟨⟨⟨Z88,(R Z3969 u14 14),Z88,Z88⟩,Z980,Z1858,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),(R u120 Z2056 120),(R u57 Z2920 57)⟩,⟨Z577,Z1379,Z2260,Z3325⟩,⟨(R u65 Z843 65),Z1637,Z2470,Z3823⟩⟩,⟨⟨⟨Z161,Z3989,Z161,Z161⟩,Z1011,(R u101 Z1890 101),(R u101 Z2732 101)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4088,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1213,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R u7 Z713 7),Z1432,(R u101 Z2317 101),Z3443⟩,⟨Z880,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3905⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,Z1062,(R u37 Z1915 37),(R u120 Z2795 120)⟩,⟨⟨(R u74 Z486 74),(R Z4113 u63 63),(R u74 Z486 74),(R u74 Z486 74)⟩,(R u57 (R u29 Z1242 29) 57),(R Z2195 u171 171),(R u121 Z3143 121)⟩,⟨Z764,(R u29 Z1505 29),(R Z2376 u126 126),Z3550⟩,⟨Z905,Z1749,(R Z2588 u122 122),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,Z1818,Z2651⟩,⟨⟨(R u71 Z331 71),Z4037,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2896 120)⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,(R u74 Z1328 74),(R u60 Z2237 60),Z3263⟩,⟨Z800,Z1589,Z2435,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z994 u28 28) u148 148),Z1867,Z2689⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1183,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨Z597,Z1389,(R Z2270 u124 124),Z3372⟩,⟨(R u65 Z856 65),Z1649,Z2484,Z3866⟩⟩,⟨⟨⟨Z182,Z3993,Z182,Z182⟩,Z1019,(R u101 Z1896 101),Z2753⟩,⟨⟨(R u74 Z472 74),Z4092,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1220,(R (R Z2138 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z723 7),(R Z1444 u124 124),(R u62 Z2332 62),Z3470⟩,⟨Z885,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3912⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4016 u63 63),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1080,(R u101 Z1935 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,(R u57 Z1250 57),Z2220,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z776,(R u62 Z1513 62),Z2386,Z3632⟩,⟨Z909,Z1753,(R Z2593 u122 122),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,Z918,Z1760,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z314 7),Z4022,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1094,(R u101 Z1940 101),(R u120 Z2839 120)⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,(R u121 Z1270 121),Z2225,Z3247⟩,⟨(R Z782 u14 14),(R u29 Z1555 29),Z2411,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3961 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z966,(R Z1843 u164 164),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),(R Z2035 u56 56),(R u120 Z2904 120)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4153,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1358,(R u60 Z2242 60),Z3317⟩,⟨Z805,Z1606,(R (R Z2458 u64 64) u176 176),Z3754⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1000,(R u37 Z1876 37),(R u37 Z2706 37)⟩,⟨⟨Z387,Z4079,Z387,Z387⟩,Z1196,(R u57 Z2083 57),(R u121 Z2937 121)⟩,⟨(R (R Z651 u69 69) u93 93),Z1421,(R u37 Z2278 37),Z3388⟩,⟨Z869,(R Z1655 u94 94),(R u57 Z2490 57),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z187,Z4002,Z187,Z187⟩,(R u29 Z1025 29),Z1905,(R u62 Z2773 62)⟩,⟨⟨(R u74 Z479 74),Z4103,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1225,(R u74 Z2161 74),(R u121 Z3036 121)⟩,⟨(R u71 Z745 71),(R (R (R u29 Z1470 29) u61 61) u157 157),(R Z2351 u14 14),Z3496⟩,⟨Z895,Z1726,Z2551,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z1787,Z2643⟩,⟨⟨(R u71 Z319 71),Z4026,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨Z523,Z4132,Z523,Z523⟩,(R Z1282 u93 93),(R u60 Z2229 60),Z3256⟩,⟨Z791,(R u29 Z1564 29),Z2418,Z3666⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3966 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z974,Z1851,Z2676⟩,⟨⟨(R u7 Z344 7),(R Z4049 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),(R u120 Z2053 120),(R u120 Z2909 120)⟩,⟨(R u74 Z573 74),(R (R Z1365 u28 28) u155 155),Z2254,Z3321⟩,⟨(R u1 Z823 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2463,Z3810⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,Z1006,(R u37 Z1885 37),(R u37 Z2719 37)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4085,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1209,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨(R Z702 u94 94),Z1426,(R u101 Z2304 101),Z3427⟩,⟨Z877,Z1659,(R u57 Z2503 57),Z3902⟩⟩,⟨⟨⟨Z285,Z4006,Z285,Z285⟩,(R Z1046 u5 5),(R u37 Z1910 37),Z2786⟩,⟨⟨(R u74 Z483 74),Z4107,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1229,(R Z2191 u171 171),(R u121 Z3040 121)⟩,⟨(R u71 Z751 71),(R u29 Z1501 29),Z2366,Z3524⟩,⟨Z902,Z1732,(R (R Z2563 u58 58) u178 178),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,Z1813,Z2647⟩,⟨⟨(R u71 Z327 71),(R Z4033 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,(R u101 (R u71 Z1988 71) 101),(R u120 Z2891 120)⟩,⟨⟨Z532,(R Z4139 u63 63),Z532,Z532⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2234,Z3260⟩,⟨Z797,Z1585,Z2430,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3970 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z982,Z1861,Z2683⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),(R u120 Z2057 120),(R u57 Z2921 57)⟩,⟨Z579,Z1384,Z2262,Z3327⟩,⟨(R u65 Z849 65),Z1638,Z2475,Z3824⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,Z1014,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R u74 Z467 74),Z4089,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u120 Z1215 120),Z2112,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z714 7),Z1434,Z2325,Z3446⟩,⟨Z881,(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3906⟩⟩,⟨⟨⟨Z290,Z4010,Z290,Z290⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1932 101),Z2798⟩,⟨⟨(R u74 Z488 74),Z4114,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u57 Z1244 57),Z2217,(R (R Z3155 u93 93) u126 126)⟩,⟨Z765,(R u62 (R u29 Z1507 29) 62),(R Z2380 u126 126),Z3606⟩,⟨Z906,Z1750,(R Z2589 u122 122),Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z954,Z1819,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z332 71),Z4038,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),Z2011,(R u120 Z2898 120)⟩,⟨⟨Z541,(R Z4146 u63 63),Z541,Z541⟩,(R (R Z1336 u94 94) u122 122),Z2238,(R u120 Z3298 120)⟩,⟨Z801,Z1597,Z2437,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z1868,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z368 71),Z4072,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨Z599,Z1390,(R Z2272 u124 124),Z3382⟩,⟨Z859,Z1651,Z2485,Z3868⟩⟩,⟨⟨⟨Z183,Z3994,Z183,Z183⟩,Z1020,(R u101 Z1898 101),(R u62 Z2758 62)⟩,⟨⟨(R u74 Z473 74),Z4093,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u120 Z1221 120),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z725 7),(R Z1445 u124 124),(R u62 Z2335 62),Z3475⟩,⟨Z889,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),Z3913⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1083,(R u101 Z1936 101),(R (R Z2831 u56 56) u63 63)⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,(R u57 Z1251 57),Z2221,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z777,(R u62 Z1515 62),Z2389,Z3637⟩,⟨Z910,Z1754,Z2594,(R Z3937 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,Z1763,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z315 7),Z4023,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1097 u150 150),(R u101 Z1941 101),(R u120 Z2841 120)⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,(R u121 Z1271 121),(R u60 Z2226 60),Z3251⟩,⟨Z787,(R u29 Z1556 29),Z2412,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3962 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R Z1844 u164 164),Z2663⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),Z2048,(R u120 Z2906 120)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R Z4157 u63 63),(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2243 60),Z3318⟩,⟨Z806,Z1608,(R (R Z2459 u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨Z155,Z3982,Z155,Z155⟩,Z1001,(R u37 Z1879 37),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z398 1),Z4080,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,Z2086,(R u121 Z2938 121)⟩,⟨(R u74 Z683 74),Z1422,(R u37 Z2281 37),Z3390⟩,⟨Z873,(R Z1656 u94 94),(R u57 Z2493 57),Z3899⟩⟩,⟨⟨⟨Z188,Z4003,Z188,Z188⟩,(R u29 Z1028 29),(R u37 Z1906 37),(R Z2776 u56 56)⟩,⟨⟨(R u74 Z480 74),Z4104,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 Z1226 120),(R Z2164 u122 122),(R u121 Z3037 121)⟩,⟨(R u71 Z746 71),(R (R (R u29 Z1471 29) u61 61) u157 157),Z2356,Z3517⟩,⟨Z897,Z1727,Z2553,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,Z1788,Z2644⟩,⟨⟨(R u71 Z320 71),Z4027,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R u37 (R u7 Z1971 7) 37),Z2858⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,Z1288,(R u60 Z2231 60),Z3257⟩,⟨Z794,(R u29 Z1565 29),Z2420,Z3668⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3967 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z976,Z1852,Z2677⟩,⟨⟨(R u71 Z361 71),Z4065,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),(R u120 Z2054 120),(R u120 Z2910 120)⟩,⟨(R u74 Z575 74),(R (R Z1366 u28 28) u155 155),Z2256,Z3322⟩,⟨(R Z833 u145 145),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2465,Z3816⟩⟩,⟨⟨⟨Z159,Z3987,Z159,Z159⟩,Z1008,(R u37 (R Z1888 u5 5) 37),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4086,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1210,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R u7 Z707 7),Z1428,(R u101 Z2313 101),Z3430⟩,⟨Z878,(R u37 (R u1 Z1666 1) 37),(R u57 Z2506 57),Z3903⟩⟩,⟨⟨⟨Z286,Z4007,Z286,Z286⟩,Z1050,(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z484 74),Z4108,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1235,(R Z2193 u171 171),(R u121 Z3041 121)⟩,⟨Z754,(R u29 Z1502 29),Z2368,Z3525⟩,⟨Z903,Z1734,(R (R Z2565 u58 58) u178 178),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,Z1814,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z328 71),Z4035,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2892 120)⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u60 Z2235 60),Z3261⟩,⟨Z798,Z1586,Z2432,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3971 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z991 u28 28) u148 148),Z1864,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),Z2059,(R u57 Z2922 57)⟩,⟨(R u74 Z583 74),Z1385,Z2264,Z3328⟩,⟨(R u65 Z853 65),Z1639,Z2482,Z3825⟩⟩,⟨⟨⟨Z179,Z3991,Z179,Z179⟩,Z1017,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R u74 Z469 74),Z4090,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u120 Z1217 120),Z2117,Z2999⟩,⟨(R u7 Z716 7),Z1437,Z2329,Z3449⟩,⟨Z882,(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3909⟩⟩,⟨⟨⟨Z293,Z4011,Z293,Z293⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1933 101),(R Z2804 u126 126)⟩,⟨⟨(R u74 Z490 74),Z4115,(R u74 Z490 74),(R u74 Z490 74)⟩,(R u57 Z1245 57),Z2218,(R u62 Z3178 62)⟩,⟨Z768,(R u62 (R u29 Z1509 29) 62),Z2382,Z3611⟩,⟨Z907,Z1751,(R Z2591 u122 122),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z958,Z1822,(R u60 Z2656 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4039,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),Z2022,(R u120 Z2900 120)⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,Z1341,(R u60 Z2239 60),(R u120 Z3299 120)⟩,⟨Z802,Z1598,Z2439,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z996 u28 28) u148 148),Z1869,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z369 71),Z4073,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R u29 Z618 29),Z1391,(R Z2273 u124 124),Z3384⟩,⟨Z864,Z1652,Z2486,Z3895⟩⟩,⟨⟨⟨Z184,(R Z3998 u63 63),Z184,Z184⟩,Z1021,(R u101 Z1899 101),(R u62 Z2762 62)⟩,⟨⟨(R u74 Z476 74),Z4094,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1222,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3013 57)⟩,⟨(R u71 Z736 71),(R Z1446 u124 124),(R u62 Z2341 62),Z3488⟩,⟨Z891,Z1712,Z2537,Z3914⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4019,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1087,(R u101 Z1937 101),(R u120 Z2833 120)⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,(R u57 (R u29 Z1253 29) 57),Z2222,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z778,(R u62 Z1518 62),(R Z2406 u63 63),Z3641⟩,⟨Z911,Z1755,Z2606,(R Z3938 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1765,Z2641⟩,⟨⟨(R u7 Z316 7),Z4024,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1098 u150 150),Z1957,Z2843⟩,⟨⟨Z519,(R Z4130 u63 63),Z519,Z519⟩,(R u121 Z1276 121),Z2227,Z3252⟩,⟨Z788,Z1558,Z2414,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3963 u14 14),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z970,Z1845,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),(R u120 Z2049 120),(R u120 Z2907 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4161 u63 63),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2250,Z3319⟩,⟨Z811,Z1614,(R (R Z2460 u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨Z156,Z3984,Z156,Z156⟩,Z1002,(R u37 Z1880 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z401 1),Z4083,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨(R u74 Z689 74),Z1423,(R u37 Z2285 37),Z3424⟩,⟨Z875,Z1657,(R u57 Z2497 57),Z3900⟩⟩,⟨⟨⟨Z189,Z4004,Z189,Z189⟩,(R u29 Z1034 29),(R u37 Z1907 37),(R u120 Z2780 120)⟩,⟨⟨(R u74 Z481 74),Z4105,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u120 Z1227 120),Z2170,(R u121 Z3038 121)⟩,⟨(R u71 Z748 71),(R (R (R u29 Z1472 29) u61 61) u157 157),Z2359,Z3519⟩,⟨Z899,Z1728,Z2560,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1791,Z2645⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),(R u37 (R u7 Z1973 7) 37),(R u120 Z2888 120)⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2232,Z3258⟩,⟨Z795,(R Z1578 u63 63),Z2424,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3968 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z977,Z1854,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2055,(R u120 Z2911 120)⟩,⟨(R u74 Z576 74),Z1378,Z2258,Z3324⟩,⟨(R u65 Z840 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2468,Z3820⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,Z1010,(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4087,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u120 Z1212 120),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R u7 Z710 7),Z1431,(R u101 Z2316 101),Z3441⟩,⟨Z879,(R u37 (R u1 Z1672 1) 37),Z2511,Z3904⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,Z1056,(R u37 Z1913 37),(R u120 Z2792 120)⟩,⟨⟨(R u74 Z485 74),Z4109,(R u74 Z485 74),(R u74 Z485 74)⟩,(R u57 Z1239 57),(R Z2194 u171 171),(R u121 Z3142 121)⟩,⟨Z758,(R u62 (R u29 Z1504 29) 62),Z2370,Z3545⟩,⟨Z904,Z1735,(R (R Z2567 u58 58) u178 178),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3952,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,Z1817,Z2650⟩,⟨⟨(R u71 Z330 71),Z4036,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2895 120)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R u74 Z1317 74),Z2236,Z3262⟩,⟨Z799,Z1588,Z2434,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3972 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z992 u28 28) u148 148),Z1865,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z366 71),Z4070,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2064,(R u57 Z2926 57)⟩,⟨(R u74 Z588 74),Z1388,Z2267,Z3352⟩,⟨(R u65 Z854 65),Z1641,Z2483,Z3854⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,Z1018,(R u101 Z1895 101),Z2748⟩,⟨⟨(R u74 Z470 74),Z4091,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1219,Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z722 7),(R Z1443 u124 124),Z2330,Z3469⟩,⟨Z884,(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3910⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4012,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u101 Z1934 101),Z2806⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,(R u57 (R u29 Z1248 29) 57),Z2219,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z775,Z1511,Z2383,Z3613⟩,⟨Z908,Z1752,(R Z2592 u122 122),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3959 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R Z1839 u164 164),Z2657⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R u7 Z1148 7),Z2029,(R u120 Z2902 120)⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,Z1353,(R u60 Z2240 60),Z3300⟩,⟨Z803,(R Z1600 u93 93),Z2450,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3979 u14 14) u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z997,Z1870,Z2700⟩,⟨⟨(R u71 Z370 71),Z4074,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨(R (R Z621 u5 5) u14 14),Z1392,(R Z2275 u124 124),Z3385⟩,⟨Z865,(R Z1653 u94 94),Z2487,Z3896⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,Z1022,(R u101 Z1901 101),(R u62 Z2770 62)⟩,⟨⟨(R u74 Z477 74),(R Z4101 u63 63),(R u74 Z477 74),(R u74 Z477 74)⟩,(R u120 Z1223 120),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3014 57)⟩,⟨(R u71 Z739 71),(R u29 Z1450 29),(R u62 Z2343 62),Z3491⟩,⟨Z892,Z1723,Z2541,Z3916⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4020,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1089,(R u101 Z1938 101),(R u120 Z2834 120)⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,(R u57 (R u29 Z1254 29) 57),Z2223,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z779 u14 14),Z1553,(R Z2408 u63 63),Z3644⟩,⟨Z914,Z1758,(R Z2615 u179 179),(R Z3939 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
